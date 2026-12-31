(* Products and signed reciprocity for finite lists of intersection descriptors.
   pairing_word_evaluation_reciprocity relates products over the two root
   lists with the odd-degree sign; pairing_signed_word_cleared_reciprocity
   extends this to numerator/denominator words without division. Validity
   and ring-carrier hypotheses are explicit, so zero evaluations are allowed. *)

Theory cryptoPairingWords
Ancestors
  cryptoPairingReciprocity ringLib list arithmetic
Libs
  ringLib

(* Positive words are products of the actual monic-y line, vertical and unit
   descriptors from Reciprocity.  FLAT preserves every repeated intersection.
   These are finite evaluation identities, not asserted valuations or a full
   Weil reciprocity theorem. *)
Overload "*"[local] = ``ring_mul (r:'a Ring)``

Definition pairing_word_value_def:
  pairing_word_value (r:'a Ring) ds p =
    pairing_ring_product r
      (MAP (\d. pairing_intersection_value r d p) ds)
End

Definition pairing_word_roots_def:
  pairing_word_roots (r:'a Ring) ds =
    FLAT (MAP (pairing_intersection_roots r) ds)
End

Definition pairing_word_valid_def:
  pairing_word_valid (r:'a Ring) a b ds <=>
    EVERY (pairing_intersection_valid r a b) ds
End

Definition pairing_word_odd_def:
  (pairing_word_odd [] = F) /\
  (pairing_word_odd (d::ds) =
    (pairing_intersection_odd d <> pairing_word_odd ds))
End

Definition pairing_word_cross_def:
  pairing_word_cross (r:'a Ring) fs gs =
    pairing_ring_product r
      (MAP (\f. pairing_ring_product r
                  (MAP (pairing_intersection_cross r f) gs)) fs)
End

Definition pairing_sign_def:
  pairing_sign (r:'a Ring) b x = if b then ring_neg r x else x
End

val primitive_carrier =
  SIMP_RULE bool_ss [EVERY_DEF] pairing_intersection_cross_carrier;

Theorem pairing_sign_mul:
  x IN ring_carrier r /\ y IN ring_carrier r ==>
  pairing_sign r b x * pairing_sign r c y =
    pairing_sign (r:'a Ring) (b <> c) (x * y)
Proof
  Cases_on `b` >> Cases_on `c` >> simp[pairing_sign_def] >>
  ringLib.RING_TAC
QED

Theorem pairing_ring_product_append:
  !xs ys.
  EVERY (\x. x IN ring_carrier r) xs /\
  EVERY (\x. x IN ring_carrier r) ys ==>
  pairing_ring_product (r:'a Ring) (xs ++ ys) =
    pairing_ring_product r xs * pairing_ring_product r ys
Proof
  Induct >>
  simp[pairing_ring_product_def, EVERY_DEF, RING_MUL_LID,
       pairing_ring_product_carrier] >>
  rpt strip_tac >> fs[] >> ringLib.RING_TAC >>
  metis_tac[pairing_ring_product_carrier]
QED

Theorem pairing_ring_product_map_flat:
  !xss.
  (!xs x. MEM xs xss /\ MEM x xs ==> f x IN ring_carrier r) ==>
  pairing_ring_product (r:'a Ring) (MAP f (FLAT xss)) =
    pairing_ring_product r
      (MAP (\xs. pairing_ring_product r (MAP f xs)) xss)
Proof
  Induct >- simp[pairing_ring_product_def] >>
  rpt strip_tac >>
  `(!x. MEM x h ==> f x IN ring_carrier r) /\
   (!xs x. MEM xs xss /\ MEM x xs ==> f x IN ring_carrier r)` by
    metis_tac[MEM] >>
  simp[FLAT, MAP_APPEND, MAP, pairing_ring_product_def] >>
  ASM_SIMP_TAC bool_ss
    [pairing_ring_product_append, EVERY_MAP, EVERY_MEM, MEM_FLAT] >>
  metis_tac[]
QED

Theorem pairing_ring_product_flat_map:
  !xs.
  (!x y. MEM x xs /\ MEM y (rs x) ==> v y IN ring_carrier r) ==>
  pairing_ring_product (r:'a Ring) (MAP v (FLAT (MAP rs xs))) =
    pairing_ring_product r
      (MAP (\x. pairing_ring_product r (MAP v (rs x))) xs)
Proof
  rpt strip_tac >>
  `!ys y. MEM ys (MAP rs xs) /\ MEM y ys ==> v y IN ring_carrier r` by
    (fs[MEM_MAP] >> metis_tac[]) >>
  drule pairing_ring_product_map_flat >>
  simp[MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem pairing_word_odd_degree:
  !ds. pairing_word_odd ds =
    ODD (LENGTH (pairing_word_roots (r:'a Ring) ds))
Proof
  Induct >>
  simp[pairing_word_odd_def, pairing_word_roots_def, ODD_ADD,
       GSYM pairing_intersection_odd_degree] >>
  metis_tac[]
QED

Theorem pairing_word_value_carrier:
  pairing_word_valid (r:'a Ring) a b ds /\
  x IN ring_carrier r /\ y IN ring_carrier r ==>
  pairing_word_value r ds (x,y) IN ring_carrier r
Proof
  rw[pairing_word_value_def, pairing_word_valid_def] >>
  irule pairing_ring_product_map_carrier >> fs[EVERY_MEM] >>
  metis_tac[pairing_intersection_value_carrier]
QED

Theorem pairing_word_cross_carrier:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b fs /\
  pairing_word_valid r a b gs ==>
  pairing_word_cross r fs gs IN ring_carrier r
Proof
  rw[pairing_word_cross_def, pairing_word_valid_def] >>
  irule pairing_ring_product_map_carrier >> rpt strip_tac >> BETA_TAC >>
  irule pairing_ring_product_map_carrier >> fs[EVERY_MEM] >>
  metis_tac[primitive_carrier]
QED

Theorem pairing_word_cross_nil:
  pairing_word_cross (r:'a Ring) [] gs = ring_1 r /\
  pairing_word_cross r fs [] = ring_1 r
Proof
  simp[pairing_word_cross_def, pairing_ring_product_def,
       pairing_ring_product_units]
QED

Theorem pairing_word_cross_cons_left:
  pairing_word_cross (r:'a Ring) (f::fs) gs =
    pairing_ring_product r (MAP (pairing_intersection_cross r f) gs) *
    pairing_word_cross r fs gs
Proof
  simp[pairing_word_cross_def, pairing_ring_product_def]
QED

Theorem pairing_word_cross_transpose:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b fs /\
  pairing_word_valid r a b gs ==>
  pairing_word_cross r fs gs =
    pairing_ring_product r
      (MAP (\g. pairing_ring_product r
                  (MAP (\f. pairing_intersection_cross r f g) fs)) gs)
Proof
  rw[pairing_word_cross_def, pairing_word_valid_def] >>
  HO_MATCH_MP_TAC pairing_ring_product_interchange >> fs[EVERY_MEM] >>
  metis_tac[primitive_carrier]
QED

Theorem pairing_word_signed_product:
  !ds. (!d. MEM d ds ==> v d IN ring_carrier r) ==>
  pairing_ring_product (r:'a Ring)
    (MAP (\d. pairing_sign r (b /\ pairing_intersection_odd d) (v d)) ds) =
    pairing_sign r (b /\ pairing_word_odd ds)
      (pairing_ring_product r (MAP v ds))
Proof
  Induct >-
    simp[pairing_word_odd_def, pairing_ring_product_def, pairing_sign_def] >>
  rpt strip_tac >>
  `v h IN ring_carrier r /\
   (!d. MEM d ds ==> v d IN ring_carrier r)` by metis_tac[MEM] >>
  `pairing_ring_product r (MAP v ds) IN ring_carrier r` by
    metis_tac[pairing_ring_product_map_carrier] >>
  ASM_SIMP_TAC bool_ss
    [MAP, pairing_ring_product_def, pairing_word_odd_def] >>
  ASM_SIMP_TAC bool_ss [pairing_sign_mul] >>
  Cases_on `b` >> simp[]
QED

(* The only exchange input here is the proved concrete resultant theorem. *)
Theorem pairing_word_row_reciprocity:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_intersection_valid (r:'a Ring) a b f /\
  pairing_word_valid r a b gs ==>
  pairing_ring_product r (MAP (pairing_intersection_cross r f) gs) =
    pairing_sign r (pairing_intersection_odd f /\ pairing_word_odd gs)
      (pairing_ring_product r
        (MAP (\g. pairing_intersection_cross r g f) gs))
Proof
  rpt strip_tac >>
  `pairing_ring_product r (MAP (pairing_intersection_cross r f) gs) =
   pairing_ring_product r
     (MAP (\g. pairing_sign r
                  (pairing_intersection_odd f /\ pairing_intersection_odd g)
                  (pairing_intersection_cross r g f)) gs)` by
    (AP_TERM_TAC >> irule MAP_CONG >>
     fs[pairing_word_valid_def, EVERY_MEM, pairing_sign_def] >>
     metis_tac[SIMP_RULE bool_ss [EVERY_DEF]
                 pairing_intersection_reciprocity]) >>
  ASM_REWRITE_TAC[] >> HO_MATCH_MP_TAC pairing_word_signed_product >>
  fs[pairing_word_valid_def, EVERY_MEM, EVERY_DEF] >>
  metis_tac[primitive_carrier]
QED

Theorem pairing_word_cross_signed_rows:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b fs /\
  pairing_word_valid r a b gs ==>
  pairing_word_cross r fs gs =
    pairing_ring_product r
      (MAP (\f. pairing_sign r
                  (pairing_word_odd gs /\ pairing_intersection_odd f)
                  (pairing_ring_product r
                    (MAP (\g. pairing_intersection_cross r g f) gs))) fs)
Proof
  rpt strip_tac >> REWRITE_TAC[pairing_word_cross_def] >> AP_TERM_TAC >>
  irule MAP_CONG >> fs[pairing_word_valid_def, EVERY_DEF, EVERY_MEM] >>
  rpt strip_tac >> ONCE_REWRITE_TAC[CONJ_COMM] >>
  irule pairing_word_row_reciprocity >>
  fs[pairing_word_valid_def, EVERY_MEM, EVERY_DEF] >>
  map_every qexists_tac [`a`,`b`] >> simp[]
QED

Theorem pairing_word_reciprocity:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b fs /\
  pairing_word_valid r a b gs ==>
  pairing_word_cross r fs gs =
    pairing_sign r (pairing_word_odd fs /\ pairing_word_odd gs)
      (pairing_word_cross r gs fs)
Proof
  rpt strip_tac >>
  `pairing_word_cross r gs fs =
   pairing_ring_product r
     (MAP (\f. pairing_ring_product r
                 (MAP (\g. pairing_intersection_cross r g f) gs)) fs)` by
    metis_tac[pairing_word_cross_transpose] >>
  ASM_SIMP_TAC bool_ss [pairing_word_cross_signed_rows] >>
  ONCE_REWRITE_TAC[CONJ_COMM] >>
  `pairing_word_cross r fs gs =
   pairing_ring_product r
     (MAP (\f. pairing_sign r
                 (pairing_word_odd gs /\ pairing_intersection_odd f)
                 (pairing_ring_product r
                   (MAP (\g. pairing_intersection_cross r g f) gs))) fs)` by
    metis_tac[pairing_word_cross_signed_rows] >>
  ASM_REWRITE_TAC[] >> HO_MATCH_MP_TAC pairing_word_signed_product >>
  rpt strip_tac >> BETA_TAC >> irule pairing_ring_product_map_carrier >>
  fs[pairing_word_valid_def, EVERY_DEF, EVERY_MEM] >>
  metis_tac[primitive_carrier]
QED

Theorem pairing_word_reciprocity_degree:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b fs /\
  pairing_word_valid r a b gs ==>
  pairing_word_cross r fs gs =
    if ODD (LENGTH (pairing_word_roots r fs)) /\
       ODD (LENGTH (pairing_word_roots r gs))
    then ring_neg r (pairing_word_cross r gs fs)
    else pairing_word_cross r gs fs
Proof
  REWRITE_TAC[GSYM pairing_word_odd_degree, GSYM pairing_sign_def] >>
  MATCH_ACCEPT_TAC pairing_word_reciprocity
QED

Theorem pairing_word_roots_on_curve:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b ds /\
  MEM (x,y) (pairing_word_roots r ds) ==>
  x IN ring_carrier r /\ y IN ring_carrier r /\
  ring_pow r y 2 =
    ring_add r (ring_add r (ring_pow r x 3) (ring_mul r a x)) b
Proof
  rw[pairing_word_roots_def, pairing_word_valid_def, MEM_FLAT, MEM_MAP] >>
  fs[EVERY_MEM] >>
  metis_tac[SIMP_RULE bool_ss [EVERY_DEF]
              pairing_intersection_roots_on_curve]
QED

Theorem pairing_word_root_evaluation_carrier:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_intersection_valid (r:'a Ring) a b d /\
  pairing_word_valid r a b gs /\ MEM p (pairing_word_roots r gs) ==>
  pairing_intersection_value r d p IN ring_carrier r
Proof
  Cases_on `p` >> rpt strip_tac >>
  rename1 `MEM (x,y) (pairing_word_roots r gs)` >>
  `x IN ring_carrier r /\ y IN ring_carrier r` by
    metis_tac[pairing_word_roots_on_curve] >>
  metis_tac[pairing_intersection_value_carrier]
QED

Theorem pairing_descriptor_word_evaluation:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_intersection_valid (r:'a Ring) a b d /\
  pairing_word_valid r a b gs ==>
  pairing_ring_product r
    (MAP (pairing_intersection_value r d) (pairing_word_roots r gs)) =
    pairing_ring_product r (MAP (pairing_intersection_cross r d) gs)
Proof
  rpt strip_tac >>
  `pairing_intersection_cross r d =
   (\g. pairing_ring_product r
          (MAP (pairing_intersection_value r d)
               (pairing_intersection_roots r g)))` by
    simp[FUN_EQ_THM, pairing_intersection_cross_def] >>
  ASM_REWRITE_TAC[pairing_word_roots_def] >>
  HO_MATCH_MP_TAC pairing_ring_product_flat_map >>
  gen_tac >> Cases >> rpt strip_tac >>
  fs[pairing_word_valid_def, EVERY_DEF, EVERY_MEM] >>
  metis_tac[SIMP_RULE bool_ss [EVERY_DEF]
              pairing_intersection_roots_on_curve,
            pairing_intersection_value_carrier]
QED

Theorem pairing_word_cross_evaluation:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b fs /\
  pairing_word_valid r a b gs ==>
  pairing_word_cross r fs gs =
    pairing_ring_product r
      (MAP (pairing_word_value r fs) (pairing_word_roots r gs))
Proof
  rpt strip_tac >>
  `pairing_word_cross r fs gs =
   pairing_ring_product r
     (MAP (\f. pairing_ring_product r
                 (MAP (pairing_intersection_value r f)
                      (pairing_word_roots r gs))) fs)` by
    (REWRITE_TAC[pairing_word_cross_def] >> AP_TERM_TAC >> irule MAP_CONG >>
     fs[pairing_word_valid_def, EVERY_DEF, EVERY_MEM] >> rpt strip_tac >>
     irule (GSYM pairing_descriptor_word_evaluation) >>
     map_every qexists_tac [`a`,`b`] >>
     simp[pairing_word_valid_def, EVERY_MEM]) >>
  `pairing_word_value r fs =
   (\p. pairing_ring_product r
          (MAP (\f. pairing_intersection_value r f p) fs))` by
    simp[FUN_EQ_THM, pairing_word_value_def] >>
  ASM_REWRITE_TAC[] >> HO_MATCH_MP_TAC pairing_ring_product_interchange >>
  rpt strip_tac >> rename1 `MEM d fs` >>
  `pairing_intersection_valid r a b d` by
    fs[pairing_word_valid_def, EVERY_MEM] >>
  metis_tac[pairing_word_root_evaluation_carrier]
QED

(* A concrete list-evaluation statement, with the sign computed from the
   actual finite intersection degrees, including multiplicity. *)
Theorem pairing_word_evaluation_reciprocity:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b fs /\
  pairing_word_valid r a b gs ==>
  pairing_ring_product r
    (MAP (pairing_word_value r fs) (pairing_word_roots r gs)) =
    if ODD (LENGTH (pairing_word_roots r fs)) /\
       ODD (LENGTH (pairing_word_roots r gs))
    then ring_neg r (pairing_ring_product r
           (MAP (pairing_word_value r gs) (pairing_word_roots r fs)))
    else pairing_ring_product r
           (MAP (pairing_word_value r gs) (pairing_word_roots r fs))
Proof
  rpt strip_tac >>
  `pairing_word_cross r fs gs = pairing_ring_product r
     (MAP (pairing_word_value r fs) (pairing_word_roots r gs))` by
    metis_tac[pairing_word_cross_evaluation] >>
  `pairing_word_cross r gs fs = pairing_ring_product r
     (MAP (pairing_word_value r gs) (pairing_word_roots r fs))` by
    metis_tac[pairing_word_cross_evaluation] >>
  `pairing_word_cross r fs gs =
   pairing_sign r (pairing_word_odd fs /\ pairing_word_odd gs)
     (pairing_word_cross r gs fs)` by
    metis_tac[pairing_word_reciprocity] >>
  fs[pairing_sign_def, GSYM pairing_word_odd_degree]
QED

Theorem pairing_sign_four_cleared[local]:
  x IN ring_carrier r /\ y IN ring_carrier r /\
  z IN ring_carrier r /\ w IN ring_carrier r ==>
  (pairing_sign r (p /\ q) x * pairing_sign r (s /\ t) y) * (w * z) =
    pairing_sign (r:'a Ring) ((p <> s) /\ (q <> t))
      ((x * y) * (pairing_sign r (p /\ t) z *
                  pairing_sign r (s /\ q) w))
Proof
  Cases_on `p` >> Cases_on `q` >> Cases_on `s` >> Cases_on `t` >>
  simp[pairing_sign_def] >> ringLib.RING_TAC
QED

(* A rational word is the pair of numerator and denominator descriptor
   lists.  A/B is its finite evaluation on the other word's signed list.
   We do not divide: zero values and all repeated intersections are legal. *)
Definition pairing_signed_word_numerator_def:
  pairing_signed_word_numerator (r:'a Ring) fn fd gn gd =
    pairing_word_cross r fn gn * pairing_word_cross r fd gd
End

Definition pairing_signed_word_denominator_def:
  pairing_signed_word_denominator (r:'a Ring) fn fd gn gd =
    pairing_word_cross r fn gd * pairing_word_cross r fd gn
End

Definition pairing_signed_word_odd_def:
  pairing_signed_word_odd fn fd = (pairing_word_odd fn <> pairing_word_odd fd)
End

Theorem pairing_signed_word_odd_degree:
  pairing_signed_word_odd fn fd =
    ODD (LENGTH (pairing_word_roots (r:'a Ring) fn) +
         LENGTH (pairing_word_roots r fd))
Proof
  simp[pairing_signed_word_odd_def, ODD_ADD, GSYM pairing_word_odd_degree]
QED

Theorem pairing_signed_word_carrier:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b fn /\
  pairing_word_valid r a b fd /\ pairing_word_valid r a b gn /\
  pairing_word_valid r a b gd ==>
  pairing_signed_word_numerator r fn fd gn gd IN ring_carrier r /\
  pairing_signed_word_denominator r fn fd gn gd IN ring_carrier r
Proof
  rw[pairing_signed_word_numerator_def, pairing_signed_word_denominator_def] >>
  irule RING_MUL >>
  metis_tac[SIMP_RULE bool_ss [EVERY_DEF] pairing_word_cross_carrier]
QED

Theorem pairing_signed_word_evaluation:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b fn /\
  pairing_word_valid r a b fd /\ pairing_word_valid r a b gn /\
  pairing_word_valid r a b gd ==>
  pairing_signed_word_numerator r fn fd gn gd =
    pairing_ring_product r
      (MAP (pairing_word_value r fn) (pairing_word_roots r gn)) *
    pairing_ring_product r
      (MAP (pairing_word_value r fd) (pairing_word_roots r gd)) /\
  pairing_signed_word_denominator r fn fd gn gd =
    pairing_ring_product r
      (MAP (pairing_word_value r fn) (pairing_word_roots r gd)) *
    pairing_ring_product r
      (MAP (pairing_word_value r fd) (pairing_word_roots r gn))
Proof
  strip_tac >>
  `pairing_word_cross r fn gn = pairing_ring_product r
     (MAP (pairing_word_value r fn) (pairing_word_roots r gn))` by
    metis_tac[pairing_word_cross_evaluation] >>
  `pairing_word_cross r fd gd = pairing_ring_product r
     (MAP (pairing_word_value r fd) (pairing_word_roots r gd))` by
    metis_tac[pairing_word_cross_evaluation] >>
  `pairing_word_cross r fn gd = pairing_ring_product r
     (MAP (pairing_word_value r fn) (pairing_word_roots r gd))` by
    metis_tac[pairing_word_cross_evaluation] >>
  `pairing_word_cross r fd gn = pairing_ring_product r
     (MAP (pairing_word_value r fd) (pairing_word_roots r gn))` by
    metis_tac[pairing_word_cross_evaluation] >>
  ASM_REWRITE_TAC
    [pairing_signed_word_numerator_def, pairing_signed_word_denominator_def]
QED

Theorem pairing_signed_word_cleared_reciprocity:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b fn /\
  pairing_word_valid r a b fd /\ pairing_word_valid r a b gn /\
  pairing_word_valid r a b gd ==>
  pairing_signed_word_numerator r fn fd gn gd *
    pairing_signed_word_denominator r gn gd fn fd =
  pairing_sign r
    (pairing_signed_word_odd fn fd /\ pairing_signed_word_odd gn gd)
    (pairing_signed_word_numerator r gn gd fn fd *
       pairing_signed_word_denominator r fn fd gn gd)
Proof
  rpt strip_tac >>
  `pairing_word_cross r fn gn =
   pairing_sign r (pairing_word_odd fn /\ pairing_word_odd gn)
     (pairing_word_cross r gn fn)` by
    metis_tac[pairing_word_reciprocity] >>
  `pairing_word_cross r fd gd =
   pairing_sign r (pairing_word_odd fd /\ pairing_word_odd gd)
     (pairing_word_cross r gd fd)` by
    metis_tac[pairing_word_reciprocity] >>
  `pairing_word_cross r fn gd =
   pairing_sign r (pairing_word_odd fn /\ pairing_word_odd gd)
     (pairing_word_cross r gd fn)` by
    metis_tac[pairing_word_reciprocity] >>
  `pairing_word_cross r fd gn =
   pairing_sign r (pairing_word_odd fd /\ pairing_word_odd gn)
     (pairing_word_cross r gn fd)` by
    metis_tac[pairing_word_reciprocity] >>
  ASM_REWRITE_TAC
    [pairing_signed_word_numerator_def, pairing_signed_word_denominator_def,
     pairing_signed_word_odd_def] >>
  irule pairing_sign_four_cleared >>
  metis_tac[pairing_word_cross_carrier]
QED

Theorem pairing_signed_word_cleared_reciprocity_degree:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b fn /\
  pairing_word_valid r a b fd /\ pairing_word_valid r a b gn /\
  pairing_word_valid r a b gd ==>
  pairing_signed_word_numerator r fn fd gn gd *
    pairing_signed_word_denominator r gn gd fn fd =
  if ODD (LENGTH (pairing_word_roots r fn) +
          LENGTH (pairing_word_roots r fd)) /\
     ODD (LENGTH (pairing_word_roots r gn) +
          LENGTH (pairing_word_roots r gd))
  then ring_neg r
         (pairing_signed_word_numerator r gn gd fn fd *
            pairing_signed_word_denominator r fn fd gn gd)
  else pairing_signed_word_numerator r gn gd fn fd *
         pairing_signed_word_denominator r fn fd gn gd
Proof
  REWRITE_TAC[GSYM pairing_signed_word_odd_degree, GSYM pairing_sign_def] >>
  MATCH_ACCEPT_TAC pairing_signed_word_cleared_reciprocity
QED
