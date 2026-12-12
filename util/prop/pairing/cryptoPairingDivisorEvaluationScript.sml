(* Finite-list multiplicity divisors and cleared product evaluation.
   pairing_point_divisor_count identifies coefficients with occurrence
   counts; pairing_point_divisor_power_product turns equality away from an
   origin into a power/product identity when evaluation at the origin is
   one and values lie in the ring. These are not function valuations. *)

Theory cryptoPairingDivisorEvaluation
Ancestors
  cryptoPairingModel cryptoPairingReciprocity cryptoPairingWords
  ringLib sorting integer rich_list list arithmetic
Libs
  ringLib intLib

(* These coefficients count finite lists, with repetitions.  They are not
   valuations of functions.  The evaluation laws below are cleared product
   identities in any Ring, including at zero values. *)
Definition pairing_point_divisor_def:
  (pairing_point_divisor [] X = (0:int)) /\
  (pairing_point_divisor (P::Ps) X =
     pairing_delta P X + pairing_point_divisor Ps X)
End

Theorem pairing_point_divisor_count:
  !Ps X. pairing_point_divisor Ps X =
    &(LENGTH (FILTER ($= X) Ps))
Proof
  Induct >- simp[pairing_point_divisor_def] >>
  map_every qx_gen_tac [`P`, `x`] >>
  Cases_on `P = x` >>
  simp[pairing_point_divisor_def, FILTER, pairing_delta_def, INT, EQ_SYM_EQ] >>
  metis_tac[INT_ADD_COMM]
QED

Theorem pairing_point_divisor_append:
  !Ps Qs X. pairing_point_divisor (Ps ++ Qs) X =
    pairing_point_divisor Ps X + pairing_point_divisor Qs X
Proof
  Induct >> simp[pairing_point_divisor_def, INT_ADD_ASSOC]
QED

Theorem pairing_point_divisor_replicate:
  !n P X. pairing_point_divisor (REPLICATE n P) X =
    (&n) * pairing_delta P X
Proof
  Induct >>
  simp[pairing_point_divisor_def, REPLICATE, INT, INT_RDISTRIB] >>
  metis_tac[INT_ADD_COMM]
QED

Theorem pairing_point_divisor_perm:
  !Ps Qs. PERM Ps Qs <=>
    !X. pairing_point_divisor Ps X = pairing_point_divisor Qs X
Proof
  simp[PERM_alt, pairing_point_divisor_count]
QED

Theorem pairing_point_divisor_signed_perm:
  (!X. pairing_point_divisor pn X - pairing_point_divisor pd X =
       pairing_point_divisor rn X - pairing_point_divisor rd X) ==>
  PERM (pn ++ rd) (rn ++ pd)
Proof
  strip_tac >>
  PURE_REWRITE_TAC[pairing_point_divisor_perm, pairing_point_divisor_append] >>
  qx_gen_tac `x` >>
  first_x_assum (qspec_then `x` mp_tac) >> intLib.ARITH_TAC
QED

Theorem pairing_ring_product_perm_carrier:
  !xs ys. PERM xs ys ==>
    (EVERY (\x. x IN ring_carrier r) xs <=>
     EVERY (\x. x IN ring_carrier r) ys) /\
    (EVERY (\x. x IN ring_carrier r) xs ==>
     pairing_ring_product (r:'a Ring) xs = pairing_ring_product r ys)
Proof
  ho_match_mp_tac PERM_IND >>
  simp[pairing_ring_product_def, EVERY_DEF] >>
  rpt strip_tac >- metis_tac[] >>
  `pairing_ring_product r ys IN ring_carrier r` by
    metis_tac[pairing_ring_product_carrier] >>
  ringLib.RING_TAC
QED

Theorem pairing_ring_product_perm:
  !xs ys. PERM xs ys /\ EVERY (\x. x IN ring_carrier r) xs ==>
    pairing_ring_product (r:'a Ring) xs = pairing_ring_product r ys
Proof
  metis_tac[pairing_ring_product_perm_carrier]
QED

Theorem pairing_point_divisor_cleared_product:
  !pn pd rn rd.
  EVERY (\P. kappa P IN ring_carrier r) (pn ++ pd ++ rn ++ rd) /\
  (!X. pairing_point_divisor pn X - pairing_point_divisor pd X =
       pairing_point_divisor rn X - pairing_point_divisor rd X) ==>
  ring_mul r (pairing_ring_product (r:'a Ring) (MAP kappa pn))
             (pairing_ring_product r (MAP kappa rd)) =
  ring_mul r (pairing_ring_product r (MAP kappa rn))
             (pairing_ring_product r (MAP kappa pd))
Proof
  rpt strip_tac >> fs[EVERY_APPEND] >>
  `PERM (MAP kappa (pn ++ rd)) (MAP kappa (rn ++ pd))` by
    metis_tac[pairing_point_divisor_signed_perm, PERM_MAP] >>
  `pairing_ring_product r (MAP kappa (pn ++ rd)) =
   pairing_ring_product r (MAP kappa (rn ++ pd))` by
    (irule pairing_ring_product_perm >> simp[EVERY_MAP, EVERY_APPEND]) >>
  pop_assum mp_tac >>
  ASM_SIMP_TAC bool_ss
    [MAP_APPEND, pairing_ring_product_append, EVERY_MAP]
QED

Theorem pairing_point_divisor_filter_origin:
  !Ps X. pairing_point_divisor (FILTER (\P. P <> origin) Ps) X =
    if X = origin then 0 else pairing_point_divisor Ps X
Proof
  Induct >> simp[pairing_point_divisor_def] >>
  map_every qx_gen_tac [`P`, `x`] >>
  Cases_on `P = origin` >> Cases_on `x = origin` >>
  simp[FILTER, pairing_point_divisor_def, pairing_delta_def, EQ_SYM_EQ]
QED

(* The origin value is a chosen unit normalization, not evaluation of a
   rational function at its infinity pole. *)
Theorem pairing_ring_product_filter_origin:
  !Ps. kappa origin = ring_1 r /\
    EVERY (\P. kappa P IN ring_carrier r) Ps ==>
    pairing_ring_product (r:'a Ring)
      (MAP kappa (FILTER (\P. P <> origin) Ps)) =
    pairing_ring_product r (MAP kappa Ps)
Proof
  Induct >> simp[pairing_ring_product_def] >>
  rpt strip_tac >> Cases_on `h = origin` >>
  fs[FILTER, pairing_ring_product_def, RING_MUL_LID,
     pairing_ring_product_carrier, EVERY_MAP]
QED

Theorem pairing_point_divisor_off_origin_product:
  !pn pd rn rd.
  kappa origin = ring_1 r /\
  EVERY (\P. kappa P IN ring_carrier r) (pn ++ pd ++ rn ++ rd) /\
  (!X. X <> origin ==>
       pairing_point_divisor pn X - pairing_point_divisor pd X =
       pairing_point_divisor rn X - pairing_point_divisor rd X) ==>
  ring_mul r (pairing_ring_product (r:'a Ring) (MAP kappa pn))
             (pairing_ring_product r (MAP kappa rd)) =
  ring_mul r (pairing_ring_product r (MAP kappa rn))
             (pairing_ring_product r (MAP kappa pd))
Proof
  rpt strip_tac >> fs[EVERY_APPEND] >>
  `ring_mul r
     (pairing_ring_product r (MAP kappa (FILTER (\P. P <> origin) pn)))
     (pairing_ring_product r (MAP kappa (FILTER (\P. P <> origin) rd))) =
   ring_mul r
     (pairing_ring_product r (MAP kappa (FILTER (\P. P <> origin) rn)))
     (pairing_ring_product r (MAP kappa (FILTER (\P. P <> origin) pd)))` by
    (irule pairing_point_divisor_cleared_product >> conj_tac
     >- (qx_gen_tac `x` >> Cases_on `x = origin` >>
         simp[pairing_point_divisor_filter_origin]) >>
     fs[EVERY_MEM, MEM_APPEND, MEM_FILTER] >> metis_tac[]) >>
  pop_assum mp_tac >>
  ASM_SIMP_TAC bool_ss [pairing_ring_product_filter_origin]
QED

Theorem pairing_ring_product_replicate:
  !n P.
  pairing_ring_product (r:'a Ring) (MAP kappa (REPLICATE n P)) =
  ring_pow r (kappa P) n
Proof
  Induct >>
  ASM_SIMP_TAC bool_ss
    [REPLICATE, MAP, pairing_ring_product_def, ring_pow]
QED

Theorem pairing_ring_mul_right_unit[local]:
  x IN ring_carrier r ==> ring_mul (r:'a Ring) x (ring_1 r) = x
Proof
  metis_tac[RING_MUL_SYM, RING_1, RING_MUL_LID]
QED

Theorem pairing_point_divisor_power_product:
  !pn pd n P.
  kappa origin = ring_1 r /\
  kappa P IN ring_carrier r /\
  EVERY (\Q. kappa Q IN ring_carrier r) (pn ++ pd) /\
  (!X. X <> origin ==>
       pairing_point_divisor pn X - pairing_point_divisor pd X =
       (&n) * pairing_delta P X) ==>
  pairing_ring_product (r:'a Ring) (MAP kappa pn) =
  ring_mul r (ring_pow r (kappa P) n)
             (pairing_ring_product r (MAP kappa pd))
Proof
  rpt strip_tac >> fs[EVERY_APPEND] >>
  `EVERY (\Q. kappa Q IN ring_carrier r)
    (pn ++ pd ++ REPLICATE n P ++ [])` by
    simp[EVERY_APPEND, EVERY_REPLICATE] >>
  `!X. X <> origin ==>
     pairing_point_divisor pn X - pairing_point_divisor pd X =
     pairing_point_divisor (REPLICATE n P) X -
     pairing_point_divisor [] X` by
    simp[pairing_point_divisor_replicate, pairing_point_divisor_def] >>
  `ring_mul r (pairing_ring_product r (MAP kappa pn))
              (pairing_ring_product r (MAP kappa [])) =
   ring_mul r (pairing_ring_product r (MAP kappa (REPLICATE n P)))
              (pairing_ring_product r (MAP kappa pd))` by
    metis_tac[pairing_point_divisor_off_origin_product] >>
  pop_assum mp_tac >>
  ASM_SIMP_TAC bool_ss
    [MAP, pairing_ring_product_def, pairing_ring_product_replicate,
     pairing_ring_mul_right_unit, pairing_ring_product_carrier, EVERY_MAP]
QED

Theorem pairing_point_divisor_nil[simp]:
  pairing_point_divisor [] X = (0:int)
Proof
  REWRITE_TAC[pairing_point_divisor_def]
QED

Theorem pairing_point_divisor_cons[simp]:
  pairing_point_divisor (P::Ps) X =
  pairing_delta P X + pairing_point_divisor Ps X
Proof
  REWRITE_TAC[pairing_point_divisor_def]
QED
