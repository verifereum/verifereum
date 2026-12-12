(* Concrete factor words realizing the recursive geometric Miller fraction.
   pairing_factor_word_divisor computes the factor boundary and
   pairing_miller_word_geometric equates word fractions with geometric
   Miller values for on-curve source and target points.
   pairing_miller_word_regular_outside proves regularity away from support. *)

Theory cryptoPairingMillerGeometry
Ancestors
  cryptoPairingGeometry cryptoPairingSupport cryptoPairingModel
  cryptoPairingMiller cryptoPairingCocycle cryptoPairingWordGeometry
  cryptoPairingWords cryptoPairingDivisorEvaluation cryptoPairingReciprocity
  shortWeierstrass shortWeierstrassGroup field ring group monoid
  integer arithmetic pred_set list
Libs
  intLib

val _ = Parse.hide "X";
val _ = temp_overload_on ("+", numSyntax.plus_tm);

(* This records the actual primitive factors in the existing scalar-linear
   geometric recurrence.  It is not a binary implementation specification. *)
Definition pairing_miller_word_def:
  (pairing_miller_word (r:'a ring) a b P 0 = ([],[])) /\
  (pairing_miller_word r a b P (SUC n) =
     let prev = pairing_miller_word r a b P n;
         d = pairing_factor_intersections r a b ((sw_group r a b).exp P n) P
     in (FST d::FST prev,SND d::SND prev))
End

Definition pairing_word_completed_divisor_def:
  pairing_word_completed_divisor (r:'a ring) fn fd X =
    integer$int_sub (pairing_word_divisor r fn fd X)
      (integer$int_mul
        (integer$int_sub
          (integer$int_of_num (LENGTH (pairing_word_points r fn)))
          (integer$int_of_num (LENGTH (pairing_word_points r fd))))
        (pairing_delta ECInfinity X))
End

val PAIR_POINT_MAP = prove
  (``(\(x:'a,y). ECAffine x y) = (\p. ECAffine (FST p) (SND p))``,
   REWRITE_TAC [FUN_EQ_THM] >> gen_tac >> PairCases_on `x` >> simp[]);

Theorem pairing_word_points_nil:
  pairing_word_points (r:'a ring) [] = []
Proof
  REWRITE_TAC [pairing_word_points_def, pairing_word_roots_def, MAP, FLAT]
QED

Theorem pairing_word_points_cons:
  pairing_word_points (r:'a ring) (d::ds) =
  pairing_intersection_points (toRing r) d ++ pairing_word_points r ds
Proof
  REWRITE_TAC
    [pairing_word_points_def, PAIR_POINT_MAP, pairing_word_roots_def,
     MAP, FLAT, MAP_APPEND, pairing_intersection_points_def] >>
  REFL_TAC
QED

Theorem pairing_word_completed_divisor_nil:
  pairing_word_completed_divisor (r:'a ring) [] [] X = 0
Proof
  REWRITE_TAC
    [pairing_word_completed_divisor_def, pairing_word_divisor_def,
     pairing_word_points_nil, pairing_point_divisor_def, LENGTH] >>
  intLib.ARITH_TAC
QED

Theorem pairing_word_completed_divisor_cons:
  pairing_word_completed_divisor (r:'a ring) (dn::fn) (dd::fd) X =
  integer$int_add
    (integer$int_sub
      (pairing_intersection_boundary (toRing r) dn X)
      (pairing_intersection_boundary (toRing r) dd X))
    (pairing_word_completed_divisor r fn fd X)
Proof
  REWRITE_TAC
    [pairing_word_completed_divisor_def, pairing_word_divisor_def,
     pairing_word_points_cons, pairing_point_divisor_append,
     pairing_intersection_boundary_def, LENGTH_APPEND, INT_ADD,
     INT_RDISTRIB, INT_SUB_RDISTRIB] >>
  intLib.ARITH_TAC
QED

val SW_POINT_MEM = prove
  (``(P:'a sw_point) IN sw_points r a b <=> sw_on_curve r a b P``,
   simp[sw_points_def]);

Theorem pairing_scalar_on_curve:
  ShortWeierstrassCurve (r:'a ring) a b /\ sw_on_curve r a b P ==>
  sw_on_curve r a b ((sw_group r a b).exp P n)
Proof
  metis_tac[short_weierstrass_group, group_exp_element, sw_group_carrier,
            SW_POINT_MEM]
QED

Theorem pairing_miller_word_valid:
  ShortWeierstrassCurve (r:'a ring) a b /\ sw_on_curve r a b P ==>
  !n. pairing_word_valid (toRing r) a b
        (FST (pairing_miller_word r a b P n)) /\
      pairing_word_valid (toRing r) a b
        (SND (pairing_miller_word r a b P n))
Proof
  strip_tac >> Induct >-
    simp[pairing_miller_word_def, pairing_word_valid_def, EVERY_DEF] >>
  `pairing_intersection_valid (toRing r) a b
      (FST (pairing_factor_intersections r a b
        ((sw_group r a b).exp P n) P)) /\
   pairing_intersection_valid (toRing r) a b
      (SND (pairing_factor_intersections r a b
        ((sw_group r a b).exp P n) P))` by
    metis_tac[pairing_factor_intersections_valid, pairing_scalar_on_curve] >>
  fs[pairing_miller_word_def, LET_THM, pairing_word_valid_def, EVERY_DEF]
QED

Theorem pairing_miller_word_boundary_sum:
  ShortWeierstrassCurve (r:'a ring) a b /\ sw_on_curve r a b P ==>
  !n. pairing_word_completed_divisor r
        (FST (pairing_miller_word r a b P n))
        (SND (pairing_miller_word r a b P n)) X =
      pairing_miller_divisor_sum (sw_group r a b) P n X
Proof
  strip_tac >> Induct >-
    simp[pairing_miller_word_def, pairing_word_completed_divisor_nil,
         pairing_miller_divisor_sum_def] >>
  `integer$int_sub
     (pairing_intersection_boundary (toRing r)
       (FST (pairing_factor_intersections r a b
         ((sw_group r a b).exp P n) P)) X)
     (pairing_intersection_boundary (toRing r)
       (SND (pairing_factor_intersections r a b
         ((sw_group r a b).exp P n) P)) X) =
   pairing_boundary (sw_group r a b) ((sw_group r a b).exp P n) P X` by
    metis_tac[pairing_factor_intersections_boundary, pairing_scalar_on_curve] >>
  ASM_SIMP_TAC std_ss
    [pairing_miller_word_def, LET_THM, pairing_word_completed_divisor_cons,
     pairing_miller_divisor_sum_def] >>
  intLib.ARITH_TAC
QED

Theorem pairing_miller_word_boundary:
  ShortWeierstrassCurve (r:'a ring) a b /\ sw_on_curve r a b P ==>
  !n. pairing_word_completed_divisor r
        (FST (pairing_miller_word r a b P n))
        (SND (pairing_miller_word r a b P n)) X =
      pairing_miller_divisor (sw_group r a b) P n X
Proof
  metis_tac[pairing_miller_word_boundary_sum,
            pairing_miller_divisor_sum_invariant, short_weierstrass_group,
            sw_group_carrier, SW_POINT_MEM]
QED

Theorem pairing_miller_word_divisor:
  ShortWeierstrassCurve (r:'a ring) a b /\ sw_on_curve r a b P /\
  X <> ECInfinity ==>
  !n. pairing_word_divisor r
        (FST (pairing_miller_word r a b P n))
        (SND (pairing_miller_word r a b P n)) X =
      pairing_miller_divisor (sw_group r a b) P n X
Proof
  rpt strip_tac >>
  `pairing_delta ECInfinity X = 0` by metis_tac[pairing_delta_def] >>
  MP_TAC pairing_miller_word_boundary >>
  ASM_SIMP_TAC std_ss
    [pairing_word_completed_divisor_def, INT_MUL_RZERO, INT_SUB_RZERO]
QED

Theorem pairing_word_value_nil_native:
  Field (r:'a ring) ==>
  pairing_word_value (toRing r) [] (x,y) = r.prod.id
Proof
  rpt strip_tac >>
  ASM_SIMP_TAC bool_ss
    [pairing_word_value_def, pairing_ring_product_def, MAP,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]
QED

Theorem pairing_word_value_cons_native:
  Field (r:'a ring) ==>
  pairing_word_value (toRing r) (d::ds) (x,y) =
  r.prod.op (pairing_intersection_value (toRing r) d (x,y))
    (pairing_word_value (toRing r) ds (x,y))
Proof
  rpt strip_tac >>
  ASM_SIMP_TAC bool_ss
    [pairing_word_value_def, pairing_ring_product_def, MAP,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]
QED

Theorem pairing_word_value_native_carrier:
  Field (r:'a ring) /\ pairing_word_valid (toRing r) a b ds /\
  x IN r.carrier /\ y IN r.carrier ==>
  pairing_word_value (toRing r) ds (x,y) IN r.carrier
Proof
  rpt strip_tac >>
  `x IN ring_carrier (toRing r) /\ y IN ring_carrier (toRing r)` by
    ASM_SIMP_TAC bool_ss
      [MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
  `pairing_word_value (toRing r) ds (x,y) IN ring_carrier (toRing r)` by
    metis_tac[pairing_word_value_carrier] >>
  qpat_x_assum `_ IN ring_carrier (toRing r)` MP_TAC >>
  ASM_SIMP_TAC bool_ss
    [MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]
QED

Theorem pairing_intersection_value_native_carrier:
  Field (r:'a ring) /\ pairing_intersection_valid (toRing r) a b d /\
  x IN r.carrier /\ y IN r.carrier ==>
  pairing_intersection_value (toRing r) d (x,y) IN r.carrier
Proof
  rpt strip_tac >>
  `x IN ring_carrier (toRing r) /\ y IN ring_carrier (toRing r)` by
    ASM_SIMP_TAC bool_ss
      [MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
  `pairing_intersection_value (toRing r) d (x,y) IN ring_carrier (toRing r)` by
    metis_tac[pairing_intersection_value_carrier] >>
  ACCEPT_TAC
    (PURE_REWRITE_RULE
       [MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]
       (ASSUME ``pairing_intersection_value (toRing r) d (x,y)
                   IN ring_carrier (toRing r)``))
QED

Theorem pairing_miller_word_value:
  ShortWeierstrassCurve (r:'a ring) a b /\ sw_on_curve r a b P /\
  x IN r.carrier /\ y IN r.carrier ==>
  !n. pairing_word_fraction r
        (FST (pairing_miller_word r a b P n))
        (SND (pairing_miller_word r a b P n)) (ECAffine x y) =
      pairing_miller_fraction r a b P n x y
Proof
  strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  Induct >-
    simp[pairing_miller_word_def, pairing_word_fraction_def,
         pairing_word_value_nil_native, pairing_miller_fraction_def] >>
  `pairing_word_value (toRing r)
      (FST (pairing_miller_word r a b P n)) (x,y) IN r.carrier /\
   pairing_word_value (toRing r)
      (SND (pairing_miller_word r a b P n)) (x,y) IN r.carrier` by
    metis_tac[pairing_word_value_native_carrier, pairing_miller_word_valid] >>
  `pairing_intersection_valid (toRing r) a b
      (FST (pairing_factor_intersections r a b
        ((sw_group r a b).exp P n) P)) /\
   pairing_intersection_valid (toRing r) a b
      (SND (pairing_factor_intersections r a b
        ((sw_group r a b).exp P n) P))` by
    metis_tac[pairing_factor_intersections_valid, pairing_scalar_on_curve] >>
  `pairing_intersection_value (toRing r)
      (FST (pairing_factor_intersections r a b
        ((sw_group r a b).exp P n) P)) (x,y) IN r.carrier /\
   pairing_intersection_value (toRing r)
      (SND (pairing_factor_intersections r a b
        ((sw_group r a b).exp P n) P)) (x,y) IN r.carrier` by
    metis_tac[pairing_intersection_value_native_carrier] >>
  `pairing_factor r a b ((sw_group r a b).exp P n) P x y =
    (pairing_intersection_value (toRing r)
       (FST (pairing_factor_intersections r a b
         ((sw_group r a b).exp P n) P)) (x,y),
     pairing_intersection_value (toRing r)
       (SND (pairing_factor_intersections r a b
         ((sw_group r a b).exp P n) P)) (x,y))` by
    metis_tac[pairing_factor_intersections_value, pairing_scalar_on_curve] >>
  qpat_x_assum `pairing_word_fraction _ _ _ _ = _`
    (fn th =>
      ASM_SIMP_TAC std_ss
        [pairing_miller_word_def, LET_THM, pairing_word_fraction_def,
         pairing_word_value_cons_native, pairing_miller_fraction_def,
         pairing_fraction_mul_def,
         GSYM (PURE_REWRITE_RULE [pairing_word_fraction_def] th)] >>
      ASM_SIMP_TAC bool_ss [field_mult_comm])
QED

Theorem pairing_miller_word_source_support:
  ShortWeierstrassCurve (r:'a ring) a b /\ ECInfinity IN src /\ P IN src /\
  (!U. U IN src ==> sw_on_curve r a b U) /\
  (!U V. U IN src /\ V IN src ==> sw_add r a b U V IN src) /\
  (!U. U IN src ==> sw_neg r U IN src) ==>
  !n. EVERY (\U. U IN src)
        (pairing_word_points r (FST (pairing_miller_word r a b P n))) /\
      EVERY (\U. U IN src)
        (pairing_word_points r (SND (pairing_miller_word r a b P n)))
Proof
  strip_tac >> Induct >-
    simp[pairing_miller_word_def, pairing_word_points_nil, EVERY_DEF] >>
  `(sw_group r a b).exp P n IN src` by
    metis_tac[pairing_closed_source_scalar] >>
  `EVERY (\U. U IN src)
      (pairing_intersection_points (toRing r)
        (FST (pairing_factor_intersections r a b
          ((sw_group r a b).exp P n) P))) /\
   EVERY (\U. U IN src)
      (pairing_intersection_points (toRing r)
        (SND (pairing_factor_intersections r a b
          ((sw_group r a b).exp P n) P)))` by
    metis_tac[pairing_factor_root_support] >>
  fs[pairing_miller_word_def, LET_THM, pairing_word_points_cons, EVERY_APPEND]
QED

Definition pairing_factor_word_def:
  pairing_factor_word (r:'a ring) a b P Q =
    ([FST (pairing_factor_intersections r a b P Q)],
     [SND (pairing_factor_intersections r a b P Q)])
End

Theorem pairing_factor_word_points:
  pairing_word_points (r:'a ring)
    (FST (pairing_factor_word r a b P Q)) =
      pairing_intersection_points (toRing r)
        (FST (pairing_factor_intersections r a b P Q)) /\
  pairing_word_points r (SND (pairing_factor_word r a b P Q)) =
      pairing_intersection_points (toRing r)
        (SND (pairing_factor_intersections r a b P Q))
Proof
  simp[pairing_factor_word_def, pairing_word_points_cons, pairing_word_points_nil]
QED

Theorem pairing_factor_word_completed:
  pairing_word_completed_divisor (r:'a ring)
    (FST (pairing_factor_word r a b P Q))
    (SND (pairing_factor_word r a b P Q)) X =
  integer$int_sub
    (pairing_intersection_boundary (toRing r)
      (FST (pairing_factor_intersections r a b P Q)) X)
    (pairing_intersection_boundary (toRing r)
      (SND (pairing_factor_intersections r a b P Q)) X)
Proof
  simp[pairing_factor_word_def, pairing_word_completed_divisor_cons,
       pairing_word_completed_divisor_nil, INT_ADD_RID]
QED

Theorem pairing_factor_word_valid:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q ==>
  pairing_word_valid (toRing r) a b
    (FST (pairing_factor_word r a b P Q)) /\
  pairing_word_valid (toRing r) a b
    (SND (pairing_factor_word r a b P Q))
Proof
  simp[pairing_factor_word_def, pairing_word_valid_def, EVERY_DEF] >>
  metis_tac[pairing_factor_intersections_valid]
QED

Theorem pairing_factor_word_value:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  x IN r.carrier /\ y IN r.carrier ==>
  pairing_word_fraction r
    (FST (pairing_factor_word r a b P Q))
    (SND (pairing_factor_word r a b P Q)) (ECAffine x y) =
  pairing_factor r a b P Q x y
Proof
  strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  `pairing_intersection_value (toRing r)
      (FST (pairing_factor_intersections r a b P Q)) (x,y) IN r.carrier /\
   pairing_intersection_value (toRing r)
      (SND (pairing_factor_intersections r a b P Q)) (x,y) IN r.carrier` by
    metis_tac[pairing_intersection_value_native_carrier,
              pairing_factor_intersections_valid] >>
  `pairing_factor r a b P Q x y =
    (pairing_intersection_value (toRing r)
       (FST (pairing_factor_intersections r a b P Q)) (x,y),
     pairing_intersection_value (toRing r)
       (SND (pairing_factor_intersections r a b P Q)) (x,y))` by
    metis_tac[pairing_factor_intersections_value] >>
  ASM_SIMP_TAC std_ss
    [pairing_factor_word_def, pairing_word_fraction_def,
     pairing_word_value_cons_native, pairing_word_value_nil_native,
     field_mult_rone]
QED

Theorem pairing_factor_word_divisor:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\ X <> ECInfinity ==>
  pairing_word_divisor r
    (FST (pairing_factor_word r a b P Q))
    (SND (pairing_factor_word r a b P Q)) X =
  pairing_boundary (sw_group r a b) P Q X
Proof
  rpt strip_tac >>
  `pairing_delta ECInfinity X = 0` by metis_tac[pairing_delta_def] >>
  `pairing_word_completed_divisor r
     (FST (pairing_factor_word r a b P Q))
     (SND (pairing_factor_word r a b P Q)) X =
   pairing_boundary (sw_group r a b) P Q X` by
    metis_tac[pairing_factor_word_completed,
              pairing_factor_intersections_boundary] >>
  ACCEPT_TAC
    (PURE_REWRITE_RULE
       [pairing_word_completed_divisor_def,
        ASSUME ``pairing_delta ECInfinity X = 0``,
        INT_MUL_RZERO, INT_SUB_RZERO]
       (ASSUME ``pairing_word_completed_divisor r
          (FST (pairing_factor_word r a b P Q))
          (SND (pairing_factor_word r a b P Q)) X =
        pairing_boundary (sw_group r a b) P Q X``))
QED

Theorem pairing_miller_word_regular_outside:
  ShortWeierstrassCurve (r:'a ring) a b /\ ECInfinity IN src /\ P IN src /\
  (!U. U IN src ==> sw_on_curve r a b U) /\
  (!U V. U IN src /\ V IN src ==> sw_add r a b U V IN src) /\
  (!U. U IN src ==> sw_neg r U IN src) /\
  sw_on_curve r a b (ECAffine x y) /\ ~(ECAffine x y IN src) ==>
  !n. pairing_fraction_regular r
        (pairing_word_fraction r
          (FST (pairing_miller_word r a b P n))
          (SND (pairing_miller_word r a b P n)) (ECAffine x y))
Proof
  rpt strip_tac >>
  `Field r /\ x IN r.carrier /\ y IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  `!U V. U IN src /\ V IN src ==>
      pairing_fraction_regular r (pairing_factor r a b U V x y)` by
    metis_tac[pairing_closed_source_factor_regular] >>
  `pairing_miller_regular r a b P n x y` by
    metis_tac[pairing_closed_source_miller_regular] >>
  metis_tac[pairing_miller_fraction_regular, pairing_miller_word_value]
QED

Theorem pairing_miller_fraction_infinity:
  Field (r:'a ring) ==>
  !n. pairing_miller_fraction r a b ECInfinity n x y =
        (r.prod.id, r.prod.id)
Proof
  strip_tac >> Induct >>
  ASM_SIMP_TAC std_ss
    [pairing_miller_fraction_def, pairing_factor_infinity,
     pairing_fraction_mul_def, field_mult_lone, field_one_element]
QED

Theorem pairing_miller_word_geometric:
  !tgt. ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b tgt ==>
  !n. pairing_word_fraction r
        (FST (pairing_miller_word r a b P n))
        (SND (pairing_miller_word r a b P n)) tgt =
      pairing_geometric_miller r a b n P tgt
Proof
  rpt strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  Cases_on `tgt` >-
    simp[pairing_word_fraction_def, pairing_geometric_miller_def] >>
  fs[sw_on_curve_ECAffine, pairing_geometric_miller_def] >>
  Cases_on `P = ECInfinity` >>
  simp[pairing_miller_word_value, pairing_miller_fraction_infinity]
QED
