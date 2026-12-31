(* Support bounds and regularity for concrete factor descriptors.
   pairing_factor_root_support locates factor roots in the source;
   pairing_closed_source_factor_regular proves nonzero numerator and
   denominator at an affine curve point outside an on-curve source closed
   under addition and negation. No generic pole avoidance is assumed. *)

Theory cryptoPairingSupport
Ancestors
  cryptoPairingGeometry cryptoPairingModel cryptoPairingCocycle
  cryptoPairingReciprocity shortWeierstrass shortWeierstrassGroup
  field ring group list pred_set

val _ = Parse.hide "X";

Theorem pairing_intersection_nonzero_outside:
  Field (r:'a ring) /\ a IN r.carrier /\ b IN r.carrier /\
  sw_on_curve r a b (ECAffine x y) /\
  pairing_intersection_valid (toRing r) a b d /\
  ~MEM (ECAffine x y) (pairing_intersection_points (toRing r) d) ==>
  pairing_intersection_value (toRing r) d (x,y) <> r.sum.id
Proof
  rpt strip_tac >>
  `MEM (x,y) (pairing_intersection_roots (toRing r) d)` by
    metis_tac[pairing_intersection_zero_complete] >>
  `MEM (ECAffine x y) (pairing_intersection_points (toRing r) d)` by
    (REWRITE_TAC [pairing_intersection_points_def, MEM_MAP] >>
     qexists_tac `(x,y)` >> BETA_TAC >>
     ASM_REWRITE_TAC [pairTheory.FST, pairTheory.SND]) >>
  metis_tac[]
QED

Theorem pairing_factor_root_support:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  P IN src /\ Q IN src /\ sw_add r a b P Q IN src /\
  sw_neg r (sw_add r a b P Q) IN src ==>
  EVERY (\R. R IN src)
    (pairing_intersection_points (toRing r)
      (FST (pairing_factor_intersections r a b P Q))) /\
  EVERY (\R. R IN src)
    (pairing_intersection_points (toRing r)
      (SND (pairing_factor_intersections r a b P Q)))
Proof
  strip_tac >>
  MP_TAC pairing_factor_intersections_points >> ASM_REWRITE_TAC [] >>
  strip_tac >>
  Cases_on `P = ECInfinity \/ Q = ECInfinity` >>
  Cases_on `sw_add r a b P Q = ECInfinity` >>
  ASM_SIMP_TAC bool_ss [EVERY_DEF]
QED

Theorem pairing_factor_regular_outside:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  sw_on_curve r a b (ECAffine x y) /\
  P IN src /\ Q IN src /\ sw_add r a b P Q IN src /\
  sw_neg r (sw_add r a b P Q) IN src /\ ~(ECAffine x y IN src) ==>
  pairing_fraction_regular r (pairing_factor r a b P Q x y)
Proof
  strip_tac >>
  `Field r /\ a IN r.carrier /\ b IN r.carrier /\
   x IN r.carrier /\ y IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  MP_TAC (SIMP_RULE bool_ss [EVERY_MEM] pairing_factor_root_support) >>
  ASM_REWRITE_TAC [] >> strip_tac >>
  MP_TAC pairing_factor_intersections_valid >>
  ASM_REWRITE_TAC [] >> strip_tac >>
  `~MEM (ECAffine x y)
      (pairing_intersection_points (toRing r)
        (FST (pairing_factor_intersections r a b P Q))) /\
   ~MEM (ECAffine x y)
      (pairing_intersection_points (toRing r)
        (SND (pairing_factor_intersections r a b P Q)))` by
    metis_tac[] >>
  `pairing_intersection_value (toRing r)
      (FST (pairing_factor_intersections r a b P Q)) (x,y) <> r.sum.id /\
   pairing_intersection_value (toRing r)
      (SND (pairing_factor_intersections r a b P Q)) (x,y) <> r.sum.id` by
    metis_tac[pairing_intersection_nonzero_outside] >>
  `pairing_factor r a b P Q x y =
    (pairing_intersection_value (toRing r)
       (FST (pairing_factor_intersections r a b P Q)) (x,y),
     pairing_intersection_value (toRing r)
       (SND (pairing_factor_intersections r a b P Q)) (x,y))` by
    metis_tac[pairing_factor_intersections_value] >>
  `FST (pairing_factor r a b P Q x y) IN r.carrier /\
   SND (pairing_factor r a b P Q x y) IN r.carrier` by
    metis_tac[pairing_factor_carrier] >>
  metis_tac[pairing_fraction_regular_def, field_nonzero_eq,
            pairTheory.FST, pairTheory.SND]
QED

Theorem pairing_closed_source_factor_regular:
  ShortWeierstrassCurve (r:'a ring) a b /\
  (!R. R IN src ==> sw_on_curve r a b R) /\
  (!R S. R IN src /\ S IN src ==> sw_add r a b R S IN src) /\
  (!R. R IN src ==> sw_neg r R IN src) /\
  sw_on_curve r a b (ECAffine x y) /\ ~(ECAffine x y IN src) ==>
  !P Q. P IN src /\ Q IN src ==>
    pairing_fraction_regular r (pairing_factor r a b P Q x y)
Proof
  rpt strip_tac >> MP_TAC pairing_factor_regular_outside >>
  ASM_SIMP_TAC bool_ss []
QED
