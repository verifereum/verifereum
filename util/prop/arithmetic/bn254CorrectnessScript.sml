(* Connect BN254 G1 parameters, homogeneous points and affine wire values to
   the independent curve instance. bn254_rep_unique and bn254_rep_infinity
   characterize representatives; bn254_valid_affine relates validation to curve
   membership. bn254_g1_scalar_reduce proves reduction modulo bn254n preserves
   scalar action on the entire G1 group, not only generator multiples. *)

Theory bn254Correctness
Ancestors
  bn254 bn254G1Instance cofactorOneInstances shortWeierstrassProjective
  bn254FieldCorrectness
  shortWeierstrass shortWeierstrassGroup
  namedPrimeFields namedPrimes fieldInstances field group monoid arithmetic

(* The implementation and the independent upstream instance use the same
   prime field, scalar order and short-Weierstrass coefficient. *)
Theorem bn254_params:
  bn254p = bn254_p /\ bn254n = bn254_n /\ bn254b = bn254_g1_b
Proof
  simp[bn254p_def, bn254n_def, bn254b_def, bn254_p_def,
       bn254_n_def, bn254_g1_b_def]
QED

Theorem bn254_moduli_positive:
  0 < bn254p /\ 1 < bn254p /\ 3 < bn254p /\ 0 < bn254n
Proof
  simp[bn254p_def, bn254n_def]
QED

Theorem bn254_fields:
  bn254_base_field = GF bn254p /\
  bn254_scalar_field = GF bn254n /\
  Field bn254_base_field /\ Field bn254_scalar_field
Proof
  simp[bn254_base_field_def, bn254_scalar_field_def, bn254_params,
       GF_field, bn254_p_prime, bn254_n_prime]
QED

Theorem bn254_curve:
  ShortWeierstrassCurve bn254_base_field 0 bn254b
Proof
  metis_tac[bn254_g1_curve, bn254_g1_a_def, bn254_params]
QED

Theorem bn254_base_carrier:
  x IN bn254_base_field.carrier <=> x < bn254p
Proof
  simp[bn254_base_field_def, GF_eval, bn254_params]
QED

(* Both operations agree on arbitrary natural inputs, although only bounded
   naturals are elements of the carrier. No implicit modular quotient is used
   to turn a noncanonical input into a valid representative. *)
Theorem bn254_fadd_field:
  bn254$fadd x y = bn254_base_field.sum.op x y
Proof
  simp[bn254Theory.fadd_def, bn254_base_field_def, GF_eval, bn254_params]
QED

Theorem bn254_fmul_field:
  bn254$fmul x y = bn254_base_field.prod.op x y
Proof
  simp[bn254Theory.fmul_def, bn254_base_field_def, GF_eval, bn254_params]
QED

(* Ethereum's wire infinity is (0,0), not the affine point (0,0). *)
Definition bn254_wire_point_def:
  bn254_wire_point (x:num,y:num) =
    if (x,y) = (0,0) then ECInfinity else ECAffine x y
End

Definition bn254_rep_def:
  bn254_rep p P <=>
    sw_projective_rep bn254_base_field bn254_g1_a bn254_g1_b p P
End

Theorem bn254_wire_infinity:
  bn254_wire_point (x,y) = ECInfinity <=> (x,y) = (0,0)
Proof
  rw[bn254_wire_point_def]
QED

Theorem bn254_rep_member:
  bn254_rep p P ==> P IN bn254_g1_group.carrier
Proof
  rewrite_tac[bn254_rep_def, bn254_g1_group_def, sw_group_carrier] >>
  metis_tac[sw_projective_rep_member]
QED

Theorem bn254_rep_unique:
  bn254_rep p P /\ bn254_rep p Q ==> P = Q
Proof
  simp[bn254_rep_def] >> metis_tac[sw_projective_rep_unique]
QED

Theorem bn254_rep_canonical:
  bn254_rep (x,y,z) P ==> x < bn254p /\ y < bn254p /\ z < bn254p
Proof
  simp[bn254_rep_def, sw_projective_rep_def,
       sw_projective_valid_def, bn254_base_carrier]
QED

Theorem bn254_rep_infinity:
  bn254_rep (x,y,z) ECInfinity <=>
    x = 0 /\ z = 0 /\ y < bn254p /\ y <> 0
Proof
  simp_tac std_ss
    [bn254_rep_def, sw_projective_rep_infinity,
     bn254_base_field_field] >>
  simp[bn254_base_field_def, GF_eval, bn254_params]
QED

Theorem bn254_zero_rep:
  bn254_rep bn254$zero ECInfinity
Proof
  simp[bn254Theory.zero_def, bn254_rep_infinity, bn254_moduli_positive]
QED

Theorem bn254_rep_affine:
  bn254_rep (x,y,z) (ECAffine u v) <=>
    x < bn254p /\ y < bn254p /\ z < bn254p /\ z <> 0 /\
    ECAffine u v IN bn254_g1_group.carrier /\
    u = bn254_base_field.prod.op x
      ((Invertibles bn254_base_field.prod).inv z) /\
    v = bn254_base_field.prod.op y
      ((Invertibles bn254_base_field.prod).inv z)
Proof
  simp_tac std_ss
    [bn254_rep_def, sw_projective_rep_affine,
     bn254_base_carrier, bn254_g1_group_def, sw_group_carrier,
     sw_points_member] >>
  simp[bn254_base_field_def, GF_eval]
QED

Theorem bn254_rep_curve:
  bn254_rep p P <=>
    sw_projective_on_curve bn254_base_field
      bn254_g1_a bn254_g1_b p /\
    sw_projective_to_point bn254_base_field p = P
Proof
  rewrite_tac[bn254_rep_def] >>
  irule sw_projective_rep_iff_curve >>
  simp[bn254_base_field_field, bn254_base_field_def, GF_eval,
       bn254_g1_a_def, bn254_g1_b_def, bn254_p_def]
QED

Theorem bn254_rep_nonzero_triple:
  ~bn254_rep (0,0,0) P
Proof
  simp[bn254_rep_def, sw_projective_rep_def,
       sw_projective_valid_def, bn254_base_field_def, GF_eval]
QED

Theorem bn254_rep_scale:
  k < bn254p /\ k <> 0 /\ bn254_rep (x,y,z) P ==>
  bn254_rep (bn254$fmul k x, bn254$fmul k y, bn254$fmul k z) P
Proof
  rewrite_tac[bn254_rep_def, bn254_fmul_field] >>
  strip_tac >>
  `k IN bn254_base_field.carrier /\
   k <> bn254_base_field.sum.id` by
    simp[bn254_base_carrier, bn254_base_field_def, GF_eval,
         GSYM (CONJUNCT1 bn254_params)] >>
  metis_tac[sw_projective_rep_scale, sw_projective_scale_def,
            bn254_base_field_field]
QED

Theorem bn254_rep_equivalent:
  sw_projective_equiv bn254_base_field p q /\ bn254_rep p P ==>
  bn254_rep q P
Proof
  rewrite_tac[bn254_rep_def] >>
  metis_tac[sw_projective_rep_equiv, bn254_base_field_field]
QED

Theorem bn254_reps_equivalent:
  bn254_rep p P /\ bn254_rep q Q ==>
  (sw_projective_equiv bn254_base_field p q <=> P = Q)
Proof
  rewrite_tac[bn254_rep_def] >>
  metis_tac[sw_projective_reps_equiv, bn254_base_field_field]
QED

Theorem bn254_weierstrass_equation:
  x < bn254p ==>
  bn254$weierstrassEquation x =
    sw_curve_rhs bn254_base_field bn254_g1_a bn254_g1_b x
Proof
  strip_tac >>
  `x IN bn254_base_field.carrier` by simp[bn254_base_carrier] >>
  `bn254_base_field.prod.exp x 3 =
   bn254_base_field.prod.op x (bn254_base_field.prod.op x x)` by
    simp[field_exp_small, bn254_base_field_field] >>
  asm_simp_tac std_ss
    [bn254Theory.weierstrassEquation_def, sw_curve_rhs_def, LET_THM] >>
  simp[bn254_g1_a_def, bn254_g1_b_def,
       bn254Theory.fadd_def, bn254Theory.fmul_def, bn254b_def,
       bn254_base_field_def, GF_eval, bn254p_def, bn254_p_def, MULT_COMM]
QED

Theorem bn254_valid_affine:
  bn254$validAffine (x,y) <=>
    x < bn254p /\ y < bn254p /\
    bn254_wire_point (x,y) IN bn254_g1_group.carrier
Proof
  Cases_on `(x,y) = (0,0)` >>
  simp[bn254Theory.validAffine_def, bn254_wire_point_def,
       bn254_g1_group_def, sw_on_curve_def] >>
  eq_tac >> strip_tac >>
  `y IN bn254_base_field.carrier` by
    fs[bn254_base_carrier] >>
  `bn254_base_field.prod.exp y 2 = bn254$fmul y y` by
    metis_tac[field_exp_small, bn254_base_field_field,
              bn254_fmul_field] >>
  fs[bn254_base_carrier, GSYM bn254_weierstrass_equation]
QED

(* Encoding agrees literally with the upstream encoder; representation then
   follows from its mathematical membership theorem, not from bounds alone. *)
Theorem bn254_from_affine_encode:
  bn254$fromAffine (x,y) =
    sw_point_to_projective bn254_base_field (bn254_wire_point (x,y))
Proof
  rw[bn254Theory.fromAffine_def, bn254_wire_point_def,
     bn254Theory.zero_def, sw_point_to_projective_def,
     bn254_base_field_def, GF_eval]
QED

Theorem bn254_from_affine_rep:
  bn254$validAffine (x,y) ==>
  bn254_rep (bn254$fromAffine (x,y)) (bn254_wire_point (x,y))
Proof
  rewrite_tac[bn254_valid_affine, bn254_from_affine_encode,
              bn254_rep_def, bn254_g1_group_def, sw_group_carrier] >>
  metis_tac[sw_point_to_projective_rep, bn254_base_field_field]
QED

Theorem bn254_from_to_affine:
  bn254$toAffine (bn254$fromAffine (x,y)) = (x,y)
Proof
  rw[bn254Theory.fromAffine_def, bn254Theory.zero_def,
     bn254Theory.toAffine_def]
QED

Theorem bn254_to_affine_zero_chart:
  bn254_rep (x,y,0) P ==>
  bn254_wire_point (bn254$toAffine (x,y,0)) = P
Proof
  simp[bn254Theory.toAffine_def, bn254_wire_point_def,
       bn254_rep_def, sw_projective_rep_def,
       sw_projective_to_point_def, bn254_base_field_def, GF_eval]
QED

Theorem bn254_affine_zero_not_on_curve[local]:
  ~sw_on_curve bn254_base_field bn254_g1_a bn254_g1_b
    (ECAffine 0 0)
Proof
  simp[sw_on_curve_def, sw_curve_rhs_def, bn254_base_field_def,
       bn254_g1_a_def, bn254_g1_b_def, bn254_p_def,
       GF_eval, monoid_exp_def, FUNPOW] >> EVAL_TAC
QED

Theorem bn254_affine_zero_not_member[local]:
  ~(ECAffine 0 0 IN bn254_g1_group.carrier)
Proof
  rewrite_tac[bn254_g1_group_def, sw_group_carrier, sw_points_member] >>
  ACCEPT_TAC bn254_affine_zero_not_on_curve
QED

Theorem bn254_to_affine_one_chart:
  bn254_rep (x,y,1) P ==>
  bn254_wire_point (bn254$toAffine (x,y,1)) = P
Proof
  strip_tac >>
  `x < bn254p /\ y < bn254p` by
    metis_tac[bn254_rep_canonical] >>
  `bn254_base_field.prod.id = 1 /\
   bn254_base_field.sum.id = 0` by
    simp[bn254_base_field_def, GF_eval] >>
  `(Invertibles bn254_base_field.prod).inv 1 = 1` by
    metis_tac[field_inv_one, bn254_base_field_field] >>
  `bn254_base_field.prod.op x 1 = x /\
   bn254_base_field.prod.op y 1 = y` by
    metis_tac[field_mult_rone, bn254_base_field_field,
              bn254_base_carrier] >>
  `P = ECAffine x y` by
    fs[bn254_rep_def, sw_projective_rep_def,
       sw_projective_to_point_def] >>
  `~((x,y) = (0,0))` by
    (strip_tac >> fs[bn254_rep_def, sw_projective_rep_def,
                     bn254_affine_zero_not_on_curve]) >>
  simp[bn254Theory.toAffine_def, bn254_wire_point_def]
QED

(* The mathematical wire encoder does not call executable arithmetic. *)
Definition bn254_point_wire_def:
  (bn254_point_wire ECInfinity = (0n,0n)) /\
  (bn254_point_wire (ECAffine x y) = (x,y))
End

Theorem bn254_point_wire_wire_point:
  bn254_point_wire (bn254_wire_point (x,y)) = (x,y)
Proof
  rw[bn254_wire_point_def, bn254_point_wire_def]
QED

Theorem bn254_wire_point_injective:
  bn254_wire_point a = bn254_wire_point b <=> a = b
Proof
  PairCases_on `a` >> PairCases_on `b` >>
  metis_tac[bn254_point_wire_wire_point]
QED

Theorem bn254_wire_point_point_wire:
  P IN bn254_g1_group.carrier ==>
  bn254_wire_point (bn254_point_wire P) = P
Proof
  Cases_on `P` >>
  rw_tac std_ss [bn254_point_wire_def, bn254_wire_point_def] >>
  metis_tac[bn254_affine_zero_not_member]
QED

Theorem bn254_valid_affine_pair:
  bn254$validAffine a <=>
    FST a < bn254p /\ SND a < bn254p /\
    bn254_wire_point a IN bn254_g1_group.carrier
Proof
  PairCases_on `a` >> simp[bn254_valid_affine]
QED

Theorem bn254_point_wire_valid:
  P IN bn254_g1_group.carrier ==>
  bn254$validAffine (bn254_point_wire P)
Proof
  strip_tac >>
  `bn254_wire_point (bn254_point_wire P) = P` by
    metis_tac[bn254_wire_point_point_wire] >>
  Cases_on `P` >>
  fs[bn254_valid_affine_pair, bn254_point_wire_def,
     bn254_g1_group_def, sw_on_curve_def, bn254_base_carrier,
     bn254_moduli_positive]
QED

Theorem bn254_wire_encoding_unique:
  P IN bn254_g1_group.carrier ==>
  (bn254$validAffine a /\ bn254_wire_point a = P <=>
   a = bn254_point_wire P)
Proof
  strip_tac >>
  `bn254$validAffine (bn254_point_wire P) /\
   bn254_wire_point (bn254_point_wire P) = P` by
    metis_tac[bn254_point_wire_valid, bn254_wire_point_point_wire] >>
  metis_tac[bn254_wire_point_injective]
QED

Theorem bn254_to_affine_canonical:
  bn254_rep (x,y,z) P ==>
  FST (bn254$toAffine (x,y,z)) < bn254p /\
  SND (bn254$toAffine (x,y,z)) < bn254p
Proof
  strip_tac >>
  `x < bn254p /\ y < bn254p` by
    metis_tac[bn254_rep_canonical] >>
  rw[bn254Theory.toAffine_def] >>
  simp[bn254Theory.fmul_def, MOD_LESS, bn254_moduli_positive]
QED

Theorem bn254_to_affine_rep:
  bn254_rep p P ==>
  bn254$validAffine (bn254$toAffine p) /\
  bn254_wire_point (bn254$toAffine p) = P
Proof
  PairCases_on `p` >> strip_tac >>
  `bn254_wire_point (bn254$toAffine (p0,p1,p2)) = P` by
   (Cases_on `p2 = 0` >-
      metis_tac[bn254_to_affine_zero_chart] >>
    Cases_on `p2 = 1` >-
      metis_tac[bn254_to_affine_one_chart] >>
    `p2 < bn254p` by metis_tac[bn254_rep_canonical] >>
    `0 < p2` by decide_tac >>
    `bn254$finv p2 =
     (Invertibles bn254_base_field.prod).inv p2` by
      metis_tac[bn254_finv_correct] >>
    `bn254_base_field.sum.id = 0` by
      simp[bn254_base_field_def, GF_eval] >>
    `P = ECAffine (bn254$fmul p0 (bn254$finv p2))
                    (bn254$fmul p1 (bn254$finv p2))` by
      fs[bn254_rep_def, sw_projective_rep_def,
         sw_projective_to_point_def, GSYM bn254_fmul_field] >>
    `~((bn254$fmul p0 (bn254$finv p2),
        bn254$fmul p1 (bn254$finv p2)) = (0,0))` by
     (strip_tac >>
      fs[bn254_rep_def, sw_projective_rep_def,
         bn254_affine_zero_not_on_curve]) >>
    qpat_x_assum `bn254$finv p2 = _` kall_tac >>
    simp[bn254Theory.toAffine_def, bn254_wire_point_def]) >>
  metis_tac[bn254_valid_affine_pair, bn254_to_affine_canonical,
            bn254_rep_member]
QED

Theorem bn254_to_affine_wire:
  bn254_rep p P ==> bn254$toAffine p = bn254_point_wire P
Proof
  metis_tac[bn254_to_affine_rep, bn254_rep_member,
            bn254_wire_encoding_unique]
QED

Theorem bn254_to_affine_from_affine_rep:
  bn254_rep p P ==>
  bn254_rep (bn254$fromAffine (bn254$toAffine p)) P
Proof
  Cases_on `bn254$toAffine p` >>
  metis_tac[bn254_to_affine_rep, bn254_from_affine_rep]
QED

Theorem bn254_to_affine_projective_roundtrip:
  bn254_rep p P ==>
  sw_projective_equiv bn254_base_field p
    (bn254$fromAffine (bn254$toAffine p))
Proof
  metis_tac[bn254_to_affine_from_affine_rep, bn254_reps_equivalent]
QED

(* The full G1 cardinality, not merely the order of its generator, licenses
   scalar reduction for every point admitted by the representation relation. *)
Theorem bn254_g1_cardinality:
  CARD bn254_g1_group.carrier = bn254n
Proof
  simp[bn254_g1_group_def, bn254_g1_card, bn254_params]
QED

Theorem bn254_g1_annihilated:
  P IN bn254_g1_group.carrier ==>
  bn254_g1_group.exp P bn254n = ECInfinity
Proof
  strip_tac >>
  `bn254_g1_group.exp P (CARD bn254_g1_group.carrier) =
   bn254_g1_group.id` by
    metis_tac[finite_abelian_Fermat, bn254_g1_finite_group] >>
  fs[bn254_g1_cardinality, bn254_g1_group_def, sw_group_id]
QED

Theorem bn254_g1_scalar_reduce:
  P IN bn254_g1_group.carrier ==>
  bn254_g1_group.exp P (k MOD bn254n) = bn254_g1_group.exp P k
Proof
  strip_tac >>
  `Group bn254_g1_group` by
    metis_tac[bn254_g1_finite_group, FiniteAbelianGroup_def,
              AbelianGroup_def] >>
  `bn254_g1_group.id = ECInfinity` by
    simp[bn254_g1_group_def, sw_group_id] >>
  `bn254_g1_group.exp P bn254n = bn254_g1_group.id` by
    metis_tac[bn254_g1_annihilated] >>
  `k = (k DIV bn254n) * bn254n + k MOD bn254n` by
    metis_tac[DIVISION, bn254_moduli_positive] >>
  metis_tac[group_exp_add, group_exp_mult, group_id_exp,
            group_exp_element, group_lid, MULT_COMM]
QED

Theorem bn254_rep_scalar_reduce:
  bn254_rep p P ==>
  bn254_g1_group.exp P (k MOD bn254n) = bn254_g1_group.exp P k
Proof
  metis_tac[bn254_rep_member, bn254_g1_scalar_reduce]
QED
