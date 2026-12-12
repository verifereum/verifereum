(* Interpret BN254 G1 wire coordinates in the named mathematical group.
   bn254_valid_affine_member equates validation with carrier membership,
   including (0,0) infinity. ecadd_correct and ecmul_correct identify the
   complete option results with group addition and exponentiation specs,
   rejecting invalid points without imposing a scalar-range restriction.
   ecmul_boundary_scalars and ecadd_doubling_agrees expose group laws. *)

Theory vfmBn254Correctness
Ancestors
  vfmExecution bn254Correctness bn254G1Instance
  shortWeierstrass shortWeierstrassGroup
  bn254GroupCorrectness group

(* Wire interpretation does not reduce coordinates. Consequently upstream
   group membership already enforces canonical coordinates, except at the
   explicit (0,0) infinity encoding, whose coordinates are canonical too. *)
Theorem bn254_valid_affine_member:
  bn254$validAffine a <=>
  bn254_wire_point a IN bn254_g1_group.carrier
Proof
  PairCases_on `a` >>
  rw[bn254_valid_affine, bn254_wire_point_def,
     bn254_g1_group_def, sw_group_carrier, sw_on_curve_def,
     bn254_base_carrier, bn254_moduli_positive]
QED

Definition bn254_ecadd_spec_def:
  bn254_ecadd_spec a b =
    if bn254_wire_point a IN bn254_g1_group.carrier /\
       bn254_wire_point b IN bn254_g1_group.carrier then
      SOME (bn254_point_wire
        (bn254_g1_group.op (bn254_wire_point a) (bn254_wire_point b)))
    else NONE
End

Definition bn254_ecmul_spec_def:
  bn254_ecmul_spec a k =
    if bn254_wire_point a IN bn254_g1_group.carrier then
      SOME (bn254_point_wire
        (bn254_g1_group.exp (bn254_wire_point a) k))
    else NONE
End

(* Rejection is established independently of the still separate addition and
   scalar-multiplication algorithm refinements. There is no scalar-range
   restriction on ECMUL. *)
Theorem ecadd_rejection:
  ecadd a b = NONE <=> bn254_ecadd_spec a b = NONE
Proof
  rw[ecadd_def, bn254_ecadd_spec_def, bn254_valid_affine_member]
QED

Theorem ecmul_rejection:
  ecmul a k = NONE <=> bn254_ecmul_spec a k = NONE
Proof
  rw[ecmul_def, bn254_ecmul_spec_def, bn254_valid_affine_member]
QED

Theorem bn254_ecadd_spec_success:
  bn254_ecadd_spec a b = SOME out ==>
  bn254$validAffine out /\
  bn254_wire_point out =
    bn254_g1_group.op (bn254_wire_point a) (bn254_wire_point b)
Proof
  rw[bn254_ecadd_spec_def] >>
  `Group bn254_g1_group` by
    metis_tac[bn254_g1_finite_group, groupTheory.FiniteAbelianGroup_def,
              groupTheory.AbelianGroup_def] >>
  `bn254_g1_group.op (bn254_wire_point a) (bn254_wire_point b)
     IN bn254_g1_group.carrier` by
    metis_tac[groupTheory.group_op_element] >>
  metis_tac[bn254_point_wire_valid, bn254_wire_point_point_wire]
QED

Theorem bn254_ecmul_spec_success:
  bn254_ecmul_spec a k = SOME out ==>
  bn254$validAffine out /\
  bn254_wire_point out = bn254_g1_group.exp (bn254_wire_point a) k
Proof
  rw[bn254_ecmul_spec_def] >>
  `Group bn254_g1_group` by
    metis_tac[bn254_g1_finite_group, groupTheory.FiniteAbelianGroup_def,
              groupTheory.AbelianGroup_def] >>
  `bn254_g1_group.exp (bn254_wire_point a) k
     IN bn254_g1_group.carrier` by
    metis_tac[groupTheory.group_exp_element] >>
  metis_tac[bn254_point_wire_valid, bn254_wire_point_point_wire]
QED

Theorem bn254_add_affine_correct:
  bn254$validAffine a /\ bn254$validAffine b ==>
  bn254$addAffine a b =
    bn254_point_wire
      (bn254_g1_group.op (bn254_wire_point a) (bn254_wire_point b))
Proof
  PairCases_on `a` >> PairCases_on `b` >> strip_tac >>
  `bn254_rep
     (bn254$add (bn254$fromAffine (a0,a1))
                (bn254$fromAffine (b0,b1)))
     (bn254_g1_group.op (bn254_wire_point (a0,a1))
                        (bn254_wire_point (b0,b1)))` by
    metis_tac[bn254_add_rep, bn254_from_affine_rep] >>
  simp[bn254Theory.addAffine_def] >>
  metis_tac[bn254_to_affine_wire]
QED

Theorem bn254_mul_affine_correct:
  bn254$validAffine a ==>
  bn254$mulAffine a k =
    bn254_point_wire (bn254_g1_group.exp (bn254_wire_point a) k)
Proof
  PairCases_on `a` >> strip_tac >>
  `bn254_rep (bn254$mul (bn254$fromAffine (a0,a1)) k)
     (bn254_g1_group.exp (bn254_wire_point (a0,a1)) k)` by
    metis_tac[bn254_mul_rep, bn254_from_affine_rep] >>
  simp[bn254Theory.mulAffine_def] >>
  metis_tac[bn254_to_affine_wire]
QED

Theorem ecadd_correct:
  ecadd a b = bn254_ecadd_spec a b
Proof
  Cases_on `bn254$validAffine a /\ bn254$validAffine b` >>
  fs[ecadd_def, bn254_ecadd_spec_def,
     GSYM bn254_valid_affine_member, bn254_add_affine_correct]
QED

Theorem ecmul_correct:
  ecmul a k = bn254_ecmul_spec a k
Proof
  Cases_on `bn254$validAffine a` >>
  fs[ecmul_def, bn254_ecmul_spec_def,
     GSYM bn254_valid_affine_member, bn254_mul_affine_correct]
QED

Theorem bn254_group_properties[local]:
  Group bn254_g1_group /\ bn254_g1_group.id = ECInfinity
Proof
  conj_tac
  >- metis_tac[bn254_g1_finite_group, FiniteAbelianGroup_def,
              AbelianGroup_def] >>
  simp[bn254_g1_group_def, sw_group_id]
QED

Theorem bn254_group_infinity[local]:
  ECInfinity IN bn254_g1_group.carrier /\
  (!P. P IN bn254_g1_group.carrier ==>
    bn254_g1_group.op P ECInfinity = P /\
    bn254_g1_group.op ECInfinity P = P /\
    bn254_g1_group.exp P 0 = ECInfinity /\
    bn254_g1_group.op P (bn254_g1_group.inv P) = ECInfinity)
Proof
  rewrite_tac[GSYM (CONJUNCT2 bn254_group_properties)] >>
  simp[CONJUNCT1 bn254_group_properties, group_id_element, group_rid,
       group_lid, group_exp_0, group_rinv]
QED

Theorem bn254_wire_zero[local]:
  bn254_wire_point (0,0) = ECInfinity /\
  bn254_point_wire ECInfinity = (0,0)
Proof
  simp[bn254_wire_point_def, bn254_point_wire_def]
QED

Theorem ecadd_right_identity:
  bn254$validAffine a ==> ecadd a (0,0) = SOME a
Proof
  PairCases_on `a` >> strip_tac >>
  `bn254_wire_point (a0,a1) IN bn254_g1_group.carrier` by
    metis_tac[bn254_valid_affine_member] >>
  simp[ecadd_correct, bn254_ecadd_spec_def, bn254_wire_zero,
       bn254_group_infinity, bn254_point_wire_wire_point]
QED

Theorem ecmul_boundary_scalars:
  bn254$validAffine a ==>
  ecmul a 0 = SOME (0,0) /\
  ecmul a 1 = SOME a /\
  ecmul a bn254n = SOME (0,0) /\
  ecmul a (bn254n+1) = SOME a
Proof
  PairCases_on `a` >> strip_tac >>
  `bn254_wire_point (a0,a1) IN bn254_g1_group.carrier` by
    metis_tac[bn254_valid_affine_member] >>
  `bn254_g1_group.exp (bn254_wire_point (a0,a1)) bn254n = ECInfinity` by
    metis_tac[bn254_g1_annihilated] >>
  simp[ecmul_correct, bn254_ecmul_spec_def, group_exp_1,
       group_exp_add, bn254_group_properties, bn254_group_infinity,
       bn254_wire_zero, bn254_point_wire_wire_point]
QED

Theorem ecadd_opposite:
  bn254$validAffine a ==>
  ecadd a (bn254_point_wire (bn254_g1_group.inv (bn254_wire_point a))) =
    SOME (0,0)
Proof
  strip_tac >>
  `bn254_wire_point a IN bn254_g1_group.carrier` by
    metis_tac[bn254_valid_affine_member] >>
  `bn254_g1_group.inv (bn254_wire_point a) IN bn254_g1_group.carrier` by
    metis_tac[group_inv_element, bn254_group_properties] >>
  simp[ecadd_correct, bn254_ecadd_spec_def,
       bn254_wire_point_point_wire, bn254_group_properties,
       bn254_group_infinity, bn254_wire_zero]
QED

Theorem ecadd_doubling_agrees:
  bn254$validAffine a ==> ecadd a a = ecmul a 2
Proof
  strip_tac >>
  `bn254_wire_point a IN bn254_g1_group.carrier` by
    metis_tac[bn254_valid_affine_member] >>
  `bn254_g1_group.exp (bn254_wire_point a) 2 =
   bn254_g1_group.op (bn254_wire_point a) (bn254_wire_point a)` by
    metis_tac[group_exp_add, group_exp_1, bn254_group_properties,
              DECIDE ``(2:num) = 1+1``] >>
  simp[ecadd_correct, ecmul_correct,
       bn254_ecadd_spec_def, bn254_ecmul_spec_def]
QED
