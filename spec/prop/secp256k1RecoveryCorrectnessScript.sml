(* Relate secp256k1 recovery to the group equation r Q = s R - h G,
   with 0 < r,s < n and R selected by x = r and ordinate parity.
   k1_recoverPoint_correct proves projective representation of that value;
   k1_recovered_key_ecdsa proves non-infinite recovered keys verify ECDSA.
   k1_ecrecover_success and k1_ecrecover_failure characterize the complete
   Ethereum address result against k1_ecrecover_spec, including rejection. *)

Theory secp256k1RecoveryCorrectness
Ancestors
  secp256k1Correctness secp256k1FieldCorrectness
  secp256k1 secp256k1Instance secp256k1GroupCorrectness
  secp256k1Endomorphism cofactorOneInstances cryptoField
  namedPrimes namedPrimeFields arithmetic group field fieldInstances ring
  shortWeierstrass shortWeierstrassGroup shortWeierstrassProjective
  cryptoHashInterface vfmExecution

open secp256k1Theory;
(* SHA-256 ancestors export round functions named r and s. *)
val _ = Parse.hide "r";
val _ = Parse.hide "s";
Overload fmul = ``secp256k1$fmul``
Overload fleg = ``secp256k1$fleg``
Overload fpow = ``secp256k1$fpow``
Overload weierstrassEquation = ``secp256k1$weierstrassEquation``

(* Ethereum uses x=r, not the extra x=r+n recovery branch, and the
   selected parity is the parity of the canonical affine ordinate. *)
Definition k1_recovery_point_def:
  k1_recovery_point r parity pt <=>
    ?y. pt = ECAffine r y /\ pt IN secp256k1_group.carrier /\
        ODD y = ODD parity
End

(* Independent group mathematics: [r^-1]([s]R-[h]G).  The total point
   value is kept separate from Ethereum's rejection of infinity. *)
Definition k1_recovery_value_def:
  k1_recovery_value h r s parity qt <=>
    0 < r /\ r < secp256k1_n /\ 0 < s /\ s < secp256k1_n /\
    ?pt. k1_recovery_point r parity pt /\
      qt = secp256k1_group.exp
        (secp256k1_group.op (secp256k1_group.exp pt s)
          (secp256k1_group.inv
            (secp256k1_group.exp secp256k1_generator h)))
        ((Invertibles secp256k1_scalar_field.prod).inv r)
End

Definition k1_recovery_key_def:
  k1_recovery_key h r s parity qt <=>
    k1_recovery_value h r s parity qt /\ qt <> ECInfinity
End

Definition k1_ecdsa_verify_def:
  k1_ecdsa_verify h r s qt <=>
    0 < r /\ r < secp256k1_n /\ 0 < s /\ s < secp256k1_n /\
    qt IN secp256k1_group.carrier /\ qt <> ECInfinity /\
    let w = (Invertibles secp256k1_scalar_field.prod).inv s in
    ?x y.
      secp256k1_group.op
        (secp256k1_group.exp secp256k1_generator
          (secp256k1_scalar_field.prod.op (h MOD secp256k1_n) w))
        (secp256k1_group.exp qt
          (secp256k1_scalar_field.prod.op r w)) = ECAffine x y /\
      x MOD secp256k1_n = r
End

Theorem k1_weierstrass_equation:
  weierstrassEquation x =
  sw_curve_rhs secp256k1_base_field secp256k1_a secp256k1_b x
Proof
  simp[weierstrassEquation_def, sw_curve_rhs_def, LET_THM,
       k1_field_power_mod, secp256k1_base_field_def, GF_eval,
       secp256k1_a_def, secp256k1_b_def, secp256k1b_def,
       GSYM (CONJUNCT1 k1_parameters), fmul_def, fadd_def,
       crypto_mod_mul_lreduce, crypto_mod_add_lreduce, EXP] >>
  ONCE_REWRITE_TAC [GSYM crypto_mod_add_lreduce] >>
  simp_tac std_ss
    [crypto_mod_mul_rreduce, EXP_2, MULT_ASSOC,
     CONV_RULE numLib.REDUCE_CONV (Q.SPECL [`x`,`2`] (CONJUNCT2 EXP))]
QED

Theorem k1_recovery_square[local]:
  secp256k1_base_field.prod.exp x 2 = fmul x x
Proof
  PURE_REWRITE_TAC [k1_field_power_mod, secp256k1Theory.fmul_def, EXP_2] >>
  REFL_TAC
QED

Theorem k1_affine_member:
  ECAffine x y IN secp256k1_group.carrier <=>
  x < secp256k1P /\ y < secp256k1P /\ fmul y y = weierstrassEquation x
Proof
  simp_tac std_ss
    [secp256k1_group_def, sw_group_carrier, sw_points_member,
     sw_on_curve_def, k1_field_carrier, k1_recovery_square,
     GSYM k1_weierstrass_equation]
QED

Theorem k1_fneg_parity:
  0 < y /\ y < secp256k1P ==> ODD (secp256k1$fneg y) <> ODD y
Proof
  strip_tac >> `y <= secp256k1P` by decide_tac >>
  `ODD secp256k1P` by EVAL_TAC >>
  simp[secp256k1Theory.fneg_def, ODD_SUB] >> decide_tac
QED

Theorem k1_recovery_ordinate_unique:
  ECAffine r y IN secp256k1_group.carrier /\
  ECAffine r z IN secp256k1_group.carrier /\ ODD y = ODD z ==>
  y = z
Proof
  strip_tac >>
  `sw_on_curve secp256k1_base_field secp256k1_a secp256k1_b
     (ECAffine r y) /\
   sw_on_curve secp256k1_base_field secp256k1_a secp256k1_b
     (ECAffine r z)` by
    fs[secp256k1_group_def, sw_group_carrier, sw_points_member] >>
  `z = y \/ z = secp256k1_base_field.sum.inv y` by
    metis_tac[sw_same_x_on_curve, secp256k1_curve] >>
  `y < secp256k1P` by fs[k1_affine_member] >>
  `y <> 0` by metis_tac[k1_affine_ordinate_nonzero] >>
  `0 < y` by decide_tac >>
  metis_tac[k1_fneg_field, k1_fneg_parity]
QED

Theorem k1_recovery_point_unique:
  k1_recovery_point r parity pt /\ k1_recovery_point r parity qt ==>
  pt = qt
Proof
  rw[k1_recovery_point_def] >> metis_tac[k1_recovery_ordinate_unique]
QED

Theorem k1_recovery_value_unique:
  k1_recovery_value h r s parity pt /\
  k1_recovery_value h r s parity qt ==> pt = qt
Proof
  rw[k1_recovery_value_def] >> metis_tac[k1_recovery_point_unique]
QED

Theorem k1_affine_neg_member:
  ECAffine r y IN secp256k1_group.carrier ==>
  ECAffine r (secp256k1$fneg y) IN secp256k1_group.carrier
Proof
  strip_tac >>
  `y < secp256k1P` by fs[k1_affine_member] >>
  `y <> 0` by metis_tac[k1_affine_ordinate_nonzero] >>
  `0 < y` by decide_tac >>
  `secp256k1$fneg y = secp256k1_base_field.sum.inv y` by
    metis_tac[k1_fneg_field] >>
  `sw_on_curve secp256k1_base_field secp256k1_a secp256k1_b
     (ECAffine r y)` by
    fs[secp256k1_group_def, sw_group_carrier, sw_points_member] >>
  `sw_on_curve secp256k1_base_field secp256k1_a secp256k1_b
     (sw_neg secp256k1_base_field (ECAffine r y))` by
    metis_tac[sw_neg_on_curve, secp256k1_curve] >>
  fs[sw_neg_def] >>
  fs[secp256k1_group_def, sw_group_carrier, sw_points_member]
QED

Theorem k1_sqrt_recovery_point:
  r < secp256k1P /\ fleg (weierstrassEquation r) = 1 ==>
  k1_recovery_point r parity
    (ECAffine r
      (if ODD parity = ODD (secp256k1$fsqrt (weierstrassEquation r))
       then secp256k1$fsqrt (weierstrassEquation r)
       else secp256k1$fneg (secp256k1$fsqrt (weierstrassEquation r))))
Proof
  strip_tac >>
  qabbrev_tac `sy = secp256k1$fsqrt (weierstrassEquation r)` >>
  `weierstrassEquation r < secp256k1P` by
    simp[weierstrassEquation_def, LET_THM, k1_fadd_canonical] >>
  `sy < secp256k1P /\ fmul sy sy = weierstrassEquation r` by
    (fs[Abbr`sy`] >> metis_tac[k1_fsqrt_square]) >>
  `ECAffine r sy IN secp256k1_group.carrier` by simp[k1_affine_member] >>
  `sy <> 0` by metis_tac[k1_affine_ordinate_nonzero] >>
  `0 < sy` by decide_tac >>
  Cases_on `ODD parity = ODD sy` >>
  simp[k1_recovery_point_def] >>
  metis_tac[k1_affine_neg_member, k1_fneg_parity]
QED

Theorem k1_recovery_group[local]:
  AbelianGroup secp256k1_group /\ Group secp256k1_group
Proof
  metis_tac[secp256k1_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem k1_recovery_generator_member[local]:
  secp256k1_generator IN secp256k1_group.carrier
Proof
  simp[secp256k1_group_def, sw_group_carrier, secp256k1_generator_member]
QED

Theorem k1_recovery_identity[local]:
  secp256k1_group.id = ECInfinity
Proof
  simp[secp256k1_group_def, sw_group_id]
QED

Theorem k1_recovery_affine_rep:
  ECAffine x y IN secp256k1_group.carrier ==>
  k1_rep (x,y,1) (ECAffine x y)
Proof
  strip_tac >>
  `ECAffine x y IN sw_points secp256k1_base_field secp256k1_a secp256k1_b`
    by fs[secp256k1_group_def, sw_group_carrier] >>
  `sw_point_to_projective secp256k1_base_field (ECAffine x y) = (x,y,1)`
    by simp[sw_point_to_projective_def, k1_field_identities] >>
  metis_tac[k1_rep_def, sw_point_to_projective_rep,
            secp256k1_base_field_field]
QED

Theorem k1_recovery_point_residue:
  r < secp256k1P ==>
  ((?pt. k1_recovery_point r parity pt) <=> fleg (weierstrassEquation r) = 1)
Proof
  strip_tac >> eq_tac
  >- (rw[k1_recovery_point_def] >>
      `y < secp256k1P /\ fmul y y = weierstrassEquation r`
        by fs[k1_affine_member] >>
      `y <> 0` by metis_tac[k1_affine_ordinate_nonzero] >>
      `weierstrassEquation r < secp256k1P` by
        simp[weierstrassEquation_def, LET_THM, k1_fadd_canonical] >>
      `weierstrassEquation r <> 0` by
        metis_tac[k1_fmul_field, field_mult_eq_zero,
                  secp256k1_base_field_field, k1_field_carrier,
                  k1_field_identities] >>
      rw[k1_fleg_quadratic_residue] >>
      metis_tac[k1_fmul_field, k1_field_carrier]) >>
  metis_tac[k1_sqrt_recovery_point]
QED

Theorem k1_recovery_negative_hash[local]:
  secp256k1_group.exp secp256k1_generator
    (secp256k1N - h MOD secp256k1N) =
  secp256k1_group.inv (secp256k1_group.exp secp256k1_generator h)
Proof
  `h MOD secp256k1N < secp256k1N` by simp[secp256k1N_def] >>
  `secp256k1N - h MOD secp256k1N + h MOD secp256k1N = secp256k1N`
    by decide_tac >>
  `secp256k1_group.op
     (secp256k1_group.exp secp256k1_generator
       (secp256k1N - h MOD secp256k1N))
     (secp256k1_group.exp secp256k1_generator h) = secp256k1_group.id` by
    metis_tac[k1_group_reduce, k1_group_annihilated, group_exp_add,
              k1_recovery_generator_member, k1_recovery_group,
              k1_recovery_identity] >>
  metis_tac[group_linv_unique, group_exp_element,
            k1_recovery_generator_member, k1_recovery_group]
QED

Theorem k1_recovery_exp_terms[local]:
  pt IN secp256k1_group.carrier ==>
  secp256k1_group.exp (secp256k1_group.exp pt s) ir =
    secp256k1_group.exp pt (s * ir) /\
  secp256k1_group.exp
    (secp256k1_group.inv (secp256k1_group.exp secp256k1_generator h)) ir =
    secp256k1_group.exp secp256k1_generator
      ((secp256k1N - h MOD secp256k1N) * ir)
Proof
  strip_tac >> conj_tac
  >- metis_tac[group_exp_mult, k1_recovery_group] >>
  metis_tac[group_exp_mult, k1_recovery_group,
            k1_recovery_negative_hash, k1_recovery_generator_member]
QED

Theorem k1_recovery_scalar_algebra:
  pt IN secp256k1_group.carrier ==>
  secp256k1_group.op
    (secp256k1_group.exp secp256k1_generator
      (((secp256k1N - h MOD secp256k1N) * ir) MOD secp256k1N))
    (secp256k1_group.exp pt ((s * ir) MOD secp256k1N)) =
  secp256k1_group.exp
    (secp256k1_group.op (secp256k1_group.exp pt s)
      (secp256k1_group.inv (secp256k1_group.exp secp256k1_generator h))) ir
Proof
  strip_tac >>
  `secp256k1_group.exp pt s IN secp256k1_group.carrier /\
   secp256k1_group.inv (secp256k1_group.exp secp256k1_generator h)
     IN secp256k1_group.carrier` by
    metis_tac[group_exp_element, group_inv_element,
              k1_recovery_group, k1_recovery_generator_member] >>
  `secp256k1_group.op (secp256k1_group.exp pt s)
     (secp256k1_group.inv (secp256k1_group.exp secp256k1_generator h)) =
   secp256k1_group.op
     (secp256k1_group.inv (secp256k1_group.exp secp256k1_generator h))
     (secp256k1_group.exp pt s)` by
    metis_tac[AbelianGroup_def, k1_recovery_group] >>
  `secp256k1_group.exp
     (secp256k1_group.op (secp256k1_group.exp pt s)
       (secp256k1_group.inv (secp256k1_group.exp secp256k1_generator h))) ir =
   secp256k1_group.op
     (secp256k1_group.exp (secp256k1_group.exp pt s) ir)
     (secp256k1_group.exp
       (secp256k1_group.inv
         (secp256k1_group.exp secp256k1_generator h)) ir)` by
    metis_tac[group_comm_op_exp, k1_recovery_group] >>
  imp_res_tac k1_recovery_exp_terms >>
  asm_simp_tac std_ss
    [k1_group_reduce, k1_recovery_generator_member] >>
  metis_tac[AbelianGroup_def, k1_recovery_group, group_exp_element,
            k1_recovery_generator_member]
QED

Theorem k1_recovery_inverse_product[local]:
  0 < r /\ r < secp256k1_n ==>
  (r * (Invertibles secp256k1_scalar_field.prod).inv r) MOD secp256k1N = 1
Proof
  strip_tac >> `r < secp256k1N` by fs[k1_parameters] >>
  metis_tac[k1_finvN_product, k1_finvN_correct]
QED

Theorem k1_recoverPoint_correct:
  0 < r /\ r < secp256k1N /\ 0 < s /\ s < secp256k1N /\
  k1_recovery_point r parity pt ==>
  k1_rep (secp256k1$recoverPoint r s parity msg)
    (secp256k1_group.exp
      (secp256k1_group.op (secp256k1_group.exp pt s)
        (secp256k1_group.inv
          (secp256k1_group.exp secp256k1_generator (w2n msg))))
      ((Invertibles secp256k1_scalar_field.prod).inv r))
Proof
  strip_tac >>
  `secp256k1N < secp256k1P` by EVAL_TAC >>
  `r < secp256k1P` by decide_tac >>
  `fleg (weierstrassEquation r) = 1` by
    metis_tac[k1_recovery_point_residue] >>
  qabbrev_tac `sy =
    if ODD parity = ODD (secp256k1$fsqrt (weierstrassEquation r))
    then secp256k1$fsqrt (weierstrassEquation r)
    else secp256k1$fneg (secp256k1$fsqrt (weierstrassEquation r))` >>
  `k1_recovery_point r parity (ECAffine r sy)` by
    (fs[Abbr`sy`] >> metis_tac[k1_sqrt_recovery_point]) >>
  `pt = ECAffine r sy` by metis_tac[k1_recovery_point_unique] >>
  `pt IN secp256k1_group.carrier` by fs[k1_recovery_point_def] >>
  `k1_rep (r,sy,1) pt` by metis_tac[k1_recovery_affine_rep] >>
  `secp256k1$finvN r = (Invertibles secp256k1_scalar_field.prod).inv r`
    by metis_tac[k1_finvN_correct] >>
  `k1_rep (secp256k1$recoverPoint r s parity msg)
    (secp256k1_group.op
      (secp256k1_group.exp secp256k1_generator
        (((secp256k1N - w2n msg MOD secp256k1N) *
          (Invertibles secp256k1_scalar_field.prod).inv r)
          MOD secp256k1N))
      (secp256k1_group.exp pt
        ((s * (Invertibles secp256k1_scalar_field.prod).inv r)
          MOD secp256k1N)))` by
   (simp_tac std_ss [secp256k1Theory.recoverPoint_def, LET_THM] >>
    qunabbrev_tac `sy` >>
    irule k1_add_rep >> conj_tac >>
    metis_tac[k1_mul_rep, k1_rep_base]) >>
  metis_tac[k1_recovery_scalar_algebra]
QED

Theorem k1_recovery_cancel_scalar[local]:
  pt IN secp256k1_group.carrier /\ (r * ir) MOD secp256k1N = 1 ==>
  secp256k1_group.exp (secp256k1_group.exp pt ir) r = pt
Proof
  strip_tac >> `(ir * r) MOD secp256k1N = 1` by metis_tac[MULT_COMM] >>
  `secp256k1_group.exp pt (ir * r) = pt` by
    metis_tac[k1_group_reduce, group_exp_1, k1_recovery_group] >>
  metis_tac[group_exp_mult, k1_recovery_group]
QED

Theorem k1_recovery_cancel_sum[local]:
  ap IN secp256k1_group.carrier /\ bp IN secp256k1_group.carrier ==>
  secp256k1_group.op bp
    (secp256k1_group.op ap (secp256k1_group.inv bp)) = ap
Proof
  strip_tac >>
  `secp256k1_group.op bp ap = secp256k1_group.op ap bp` by
    metis_tac[AbelianGroup_def, k1_recovery_group] >>
  `secp256k1_group.inv bp IN secp256k1_group.carrier` by
    metis_tac[group_inv_element, k1_recovery_group] >>
  metis_tac[group_assoc, group_rinv, group_rid, k1_recovery_group]
QED

Theorem k1_recovery_comm_power[local]:
  ap IN secp256k1_group.carrier /\ bp IN secp256k1_group.carrier ==>
  secp256k1_group.exp (secp256k1_group.op ap bp) w =
  secp256k1_group.op (secp256k1_group.exp ap w)
    (secp256k1_group.exp bp w)
Proof
  strip_tac >>
  `secp256k1_group.op ap bp = secp256k1_group.op bp ap` by
    metis_tac[AbelianGroup_def, k1_recovery_group] >>
  metis_tac[group_comm_op_exp, k1_recovery_group]
QED

Theorem k1_recovery_signature_equation:
  k1_recovery_value h r s parity qt ==>
  qt IN secp256k1_group.carrier /\
  ?pt. k1_recovery_point r parity pt /\
    secp256k1_group.op (secp256k1_group.exp secp256k1_generator h)
      (secp256k1_group.exp qt r) = secp256k1_group.exp pt s
Proof
  rw[k1_recovery_value_def] >>
  `pt IN secp256k1_group.carrier` by fs[k1_recovery_point_def] >>
  `secp256k1_group.exp pt s IN secp256k1_group.carrier /\
   secp256k1_group.exp secp256k1_generator h IN secp256k1_group.carrier`
    by metis_tac[group_exp_element, k1_recovery_group,
                  k1_recovery_generator_member] >>
  `secp256k1_group.op (secp256k1_group.exp pt s)
     (secp256k1_group.inv (secp256k1_group.exp secp256k1_generator h))
     IN secp256k1_group.carrier` by
    metis_tac[group_op_element, group_inv_element, k1_recovery_group] >>
  `secp256k1_group.exp
     (secp256k1_group.exp
       (secp256k1_group.op (secp256k1_group.exp pt s)
         (secp256k1_group.inv
           (secp256k1_group.exp secp256k1_generator h)))
       ((Invertibles secp256k1_scalar_field.prod).inv r)) r =
   secp256k1_group.op (secp256k1_group.exp pt s)
     (secp256k1_group.inv (secp256k1_group.exp secp256k1_generator h))` by
    metis_tac[k1_recovery_cancel_scalar, k1_recovery_inverse_product] >>
  metis_tac[k1_recovery_cancel_sum, group_exp_element, k1_recovery_group]
QED

Theorem k1_recovery_verify_sum[local]:
  pt IN secp256k1_group.carrier /\ qt IN secp256k1_group.carrier /\
  (s * iw) MOD secp256k1N = 1 /\
  secp256k1_group.op (secp256k1_group.exp secp256k1_generator h)
    (secp256k1_group.exp qt r) = secp256k1_group.exp pt s ==>
  secp256k1_group.op
    (secp256k1_group.exp secp256k1_generator
      (((h MOD secp256k1N) * iw) MOD secp256k1N))
    (secp256k1_group.exp qt ((r * iw) MOD secp256k1N)) = pt
Proof
  strip_tac >>
  `secp256k1_group.exp (secp256k1_group.exp pt s) iw = pt` by
    metis_tac[k1_recovery_cancel_scalar, MULT_COMM] >>
  `secp256k1_group.exp secp256k1_generator h IN secp256k1_group.carrier /\
   secp256k1_group.exp qt r IN secp256k1_group.carrier` by
    metis_tac[group_exp_element, k1_recovery_generator_member,
              k1_recovery_group] >>
  `secp256k1_group.op
     (secp256k1_group.exp (secp256k1_group.exp secp256k1_generator h) iw)
     (secp256k1_group.exp (secp256k1_group.exp qt r) iw) = pt`
    by metis_tac[k1_recovery_comm_power] >>
  `secp256k1_group.op
     (secp256k1_group.exp secp256k1_generator (h * iw))
     (secp256k1_group.exp qt (r * iw)) = pt` by
    metis_tac[group_exp_mult, k1_recovery_generator_member,
              k1_recovery_group] >>
  `((h MOD secp256k1N) * iw) MOD secp256k1N =
   (h * iw) MOD secp256k1N` by simp[crypto_mod_mul_lreduce] >>
  metis_tac[k1_group_reduce, k1_recovery_generator_member]
QED

Theorem k1_recovered_key_ecdsa:
  k1_recovery_key h r s parity qt ==> k1_ecdsa_verify h r s qt
Proof
  strip_tac >>
  `k1_recovery_value h r s parity qt /\ qt <> ECInfinity`
    by fs[k1_recovery_key_def] >>
  `0 < r /\ r < secp256k1_n /\ 0 < s /\ s < secp256k1_n`
    by fs[k1_recovery_value_def] >>
  `qt IN secp256k1_group.carrier /\
   ?pt. k1_recovery_point r parity pt /\
     secp256k1_group.op (secp256k1_group.exp secp256k1_generator h)
       (secp256k1_group.exp qt r) = secp256k1_group.exp pt s`
    by metis_tac[k1_recovery_signature_equation] >>
  `?y. pt = ECAffine r y /\ pt IN secp256k1_group.carrier`
    by metis_tac[k1_recovery_point_def] >>
  `(s * (Invertibles secp256k1_scalar_field.prod).inv s)
     MOD secp256k1N = 1` by metis_tac[k1_recovery_inverse_product] >>
  `secp256k1_group.op
     (secp256k1_group.exp secp256k1_generator
       (((h MOD secp256k1N) *
         (Invertibles secp256k1_scalar_field.prod).inv s) MOD secp256k1N))
     (secp256k1_group.exp qt
       ((r * (Invertibles secp256k1_scalar_field.prod).inv s)
         MOD secp256k1N)) = pt` by metis_tac[k1_recovery_verify_sum] >>
  asm_simp_tac std_ss [k1_ecdsa_verify_def, LET_THM] >>
  qexists_tac `r` >> qexists_tac `y` >>
  full_simp_tac std_ss
    [secp256k1_scalar_field_def, GF_eval,
     GSYM (CONJUNCT1 (CONJUNCT2 k1_parameters)), LESS_MOD]
QED

Theorem k1_recoverPoint_value:
  k1_recovery_value (w2n msg) r s parity qt ==>
  k1_rep (secp256k1$recoverPoint r s parity msg) qt
Proof
  rw[k1_recovery_value_def] >>
  metis_tac[k1_recoverPoint_correct, k1_parameters]
QED

Theorem k1_recoverPoint_exists:
  0 < r /\ r < secp256k1N /\ 0 < s /\ s < secp256k1N /\
  fleg (weierstrassEquation r) = 1 ==>
  ?qt. k1_recovery_value (w2n msg) r s parity qt /\
       k1_rep (secp256k1$recoverPoint r s parity msg) qt
Proof
  strip_tac >> `secp256k1N < secp256k1P` by EVAL_TAC >>
  `r < secp256k1P` by decide_tac >>
  `?pt. k1_recovery_point r parity pt`
    by metis_tac[k1_recovery_point_residue] >>
  metis_tac[k1_recovery_value_def, k1_recoverPoint_correct, k1_parameters]
QED

Theorem k1_recoverPoint_key:
  k1_recovery_key (w2n msg) r s parity qt ==>
  k1_rep (secp256k1$recoverPoint r s parity msg) qt /\
  k1_ecdsa_verify (w2n msg) r s qt
Proof
  metis_tac[k1_recovery_key_def, k1_recoverPoint_value,
            k1_recovered_key_ecdsa]
QED

Theorem k1_recoverPoint_rejection:
  0 < r /\ r < secp256k1N /\ 0 < s /\ s < secp256k1N /\
  fleg (weierstrassEquation r) = 1 ==>
  ((?qt. k1_recovery_key (w2n msg) r s parity qt) <=>
   ~k1_rep (secp256k1$recoverPoint r s parity msg) ECInfinity)
Proof
  strip_tac >>
  `?qt. k1_recovery_value (w2n msg) r s parity qt /\
        k1_rep (secp256k1$recoverPoint r s parity msg) qt`
    by metis_tac[k1_recoverPoint_exists] >>
  metis_tac[k1_recovery_key_def, k1_recovery_value_unique, k1_rep_unique]
QED

Theorem k1_recovery_rep_z_zero:
  k1_rep (x,y,z) pt ==> (z = 0 <=> pt = ECInfinity)
Proof
  Cases_on `pt` >> simp[k1_rep_infinity, k1_rep_affine] >> metis_tac[]
QED

Theorem k1_recovery_rep_z:
  k1_rep p pt ==> (SND (SND p) = 0 <=> pt = ECInfinity)
Proof
  PairCases_on `p` >> simp_tac std_ss [] >>
  metis_tac[k1_recovery_rep_z_zero]
QED

Definition k1_ecrecover_spec_def:
  k1_ecrecover_spec (hash:bytes32) v r s (addr:address) <=>
    (v = 27 \/ v = 28) /\
    ?x y. k1_recovery_key (w2n hash) r s (v - 27) (ECAffine x y) /\
          addr = keccak_xy_address_spec x y
End

Theorem k1_point_address:
  k1_rep p (ECAffine x y) ==>
  (word_of_bytes T 0w
    (DROP 12 (Keccak_256_w64 (pointToUncompressedBytes p))):address) =
  keccak_xy_address_spec x y
Proof
  strip_tac >>
  `x < secp256k1P /\ y < secp256k1P` by
    (imp_res_tac k1_rep_member >>
     fs[secp256k1_group_def, sw_group_carrier, sw_points_member,
        sw_on_curve_def, k1_field_carrier]) >>
  `secp256k1P < 2 ** 256` by EVAL_TAC >>
  `x < 2 ** 256 /\ y < 2 ** 256` by decide_tac >>
  `pointToUncompressedBytes p = crypto_xy_bytes x y` by
    simp[k1_point_bytes_correct, crypto_xy_bytes_def] >>
  metis_tac[keccak_xy_address_interface]
QED

Theorem k1_ecrecover_success:
  ecrecover hash v rr ss = SOME addr <=>
  k1_ecrecover_spec hash v rr ss addr
Proof
  eq_tac
  >- (strip_tac >>
      `v = 27 \/ v = 28` by
        (CCONTR_TAC >> fs[ecrecover_def]) >>
      `0 < rr /\ rr < secp256k1N /\ 0 < ss /\ ss < secp256k1N /\
       secp256k1$fleg (secp256k1$weierstrassEquation rr) = 1` by
        (fs[ecrecover_def, LET_THM] >> metis_tac[]) >>
      `?qt. k1_recovery_value (w2n hash) rr ss (v - 27) qt /\
            k1_rep (secp256k1$recoverPoint rr ss (v - 27) hash) qt`
        by metis_tac[k1_recoverPoint_exists] >>
      `qt <> ECInfinity` by
       (CCONTR_TAC >>
        `SND (SND (secp256k1$recoverPoint rr ss (v - 27) hash)) = 0` by
          metis_tac[k1_recovery_rep_z] >>
        fs[ecrecover_def, LET_THM]) >>
      `?x y. qt = ECAffine x y` by (Cases_on `qt` >> fs[]) >>
      `k1_rep (secp256k1$recoverPoint rr ss (v - 27) hash)
        (ECAffine x y)` by metis_tac[] >>
      `k1_recovery_key (w2n hash) rr ss (v - 27) (ECAffine x y)`
        by metis_tac[k1_recovery_key_def, sw_point_distinct] >>
      `SND (SND (secp256k1$recoverPoint rr ss (v - 27) hash)) <> 0` by
        metis_tac[k1_recovery_rep_z, sw_point_distinct] >>
      `addr = keccak_xy_address_spec x y` by
        (imp_res_tac k1_point_address >> fs[ecrecover_def, LET_THM]) >>
      gvs[k1_ecrecover_spec_def] >> metis_tac[]) >>
  PURE_REWRITE_TAC [k1_ecrecover_spec_def] >> strip_tac >>
  `k1_recovery_value (w2n hash) rr ss (v - 27) (ECAffine x y)`
    by fs[k1_recovery_key_def] >>
  `0 < rr /\ rr < secp256k1N /\ 0 < ss /\ ss < secp256k1N`
    by fs[k1_recovery_value_def, k1_parameters] >>
  `?pt. k1_recovery_point rr (v - 27) pt` by metis_tac[k1_recovery_value_def] >>
  `secp256k1N < secp256k1P` by EVAL_TAC >>
  `rr < secp256k1P` by decide_tac >>
  `secp256k1$fleg (secp256k1$weierstrassEquation rr) = 1`
    by metis_tac[k1_recovery_point_residue] >>
  `k1_rep (secp256k1$recoverPoint rr ss (v - 27) hash) (ECAffine x y)`
    by metis_tac[k1_recoverPoint_value] >>
  `SND (SND (secp256k1$recoverPoint rr ss (v - 27) hash)) <> 0` by
    metis_tac[k1_recovery_rep_z, sw_point_distinct] >>
  imp_res_tac k1_point_address >> gvs[ecrecover_def, LET_THM]
QED

Theorem k1_ecrecover_failure:
  ecrecover hash v rr ss = NONE <=>
  ~(?addr. k1_ecrecover_spec hash v rr ss addr)
Proof
  Cases_on `ecrecover hash v rr ss` >>
  simp[GSYM k1_ecrecover_success]
QED

Theorem k1_ecrecover_ecdsa:
  ecrecover hash v rr ss = SOME addr ==>
  ?qt. k1_recovery_key (w2n hash) rr ss (v - 27) qt /\
       k1_ecdsa_verify (w2n hash) rr ss qt
Proof
  rw[k1_ecrecover_success, k1_ecrecover_spec_def] >>
  metis_tac[k1_recovered_key_ecdsa]
QED
