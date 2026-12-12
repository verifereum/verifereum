(* Mathematical Frobenius on the BLS12-381 inverse-W twist.
   bls12381_pairing_embedded_frobenius_eigenvalue and
   bls12381_pairing_embedded_frobenius_relation extend the generator
   certificate to the named G2 subgroup;
   bls12381_pairing_positive_scalar_divisibility proves n divides |x|+p.
   These are source-geometry results, not executable pairing correctness. *)

Theory bls12381PairingEndomorphism
Ancestors
  cryptoExtensionEmbedding cryptoPairingNaturality pairingTwistInstances
  pairingTwistMorphisms pairingFieldEmbeddings
  pairingQuadraticFields pairingDegree12Fields
  bls12381Degree12Certificate
  ellipticMorphisms ellipticScaling shortWeierstrassGroup shortWeierstrass
  namedPrimes fieldMap field ring group monoid arithmetic pred_set divides
  polynomial polyWeak polyRing polyModuloRing fieldInstances
Libs
  pairingCurveCertificateLib pairingFieldCertificateLib certificateComputeLib

(* Pure mathematical Frobenius on the named inverse-W twist.  The short
   generator certificate is extended to the complete generated subgroup;
   no executable pairing operation or pairing-correctness theorem is used. *)
Definition bls12381_pairing_absx_def:
  bls12381_pairing_absx = 15132376222941642752n
End

Definition bls12381_pairing_alpha_def:
  bls12381_pairing_alpha =
    bls12381_fp2.prod.exp [1;1] ((bls12381_p-1) DIV 6)
End

Definition bls12381_pairing_psi_def:
  bls12381_pairing_psi =
    sw_scale_point bls12381_fp2
      (bls12381_fp2.prod.inv bls12381_pairing_alpha) o
    sw_map_point (\z. bls12381_fp2.prod.exp z bls12381_p)
End

Definition bls12381_pairing_frobenius_def:
  bls12381_pairing_frobenius =
    sw_map_point (\z. bls12381_fp12.prod.exp z bls12381_p)
End

Theorem bls12381_pairing_fields[local]:
  Field bls12381_fp2 /\ Field bls12381_fp12
Proof
  metis_tac[FiniteField_def, bls12381_fp2_finite_field,
            bls12381_fp12_finite_field]
QED

val bls12381_pairing_numeric_defs =
  [bls12381_fp2_def, bls12381_fp2_poly_def, bls12381_p_def];
val bls12381_pairing_numeric_prime =
  REWRITE_RULE bls12381_pairing_numeric_defs bls12381_p_prime;
val bls12381_pairing_numeric_field =
  REWRITE_RULE bls12381_pairing_numeric_defs
    (CONJUNCT1 bls12381_pairing_fields);
val bls12381_pairing_quotient =
  pairingFieldCertificateLib.QUOTIENT_CONV
    bls12381_pairing_numeric_prime ``[1n;0;1]``;

val bls12381_pairing_alpha_eval = save_thm
  ("bls12381_pairing_alpha_eval",
   (REWRITE_CONV
      (bls12381_pairing_alpha_def :: bls12381_pairing_numeric_defs) THENC
    bls12381_pairing_quotient) ``bls12381_pairing_alpha``);

val bls12381_pairing_b_frobenius = save_thm
  ("bls12381_pairing_b_frobenius",
   (REWRITE_CONV
      (bls12381_g2_b_def :: bls12381_pairing_numeric_defs) THENC
    bls12381_pairing_quotient)
   ``bls12381_fp2.prod.exp bls12381_g2_b bls12381_p``);

Theorem bls12381_pairing_scale_parameters:
  bls12381_fp2.prod.inv bls12381_pairing_alpha IN bls12381_fp2.carrier /\
  bls12381_fp2.prod.inv bls12381_pairing_alpha <> bls12381_fp2.sum.id /\
  bls12381_fp2.prod.op
    (bls12381_fp2.prod.exp (bls12381_fp2.prod.inv bls12381_pairing_alpha) 4)
    (bls12381_fp2.prod.exp bls12381_g2_a bls12381_p) = bls12381_g2_a /\
  bls12381_fp2.prod.op
    (bls12381_fp2.prod.exp (bls12381_fp2.prod.inv bls12381_pairing_alpha) 6)
    (bls12381_fp2.prod.exp bls12381_g2_b bls12381_p) = bls12381_g2_b
Proof
  CONV_TAC
    (REWRITE_CONV
       ([bls12381_pairing_alpha_eval, bls12381_pairing_b_frobenius,
         bls12381_g2_a_def, bls12381_g2_b_def] @
        bls12381_pairing_numeric_defs) THENC
     pairingCurveCertificateLib.FIELD_CONV
       bls12381_pairing_numeric_prime bls12381_pairing_numeric_field)
QED

(* The certificate uses only the 64-bit positive absolute Ate parameter. *)
val bls12381_pairing_scalar_defs =
  [bls12381_g2_group_def, bls12381_g2_a_def, bls12381_g2_b_def,
   bls12381_g2_generator_def, bls12381_pairing_absx_def] @
  bls12381_pairing_numeric_defs;
val bls12381_pairing_generator_scalar = save_thm
  ("bls12381_pairing_generator_scalar",
   (REWRITE_CONV bls12381_pairing_scalar_defs THENC
    pairingCurveCertificateLib.SCALAR_CONV
      bls12381_pairing_numeric_prime bls12381_pairing_numeric_field
      (REWRITE_RULE bls12381_pairing_scalar_defs bls12381_g2_curve)
      (REWRITE_RULE bls12381_pairing_scalar_defs
         bls12381_g2_generator_member))
   ``bls12381_g2_group.exp bls12381_g2_generator bls12381_pairing_absx``);

val bls12381_pairing_generator_frobenius = save_thm
  ("bls12381_pairing_generator_frobenius",
   (REWRITE_CONV
      ([bls12381_g2_generator_def, sw_map_point_def] @
       bls12381_pairing_numeric_defs) THENC
    bls12381_pairing_quotient)
   ``sw_map_point (\z. bls12381_fp2.prod.exp z bls12381_p)
       bls12381_g2_generator``);

Theorem bls12381_pairing_generator_eigen_neg[local]:
  bls12381_pairing_psi bls12381_g2_generator =
  sw_neg bls12381_fp2
    (bls12381_g2_group.exp bls12381_g2_generator bls12381_pairing_absx)
Proof
  CONV_TAC
    (REWRITE_CONV [bls12381_pairing_psi_def, combinTheory.o_THM] THENC
     REWRITE_CONV [bls12381_pairing_generator_frobenius,
                   bls12381_pairing_generator_scalar] THENC
     REWRITE_CONV
       ([bls12381_pairing_alpha_eval, sw_scale_point_def, sw_neg_def] @
        bls12381_pairing_numeric_defs) THENC
     pairingCurveCertificateLib.FIELD_CONV
       bls12381_pairing_numeric_prime bls12381_pairing_numeric_field)
QED

Theorem bls12381_pairing_fp2_frobenius_homo:
  FieldHomo (\z. bls12381_fp2.prod.exp z bls12381_p)
    bls12381_fp2 bls12381_fp2
Proof
  mp_tac (Q.INST [`r` |-> `bls12381_fp2`, `k` |-> `1n`]
    (INST_TYPE [alpha |-> ``:num list``] pairing_field_frobenius_homo)) >>
  simp[bls12381_fp2_finite_field, bls12381_fp2_char]
QED

Theorem bls12381_pairing_psi_group_homo:
  GroupHomo bls12381_pairing_psi bls12381_g2_group bls12381_g2_group
Proof
  let
    val data = LIST_CONJ
      [bls12381_g2_curve, CONJUNCT1 bls12381_pairing_fields,
       bls12381_pairing_fp2_frobenius_homo]
    val curve = MATCH_MP sw_field_homo_curve data
    val mapped = MATCH_MP sw_field_homo_group data
    val parameters = bls12381_pairing_scale_parameters
    val scaled = MATCH_MP sw_scale_group_homo
      (CONJ curve (CONJ (CONJUNCT1 parameters)
        (CONJUNCT1 (CONJUNCT2 parameters))))
    val composed = MATCH_MP group_homo_compose (CONJ mapped scaled)
  in
    ACCEPT_TAC (REWRITE_RULE
      [CONJUNCT1 (CONJUNCT2 (CONJUNCT2 parameters)),
       CONJUNCT2 (CONJUNCT2 (CONJUNCT2 parameters)),
       GSYM bls12381_g2_group_def, GSYM bls12381_pairing_psi_def]
      (BETA_RULE composed))
  end
QED

Theorem bls_pairing_generated_negative_eigen[local]:
  Group (g:'a group) /\ GroupHomo f g g /\ a IN g.carrier /\
  f a = g.inv (g.exp a k) /\ x IN (Generated g a).carrier ==>
  f x = g.inv (g.exp x k)
Proof
  rw[generated_element] >> rename1 `f (g.exp a n)` >>
  `g.exp a k IN g.carrier` by metis_tac[group_exp_element] >>
  `f (g.exp a n) = g.exp (g.inv (g.exp a k)) n` by
    metis_tac[group_homo_exp] >>
  metis_tac[group_inv_exp, group_exp_mult, MULT_COMM]
QED

Theorem bls12381_pairing_g2_group:
  Group bls12381_g2_group
Proof
  metis_tac[bls12381_g2_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem bls12381_pairing_generator_member[local]:
  bls12381_g2_generator IN bls12381_g2_group.carrier
Proof
  simp[bls12381_g2_group_def, sw_group_carrier, bls12381_g2_generator_member]
QED

Theorem bls12381_pairing_generator_eigenvalue:
  bls12381_pairing_psi bls12381_g2_generator =
  bls12381_g2_group.inv
    (bls12381_g2_group.exp bls12381_g2_generator bls12381_pairing_absx)
Proof
  `bls12381_g2_group.exp bls12381_g2_generator bls12381_pairing_absx
     IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_pairing_g2_group,
              bls12381_pairing_generator_member, group_exp_element] >>
  metis_tac[bls12381_pairing_generator_eigen_neg, bls12381_g2_curve,
            bls12381_g2_group_def, sw_group_inv, sw_group_carrier]
QED

Theorem bls12381_pairing_psi_eigenvalue:
  !Q. Q IN bls12381_g2_subgroup.carrier ==>
    bls12381_pairing_psi Q =
    bls12381_g2_group.inv (bls12381_g2_group.exp Q bls12381_pairing_absx)
Proof
  metis_tac[bls_pairing_generated_negative_eigen,
            bls12381_pairing_g2_group, bls12381_pairing_psi_group_homo,
            bls12381_pairing_generator_member,
            bls12381_pairing_generator_eigenvalue, bls12381_g2_subgroup_def]
QED

Theorem bls12381_pairing_g2_subgroup_group:
  Group bls12381_g2_subgroup
Proof
  metis_tac[bls12381_g2_subgroup_is_subgroup, subgroup_property]
QED

Theorem bls12381_pairing_psi_subgroup_closed:
  !Q. Q IN bls12381_g2_subgroup.carrier ==>
    bls12381_pairing_psi Q IN bls12381_g2_subgroup.carrier
Proof
  rpt strip_tac >>
  `bls12381_g2_subgroup.exp Q bls12381_pairing_absx
     IN bls12381_g2_subgroup.carrier` by
    metis_tac[bls12381_pairing_g2_subgroup_group, group_exp_element] >>
  `bls12381_g2_group.exp Q bls12381_pairing_absx
     IN bls12381_g2_subgroup.carrier` by
    metis_tac[subgroup_exp, bls12381_g2_subgroup_is_subgroup] >>
  metis_tac[bls12381_pairing_psi_eigenvalue, subgroup_inv,
            bls12381_g2_subgroup_is_subgroup,
            bls12381_pairing_g2_subgroup_group, group_inv_element]
QED

Theorem bls12381_pairing_psi_subgroup_homo:
  GroupHomo bls12381_pairing_psi bls12381_g2_subgroup bls12381_g2_subgroup
Proof
  rw[GroupHomo_def] >>
  metis_tac[bls12381_pairing_psi_subgroup_closed,
            bls12381_pairing_psi_group_homo, GroupHomo_def,
            bls12381_g2_subgroup_is_subgroup, subgroup_op, subgroup_element]
QED

Theorem bls12381_pairing_psi_subgroup_relation:
  !Q. Q IN bls12381_g2_subgroup.carrier ==>
    bls12381_g2_subgroup.op
      (bls12381_g2_subgroup.exp Q bls12381_pairing_absx)
      (bls12381_pairing_psi Q) = bls12381_g2_subgroup.id
Proof
  rpt strip_tac >>
  `bls12381_g2_subgroup.exp Q bls12381_pairing_absx
     IN bls12381_g2_subgroup.carrier` by
    metis_tac[bls12381_pairing_g2_subgroup_group, group_exp_element] >>
  `bls12381_pairing_psi Q =
   bls12381_g2_subgroup.inv
     (bls12381_g2_subgroup.exp Q bls12381_pairing_absx)` by
    metis_tac[bls12381_pairing_psi_eigenvalue, subgroup_exp, subgroup_inv,
              bls12381_g2_subgroup_is_subgroup] >>
  metis_tac[group_rinv, bls12381_pairing_g2_subgroup_group]
QED

Theorem bls_pairing_native_inv_mult[local]:
  Field (r:'a ring) /\ x IN r.carrier /\ x <> r.sum.id /\
  y IN r.carrier /\ y <> r.sum.id ==>
  r.prod.inv (r.prod.op x y) = r.prod.op (r.prod.inv x) (r.prod.inv y)
Proof
  strip_tac >>
  `x IN ring_nonzero r /\ y IN ring_nonzero r /\
   r.prod.op x y IN ring_nonzero r` by
    ASM_SIMP_TAC bool_ss
      [field_nonzero_eq, field_mult_element, field_mult_eq_zero] >>
  metis_tac[field_inv_mult, sw_field_prod_inv_eq,
            field_mult_element, field_mult_eq_zero]
QED

Theorem bls_pairing_native_inv_exp[local]:
  Field (r:'a ring) /\ x IN r.carrier /\ x <> r.sum.id ==>
  !n. r.prod.exp (r.prod.inv x) n = r.prod.inv (r.prod.exp x n)
Proof
  strip_tac >>
  `x IN ring_nonzero r` by ASM_SIMP_TAC bool_ss[field_nonzero_eq] >>
  `!n. r.prod.exp x n IN r.carrier /\ r.prod.exp x n <> r.sum.id` by
    metis_tac[field_exp_element, field_exp_eq_zero] >>
  metis_tac[field_exp_inv, sw_field_prod_inv_eq]
QED

Theorem bls_pairing_native_homo_inv[local]:
  Field (r:'a ring) /\ Field (s:'b ring) /\ FieldHomo f r s /\
  x IN r.carrier /\ x <> r.sum.id ==>
  f (r.prod.inv x) = s.prod.inv (f x)
Proof
  strip_tac >>
  `x IN ring_nonzero r` by ASM_SIMP_TAC bool_ss[field_nonzero_eq] >>
  `f x IN s.carrier /\ f x <> s.sum.id` by
    metis_tac[field_homo_element, field_homo_eq_zero] >>
  metis_tac[field_homo_inv, sw_field_prod_inv_eq]
QED

Theorem bls12381_pairing_alpha_member:
  bls12381_pairing_alpha IN bls12381_fp2.carrier /\
  bls12381_pairing_alpha <> bls12381_fp2.sum.id
Proof
  CONV_TAC
    (REWRITE_CONV
       (bls12381_pairing_alpha_eval :: bls12381_pairing_numeric_defs) THENC
     pairingCurveCertificateLib.FIELD_CONV
       bls12381_pairing_numeric_prime bls12381_pairing_numeric_field)
QED

Theorem bls12381_pairing_p_decomposition[local]:
  bls12381_p = 1 + 6 * ((bls12381_p-1) DIV 6)
Proof
  REWRITE_TAC[bls12381_p_def] >> CONV_TAC certificateComputeLib.NAT_CONV
QED

Theorem bls12381_pairing_w_frobenius:
  bls12381_fp12.prod.exp bls12381_fp12_w bls12381_p =
  bls12381_fp12.prod.op bls12381_fp12_w
    (bls12381_fp2_to_fp12 bls12381_pairing_alpha)
Proof
  `Field bls12381_fp2 /\ Field bls12381_fp12 /\ Ring bls12381_fp12` by
    metis_tac[bls12381_pairing_fields, field_is_ring] >>
  `[1;1] IN bls12381_fp2.carrier` by
    simp[bls12381_fp2_carrier, Poly_def, Weak_def,
         zero_poly_def, poly_deg_def, GF_eval, bls12381_p_def] >>
  assume_tac (Q.ISPECL
    [`bls12381_fp2`, `bls12381_fp12`, `bls12381_fp2_to_fp12`]
    field_homo_exp) >>
  `bls12381_fp2_to_fp12 bls12381_pairing_alpha =
   bls12381_fp12.prod.exp (bls12381_fp12.prod.exp bls12381_fp12_w 6)
     ((bls12381_p-1) DIV 6)` by
    ASM_SIMP_TAC std_ss
      [bls12381_pairing_alpha_def, bls12381_fp2_to_fp12_field_homo,
       extension_bls_fp2_one_i] >>
  `bls12381_fp12_w IN bls12381_fp12.carrier` by
    metis_tac[bls12381_fp12_w_member] >>
  metis_tac[bls12381_pairing_p_decomposition,
            ring_exp_add, ring_exp_mult, ring_exp_1]
QED

Theorem bls12381_pairing_inverse_w_frobenius:
  bls12381_fp12.prod.exp (bls12381_fp12.prod.inv bls12381_fp12_w) bls12381_p =
  bls12381_fp12.prod.op (bls12381_fp12.prod.inv bls12381_fp12_w)
    (bls12381_fp2_to_fp12 (bls12381_fp2.prod.inv bls12381_pairing_alpha))
Proof
  `Field bls12381_fp2 /\ Field bls12381_fp12` by
    metis_tac[bls12381_pairing_fields] >>
  `bls12381_fp12_w IN bls12381_fp12.carrier /\
   bls12381_fp12_w <> bls12381_fp12.sum.id` by
    metis_tac[bls12381_fp12_w_member] >>
  `bls12381_fp2_to_fp12 bls12381_pairing_alpha IN bls12381_fp12.carrier /\
   bls12381_fp2_to_fp12 bls12381_pairing_alpha <> bls12381_fp12.sum.id` by
    metis_tac[field_homo_element, field_homo_eq_zero,
              bls12381_pairing_alpha_member, bls12381_fp2_to_fp12_field_homo] >>
  `bls12381_fp2_to_fp12 (bls12381_fp2.prod.inv bls12381_pairing_alpha) =
   bls12381_fp12.prod.inv (bls12381_fp2_to_fp12 bls12381_pairing_alpha)` by
    metis_tac[bls_pairing_native_homo_inv, bls12381_pairing_alpha_member,
              bls12381_fp2_to_fp12_field_homo] >>
  ASM_SIMP_TAC bool_ss
    [bls_pairing_native_inv_exp, bls12381_pairing_w_frobenius,
     bls_pairing_native_inv_mult]
QED

Theorem bls_pairing_scale_frobenius_coordinate[local]:
  !r:'a ring. !s:'b ring. !f u v x p n.
  Field r /\ Field s /\ FieldHomo f r s /\
  u IN r.carrier /\ v IN s.carrier /\ x IN r.carrier /\
  s.prod.exp v p = s.prod.op v (f u) ==>
  s.prod.op (s.prod.exp v n)
    (f (r.prod.op (r.prod.exp u n) (r.prod.exp x p))) =
  s.prod.exp (s.prod.op (s.prod.exp v n) (f x)) p
Proof
  metis_tac[extension_scale_frobenius_coordinate]
QED

Theorem bls12381_pairing_twist_frobenius:
  !Q. Q IN bls12381_g2_group.carrier ==>
    bls12381_twist_embedding (bls12381_pairing_psi Q) =
    sw_map_point (\z. bls12381_fp12.prod.exp z bls12381_p)
      (bls12381_twist_embedding Q)
Proof
  gen_tac >> Cases_on `Q`
  >- simp[bls12381_twist_embedding_def, bls12381_pairing_psi_def,
          combinTheory.o_THM, sw_map_point_def, sw_scale_point_def] >>
  rename1 `ECAffine x y` >> strip_tac >>
  `x IN bls12381_fp2.carrier /\ y IN bls12381_fp2.carrier` by
    fs[bls12381_g2_group_def, sw_group_carrier,
       sw_points_def, sw_on_curve_def] >>
  `Field bls12381_fp2 /\ Field bls12381_fp12` by
    metis_tac[bls12381_pairing_fields] >>
  `bls12381_fp12.prod.inv bls12381_fp12_w IN bls12381_fp12.carrier` by
    metis_tac[sw_field_prod_inv, bls12381_fp12_w_member] >>
  `bls12381_fp2.prod.inv bls12381_pairing_alpha IN bls12381_fp2.carrier` by
    metis_tac[bls12381_pairing_scale_parameters] >>
  ASM_SIMP_TAC (srw_ss())
    [bls12381_twist_embedding_def, bls12381_pairing_psi_def,
     combinTheory.o_THM, sw_map_point_def, sw_scale_point_def] >>
  conj_tac >> match_mp_tac bls_pairing_scale_frobenius_coordinate >>
  ASM_REWRITE_TAC
    [bls12381_fp2_to_fp12_field_homo, bls12381_pairing_inverse_w_frobenius]
QED

Theorem bls12381_pairing_fp12_frobenius_homo:
  FieldHomo (\z. bls12381_fp12.prod.exp z bls12381_p)
    bls12381_fp12 bls12381_fp12
Proof
  mp_tac (Q.INST [`r` |-> `bls12381_fp12`, `k` |-> `1n`]
    (INST_TYPE [alpha |-> ``:num list``] pairing_field_frobenius_homo)) >>
  simp[bls12381_fp12_finite_field, bls12381_fp12_char]
QED

Theorem bls12381_pairing_fp12_four[local]:
  bls12381_fp12.sum.exp bls12381_fp12.prod.id 4 = [4]
Proof
  REWRITE_TAC[bls12381_fp12_def] >>
  mp_tac (Q.SPECL [`bls12381_p`, `bls12381_fp12_poly`, `4n`]
    extension_GF_numeral) >>
  simp[bls12381_fp12_poly_monic, bls12381_fp12_poly_degree,
       bls12381_p_def, poly_chop_def, GF_eval]
QED

Theorem bls12381_pairing_fp12_coefficients_fixed[local]:
  bls12381_fp12.prod.exp [] bls12381_p = [] /\
  bls12381_fp12.prod.exp [4] bls12381_p = [4]
Proof
  let
    val numerals = BETA_RULE (MATCH_MP
      (Q.ISPECL
        [`bls12381_fp12`, `bls12381_fp12`,
         `\z. bls12381_fp12.prod.exp z bls12381_p`] field_homo_num)
      (LIST_CONJ
        [CONJUNCT2 bls12381_pairing_fields,
         CONJUNCT2 bls12381_pairing_fields,
         bls12381_pairing_fp12_frobenius_homo]))
    val zero = EVAL ``bls12381_fp12.sum.exp bls12381_fp12.prod.id 0``
  in
    ACCEPT_TAC
      (CONJ (REWRITE_RULE[zero] (SPEC ``0n`` numerals))
        (REWRITE_RULE[bls12381_pairing_fp12_four] (SPEC ``4n`` numerals)))
  end
QED

Theorem bls12381_pairing_frobenius_group_homo:
  GroupHomo bls12381_pairing_frobenius
    bls12381_fp12_curve_group bls12381_fp12_curve_group
Proof
  REWRITE_TAC[bls12381_pairing_frobenius_def,
              bls12381_fp12_curve_group_def] >>
  match_mp_tac pairing_field_homo_curve_endo >>
  simp_tac std_ss
    [bls12381_pairing_fp12_frobenius_homo,
     bls12381_pairing_fp12_coefficients_fixed, bls12381_fp12_curve]
QED

Theorem bls12381_pairing_fp12_curve_group:
  Group bls12381_fp12_curve_group
Proof
  REWRITE_TAC[bls12381_fp12_curve_group_def] >>
  metis_tac[short_weierstrass_group, bls12381_fp12_curve]
QED

Theorem bls12381_pairing_embedded_frobenius_eigenvalue:
  !Q. Q IN bls12381_g2_subgroup.carrier ==>
    bls12381_pairing_frobenius (bls12381_twist_embedding Q) =
    bls12381_fp12_curve_group.inv
      (bls12381_fp12_curve_group.exp
        (bls12381_twist_embedding Q) bls12381_pairing_absx)
Proof
  rpt strip_tac >>
  `Q IN bls12381_g2_group.carrier` by
    metis_tac[subgroup_element, bls12381_g2_subgroup_is_subgroup] >>
  `bls12381_g2_group.exp Q bls12381_pairing_absx
     IN bls12381_g2_group.carrier` by
    metis_tac[group_exp_element, bls12381_pairing_g2_group] >>
  `bls12381_pairing_frobenius (bls12381_twist_embedding Q) =
   bls12381_twist_embedding (bls12381_pairing_psi Q)` by
    metis_tac[bls12381_pairing_twist_frobenius,
              bls12381_pairing_frobenius_def] >>
  metis_tac[bls12381_pairing_psi_eigenvalue, group_homo_inv,
            bls12381_twist_embedding_group_homo,
            bls12381_pairing_g2_group, bls12381_pairing_fp12_curve_group,
            bls12381_twist_embedding_scalar]
QED

Theorem bls12381_pairing_embedded_frobenius_relation:
  !Q. Q IN bls12381_g2_subgroup.carrier ==>
    bls12381_fp12_curve_group.op
      (bls12381_pairing_frobenius (bls12381_twist_embedding Q))
      (bls12381_fp12_curve_group.exp
        (bls12381_twist_embedding Q) bls12381_pairing_absx) = ECInfinity
Proof
  rpt strip_tac >>
  `Q IN bls12381_g2_group.carrier` by
    metis_tac[subgroup_element, bls12381_g2_subgroup_is_subgroup] >>
  `bls12381_twist_embedding Q IN bls12381_fp12_curve_group.carrier` by
    metis_tac[bls12381_twist_embedding_group_homo, group_homo_element] >>
  `bls12381_fp12_curve_group.exp
     (bls12381_twist_embedding Q) bls12381_pairing_absx
     IN bls12381_fp12_curve_group.carrier` by
    metis_tac[group_exp_element, bls12381_pairing_fp12_curve_group] >>
  `bls12381_fp12_curve_group.id = ECInfinity` by
    simp[bls12381_fp12_curve_group_def, sw_group_id] >>
  metis_tac[bls12381_pairing_embedded_frobenius_eigenvalue,
            group_linv, bls12381_pairing_fp12_curve_group]
QED

Theorem bls12381_pairing_embedded_frobenius_closed:
  !Q. Q IN bls12381_g2_subgroup.carrier ==>
    bls12381_pairing_frobenius (bls12381_twist_embedding Q) IN
    IMAGE bls12381_twist_embedding bls12381_g2_subgroup.carrier
Proof
  rpt strip_tac >> REWRITE_TAC[IN_IMAGE] >>
  qexists_tac `bls12381_pairing_psi Q` >>
  metis_tac[bls12381_pairing_psi_subgroup_closed,
            bls12381_pairing_twist_frobenius,
            bls12381_pairing_frobenius_def,
            subgroup_element, bls12381_g2_subgroup_is_subgroup]
QED

Theorem bls12381_pairing_scalar_divisibility:
  bls12381_n divides (bls12381_p + 15132376222941642752)
Proof
  REWRITE_TAC[bls12381_n_def, bls12381_p_def,
              dividesTheory.divides_def] >>
  qexists_tac `76329603384216526031706109802092473003` >>
  CONV_TAC certificateComputeLib.NAT_CONV
QED

Theorem bls12381_pairing_positive_scalar_divisibility:
  bls12381_n divides (bls12381_pairing_absx + bls12381_p)
Proof
  metis_tac[bls12381_pairing_scalar_divisibility,
            bls12381_pairing_absx_def, ADD_COMM]
QED
