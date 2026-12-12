(* Mathematical Frobenius on the BN254 twist, independently of executable
   tables. bn254_twist_psi_generator_short_scalar certifies its generator
   action; bn254_twist_h_psi extends the N+psi-psi^2+psi^3 closure relation
   to the entire named G2 subgroup, and bn254_embedded_h_frobenius gives
   the corresponding relation after embedding into the degree-twelve curve. *)

Theory bn254PairingEndomorphism
Ancestors
  cryptoExtensionEmbedding cryptoPairingNaturality
  pairingTwistMorphisms pairingTwistInstances
  pairingFieldEmbeddings pairingQuadraticFields pairingDegree12Fields
  bn254Degree12Certificate namedPrimes namedPrimeFields ellipticMorphisms
  ellipticScaling ellipticTorsion shortWeierstrassGroup shortWeierstrass
  fieldMap field ring group monoid arithmetic pred_set polynomial polyModuloRing
Libs
  pairingCurveCertificateLib pairingFieldCertificateLib

(* Frobenius on the mathematical twist, independently of the executable
   Frobenius tables.  The generator certificate below is used only after
   proving that this map is a homomorphism on the entire twist group. *)
Definition bn254_twist_alpha_def:
  bn254_twist_alpha = bn254_fp2.prod.exp [9;1] ((bn254_p-1) DIV 6)
End

Definition bn254_twist_psi_def:
  bn254_twist_psi = sw_scale_point bn254_fp2 bn254_twist_alpha o
    sw_map_point (\z. bn254_fp2.prod.exp z bn254_p)
End

Theorem bn254_endo_fields[local]:
  Field bn254_fp2 /\ Field bn254_fp12
Proof
  metis_tac[bn254_fp2_finite_field, bn254_fp12_finite_field, FiniteField_def]
QED

val endo_defs = [bn254_fp2_def, bn254_fp2_poly_def, bn254_p_def];
val endo_prime = REWRITE_RULE endo_defs bn254_p_prime;
val endo_field = REWRITE_RULE endo_defs (CONJUNCT1 bn254_endo_fields);
val endo_arith = pairingCurveCertificateLib.FIELD_CONV endo_prime endo_field;

Theorem bn254_twist_alpha_certificate:
  bn254_twist_alpha =
    [8376118865763821496583973867626364092589906065868298776909617916018768340080n;
     16469823323077808223889137241176536799009286646108169935659301613961712198316n]
Proof
  CONV_TAC (REWRITE_CONV (bn254_twist_alpha_def::endo_defs) THENC endo_arith)
QED

Theorem bn254_endo_frobenius[local]:
  FieldHomo (\z. bn254_fp2.prod.exp z bn254_p) bn254_fp2 bn254_fp2 /\
  FieldHomo (\z. bn254_fp12.prod.exp z bn254_p) bn254_fp12 bn254_fp12
Proof
  conj_tac >-
    (mp_tac (Q.ISPEC `bn254_fp2`
       (Q.GEN `r` (Q.INST [`k` |-> `1`] pairing_field_frobenius_homo))) >>
     simp[bn254_fp2_finite_field, bn254_fp2_char]) >>
  mp_tac (Q.ISPEC `bn254_fp12`
    (Q.GEN `r` (Q.INST [`k` |-> `1`] pairing_field_frobenius_homo))) >>
  simp[bn254_fp12_finite_field, bn254_fp12_char]
QED

Theorem bn254_endo_prime_difference:
  bn254_p = bn254_n + 6 * 4965661367192848881 ** 2
Proof
  REWRITE_TAC[bn254_p_def, bn254_n_def] >> EVAL_TAC
QED

(* Natural subtraction is deliberately last, so this is the literal value
   of N+p-p^2+p^3, not truncated subtraction at an intermediate stage. *)
Theorem bn254_pairing_h_divisible:
  bn254_n divides
    (29793968203157093288 + bn254_p + bn254_p ** 3 - bn254_p ** 2)
Proof
  REWRITE_TAC[bn254_n_def, bn254_p_def] >> EVAL_TAC
QED

Theorem bn254_twist_coefficients[local]:
  bn254_twist_alpha IN bn254_fp2.carrier /\
  bn254_twist_alpha <> bn254_fp2.sum.id /\
  bn254_fp2.prod.op (bn254_fp2.prod.exp bn254_twist_alpha 4)
    (bn254_fp2.prod.exp bn254_g2_a bn254_p) = bn254_g2_a /\
  bn254_fp2.prod.op (bn254_fp2.prod.exp bn254_twist_alpha 6)
    (bn254_fp2.prod.exp bn254_g2_b bn254_p) = bn254_g2_b
Proof
  REWRITE_TAC[bn254_twist_alpha_certificate, bn254_g2_a_def, bn254_g2_b_def] >>
  CONV_TAC (REWRITE_CONV endo_defs THENC endo_arith)
QED

val endo_frob_group = BETA_RULE (MATCH_MP sw_field_homo_group
  (CONJ bn254_g2_curve (CONJ (CONJUNCT1 bn254_endo_fields)
    (CONJUNCT1 bn254_endo_frobenius))));
val endo_frob_curve = BETA_RULE (MATCH_MP sw_field_homo_curve
  (CONJ bn254_g2_curve (CONJ (CONJUNCT1 bn254_endo_fields)
    (CONJUNCT1 bn254_endo_frobenius))));
val endo_scale_group = REWRITE_RULE (CONJUNCTS bn254_twist_coefficients)
  (MATCH_MP sw_scale_group_homo
    (CONJ endo_frob_curve (CONJ (CONJUNCT1 bn254_twist_coefficients)
      (CONJUNCT1 (CONJUNCT2 bn254_twist_coefficients)))));

Theorem bn254_twist_psi_group_homo:
  GroupHomo bn254_twist_psi bn254_g2_group bn254_g2_group
Proof
  REWRITE_TAC[bn254_twist_psi_def, bn254_g2_group_def] >>
  metis_tac[group_homo_compose, endo_frob_group, endo_scale_group]
QED

Theorem endo_scale_frobenius[local]:
  !(r:'a ring) (s:'b ring) f u v x p n.
    Field r /\ Field s /\ FieldHomo f r s /\
    u IN r.carrier /\ v IN s.carrier /\ x IN r.carrier /\
    s.prod.exp v p = s.prod.op v (f u) ==>
    s.prod.op (s.prod.exp v n)
      (f (r.prod.op (r.prod.exp u n) (r.prod.exp x p))) =
    s.prod.exp (s.prod.op (s.prod.exp v n) (f x)) p
Proof
  metis_tac[extension_scale_frobenius_coordinate]
QED

Theorem endo_delta_member[local]:
  [9;1] IN bn254_fp2.carrier
Proof
  CONV_TAC (REWRITE_CONV endo_defs THENC endo_arith)
QED

val endo_fp12_arith = pairingFieldCertificateLib.QUOTIENT_CONV endo_prime
  (rhs (concl (EVAL ``bn254_fp12_poly``)));

Theorem endo_delta_image[local]:
  bn254_fp2_to_fp12 [9;1] = bn254_fp12.prod.exp bn254_fp12_w 6
Proof
  REWRITE_TAC[bn254_fp2_to_fp12_def, bn254_fp12_i_def, bn254_fp12_def,
    bn254_fp12_w_def, bn254_fp12_poly_def, bn254_p_def] >>
  CONV_TAC endo_fp12_arith
QED

Theorem bn254_twist_alpha_embedding:
  bn254_fp12.prod.exp bn254_fp12_w bn254_p =
    bn254_fp12.prod.op bn254_fp12_w
      (bn254_fp2_to_fp12 bn254_twist_alpha)
Proof
  `Ring bn254_fp2 /\ Ring bn254_fp12 /\
   RingHomo bn254_fp2_to_fp12 bn254_fp2 bn254_fp12` by
    metis_tac[bn254_endo_fields, field_is_ring, FieldHomo_def,
              bn254_fp2_to_fp12_field_homo] >>
  `bn254_fp12_w IN bn254_fp12.carrier` by
    metis_tac[bn254_fp12_w_member] >>
  `bn254_p = 1+6*((bn254_p-1) DIV 6)` by EVAL_TAC >>
  `bn254_fp12.prod.exp bn254_fp12_w bn254_p =
   bn254_fp12.prod.op bn254_fp12_w
     (bn254_fp12.prod.exp (bn254_fp12.prod.exp bn254_fp12_w 6)
       ((bn254_p-1) DIV 6))` by
    metis_tac[ring_exp_add, ring_exp_mult, ring_exp_1] >>
  `bn254_fp2_to_fp12 bn254_twist_alpha =
   bn254_fp12.prod.exp (bn254_fp2_to_fp12 [9;1])
     ((bn254_p-1) DIV 6)` by
    metis_tac[bn254_twist_alpha_def, ring_homo_exp, endo_delta_member] >>
  metis_tac[endo_delta_image]
QED

Theorem bn254_twist_psi_covariance:
  !Q. Q IN bn254_g2_group.carrier ==>
    bn254_twist_embedding (bn254_twist_psi Q) =
    sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
      (bn254_twist_embedding Q)
Proof
  gen_tac >> Cases_on `Q` >-
    simp[bn254_twist_psi_def, bn254_twist_embedding_def, combinTheory.o_THM,
         sw_scale_point_def, sw_map_point_def] >>
  rename1 `ECAffine x y` >> strip_tac >>
  `x IN bn254_fp2.carrier /\ y IN bn254_fp2.carrier` by
    fs[bn254_g2_group_def, sw_group_carrier, sw_points_member, sw_on_curve_def] >>
  simp_tac bool_ss
    [bn254_twist_psi_def, bn254_twist_embedding_def, combinTheory.o_THM,
     sw_scale_point_def, sw_map_point_def, sw_point_11] >>
  conj_tac >> irule endo_scale_frobenius >>
  metis_tac[bn254_endo_fields, bn254_fp2_to_fp12_field_homo,
    bn254_twist_coefficients, bn254_fp12_w_member, bn254_twist_alpha_embedding]
QED

Theorem bn254_endo_groups[local]:
  Group bn254_g2_group /\ Group bn254_fp12_curve_group /\
  bn254_g2_group.id = ECInfinity /\ bn254_fp12_curve_group.id = ECInfinity
Proof
  simp[bn254_g2_group_def, bn254_fp12_curve_group_def,
       short_weierstrass_group, bn254_g2_curve, bn254_fp12_curve]
QED

Theorem endo_gen_member[local]:
  bn254_g2_generator IN bn254_g2_group.carrier
Proof
  simp[bn254_g2_group_def, bn254_g2_generator_member]
QED

Theorem bn254_twist_psi_scalar:
  !Q n. Q IN bn254_g2_group.carrier ==>
    bn254_twist_psi (bn254_g2_group.exp Q n) =
    bn254_g2_group.exp (bn254_twist_psi Q) n
Proof
  metis_tac[group_homo_exp, bn254_endo_groups, bn254_twist_psi_group_homo]
QED

val scalar_defs =
  [bn254_g2_group_def, bn254_fp2_def, bn254_fp2_poly_def, bn254_p_def,
   bn254_g2_a_def, bn254_g2_b_def, bn254_g2_generator_def];
val scalar_curve = REWRITE_RULE scalar_defs bn254_g2_curve;
val scalar_member = REWRITE_RULE scalar_defs bn254_g2_generator_member;
val endo_scalar_conv = pairingCurveCertificateLib.SCALAR_CONV
  endo_prime endo_field scalar_curve scalar_member;

(* This single generator computation certifies the 128-bit scalar 6*u^2.
   The all-point result below follows from homomorphism and generation. *)
Theorem bn254_twist_psi_generator:
  bn254_twist_psi bn254_g2_generator =
  bn254_g2_group.exp bn254_g2_generator 147946756881789318990833708069417712966
Proof
  CONV_TAC SYM_CONV >>
  CONV_TAC (LAND_CONV (REWRITE_CONV scalar_defs THENC endo_scalar_conv)) >>
  CONV_TAC (RAND_CONV
    (REWRITE_CONV [bn254_twist_psi_def, bn254_twist_alpha_certificate,
       bn254_g2_generator_def, combinTheory.o_THM,
       sw_scale_point_def, sw_map_point_def] THENC
     DEPTH_CONV BETA_CONV THENC REWRITE_CONV endo_defs THENC endo_arith)) >>
  REFL_TAC
QED

Theorem endo_p_split[local]:
  bn254_p = bn254_n + 147946756881789318990833708069417712966
Proof
  REWRITE_TAC[bn254_p_def, bn254_n_def] >> EVAL_TAC
QED

val endo_gen_torsion = REWRITE_RULE
  [GSYM (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 bn254_endo_groups)))]
  bn254_g2_generator_annihilated;

Theorem endo_generator_p[local]:
  bn254_g2_group.exp bn254_g2_generator bn254_p =
  bn254_g2_group.exp bn254_g2_generator 147946756881789318990833708069417712966
Proof
  REWRITE_TAC[endo_p_split] >>
  simp_tac std_ss [CONJUNCT1 bn254_endo_groups, endo_gen_member,
    group_exp_add, endo_gen_torsion, group_exp_element, group_lid]
QED

Theorem bn254_twist_psi_is_p_scalar:
  !Q. Q IN bn254_g2_subgroup.carrier ==>
    bn254_twist_psi Q = bn254_g2_group.exp Q bn254_p
Proof
  rpt strip_tac >>
  `?k. Q = bn254_g2_group.exp bn254_g2_generator k` by
    metis_tac[bn254_g2_subgroup_def, bn254_g2_group_def, sw_generated_member] >>
  fs[bn254_twist_psi_scalar, endo_gen_member,
     bn254_twist_psi_generator, GSYM endo_generator_p] >>
  metis_tac[group_exp_mult_comm, bn254_endo_groups, endo_gen_member]
QED

Theorem bn254_twist_psi_subgroup_closed:
  !Q. Q IN bn254_g2_subgroup.carrier ==>
    bn254_twist_psi Q IN bn254_g2_subgroup.carrier
Proof
  metis_tac[bn254_twist_psi_is_p_scalar, bn254_g2_subgroup_is_subgroup,
    subgroup_exp, subgroup_groups, group_exp_element]
QED

Theorem bn254_twist_psi_subgroup_homo:
  GroupHomo bn254_twist_psi bn254_g2_subgroup bn254_g2_subgroup
Proof
  `bn254_g2_subgroup.op = bn254_g2_group.op` by
    metis_tac[bn254_g2_subgroup_is_subgroup, Subgroup_def] >>
  fs[GroupHomo_def, bn254_twist_psi_subgroup_closed] >>
  metis_tac[bn254_twist_psi_group_homo, GroupHomo_def, subgroup_element,
    bn254_g2_subgroup_is_subgroup]
QED

Theorem bn254_embedded_frobenius_scalar:
  !Q. Q IN bn254_g2_subgroup.carrier ==>
    sw_map_point (\z. bn254_fp12.prod.exp z bn254_p) (bn254_twist_embedding Q) =
    bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254_p
Proof
  metis_tac[bn254_twist_psi_covariance, bn254_twist_psi_is_p_scalar,
    bn254_twist_embedding_scalar, bn254_g2_subgroup_is_subgroup, subgroup_element]
QED

Theorem bn254_pairing_subgroup_domain:
  !Q. Q IN bn254_g2_subgroup.carrier ==>
    Q IN bn254_g2_group.carrier /\
    bn254_twist_embedding Q IN bn254_fp12_curve_group.carrier
Proof
  metis_tac[bn254_g2_subgroup_is_subgroup, subgroup_element,
    group_homo_element, bn254_twist_embedding_group_homo]
QED

Theorem bn254_g2_subgroup_torsion:
  !Q. Q IN bn254_g2_subgroup.carrier ==>
    bn254_g2_group.exp Q bn254_n = bn254_g2_group.id
Proof
  rpt strip_tac >>
  `?k. Q = bn254_g2_group.exp bn254_g2_generator k` by
    metis_tac[bn254_g2_subgroup_def, bn254_g2_group_def, sw_generated_member] >>
  fs[] >>
  `bn254_g2_group.exp (bn254_g2_group.exp bn254_g2_generator k) bn254_n =
   bn254_g2_group.exp
     (bn254_g2_group.exp bn254_g2_generator bn254_n) k` by
    metis_tac[group_exp_mult_comm, bn254_endo_groups, endo_gen_member] >>
  ASM_SIMP_TAC std_ss
    [endo_gen_torsion, group_id_exp, CONJUNCT1 bn254_endo_groups]
QED

Theorem bn254_embedded_subgroup_torsion:
  !Q. Q IN bn254_g2_subgroup.carrier ==>
    bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254_n =
    bn254_fp12_curve_group.id
Proof
  metis_tac[bn254_pairing_subgroup_domain, bn254_g2_subgroup_torsion,
    bn254_twist_embedding_group_homo, bn254_twist_embedding_scalar,
    bn254_endo_groups, group_homo_id]
QED

Theorem endo_point_power_comp[local]:
  !(r:'a ring) a b Q m n.
    Field r /\ Q IN sw_points r a b ==>
    sw_map_point (\z. r.prod.exp z (m*n)) Q =
    sw_map_point (\z. r.prod.exp z n)
      (sw_map_point (\z. r.prod.exp z m) Q)
Proof
  rpt gen_tac >> Cases_on `Q` >> simp[sw_map_point_def] >>
  rename1 `ECAffine x y` >> strip_tac >>
  `x IN r.carrier /\ y IN r.carrier` by
    fs[sw_points_member, sw_on_curve_def] >>
  ASM_SIMP_TAC std_ss [field_is_ring, ring_exp_mult]
QED

Theorem endo_point_power_one[local]:
  !(r:'a ring) a b Q.
    Field r /\ Q IN sw_points r a b ==>
    sw_map_point (\z. r.prod.exp z 1) Q = Q
Proof
  rpt gen_tac >> Cases_on `Q` >> simp[sw_map_point_def] >>
  rename1 `ECAffine x y` >> strip_tac >>
  `x IN r.carrier /\ y IN r.carrier` by
    fs[sw_points_member, sw_on_curve_def] >>
  ASM_SIMP_TAC std_ss [field_is_ring, ring_exp_1]
QED

Theorem bn254_pairing_h_balance:
  29793968203157093288 + bn254_p + bn254_p ** 3 =
  bn254_p ** 2 + bn254_n *
    ((29793968203157093288 + bn254_p + bn254_p ** 3 - bn254_p ** 2) DIV bn254_n)
Proof
  REWRITE_TAC[bn254_p_def, bn254_n_def] >> EVAL_TAC
QED

Theorem endo_group_shuffle[local]:
  !(g:'a group) a b c.
    AbelianGroup g /\ a IN g.carrier /\ b IN g.carrier /\ c IN g.carrier ==>
    g.op (g.op a (g.inv b)) c = g.op (g.op a c) (g.inv b)
Proof
  rpt strip_tac >> `Group g` by fs[AbelianGroup_def] >>
  `g.op (g.inv b) c = g.op c (g.inv b)` by
    metis_tac[AbelianGroup_def, group_inv_element] >>
  ASM_SIMP_TAC std_ss [group_assoc, group_inv_element]
QED

Theorem endo_h_scalar_word[local]:
  !(g:'a group) Q.
    AbelianGroup g /\ Q IN g.carrier /\ g.exp Q bn254_n = g.id ==>
    g.op
      (g.op
        (g.op (g.exp Q 29793968203157093288) (g.exp Q bn254_p))
        (g.inv (g.exp Q (bn254_p ** 2))))
      (g.exp Q (bn254_p ** 3)) = g.id
Proof
  rpt strip_tac >> `Group g` by fs[AbelianGroup_def] >>
  `g.exp Q (29793968203157093288 + bn254_p + bn254_p ** 3) =
   g.exp Q (bn254_p ** 2)` by
    (ONCE_REWRITE_TAC[bn254_pairing_h_balance] >>
     ASM_SIMP_TAC std_ss [group_exp_add, group_exp_mult, group_id_exp,
       group_rid, group_exp_element]) >>
  ASM_SIMP_TAC std_ss [endo_group_shuffle, group_exp_element,
    group_op_element, GSYM group_exp_add, group_rinv]
QED

val endo_target_power_one =
  Q.ISPECL [`bn254_fp12`, `[]:num list`, `[3n]`] endo_point_power_one;
val endo_target_power_comp =
  Q.ISPECL [`bn254_fp12`, `[]:num list`, `[3n]`] endo_point_power_comp;

Theorem bn254_embedded_frobenius_iterates:
  !k Q. Q IN bn254_g2_subgroup.carrier ==>
    sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** k))
      (bn254_twist_embedding Q) =
    bn254_fp12_curve_group.exp (bn254_twist_embedding Q) (bn254_p ** k)
Proof
  Induct >-
    (rpt strip_tac >>
     `bn254_twist_embedding Q IN sw_points bn254_fp12 [] [3]` by
       metis_tac[bn254_pairing_subgroup_domain, bn254_fp12_curve_group_def,
         sw_group_carrier] >>
     `bn254_twist_embedding Q IN bn254_fp12_curve_group.carrier` by
       metis_tac[bn254_pairing_subgroup_domain] >>
     ASM_SIMP_TAC std_ss [EXP, group_exp_1,
       CONJUNCT1 (CONJUNCT2 bn254_endo_groups), bn254_endo_fields,
       endo_target_power_one]) >>
  rpt strip_tac >>
  `Q IN bn254_g2_group.carrier /\
   bn254_twist_embedding Q IN bn254_fp12_curve_group.carrier` by
    metis_tac[bn254_pairing_subgroup_domain] >>
  `bn254_twist_embedding Q IN sw_points bn254_fp12 [] [3]` by
    fs[bn254_fp12_curve_group_def] >>
  `bn254_twist_psi Q IN bn254_g2_subgroup.carrier` by
    metis_tac[bn254_twist_psi_subgroup_closed] >>
  ASM_SIMP_TAC std_ss [EXP, endo_target_power_comp, bn254_endo_fields,
    GSYM bn254_twist_psi_covariance] >>
  ASM_SIMP_TAC std_ss [bn254_twist_psi_is_p_scalar, bn254_twist_embedding_scalar,
    GSYM group_exp_mult, CONJUNCT1 (CONJUNCT2 bn254_endo_groups)]
QED

Theorem endo_h2_facts[local]:
  AbelianGroup bn254_g2_subgroup /\ Group bn254_g2_subgroup /\
  bn254_g2_subgroup.id = ECInfinity
Proof
  metis_tac[bn254_g2_subgroup_cyclic, cyclic_group_abelian, AbelianGroup_def,
    bn254_g2_subgroup_is_subgroup, subgroup_id, bn254_endo_groups]
QED

Theorem bn254_twist_psi_subgroup_scalar:
  !Q. Q IN bn254_g2_subgroup.carrier ==>
    bn254_twist_psi Q = bn254_g2_subgroup.exp Q bn254_p
Proof
  metis_tac[bn254_twist_psi_is_p_scalar, subgroup_exp,
    bn254_g2_subgroup_is_subgroup]
QED

Theorem endo_h2_torsion[local]:
  !Q. Q IN bn254_g2_subgroup.carrier ==>
    bn254_g2_subgroup.exp Q bn254_n = bn254_g2_subgroup.id
Proof
  metis_tac[bn254_g2_subgroup_torsion, subgroup_exp, subgroup_id,
    bn254_g2_subgroup_is_subgroup]
QED

Theorem endo_target_abelian[local]:
  AbelianGroup bn254_fp12_curve_group
Proof
  simp[bn254_fp12_curve_group_def,
    short_weierstrass_abelian_group, bn254_fp12_curve]
QED

Theorem bn254_twist_psi_iterates:
  !k Q. Q IN bn254_g2_subgroup.carrier ==>
    FUNPOW bn254_twist_psi k Q = bn254_g2_subgroup.exp Q (bn254_p ** k)
Proof
  Induct >- simp[FUNPOW_0, EXP, endo_h2_facts, group_exp_1] >>
  rpt strip_tac >>
  `bn254_twist_psi (bn254_g2_subgroup.exp Q (bn254_p ** k)) =
   bn254_g2_subgroup.exp (bn254_twist_psi Q) (bn254_p ** k)` by
    metis_tac[group_homo_exp, endo_h2_facts, bn254_twist_psi_subgroup_homo] >>
  ASM_SIMP_TAC std_ss [FUNPOW_SUC, EXP, bn254_twist_psi_subgroup_scalar,
    GSYM group_exp_mult, endo_h2_facts]
QED

Theorem bn254_twist_psi_generator_short_scalar:
  bn254_twist_psi bn254_g2_generator =
  bn254_g2_group.exp bn254_g2_generator (6 * 4965661367192848881 ** 2)
Proof
  CONV_TAC numLib.REDUCE_CONV >> ACCEPT_TAC bn254_twist_psi_generator
QED

(* h(psi) vanishes on the original generated group, including infinity.
   FUNPOW records genuine repeated application of the field-induced map. *)
Theorem bn254_twist_h_psi:
  !Q. Q IN bn254_g2_subgroup.carrier ==>
    bn254_g2_subgroup.op
      (bn254_g2_subgroup.op
        (bn254_g2_subgroup.op
          (bn254_g2_subgroup.exp Q 29793968203157093288)
          (bn254_twist_psi Q))
        (bn254_g2_subgroup.inv (FUNPOW bn254_twist_psi 2 Q)))
      (FUNPOW bn254_twist_psi 3 Q) = ECInfinity
Proof
  rpt strip_tac >>
  ASM_SIMP_TAC std_ss
    [bn254_twist_psi_subgroup_scalar, bn254_twist_psi_iterates] >>
  REWRITE_TAC[GSYM (CONJUNCT2 (CONJUNCT2 endo_h2_facts))] >>
  irule endo_h_scalar_word >>
  ASM_SIMP_TAC std_ss [endo_h2_facts, endo_h2_torsion]
QED

val endo_target_id = CONJUNCT2 (CONJUNCT2 (CONJUNCT2 bn254_endo_groups));

(* Under the existing twist embedding, the same polynomial is
   N + Phi - Phi^2 + Phi^3 on the native degree-twelve curve group. *)
Theorem bn254_embedded_h_frobenius:
  !Q. Q IN bn254_g2_subgroup.carrier ==>
    bn254_fp12_curve_group.op
      (bn254_fp12_curve_group.op
        (bn254_fp12_curve_group.op
          (bn254_fp12_curve_group.exp
            (bn254_twist_embedding Q) 29793968203157093288)
          (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
            (bn254_twist_embedding Q)))
        (bn254_fp12_curve_group.inv
          (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
            (bn254_twist_embedding Q))))
      (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 3))
        (bn254_twist_embedding Q)) = ECInfinity
Proof
  rpt strip_tac >>
  ASM_SIMP_TAC std_ss
    [bn254_embedded_frobenius_scalar, bn254_embedded_frobenius_iterates] >>
  REWRITE_TAC[GSYM endo_target_id] >>
  irule endo_h_scalar_word >>
  metis_tac[endo_target_abelian, bn254_pairing_subgroup_domain,
    bn254_embedded_subgroup_torsion]
QED
