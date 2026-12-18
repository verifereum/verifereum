(* Algebraic foundations for the EIP-2537 Fp-to-G1 map.
   bls12381_sqrt_div_fq_complete characterizes success by existence of y
   with y^2*v=u for canonical field inputs, including zero denominators.
   bls12381_map_g1_effective_clearing sends every ambient G1 point into
   the prime-order subgroup. bls12381_map_g1_isogeny_polynomial certifies
   the rational-map polynomial identity, while parameter and rejection
   lemmas check literals and the exact 64-byte canonical-input domain.
   End-to-end map refinement is established in the refinement theory. *)

Theory bls12381MapG1Correctness
Ancestors
  bls12381SourceGroups
  bls12381 bls12381FieldCorrectness
  bls12381G1Correctness bls12381G1Instance namedPrimeFields
  cryptoField polynomial polyWeak field fieldInstances ring group monoid
  arithmetic list rich_list shortWeierstrass shortWeierstrassGroup
  bls12381Cardinality pred_set curvePointBound ringLib
Libs
  ringLib certificateComputeLib polynomialCertificateLib

(* Primary specification: Ethereum EIP-2537, field_to_curve, Fp-to-G1:
   https://eips.ethereum.org/assets/eip-2537/field_to_curve
   This is the single-field-element map, not hash_to_curve or encode_to_curve.
   RFC 9380 sections 6.6.2, 6.6.3, 8.8.1 and E.2 fix the same SWU and
   rational-map parameters.  In particular the sign is parity, not the
   compressed-point lexicographic sign.  Coefficients below are in ascending
   order; the monic denominator coefficients are explicit. *)
Definition bls12381_map_g1_a_def:
  bls12381_map_g1_a =
    0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1dn
End

Definition bls12381_map_g1_b_def:
  bls12381_map_g1_b =
    0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0n
End

Definition bls12381_map_g1_z_def:
  bls12381_map_g1_z = 11n
End

Definition bls12381_map_g1_h_eff_def:
  bls12381_map_g1_h_eff = 0xd201000000010001n
End

Definition bls12381_map_g1_x_num_def:
  bls12381_map_g1_x_num : num list = [
    0x11a05f2b1e833340b809101dd99815856b303e88a2d7005ff2627b56cdb4e2c85610c2d5f2e62d6eaeac1662734649b7n;
    0x17294ed3e943ab2f0588bab22147a81c7c17e75b2f6a8417f565e33c70d1e86b4838f2a6f318c356e834eef1b3cb83bbn;
    0xd54005db97678ec1d1048c5d10a9a1bce032473295983e56878e501ec68e25c958c3e3d2a09729fe0179f9dac9edcb0n;
    0x1778e7166fcc6db74e0609d307e55412d7f5e4656a8dbf25f1b33289f1b330835336e25ce3107193c5b388641d9b6861n;
    0xe99726a3199f4436642b4b3e4118e5499db995a1257fb3f086eeb65982fac18985a286f301e77c451154ce9ac8895d9n;
    0x1630c3250d7313ff01d1201bf7a74ab5db3cb17dd952799b9ed3ab9097e68f90a0870d2dcae73d19cd13c1c66f652983n;
    0xd6ed6553fe44d296a3726c38ae652bfb11586264f0f8ce19008e218f9c86b2a8da25128c1052ecaddd7f225a139ed84n;
    0x17b81e7701abdbe2e8743884d1117e53356de5ab275b4db1a682c62ef0f2753339b7c8f8c8f475af9ccb5618e3f0c88en;
    0x80d3cf1f9a78fc47b90b33563be990dc43b756ce79f5574a2c596c928c5d1de4fa295f296b74e956d71986a8497e317n;
    0x169b1f8e1bcfa7c42e0c37515d138f22dd2ecb803a0c5c99676314baf4bb1b7fa3190b2edc0327797f241067be390c9en;
    0x10321da079ce07e272d8ec09d2565b0dfa7dccdde6787f96d50af36003b14866f69b771f8c285decca67df3f1605fb7bn;
    0x6e08c248e260e70bd1e962381edee3d31d79d7e22c837bc23c0bf1bc24c6b68c24b1b80b64d391fa9c8ba2e8ba2d229n]
End

Definition bls12381_map_g1_x_den_def:
  bls12381_map_g1_x_den : num list = [
    0x8ca8d548cff19ae18b2e62f4bd3fa6f01d5ef4ba35b48ba9c9588617fc8ac62b558d681be343df8993cf9fa40d21b1cn;
    0x12561a5deb559c4348b4711298e536367041e8ca0cf0800c0126c2588c48bf5713daa8846cb026e9e5c8276ec82b3bffn;
    0xb2962fe57a3225e8137e629bff2991f6f89416f5a718cd1fca64e00b11aceacd6a3d0967c94fedcfcc239ba5cb83e19n;
    0x3425581a58ae2fec83aafef7c40eb545b08243f16b1655154cca8abc28d6fd04976d5243eecf5c4130de8938dc62cd8n;
    0x13a8e162022914a80a6f1d5f43e7a07dffdfc759a12062bb8d6b44e833b306da9bd29ba81f35781d539d395b3532a21en;
    0xe7355f8e4e667b955390f7f0506c6e9395735e9ce9cad4d0a43bcef24b8982f7400d24bc4228f11c02df9a29f6304a5n;
    0x772caacf16936190f3e0c63e0596721570f5799af53a1894e2e073062aede9cea73b3538f0de06cec2574496ee84a3an;
    0x14a7ac2a9d64a8b230b3f5b074cf01996e7f63c21bca68a81996e1cdf9822c580fa5b9489d11e2d311f7d99bbdcc5a5en;
    0xa10ecf6ada54f825e920b3dafc7a3cce07f8d1d7161366b74100da67f39883503826692abba43704776ec3a79a1d641n;
    0x95fc13ab9e92ad4476d6e3eb3a56680f682b4ee96f7d03776df533978f31c1593174e4b4b7865002d6384d168ecdd0an;
    1n]
End

Definition bls12381_map_g1_y_num_def:
  bls12381_map_g1_y_num : num list = [
    0x90d97c81ba24ee0259d1f094980dcfa11ad138e48a869522b52af6c956543d3cd0c7aee9b3ba3c2be9845719707bb33n;
    0x134996a104ee5811d51036d776fb46831223e96c254f383d0f906343eb67ad34d6c56711962fa8bfe097e75a2e41c696n;
    0xcc786baa966e66f4a384c86a3b49942552e2d658a31ce2c344be4b91400da7d26d521628b00523b8dfe240c72de1f6n;
    0x1f86376e8981c217898751ad8746757d42aa7b90eeb791c09e4a3ec03251cf9de405aba9ec61deca6355c77b0e5f4cbn;
    0x8cc03fdefe0ff135caf4fe2a21529c4195536fbe3ce50b879833fd221351adc2ee7f8dc099040a841b6daecf2e8fedbn;
    0x16603fca40634b6a2211e11db8f0a6a074a7d0d4afadb7bd76505c3d3ad5544e203f6326c95a807299b23ab13633a5f0n;
    0x4ab0b9bcfac1bbcb2c977d027796b3ce75bb8ca2be184cb5231413c4d634f3747a87ac2460f415ec961f8855fe9d6f2n;
    0x987c8d5333ab86fde9926bd2ca6c674170a05bfe3bdd81ffd038da6c26c842642f64550fedfe935a15e4ca31870fb29n;
    0x9fc4018bd96684be88c9e221e4da1bb8f3abd16679dc26c1e8b6e6a1f20cabe69d65201c78607a360370e577bdba587n;
    0xe1bba7a1186bdb5223abde7ada14a23c42a0ca7915af6fe06985e7ed1e4d43b9b3f7055dd4eba6f2bafaaebca731c30n;
    0x19713e47937cd1be0dfd0b8f1d43fb93cd2fcbcb6caf493fd1183e416389e61031bf3a5cce3fbafce813711ad011c132n;
    0x18b46a908f36f6deb918c143fed2edcc523559b8aaf0c2462e6bfe7f911f643249d9cdf41b44d606ce07c8a4d0074d8en;
    0xb182cac101b9399d155096004f53f447aa7b12a3426b08ec02710e807b4633f06c851c1919211f20d4c04f00b971ef8n;
    0x245a394ad1eca9b72fc00ae7be315dc757b3b080d4c158013e6632d3c40659cc6cf90ad1c232a6442d9d3f5db980133n;
    0x5c129645e44cf1102a159f748c4a3fc5e673d81d7e86568d9ab0f5d396a7ce46ba1049b6579afb7866b1e715475224bn;
    0x15e6be4e990f03ce4ea50b3b42df2eb5cb181d8f84965a3957add4fa95af01b2b665027efec01c7704b456be69c8b604n]
End

Definition bls12381_map_g1_y_den_def:
  bls12381_map_g1_y_den : num list = [
    0x16112c4c3a9c98b252181140fad0eae9601a6de578980be6eec3232b5be72e7a07f3688ef60c206d01479253b03663c1n;
    0x1962d75c2381201e1a0cbd6c43c348b885c84ff731c4d59ca4a10356f453e01f78a4260763529e3532f6102c2e49a03dn;
    0x58df3306640da276faaae7d6e8eb15778c4855551ae7f310c35a5dd279cd2eca6757cd636f96f891e2538b53dbf67f2n;
    0x16b7d288798e5395f20d23bf89edb4d1d115c5dbddbcd30e123da489e726af41727364f2c28297ada8d26d98445f5416n;
    0xbe0e079545f43e4b00cc912f8228ddcc6d19c9f0f69bbb0542eda0fc9dec916a20b15dc0fd2ededda39142311a5001dn;
    0x8d9e5297186db2d9fb266eaac783182b70152c65550d881c5ecd87b6f0f5a6449f38db9dfa9cce202c6477faaf9b7acn;
    0x166007c08a99db2fc3ba8734ace9824b5eecfdfa8d0cf8ef5dd365bc400a0051d5fa9c01a58b1fb93d1a1399126a775cn;
    0x16a3ef08be3ea7ea03bcddfabba6ff6ee5a4375efa1f4fd7feb34fd206357132b920f5b00801dee460ee415a15812ed9n;
    0x1866c8ed336c61231a1be54fd1d74cc4f9fb0ce4c6af5920abc5750c4bf39b4852cfe2f7bb9248836b233d9d55535d4an;
    0x167a55cda70a6e1cea820597d94a84903216f763e13d87bb5308592e7ea7d4fbc7385ea3d529b35e346ef48bb8913f55n;
    0x4d2f259eea405bd48f010a01ad2911d9c6dd039bb61a6290e591b36e636a5c871a5c29f4f83060400f8b49cba8f6aa8n;
    0xaccbb67481d033ff5852c1e48c50c477f94ff8aefce42d28c0f9a88cea7913516f968986f7ebbea9684b529e2561092n;
    0xad6b9514c767fe3c3613144b45f1496543346d98adf02267d5ceef9a00d9b8693000763e3b90ac11e99b138573345ccn;
    0x2660400eb2e4f3b628bdd0d53cd76f2bf565b94e72927c1cb748df27942480e420517bd8714cc80d1fadc1326ed06f7n;
    0xe0fa1d816ddc03e6b24255e0d7819c171c40f65e273b853324efcd6356caa205ca2f570f13497804415473a1d634b8fn;
    1n]
End

(* This inverse is explicitly totalized at zero, independently of any
   executable Euclidean algorithm. *)
Definition bls12381_map_g1_inv0_def:
  bls12381_map_g1_inv0 x =
    if x = 0 then 0 else (Invertibles bls12381_base_field.prod).inv x
End

Definition bls12381_map_g1_rhs_def:
  bls12381_map_g1_rhs x =
    bls12381_base_field.sum.op
      (bls12381_base_field.prod.exp x 3)
      (bls12381_base_field.sum.op
        (bls12381_base_field.prod.op bls12381_map_g1_a x)
        bls12381_map_g1_b)
End

Definition bls12381_map_g1_square_def:
  bls12381_map_g1_square x <=>
    ?y. y IN bls12381_base_field.carrier /\
        bls12381_base_field.prod.op y y = x
End

(* The affine specification uses inversion, not the executable projective
   numerator/denominator schedule or its square-root-division candidate. *)
Definition bls12381_map_g1_x1_def:
  bls12381_map_g1_x1 u =
    let t = bls12381_base_field.prod.op bls12381_map_g1_z
              (bls12381_base_field.prod.exp u 2) in
    let d = bls12381_base_field.sum.op t
              (bls12381_base_field.prod.op t t) in
    if d = 0 then
      bls12381_base_field.prod.op bls12381_map_g1_b
        (bls12381_map_g1_inv0
          (bls12381_base_field.prod.op bls12381_map_g1_z
            bls12381_map_g1_a))
    else
      bls12381_base_field.prod.op
        (bls12381_base_field.sum.inv
          (bls12381_base_field.prod.op bls12381_map_g1_b
            (bls12381_map_g1_inv0 bls12381_map_g1_a)))
        (bls12381_base_field.sum.op 1 (bls12381_map_g1_inv0 d))
End

Definition bls12381_map_g1_swu_spec_def:
  bls12381_map_g1_swu_spec u P <=>
    u IN bls12381_base_field.carrier /\
    ?x y.
      x = (if bls12381_map_g1_square
                (bls12381_map_g1_rhs (bls12381_map_g1_x1 u))
           then bls12381_map_g1_x1 u
           else bls12381_base_field.prod.op
                  (bls12381_base_field.prod.op bls12381_map_g1_z
                    (bls12381_base_field.prod.exp u 2))
                  (bls12381_map_g1_x1 u)) /\
      x IN bls12381_base_field.carrier /\
      y IN bls12381_base_field.carrier /\
      bls12381_base_field.prod.op y y = bls12381_map_g1_rhs x /\
      y MOD 2 = u MOD 2 /\ P = ECAffine x y
End

Definition bls12381_map_g1_isogeny_def:
  (bls12381_map_g1_isogeny ECInfinity = ECInfinity) /\
  (bls12381_map_g1_isogeny (ECAffine x y) =
    let xn = poly_eval bls12381_base_field bls12381_map_g1_x_num x in
    let xd = poly_eval bls12381_base_field bls12381_map_g1_x_den x in
    let yn = poly_eval bls12381_base_field bls12381_map_g1_y_num x in
    let yd = poly_eval bls12381_base_field bls12381_map_g1_y_den x in
    if xd = 0 \/ yd = 0 then ECInfinity
    else ECAffine
      (bls12381_base_field.prod.op xn (bls12381_map_g1_inv0 xd))
      (bls12381_base_field.prod.op
        (bls12381_base_field.prod.op y yn) (bls12381_map_g1_inv0 yd)))
End

Definition bls12381_map_g1_spec_def:
  bls12381_map_g1_spec u P <=>
    ?Q. bls12381_map_g1_swu_spec u Q /\
        P = bls12381_g1_group.exp (bls12381_map_g1_isogeny Q)
              bls12381_map_g1_h_eff
End

Theorem bls12381_map_g1_literal_parameters:
  iso_11_a = bls12381_map_g1_a /\
  iso_11_b = bls12381_map_g1_b /\
  sswu_z_g1 = bls12381_map_g1_z /\
  15132376222941642753 = bls12381_map_g1_h_eff /\
  iso_11_x_num = bls12381_map_g1_x_num /\
  iso_11_x_den = bls12381_map_g1_x_den /\
  iso_11_y_num = bls12381_map_g1_y_num /\
  iso_11_y_den = bls12381_map_g1_y_den
Proof
  EVAL_TAC
QED

Theorem bls12381_map_g1_parameter_bounds:
  sswu_z_g1 = 11 /\ 0 < iso_11_a /\ iso_11_a < bls12381p /\
  0 < iso_11_b /\ iso_11_b < bls12381p /\
  p_minus_3_div_4 = (bls12381p - 3) DIV 4 /\
  bls12381p MOD 4 = 3 /\ bls12381_map_g1_h_eff < bls12381n
Proof
  EVAL_TAC
QED

Theorem bls12381_map_g1_adjustment_square:
  sqrt_minus_11_cubed < bls12381p /\
  bls12381$fmul sqrt_minus_11_cubed sqrt_minus_11_cubed =
    bls12381$fneg (bls12381$fmul 11 (bls12381$fmul 11 11))
Proof
  EVAL_TAC
QED

Theorem bls12381_map_g1_sub_zero[local]:
  x < bls12381p /\ y < bls12381p ==>
  (bls12381$fsub x y = 0 <=> x = y)
Proof
  rw[bls12381Theory.fsub_def] >> fs[LESS_MOD] >> decide_tac
QED

Theorem bls12381_sqrt_div_fq_check:
  u < bls12381p ==>
  (FST (sqrt_div_fq u v) <=>
   bls12381$fmul
     (bls12381$fmul (SND (sqrt_div_fq u v)) (SND (sqrt_div_fq u v))) v = u)
Proof
  simp[sqrt_div_fq_def, LET_THM, bls12381_map_g1_sub_zero,
       bls12381_field_lt]
QED

Theorem bls12381_sqrt_div_fq_closed:
  SND (sqrt_div_fq u v) < bls12381p
Proof
  simp[sqrt_div_fq_def, LET_THM, bls12381_field_lt]
QED

Theorem bls12381_sqrt_div_fq_zero_denominator:
  u < bls12381p ==> sqrt_div_fq u 0 = (u = 0,0)
Proof
  simp[sqrt_div_fq_def, LET_THM, bls12381Theory.fmul_def,
       bls12381Theory.fsub_def, LESS_MOD]
QED

(* This is exact API rejection, not an assertion that the successful output
   has already been identified with bls12381_map_g1_spec. *)
Theorem bls12381_map_fp_to_g1_rejection:
  bls_map_fp_to_g1 input = NONE <=>
  LENGTH input <> 64 \/
  ~(num_of_be_bytes input IN bls12381_base_field.carrier)
Proof
  rw[bls_map_fp_to_g1_def, decode_fq_def, bls12381_base_carrier,
     AllCaseEqs()]
QED

Theorem bls12381_map_g1_auxiliary_curve:
  ShortWeierstrassCurve bls12381_base_field
    bls12381_map_g1_a bls12381_map_g1_b
Proof
  REWRITE_TAC [ShortWeierstrassCurve_def, bls12381_base_field_field,
    bls12381_base_field_char, sw_discriminant_def, bls12381_base_exp_residue] >>
  REWRITE_TAC [bls12381_fields, GF_eval, GF_sum_inv] >>
  REWRITE_TAC [CONJUNCT1 (CONJUNCT2 (SPEC_ALL GF_property)),
    MATCH_MP add_mod_exp (CONJUNCT1 bls12381_moduli_positive)] >>
  ONCE_REWRITE_TAC [add_mod_inv_compute] >>
  REWRITE_TAC [bls12381Theory.bls12381p_def, namedPrimesTheory.bls12381_p_def,
    bls12381_map_g1_a_def, bls12381_map_g1_b_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >> SIMP_TAC std_ss []
QED

Theorem bls12381_map_g1_coefficients_canonical:
  EVERY (\c. c < bls12381p)
    (bls12381_map_g1_x_num ++ bls12381_map_g1_x_den ++
     bls12381_map_g1_y_num ++ bls12381_map_g1_y_den) /\
  LENGTH bls12381_map_g1_x_num = 12 /\
  LENGTH bls12381_map_g1_x_den = 11 /\
  LENGTH bls12381_map_g1_y_num = 16 /\
  LENGTH bls12381_map_g1_y_den = 16
Proof
  EVAL_TAC
QED

(* The effective scalar is NOT the full cofactor.  The following proof uses
   the two cyclic factors in the upstream cardinality certificate, rather
   than inferring an exponent bound from the full curve cardinality. *)
Theorem bls12381_map_g1_group_facts[local]:
  Group bls12381_g1_group /\ AbelianGroup bls12381_g1_group /\
  FINITE bls12381_g1_group.carrier /\
  bls12381_g1_group.id = ECInfinity
Proof
  metis_tac[bls12381_g1_finite_group, FiniteAbelianGroup_def,
    FiniteGroup_def, bls12381_g1_group_is_group, bls12381_g1_identity]
QED

Theorem bls12381_map_g1_full_product:
  bls12381_full_certificate_subgroup.carrier = bls12381_g1_group.carrier
Proof
  `bls12381_full_certificate_subgroup.carrier SUBSET
     bls12381_g1_group.carrier` by
    metis_tac[bls12381_full_certificate_subgroup, subgroup_carrier_subset] >>
  `CARD bls12381_full_certificate_subgroup.carrier =
     CARD bls12381_g1_group.carrier` by
    simp[bls12381_full_certificate_subgroup_card, bls12381_g1_group_def,
      sw_group_carrier, bls12381_g1_a_def, bls12381_g1_b_def,
      bls12381_g1_full_cardinality] >>
  metis_tac[SUBSET_EQ_CARD, SUBSET_FINITE, bls12381_map_g1_group_facts]
QED

Theorem bls12381_map_g1_full_decomposition:
  P IN bls12381_g1_group.carrier <=>
  ?i j. P = bls12381_g1_group.op
              (bls12381_g1_group.exp bls12381_large_point i)
              (bls12381_g1_group.exp bls12381_second_point j)
Proof
  ONCE_REWRITE_TAC[GSYM bls12381_map_g1_full_product] >>
  simp[bls12381_full_certificate_subgroup_def, subgroup_cross_property,
    subset_cross_element_iff, generated_element] >>
  metis_tac[]
QED

Theorem bls12381_map_g1_effective_factorization:
  bls12381_large_order = bls12381_map_g1_h_eff * bls12381_n /\
  bls12381_large_order = bls12381_torsion_factor * (3 * bls12381_n)
Proof
  EVAL_TAC
QED

Theorem bls12381_map_generated_annihilation[local]:
  !g:'a group. !a k n.
    Group g /\ a IN g.carrier /\ g.exp a n = g.id ==>
    g.exp (g.exp a k) n = g.id
Proof
  rpt strip_tac >>
  `g.exp (g.exp a k) n = g.exp (g.exp a n) k` by
    metis_tac[group_exp_mult_comm] >>
  qpat_x_assum `g.exp (g.exp a k) n = _`
    (fn th => ONCE_REWRITE_TAC[th]) >>
  asm_simp_tac std_ss[group_id_exp]
QED

Theorem bls12381_map_product_annihilation[local]:
  !g:'a group. !a b i j n.
    AbelianGroup g /\ a IN g.carrier /\ b IN g.carrier /\
    g.exp a n = g.id /\ g.exp b n = g.id ==>
    g.exp (g.op (g.exp a i) (g.exp b j)) n = g.id
Proof
  rpt strip_tac >>
  `Group g` by metis_tac[AbelianGroup_def] >>
  `g.exp a i IN g.carrier /\ g.exp b j IN g.carrier` by
    metis_tac[group_exp_element] >>
  `g.op (g.exp a i) (g.exp b j) = g.op (g.exp b j) (g.exp a i)` by
    metis_tac[AbelianGroup_def] >>
  `g.exp (g.exp a i) n = g.id /\ g.exp (g.exp b j) n = g.id` by
    metis_tac[bls12381_map_generated_annihilation] >>
  `g.exp (g.op (g.exp a i) (g.exp b j)) n =
     g.op (g.exp (g.exp a i) n) (g.exp (g.exp b j) n)` by
    metis_tac[group_comm_op_exp] >>
  metis_tac[group_lid, group_id_element]
QED

Theorem bls12381_map_g1_certificate_members[local]:
  bls12381_large_point IN bls12381_g1_group.carrier /\
  bls12381_second_point IN bls12381_g1_group.carrier
Proof
  simp[bls12381_g1_group_def, bls12381_g1_a_def, bls12381_g1_b_def,
    bls12381_large_point_member, bls12381_second_point_member]
QED

Theorem bls12381_map_g1_second_large_annihilation[local]:
  bls12381_g1_group.exp bls12381_second_point bls12381_large_order =
    ECInfinity
Proof
  REWRITE_TAC[CONJUNCT2 bls12381_map_g1_effective_factorization] >>
  simp[group_exp_mult, bls12381_map_g1_group_facts,
    bls12381_map_g1_certificate_members, bls12381_second_point_scalar_tests] >>
  metis_tac[bls12381_map_g1_group_facts, group_id_exp]
QED

Theorem bls12381_map_g1_full_annihilation:
  P IN bls12381_g1_group.carrier ==>
  bls12381_g1_group.exp P bls12381_large_order = ECInfinity
Proof
  rw[bls12381_map_g1_full_decomposition] >>
  metis_tac[bls12381_map_product_annihilation,
    bls12381_map_g1_group_facts, bls12381_map_g1_certificate_members,
    bls12381_large_point_scalar_tests,
    bls12381_map_g1_second_large_annihilation]
QED

Theorem bls12381_map_g1_effective_clearing:
  P IN bls12381_g1_group.carrier ==>
  bls12381_g1_group.exp P bls12381_map_g1_h_eff IN
    bls12381_g1_subgroup.carrier
Proof
  strip_tac >>
  `bls12381_g1_group.exp P bls12381_map_g1_h_eff IN
     bls12381_g1_group.carrier` by
    metis_tac[bls12381_map_g1_group_facts, group_exp_element] >>
  `bls12381_g1_group.exp
     (bls12381_g1_group.exp P bls12381_map_g1_h_eff) bls12381n =
     ECInfinity` by
    metis_tac[bls12381_map_g1_full_annihilation,
      bls12381_map_g1_effective_factorization, group_exp_mult,
      bls12381_map_g1_group_facts, bls12381_moduli] >>
  metis_tac[bls12381_g1_subgroup_torsion]
QED

Theorem bls12381_map_g1_clear_rep:
  bls12381_g1_rep p P ==>
  bls12381_g1_rep (g1_mul p bls12381_map_g1_h_eff)
    (bls12381_g1_group.exp P bls12381_map_g1_h_eff) /\
  bls12381_g1_group.exp P bls12381_map_g1_h_eff IN
    bls12381_g1_subgroup.carrier
Proof
  metis_tac[bls12381_g1_mul_exact_rep, bls12381_map_g1_parameter_bounds,
    bls12381_g1_rep_member, bls12381_map_g1_effective_clearing]
QED

Theorem bls12381_map_exp_double[local]:
  !(a:num) e. a ** (2 * e + 1) = a * (a ** e) ** 2
Proof
  simp_tac std_ss[EXP_ADD, GSYM EXP_EXP_MULT, EXP_1, MULT_COMM]
QED

Theorem bls12381_map_g1_exponents[local]:
  2 * p_minus_3_div_4 + 1 = (bls12381p - 1) DIV 2 /\
  2 * ((bls12381p - 1) DIV 2) = bls12381p - 1
Proof
  EVAL_TAC
QED

fun bls12381_map_natural_ring_tac (asl,w) =
  let
    val th = Grobner.NUM_RING w
  in
    ACCEPT_TAC (if aconv (concl th) w then th else EQT_ELIM th) (asl,w)
  end;

Theorem bls12381_sqrt_div_fq_power:
  bls12381$fmul
    (bls12381$fmul (SND (sqrt_div_fq u v)) (SND (sqrt_div_fq u v))) v =
  (u * (u * v ** 3) ** ((bls12381p - 1) DIV 2)) MOD bls12381p
Proof
  simp[sqrt_div_fq_def, LET_THM, bls12381_fexp_correct,
    bls12381_field_lt, bls12381_base_exp_residue,
    bls12381Theory.fmul_def, crypto_mod_mul_lreduce,
    crypto_mod_mul_rreduce, MOD_EXP] >>
  REWRITE_TAC[GSYM (CONJUNCT1 bls12381_map_g1_exponents),
    bls12381_map_exp_double] >>
  AP_THM_TAC >> AP_TERM_TAC >> bls12381_map_natural_ring_tac
QED

Theorem bls12381_map_ratio_power[local]:
  (((y:num) * y * v) * v ** 3) ** ((bls12381p - 1) DIV 2) =
  y ** (bls12381p - 1) * (v ** (bls12381p - 1)) ** 2
Proof
  `((y * y * v) * v ** 3) = y ** 2 * v ** 4` by
    bls12381_map_natural_ring_tac >>
  pop_assum (fn th => REWRITE_TAC[th]) >>
  REWRITE_TAC[EXP_BASE_MULT, GSYM EXP_EXP_MULT, bls12381p_def] >>
  CONV_TAC numLib.REDUCE_CONV
QED

Theorem bls12381_map_mod_mul_exp[local]:
  ((a MOD p) * b) ** n MOD p = (a * b) ** n MOD p
Proof
  metis_tac[MOD_EXP, crypto_mod_mul_lreduce]
QED

Theorem bls12381_map_ratio_fermat[local]:
  u < bls12381p /\ v < bls12381p /\ y < bls12381p /\ u <> 0 /\
  (y * y * v) MOD bls12381p = u ==>
  (u * v ** 3) ** ((bls12381p - 1) DIV 2) MOD bls12381p = 1
Proof
  strip_tac >>
  `y <> 0 /\ v <> 0` by (conj_tac >> CCONTR_TAC >> fs[]) >>
  `0 < y /\ 0 < v` by decide_tac >>
  `y ** (bls12381p - 1) MOD bls12381p = 1 /\
   v ** (bls12381p - 1) MOD bls12381p = 1` by
    metis_tac[fermat_little, bls12381_moduli_prime] >>
  `((v ** (bls12381p - 1)) ** 2) MOD bls12381p = 1` by
   (ONCE_REWRITE_TAC[GSYM MOD_EXP] >>
    asm_simp_tac std_ss[EXP_2, MULT_CLAUSES, LESS_MOD,
      bls12381_moduli_positive]) >>
  qpat_x_assum `(y * y * v) MOD bls12381p = u`
    (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
  REWRITE_TAC[bls12381_map_mod_mul_exp, bls12381_map_ratio_power] >>
  ONCE_REWRITE_TAC[GSYM MOD_TIMES2] >>
  asm_simp_tac std_ss[MULT_CLAUSES, LESS_MOD, bls12381_moduli_positive]
QED

Theorem bls12381_sqrt_div_fq_zero_numerator:
  sqrt_div_fq 0 v = (T,0)
Proof
  simp[sqrt_div_fq_def, LET_THM, bls12381Theory.fmul_def,
    bls12381Theory.fsub_def]
QED

Theorem bls12381_sqrt_div_fq_complete:
  u < bls12381p /\ v < bls12381p ==>
  (FST (sqrt_div_fq u v) <=>
   ?y. y < bls12381p /\ bls12381$fmul (bls12381$fmul y y) v = u)
Proof
  strip_tac >> eq_tac
  >- metis_tac[bls12381_sqrt_div_fq_check, bls12381_sqrt_div_fq_closed] >>
  strip_tac >> Cases_on `u = 0`
  >- simp[bls12381_sqrt_div_fq_zero_numerator] >>
  `(y * y * v) MOD bls12381p = u` by
    fs[bls12381Theory.fmul_def, crypto_mod_mul_lreduce,
      crypto_mod_mul_rreduce, GSYM EXP_2, MULT_COMM] >>
  `(u * v ** 3) ** ((bls12381p - 1) DIV 2) MOD bls12381p = 1` by
    metis_tac[bls12381_map_ratio_fermat] >>
  `bls12381$fmul
     (bls12381$fmul (SND (sqrt_div_fq u v)) (SND (sqrt_div_fq u v))) v = u` by
   (REWRITE_TAC[bls12381_sqrt_div_fq_power] >>
    ONCE_REWRITE_TAC[GSYM crypto_mod_mul_rreduce] >>
    asm_simp_tac std_ss[MULT_CLAUSES, LESS_MOD]) >>
  metis_tac[bls12381_sqrt_div_fq_check]
QED

Theorem bls12381_sqrt_div_fq_field:
  u IN bls12381_base_field.carrier /\
  v IN bls12381_base_field.carrier ==>
  (FST (sqrt_div_fq u v) <=>
   ?y. y IN bls12381_base_field.carrier /\
       bls12381_base_field.prod.op (bls12381_base_field.prod.op y y) v = u)
Proof
  simp[bls12381_base_carrier, GSYM bls12381_fmul_field,
    bls12381_sqrt_div_fq_complete]
QED

Theorem bls12381_sswu_g1_denominator_nonzero:
  SND (SND (sswu_g1 t)) <> 0
Proof
  simp_tac std_ss[sswu_g1_def, LET_THM] >>
  pairarg_tac >> fs[] >>
  Cases_on `is_root` >> fs[] >> rw[] >> EVAL_TAC
QED

Theorem bls12381_sswu_g1_closed:
  FST (sswu_g1 t) < bls12381p /\
  FST (SND (sswu_g1 t)) < bls12381p /\
  SND (SND (sswu_g1 t)) < bls12381p
Proof
  simp_tac std_ss[sswu_g1_def, LET_THM] >>
  pairarg_tac >> fs[] >>
  Cases_on `is_root` >> fs[] >> rw[] >>
  simp[bls12381_field_lt]
QED

Theorem bls12381_map_g1_sign_convention:
  bls12381$fsgn0 x = x MOD 2
Proof
  simp[bls12381Theory.fsgn0_def]
QED

Theorem bls12381_map_g1_sign_negation:
  y < bls12381p /\ y <> 0 ==>
  bls12381$fsgn0 (bls12381$fneg y) <> bls12381$fsgn0 y
Proof
  strip_tac >>
  `bls12381p MOD 2 = 1` by EVAL_TAC >>
  simp[bls12381Theory.fsgn0_def, bls12381Theory.fneg_def] >>
  Omega.OMEGA_TAC
QED

val map_polynomial_product_conv =
  computeLib.CBV_CONV
    (computeLib.add_thms [poly_mult_def, weak_mult_def, weak_cmult_def,
      weak_add_def, poly_shift_1_cons, poly_shift_of_zero, poly_chop_def]
      (certificateComputeLib.EVAL_COMPSET ()));

val _ = hide "R";

(* A coefficient-level certificate for the rational map.  Its evaluation
   uses kernel CV arithmetic for coefficients, not a trusted external
   polynomial or point-count calculation.  This identity is separate from
   the executable Horner evaluator and from the still distinct projective
   refinement obligation. *)
Theorem bls12381_map_g1_isogeny_polynomial:
  R = PolyRing bls12381_base_field /\
  g = [bls12381_map_g1_b; bls12381_map_g1_a; 0; 1] ==>
  R.prod.op
        (R.prod.op g (R.prod.exp bls12381_map_g1_y_num 2))
        (R.prod.exp bls12381_map_g1_x_den 3) =
      R.prod.op
        (R.sum.op
          (R.prod.exp bls12381_map_g1_x_num 3)
          (poly_cmult bls12381_base_field 4
            (R.prod.exp bls12381_map_g1_x_den 3)))
        (R.prod.exp bls12381_map_g1_y_den 2)
Proof
  MAP_EVERY Q.SPEC_TAC [(`g`, `g`), (`R`, `R`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  REWRITE_TAC [bls12381_base_field_def, namedPrimesTheory.bls12381_p_def,
    bls12381_map_g1_a_def, bls12381_map_g1_b_def, bls12381_map_g1_x_num_def,
    bls12381_map_g1_x_den_def, bls12381_map_g1_y_num_def,
    bls12381_map_g1_y_den_def] >>
  CONV_TAC (LAND_CONV (RAND_CONV polynomialCertificateLib.ARITH_CONV)) >>
  CONV_TAC (LAND_CONV
    (RATOR_CONV (RAND_CONV (RAND_CONV polynomialCertificateLib.ARITH_CONV)))) >>
  CONV_TAC (LAND_CONV (RATOR_CONV (RAND_CONV polynomialCertificateLib.ARITH_CONV))) >>
  CONV_TAC (LAND_CONV map_polynomial_product_conv) >>
  CONV_TAC (RAND_CONV (RAND_CONV polynomialCertificateLib.ARITH_CONV)) >>
  CONV_TAC (RAND_CONV (RATOR_CONV (RAND_CONV
    (RATOR_CONV (RAND_CONV polynomialCertificateLib.ARITH_CONV))))) >>
  CONV_TAC (RAND_CONV (RATOR_CONV (RAND_CONV
    (RAND_CONV (RAND_CONV polynomialCertificateLib.ARITH_CONV))))) >>
  CONV_TAC (RAND_CONV (RATOR_CONV (RAND_CONV
    (RAND_CONV polynomialCertificateLib.ARITH_CONV)))) >>
  CONV_TAC (RAND_CONV (RATOR_CONV (RAND_CONV polynomialCertificateLib.ARITH_CONV))) >>
  CONV_TAC (RAND_CONV map_polynomial_product_conv) >>
  REFL_TAC
QED

Theorem bls12381_map_g2_square_factor:
  !(r:'a Ring) xx yy.
    xx IN ring_carrier r /\ yy IN ring_carrier r ==>
    ring_mul r (ring_sub r xx yy) (ring_add r xx yy) =
      ring_sub r (ring_pow r xx 2) (ring_pow r yy 2)
Proof
  ringLib.RING_TAC
QED

Theorem bls12381_map_g2_product_shuffle:
  !(r:'a Ring) aa bb cc dd.
    aa IN ring_carrier r /\ bb IN ring_carrier r /\
    cc IN ring_carrier r /\ dd IN ring_carrier r ==>
    ring_mul r (ring_mul r aa bb) (ring_mul r cc dd) =
      ring_mul r (ring_mul r aa cc) (ring_mul r bb dd)
Proof
  ringLib.RING_TAC
QED

Theorem bls12381_map_g2_swu_inverse_chart:
  !(r:'a Ring) aa ss bb ia iss idd.
  aa IN ring_carrier r /\ ss IN ring_carrier r /\ bb IN ring_carrier r /\
  ia IN ring_carrier r /\ iss IN ring_carrier r /\ idd IN ring_carrier r /\
  ring_mul r aa ia = ring_1 r /\
  ring_mul r ss iss = ring_1 r /\
  ring_mul r (ring_neg r (ring_mul r aa ss)) idd = ring_1 r ==>
  ring_mul r (ring_mul r bb (ring_add r ss (ring_1 r))) idd =
    ring_mul r (ring_mul r (ring_neg r bb) ia)
      (ring_add r (ring_1 r) iss)
Proof
  ringLib.RING_TAC
QED
