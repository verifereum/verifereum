(* Certification of the fixed KZG G2 setup point and public equation.
   kzg_setup_source_unique identifies the unique point with the specified
   compressed entry, including its sign; kzg_setup_rep links executable
   coordinates to that point. kzg_setup_prime_order proves its order is r,
   and kzg_setup_subgroup_member places it in the named G2 subgroup.
   The public-equation lemmas fix pairing argument order and zero-scalar
   behavior. These certify a concrete public point, not trusted generation,
   secrecy of a setup scalar, or commitment security. *)

Theory kzgSetupCorrectness
Ancestors
  bls12381G2Correctness bls12381G1Correctness cryptoSubgroup
  bls12381 bls12381FieldCorrectness cryptoQuadraticCorrectness
  cryptoQuadraticField pairingTwistInstances pairingQuadraticFields
  bls12381TwistCardinality bls12381TwistCardinalityCertificates
  ellipticCertificates shortWeierstrass shortWeierstrassGroup
  namedPrimes field group monoid arithmetic
Libs
  pairingCurveCertificateLib

(* Public parameter provenance (not an assumption about a secret tau):
   ethereum/execution-specs, src/ethereum/crypto/kzg.py,
   commit 4ac7a9ba5c545487cd6fbebbabbd16779f25cbf9, 2025-09-25.
   https://github.com/ethereum/execution-specs/blob/
     4ac7a9ba5c545487cd6fbebbabbd16779f25cbf9/src/ethereum/crypto/kzg.py
   GitHub commits?path=src/ethereum/crypto/kzg.py identifies this version.
   KZG_SETUP_G2_MONOMIAL_1 is the following two 48-byte big-endian limbs.
   The first limb contains compression/infinity/sign flags and imaginary x;
   the second is real x. Field polynomials below use real-first order.
   The serialization convention is also recorded in ethereum/py_ecc,
   py_ecc/bls/point_compression.py, compress_G2/decompress_G2,
   commit 04151f01f59f902ab932a51e0ca0ebce3883fc51 (v8.0.0).
   Neither source is trusted as an arithmetic oracle: the entry's curve
   equation, sign, representation and scalar certificate are proved below. *)
Definition kzg_setup_compressed_def:
  kzg_setup_compressed =
    (0xb5bfd7dd8cdeb128843bc287230af38926187075cbfbefa81009a2ce615ac53d2914e5870cb452d2afaaab24f3499f72n,
     0x185cbfee53492714734429b7b38608e23926c911cceceac9a36851477ba4c60b087041de621000edc98edada20c1def2n)
End

(* A mathematical compressed affine entry, not a decompression algorithm.
   In Fp2 the lexicographically larger root is determined by imaginary y,
   except that real y is used when imaginary y is zero. *)
Definition kzg_g2_compressed_entry_def:
  kzg_g2_compressed_entry (hi,lo) P <=>
    hi < 2 ** 384 /\ lo < bls12381_p /\
    hi DIV 2 ** 383 = 1 /\ (hi DIV 2 ** 382) MOD 2 = 0 /\
    ?x0 x1 y0 y1.
      x0 = lo /\ x1 = hi MOD 2 ** 381 /\
      x0 < bls12381_p /\ x1 < bls12381_p /\
      y0 < bls12381_p /\ y1 < bls12381_p /\
      (hi DIV 2 ** 381) MOD 2 =
        (2 * (if y1 = 0 then y0 else y1)) DIV bls12381_p /\
      P = ECAffine (fp2_of_pair bls12381_p (x0,x1))
                   (fp2_of_pair bls12381_p (y0,y1)) /\
      P IN bls12381_g2_group.carrier
End

Definition kzg_setup_point_def:
  kzg_setup_point = ECAffine
    [3749701713850085193403383609513386037494151572263731328608276629425322978272408394373143740944003571525027436289778n;
     3347537128081568434923729147580015899756771550835613107520576615563260658656019591232316627827007503930666726825842n]
    [194392958648403190675529552496435226424111592982833162118538452666741235889530674000225873281133418439621742897817n;
     3447898402727835650716129438012169492682148398295533958400255525306573911008434577489634554212211450783070687991119n]
End

Theorem kzg_setup_on_curve:
  kzg_setup_point IN
    sw_points bls12381_fp2 bls12381_g2_a bls12381_g2_b
Proof
  let
    val defs = [bls12381_fp2_def, bls12381_fp2_poly_def,
      bls12381_p_def, bls12381_g2_a_def, bls12381_g2_b_def,
      kzg_setup_point_def, sw_points_member, sw_on_curve_def,
      sw_curve_rhs_def]
    val prime = REWRITE_RULE defs bls12381_p_prime
    val field = REWRITE_RULE defs bls12381_g2_field
  in
    CONV_TAC (REWRITE_CONV defs THENC
      pairingCurveCertificateLib.FIELD_CONV prime field)
  end
QED

Theorem kzg_setup_member:
  kzg_setup_point IN bls12381_g2_group.carrier
Proof
  metis_tac[kzg_setup_on_curve, bls12381_g2_group_def, sw_group_carrier]
QED

Theorem kzg_setup_nonidentity:
  kzg_setup_point <> ECInfinity
Proof
  simp[kzg_setup_point_def]
QED

Theorem kzg_setup_source_entry:
  kzg_g2_compressed_entry kzg_setup_compressed kzg_setup_point
Proof
  rewrite_tac[kzg_g2_compressed_entry_def, kzg_setup_compressed_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >>
  simp[kzg_setup_member, kzg_setup_point_def, fp2_of_pair_cases,
       bls12381_p_def] >>
  qexists_tac `194392958648403190675529552496435226424111592982833162118538452666741235889530674000225873281133418439621742897817` >>
  qexists_tac `3447898402727835650716129438012169492682148398295533958400255525306573911008434577489634554212211450783070687991119` >>
  CONV_TAC certificateComputeLib.NAT_CONV >> simp[]
QED

Theorem kzg_setup_rep:
  bls12381_g2_rep kzg_setup_g2 kzg_setup_point
Proof
  simp_tac std_ss [kzg_setup_g2_def, kzg_setup_point_def] >>
  irule bls12381_g2_affine_rep >>
  simp[fp2_rep_def, fp2_of_pair_cases, bls12381_p_def] >>
  metis_tac[kzg_setup_point_def, kzg_setup_member]
QED

(* The certificate library proposes intermediate coordinates and inverses,
   then proves every operation in the native quotient field. No external
   arithmetic verdict and no implementation-correctness premise is used. *)
val kzg_setup_scalar_defs =
  [bls12381_g2_group_def, bls12381_fp2_def, bls12381_fp2_poly_def,
   bls12381_p_def, bls12381_n_def, bls12381_g2_a_def,
   bls12381_g2_b_def, kzg_setup_point_def]

fun kzg_setup_scalar_certificate_tac goal =
  let fun numeric th = REWRITE_RULE kzg_setup_scalar_defs th in
    pairingCurveCertificateLib.SCALAR_CERTIFICATE_TAC
      (numeric bls12381_p_prime) (numeric bls12381_g2_field)
      (numeric bls12381_g2_curve) (numeric kzg_setup_on_curve) goal
  end

fun kzg_setup_scalar_step_tac goal =
  let fun numeric th = REWRITE_RULE kzg_setup_scalar_defs th in
    pairingCurveCertificateLib.SCALAR_STEP_TAC
      (numeric bls12381_p_prime) (numeric bls12381_g2_field)
      (numeric bls12381_g2_curve) (numeric kzg_setup_on_curve) goal
  end

Theorem kzg_setup_annihilated:
  bls12381_g2_group.exp kzg_setup_point bls12381_n = ECInfinity
Proof
  CONV_TAC (LAND_CONV (REWRITE_CONV kzg_setup_scalar_defs)) >>
  kzg_setup_scalar_certificate_tac >- kzg_setup_scalar_step_tac
  >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac) >>
  kzg_setup_scalar_certificate_tac >>~- ([`_ ==> _`], kzg_setup_scalar_step_tac)
QED

Theorem kzg_setup_prime_order:
  order bls12381_g2_group kzg_setup_point = bls12381_n
Proof
  rewrite_tac[bls12381_g2_group_def] >>
  irule sw_prime_generator_order >>
  simp[kzg_setup_on_curve, kzg_setup_nonidentity, bls12381_n_prime,
       bls12381_g2_curve,
       REWRITE_RULE [bls12381_g2_group_def] kzg_setup_annihilated]
QED

Theorem kzg_setup_entry_form[local]:
  kzg_g2_compressed_entry kzg_setup_compressed P <=>
    ?a b. a < bls12381_p /\ b < bls12381_p /\
      (2 * (if b = 0 then a else b)) DIV bls12381_p = 1 /\
      P = ECAffine (fp2_of_pair bls12381_p (3749701713850085193403383609513386037494151572263731328608276629425322978272408394373143740944003571525027436289778,3347537128081568434923729147580015899756771550835613107520576615563260658656019591232316627827007503930666726825842))
                   (fp2_of_pair bls12381_p (a,b)) /\
      P IN bls12381_g2_group.carrier
Proof
  rewrite_tac[kzg_g2_compressed_entry_def, kzg_setup_compressed_def,
              bls12381_p_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >> simp[]
QED

Theorem kzg_setup_negative_y[local]:
  bls12381_fp2.sum.inv [194392958648403190675529552496435226424111592982833162118538452666741235889530674000225873281133418439621742897817n;3447898402727835650716129438012169492682148398295533958400255525306573911008434577489634554212211450783070687991119n] =
    [3808016596573264202742260273239468930132771226956174723213519683457290414601307190442461755847882245598272529661970n;554511152493831742701660387723734663874734421643473926931802610817457739482403286953053074916804213254823584568668n]
Proof
  let
    val defs = [bls12381_fp2_def, bls12381_fp2_poly_def, bls12381_p_def]
  in
    CONV_TAC (REWRITE_CONV defs THENC
      pairingCurveCertificateLib.FIELD_CONV
        (REWRITE_RULE defs bls12381_p_prime)
        (REWRITE_RULE defs bls12381_g2_field))
  end
QED

Theorem kzg_setup_negative_not_source[local]:
  ~kzg_g2_compressed_entry kzg_setup_compressed
    (sw_neg bls12381_fp2 kzg_setup_point)
Proof
  simp[kzg_setup_entry_form, kzg_setup_point_def, sw_neg_def,
       kzg_setup_negative_y, fp2_of_pair_cases] >>
  rpt gen_tac >> Cases_on `b = 0` >> Cases_on `a = 0` >>
  simp[bls12381_p_def] >> rpt strip_tac >> fs[] >>
  pop_assum mp_tac >> CONV_TAC certificateComputeLib.NAT_CONV >> simp[]
QED

Theorem kzg_setup_source_unique:
  kzg_g2_compressed_entry kzg_setup_compressed P <=> P = kzg_setup_point
Proof
  eq_tac >- (
    strip_tac >>
    `?a b. P = ECAffine (fp2_of_pair bls12381_p (3749701713850085193403383609513386037494151572263731328608276629425322978272408394373143740944003571525027436289778,3347537128081568434923729147580015899756771550835613107520576615563260658656019591232316627827007503930666726825842))
                        (fp2_of_pair bls12381_p (a,b))` by
      metis_tac[kzg_setup_entry_form] >>
    `P IN sw_points bls12381_fp2 bls12381_g2_a bls12381_g2_b` by
      metis_tac[kzg_setup_entry_form, bls12381_g2_group_def, sw_group_carrier] >>
    `P = kzg_setup_point \/ P = sw_neg bls12381_fp2 kzg_setup_point` by
      (fs[kzg_setup_point_def, fp2_of_pair_cases, sw_points_member] >>
       metis_tac[sw_same_x_on_curve, bls12381_g2_curve,
                 REWRITE_RULE [kzg_setup_point_def, sw_points_member]
                   kzg_setup_on_curve, sw_neg_def]) >>
    metis_tac[kzg_setup_negative_not_source]) >>
  simp[kzg_setup_source_entry]
QED

(* G2-first argument order is explicit. No executable verifier or Miller
   loop occurs in this specification; e remains a mathematical parameter.
   The fixed negative generator is the FIRST pairing's G2 argument, while
   setup - [z]G2 is the SECOND pairing's G2 argument. *)
Definition kzg_public_equation_def:
  kzg_public_equation (G1:'a group) (G2:'b group) (GT:'c group)
    e generator1 generator2 setup commitment z y proof <=>
    GT.op
      (e (G2.inv generator2)
         (G1.op commitment (G1.inv (G1.exp generator1 y))))
      (e (G2.op setup (G2.inv (G2.exp generator2 z))) proof) = GT.id
End

Definition kzg_bls_public_equation_def:
  kzg_bls_public_equation GT e commitment z y proof <=>
    kzg_public_equation bls12381_g1_group bls12381_g2_group GT e
      bls12381_g1_generator bls12381_g2_generator kzg_setup_point
      commitment z y proof
End

Theorem kzg_public_equation_arguments:
  left = G1.op commitment (G1.inv (G1.exp generator1 y)) /\
  right = G2.op setup (G2.inv (G2.exp generator2 z)) ==>
  (kzg_public_equation G1 G2 GT e generator1 generator2 setup
     commitment z y proof <=>
   GT.op (e (G2.inv generator2) left) (e right proof) = GT.id)
Proof
  simp[kzg_public_equation_def]
QED

Theorem kzg_public_equation_zero_scalars:
  Group G1 /\ Group G2 /\
  commitment IN G1.carrier /\ setup IN G2.carrier ==>
  (kzg_public_equation G1 G2 GT e generator1 generator2 setup
     commitment 0 0 proof <=>
   GT.op (e (G2.inv generator2) commitment) (e setup proof) = GT.id)
Proof
  simp[kzg_public_equation_def, monoid_exp_0, group_inv_id, group_rid]
QED

(* Full twist cardinality and a coprime subgroup index identify the selected
   prime-order point with the named generated subgroup. Exact point order
   alone would not justify this identification. *)
Theorem kzg_setup_cofactor_coprime[local]:
  coprime bls12381_n bls12381_g2_full_cofactor
Proof
  rewrite_tac[bls12381_n_def, bls12381_g2_full_cofactor_def] >>
  EVAL_TAC
QED

Theorem kzg_setup_subgroup_member:
  kzg_setup_point IN bls12381_g2_subgroup.carrier
Proof
  mp_tac (Q.ISPECL
    [`bls12381_g2_group`, `bls12381_g2_subgroup`,
     `bls12381_n`, `bls12381_g2_full_cofactor`]
    crypto_coprime_index_torsion_subset) >>
  simp[bls12381_g2_finite_group, bls12381_g2_subgroup_is_subgroup,
       bls12381_g2_subgroup_card, bls12381_g2_group_card,
       kzg_setup_cofactor_coprime, bls12381_n_def] >>
  metis_tac[kzg_setup_member, kzg_setup_annihilated,
            bls12381_g2_group_def, sw_group_id, bls12381_n_def]
QED
