(* Byte-level BLS12-381 G2 addition and MSM refinement.
   bls12381_decode_g2_correct relates decoding to the mathematical wire
   specification; bls12381_decode_g2_scalar_full_width handles full-width
   scalars. bls_g2add_correct and bls_g2msm_correct equate the APIs with their
   specifications, including their validation; bls_g2add_output_length and
   bls_g2msm_output_length give 256-byte successful outputs. Direct inductions
   over 288-byte streams prove wire order and exact chunk counts. *)

Theory bls12381G2ApiCorrectness
Ancestors
  bls12381G2Correctness bls12381G2GroupCorrectness
  bls12381 cryptoBytes cryptoQuadraticCorrectness cryptoQuadraticField
  bls12381FieldCorrectness pairingTwistInstances pairingQuadraticFields
  namedPrimes namedPrimeFields curvePointBound fieldInstances
  shortWeierstrass shortWeierstrassGroup
  field group arithmetic list rich_list option pair words polynomial
  vfmTypes numposrep
Libs
  wordsLib


Theorem bls_all_zeros_every:
  !bs. all_zeros bs <=> EVERY (\b. b = 0w) bs
Proof
  Induct >> simp[all_zeros_def]
QED

Theorem bls_all_zeros_numeric:
  all_zeros (bs:byte list) <=> num_of_be_bytes bs = 0
Proof
  simp[bls_all_zeros_every, num_of_be_bytes_eq_zero]
QED

Theorem bls_all_zeros_split:
  all_zeros (xs ++ ys) <=> all_zeros xs /\ all_zeros ys
Proof
  simp[bls_all_zeros_every, EVERY_APPEND]
QED

Theorem bls_all_zeros_replicate:
  all_zeros (REPLICATE n (0w:byte))
Proof
  simp[bls_all_zeros_every]
QED

(* Native Fq2 elements are polynomials with ascending coefficients.  The
   wire order is x.c0, x.c1, y.c0, y.c1; each limb occupies 64 bytes. *)

Definition bls12381_g2_bytes_def:
  (bls12381_g2_bytes ECInfinity = REPLICATE 256 (0w:byte)) /\
  (bls12381_g2_bytes (ECAffine x y) =
    PAD_LEFT 0w 64 (num_to_be_bytes (poly_coeff (GF bls12381_p) x 0)) ++
    PAD_LEFT 0w 64 (num_to_be_bytes (poly_coeff (GF bls12381_p) x 1)) ++
    PAD_LEFT 0w 64 (num_to_be_bytes (poly_coeff (GF bls12381_p) y 0)) ++
    PAD_LEFT 0w 64 (num_to_be_bytes (poly_coeff (GF bls12381_p) y 1)))
End

(* Independent canonical wire meaning: field-coordinate ranges and
   membership in the entire named rational twist, with all-zero infinity.
   No executable curve test or point arithmetic occurs in this decoder. *)

Definition bls12381_g2_wire_spec_def:
  bls12381_g2_wire_spec (bs:byte list) =
    if LENGTH bs <> 256 then NONE
    else let x0 = num_of_be_bytes (TAKE 64 (TAKE 128 bs));
             x1 = num_of_be_bytes (DROP 64 (TAKE 128 bs));
             y0 = num_of_be_bytes (TAKE 64 (DROP 128 bs));
             y1 = num_of_be_bytes (DROP 64 (DROP 128 bs));
             P = if x0 = 0 /\ x1 = 0 /\ y0 = 0 /\ y1 = 0
                 then ECInfinity
                 else ECAffine (fp2_of_pair bls12381_p (x0,x1))
                               (fp2_of_pair bls12381_p (y0,y1))
         in if x0 IN bls12381_base_field.carrier /\
               x1 IN bls12381_base_field.carrier /\
               y0 IN bls12381_base_field.carrier /\
               y1 IN bls12381_base_field.carrier /\
               P IN bls12381_g2_group.carrier
            then SOME P else NONE
End

(* This helper records the concrete normalized decoder representative.
   It is not an equality test for arbitrary projective representatives. *)

Definition bls12381_g2_canonical_def:
  (bls12381_g2_canonical ECInfinity = ((1n,0n),(1n,0n),(0n,0n))) /\
  (bls12381_g2_canonical (ECAffine x y) =
    ((poly_coeff (GF bls12381_p) x 0, poly_coeff (GF bls12381_p) x 1),
     (poly_coeff (GF bls12381_p) y 0, poly_coeff (GF bls12381_p) y 1),
     (1n,0n)))
End

(* The wire scalar is every unsigned 256-bit natural, not a scalar-field
   element restricted below the prime subgroup order. *)

Definition bls12381_g2_scalar_spec_def:
  bls12381_g2_scalar_spec bs =
    if LENGTH bs <> 288 then NONE
    else OPTION_MAP (\P. (P,num_of_be_bytes (DROP 256 bs)))
      (bls12381_g2_wire_spec (TAKE 256 bs))
End

Definition bls12381_g2_pair_canonical_def:
  bls12381_g2_pair_canonical (P,k) = (bls12381_g2_canonical P,k)
End

(* Mathematical sequential grammar.  The implementation uses a reversed
   accumulator; its correspondence below proves the original list order. *)

Definition bls12381_g2_scalars_spec_def:
  bls12381_g2_scalars_spec bs =
    if bs = [] then SOME []
    else if LENGTH bs < 288 then NONE
    else case bls12381_g2_scalar_spec (TAKE 288 bs) of
      NONE => NONE
    | SOME ps => OPTION_MAP (CONS ps)
        (bls12381_g2_scalars_spec (DROP 288 bs))
Termination
  WF_REL_TAC `measure LENGTH` >> rw[] >> simp[]
End

(* Independent scalar multiplication and summation in the named group. *)

Definition bls12381_g2_msm_sum_def:
  (bls12381_g2_msm_sum [] = ECInfinity) /\
  (bls12381_g2_msm_sum ((P,k)::ps) =
    bls12381_g2_group.op (bls12381_g2_group.exp P k)
      (bls12381_g2_msm_sum ps))
End

(* Addition deliberately uses the full rational group, without a subgroup
   filter.  MSM below has the separate protocol subgroup requirement. *)

Definition bls12381_g2add_spec_def:
  bls12381_g2add_spec input =
    if LENGTH input <> 512 then NONE
    else case bls12381_g2_wire_spec (TAKE 256 input) of
      NONE => NONE
    | SOME P => case bls12381_g2_wire_spec (DROP 256 input) of
        NONE => NONE
      | SOME Q => SOME (bls12381_g2_bytes (bls12381_g2_group.op P Q))
End

Definition bls12381_g2msm_spec_def:
  bls12381_g2msm_spec input =
    if input = [] then NONE
    else if LENGTH input MOD 288 <> 0 then NONE
    else case bls12381_g2_scalars_spec input of
      NONE => NONE
    | SOME ps => if EVERY (\(P,k). P IN bls12381_g2_subgroup.carrier) ps
        then SOME (bls12381_g2_bytes (bls12381_g2_msm_sum ps))
        else NONE
End

Theorem bls12381_g2_wire_spec_valid:
  bls12381_g2_wire_spec bs = SOME P ==>
  LENGTH bs = 256 /\ P IN bls12381_g2_group.carrier
Proof
  rw[bls12381_g2_wire_spec_def, LET_THM] >> fs[]
QED

Theorem bls12381_g2_scalar_spec_success:
  bls12381_g2_scalar_spec bs = SOME (P,k) <=>
  LENGTH bs = 288 /\
  bls12381_g2_wire_spec (TAKE 256 bs) = SOME P /\
  k = num_of_be_bytes (DROP 256 bs)
Proof
  rw[bls12381_g2_scalar_spec_def] >>
  Cases_on `bls12381_g2_wire_spec (TAKE 256 bs)` >> simp[]
QED

Theorem bls_all_zeros_split_at:
  all_zeros bs <=> all_zeros (TAKE n bs) /\ all_zeros (DROP n bs)
Proof
  mp_tac (Q.INST [`xs` |-> `TAKE n bs`, `ys` |-> `DROP n bs`]
    bls_all_zeros_split) >> simp[TAKE_DROP]
QED

Theorem bls_g2_all_zeros_coefficients:
  all_zeros bs <=>
  num_of_be_bytes (TAKE 64 (TAKE 128 bs)) = 0 /\
  num_of_be_bytes (DROP 64 (TAKE 128 bs)) = 0 /\
  num_of_be_bytes (TAKE 64 (DROP 128 bs)) = 0 /\
  num_of_be_bytes (DROP 64 (DROP 128 bs)) = 0
Proof
  once_rewrite_tac[Q.INST [`n` |-> `128`] bls_all_zeros_split_at] >>
  once_rewrite_tac[Q.INST [`n` |-> `64`] bls_all_zeros_split_at] >>
  simp[bls_all_zeros_numeric, CONJ_ASSOC]
QED

Theorem bls12381_g2_wire_infinity:
  bls12381_g2_wire_spec bs = SOME ECInfinity <=>
  LENGTH bs = 256 /\ all_zeros bs
Proof
  Cases_on `LENGTH bs = 256` >>
  simp[bls12381_g2_wire_spec_def, LET_THM,
       GSYM bls_g2_all_zeros_coefficients] >>
  Cases_on `all_zeros bs` >>
  fs[bls_g2_all_zeros_coefficients, bls12381_base_carrier,
     bls12381_moduli_positive, bls12381_g2_group_def,
     sw_group_carrier, sw_points_member, sw_on_curve_def]
QED

Theorem bls12381_g2_scalar_spec_bound:
  bls12381_g2_scalar_spec bs = SOME (P,k) ==>
  P IN bls12381_g2_group.carrier /\ k < 256 ** 32
Proof
  simp[bls12381_g2_scalar_spec_success] >> strip_tac >>
  conj_tac >- metis_tac[bls12381_g2_wire_spec_valid] >>
  mp_tac (Q.INST [`bs` |-> `DROP 256 bs`]
    (INST_TYPE [alpha |-> ``:8``] num_of_be_bytes_lt)) >> simp[]
QED

Theorem bls12381_g2_scalars_spec_valid:
  !bs ps. bls12381_g2_scalars_spec bs = SOME ps ==>
  EVERY (\(P,k). P IN bls12381_g2_group.carrier /\ k < 256 ** 32) ps /\
  LENGTH bs = 288 * LENGTH ps
Proof
  ho_match_mp_tac bls12381_g2_scalars_spec_ind >> gen_tac >> strip_tac >>
  gen_tac >> ONCE_REWRITE_TAC [bls12381_g2_scalars_spec_def] >>
  Cases_on `bs = []` >> fs[] >>
  Cases_on `LENGTH bs < 288` >> fs[] >>
  Cases_on `bls12381_g2_scalar_spec (TAKE 288 bs)` >> fs[] >>
  Cases_on `bls12381_g2_scalars_spec (DROP 288 bs)` >> fs[] >>
  rename1 `bls12381_g2_scalar_spec _ = SOME head` >>
  PairCases_on `head` >>
  drule bls12381_g2_scalar_spec_bound >> fs[MULT_SUC] >> decide_tac
QED

Theorem bls12381_decode_g2_scalar_success:
  decode_g2_scalar bs = SOME (p,k) <=>
  LENGTH bs = 288 /\ decode_g2 (TAKE 256 bs) = SOME p /\
  k = num_of_be_bytes (DROP 256 bs)
Proof
  rw[decode_g2_scalar_def, AllCaseEqs(), LET_THM] >> metis_tac[]
QED

Theorem bls12381_decode_g2_scalar_full_width:
  LENGTH point_bytes = 256 /\ decode_g2 point_bytes = SOME p /\
  k < 256 ** 32 ==>
  decode_g2_scalar
    (point_bytes ++ PAD_LEFT 0w 32 (num_to_be_bytes k)) = SOME (p,k)
Proof
  strip_tac >>
  simp[decode_g2_scalar_def, padded_be_bytes_length,
       TAKE_APPEND, DROP_APPEND, TAKE_LENGTH_TOO_LONG,
       DROP_LENGTH_TOO_LONG]
QED

Theorem bls12381_g2_codec_field[local]:
  Field bls12381_fp2
Proof
  metis_tac[bls12381_fp2_finite_field, FiniteField_def]
QED

Theorem bls12381_g2_codec_zero[local]:
  bls12381_fp2.sum.id = []
Proof
  mp_tac bls12381_f2zero_rep >>
  simp[fp2_rep_def, f2zero_def]
QED

Theorem bls12381_g2_b_rep[local]:
  fp2_rep bls12381_p g2_b bls12381_g2_b
Proof
  simp[g2_b_def, bls12381_g2_b_def, fp2_rep_def,
       fp2_of_pair_cases, bls12381_p_def]
QED

Theorem bls12381_g2_small_powers[local]:
  fx IN bls12381_fp2.carrier ==>
  bls12381_fp2.prod.exp fx 2 = bls12381_fp2.prod.op fx fx /\
  bls12381_fp2.prod.exp fx 3 =
    bls12381_fp2.prod.op fx (bls12381_fp2.prod.op fx fx)
Proof
  strip_tac >>
  `bls12381_fp2.prod.exp fx 2 = bls12381_fp2.prod.op fx fx` by
    metis_tac[bls12381_g2_codec_field, field_exp_suc, field_exp_1,
              DECIDE ``SUC 1 = 2``] >>
  `bls12381_fp2.prod.exp fx 3 =
   bls12381_fp2.prod.op (bls12381_fp2.prod.exp fx 2) fx` by
    metis_tac[bls12381_g2_codec_field, field_exp_suc,
              DECIDE ``SUC 2 = 3``] >>
  metis_tac[bls12381_g2_codec_field, field_mult_assoc]
QED

Theorem bls12381_g2_on_curve_correct:
  fp2_rep bls12381_p x fx /\ fp2_rep bls12381_p y fy ==>
  (g2_on_curve x y <=> ECAffine fx fy IN bls12381_g2_group.carrier)
Proof
  strip_tac >>
  `fx IN bls12381_fp2.carrier /\ fy IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `fp2_rep bls12381_p (bls12381$f2mul y y)
     (bls12381_fp2.prod.op fy fy)` by
    metis_tac[bls12381_f2mul_rep] >>
  `fp2_rep bls12381_p
     (bls12381$f2add (bls12381$f2mul x (bls12381$f2mul x x)) bls12381$g2_b)
     (bls12381_fp2.sum.op
       (bls12381_fp2.prod.op fx (bls12381_fp2.prod.op fx fx)) bls12381_g2_b)` by
    metis_tac[bls12381_f2mul_rep, bls12381_f2add_rep, bls12381_g2_b_rep] >>
  asm_simp_tac std_ss
    [g2_on_curve_def, bls12381_g2_group_def, sw_group_carrier,
     sw_points_member, sw_on_curve_def, sw_curve_rhs_def,
     bls12381_g2_a_def, GSYM bls12381_g2_codec_zero,
     bls12381_g2_codec_field, field_mult_lzero, field_add_rzero, field_mult_element,
     bls12381_g2_small_powers] >>
  metis_tac[fp2_rep_unique, fp2_rep_pair_unique]
QED

Theorem bls12381_g2_pair_self_rep[local]:
  a IN bls12381_base_field.carrier /\ b IN bls12381_base_field.carrier ==>
  fp2_rep bls12381_p (a,b) (fp2_of_pair bls12381_p (a,b))
Proof
  simp[fp2_rep_def, bls12381_base_carrier, GSYM bls12381_moduli]
QED

Theorem bls12381_g2_pair_on_curve[local]:
  a IN bls12381_base_field.carrier /\ b IN bls12381_base_field.carrier /\
  c IN bls12381_base_field.carrier /\ d IN bls12381_base_field.carrier ==>
  (g2_on_curve (a,b) (c,d) <=>
   ECAffine (fp2_of_pair bls12381_p (a,b))
     (fp2_of_pair bls12381_p (c,d)) IN bls12381_g2_group.carrier)
Proof
  metis_tac[bls12381_g2_on_curve_correct, bls12381_g2_pair_self_rep]
QED

Theorem bls12381_g2_fq2_decode_exact[local]:
  decode_fq2 bs =
  if LENGTH bs = 128 /\
     num_of_be_bytes (TAKE 64 bs) IN bls12381_base_field.carrier /\
     num_of_be_bytes (DROP 64 bs) IN bls12381_base_field.carrier
  then SOME (num_of_be_bytes (TAKE 64 bs), num_of_be_bytes (DROP 64 bs))
  else NONE
Proof
  rw[decode_fq2_def, decode_fq_def, bls12381_base_carrier,
     LET_THM, LENGTH_TAKE_EQ] >> fs[]
QED

(* Exact point decoding, including infinity and canonical coefficient order. *)

Theorem bls12381_decode_g2_correct:
  decode_g2 bs = OPTION_MAP bls12381_g2_canonical
    (bls12381_g2_wire_spec bs)
Proof
  Cases_on `LENGTH bs = 256`
  >- (Cases_on `all_zeros bs`
      >- (`num_of_be_bytes (TAKE 64 (TAKE 128 bs)) = 0 /\
           num_of_be_bytes (DROP 64 (TAKE 128 bs)) = 0 /\
           num_of_be_bytes (TAKE 64 (DROP 128 bs)) = 0 /\
           num_of_be_bytes (DROP 64 (DROP 128 bs)) = 0` by
            fs[bls_g2_all_zeros_coefficients] >>
          asm_simp_tac std_ss
            [decode_g2_def, bls12381_g2_wire_spec_def, LET_THM,
             bls12381_g2_canonical_def, g2_zero_def,
             f2zero_def, f2one_def, bls12381_g2_group_def,
             sw_group_carrier, sw_points_member, sw_on_curve_def,
             bls12381_base_carrier, bls12381_moduli_positive,
             optionTheory.OPTION_MAP_DEF]) >>
      rw[decode_g2_def, bls12381_g2_wire_spec_def,
         bls12381_g2_fq2_decode_exact, LET_THM,
         GSYM bls_g2_all_zeros_coefficients,
         bls12381_g2_canonical_def, fp2_of_pair_coefficients,
         f2one_def, optionTheory.OPTION_MAP_DEF] >>
      fs[bls12381_g2_pair_on_curve]) >>
  simp[decode_g2_def, bls12381_g2_wire_spec_def]
QED

Theorem bls12381_decode_g2_scalar_correct:
  decode_g2_scalar bs = OPTION_MAP bls12381_g2_pair_canonical
    (bls12381_g2_scalar_spec bs)
Proof
  rw[decode_g2_scalar_def, bls12381_g2_scalar_spec_def,
     bls12381_decode_g2_correct] >>
  Cases_on `bls12381_g2_wire_spec (TAKE 256 bs)` >>
  simp[bls12381_g2_pair_canonical_def]
QED

(* The accumulator contributes REVERSE acc, followed by new mathematical
   inputs in wire order.  No scalar reduction or range restriction is added. *)

Theorem bls12381_decode_g2_scalars_acc_correct:
  !acc bs.
  decode_g2_scalars_acc acc bs =
    OPTION_MAP (\ps. REVERSE acc ++ MAP bls12381_g2_pair_canonical ps)
      (bls12381_g2_scalars_spec bs)
Proof
  ho_match_mp_tac decode_g2_scalars_acc_ind >> rpt gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC [decode_g2_scalars_acc_def, bls12381_g2_scalars_spec_def] >>
  Cases_on `bs = []` >> fs[] >>
  Cases_on `LENGTH bs < 288` >> fs[] >>
  Cases_on `bls12381_g2_scalar_spec (TAKE 288 bs)` >>
  fs[bls12381_decode_g2_scalar_correct] >>
  Cases_on `bls12381_g2_scalars_spec (DROP 288 bs)` >>
  fs[REVERSE_APPEND, APPEND_ASSOC]
QED

Theorem bls12381_decode_g2_scalars_correct:
  decode_g2_scalars bs = OPTION_MAP (MAP bls12381_g2_pair_canonical)
    (bls12381_g2_scalars_spec bs)
Proof
  simp[decode_g2_scalars_def, bls12381_decode_g2_scalars_acc_correct] >>
  Cases_on `bls12381_g2_scalars_spec bs` >> simp[]
QED

Theorem bls12381_g2_coordinate_canonical:
  fx IN bls12381_fp2.carrier ==>
  poly_coeff (GF bls12381_p) fx 0 IN bls12381_base_field.carrier /\
  poly_coeff (GF bls12381_p) fx 1 IN bls12381_base_field.carrier /\
  fp2_of_pair bls12381_p
    (poly_coeff (GF bls12381_p) fx 0, poly_coeff (GF bls12381_p) fx 1) = fx
Proof
  strip_tac >>
  `fp2_rep bls12381_p
     (poly_coeff (GF bls12381_p) fx 0, poly_coeff (GF bls12381_p) fx 1) fx` by
    simp[fp2_rep_bls12381_iff] >>
  fs[fp2_rep_def, bls12381_base_carrier, GSYM bls12381_moduli]
QED

Theorem bls12381_g2_bytes_length:
  P IN bls12381_g2_group.carrier ==> LENGTH (bls12381_g2_bytes P) = 256
Proof
  Cases_on `P` >- simp[bls12381_g2_bytes_def] >>
  rename1 `ECAffine fx fy IN bls12381_g2_group.carrier` >> strip_tac >>
  `fx IN bls12381_fp2.carrier /\ fy IN bls12381_fp2.carrier` by
    fs[bls12381_g2_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def] >>
  imp_res_tac bls12381_g2_coordinate_canonical >>
  fs[bls12381_base_carrier] >>
  simp[bls12381_g2_bytes_def, GSYM encode_fq_def, LENGTH_encode_fq]
QED

Theorem bls12381_g2_zero_affine_excluded[local]:
  ~(ECAffine bls12381_fp2.sum.id bls12381_fp2.sum.id IN
      bls12381_g2_group.carrier)
Proof
  `bls12381_g2_a IN bls12381_fp2.carrier /\
   bls12381_g2_b IN bls12381_fp2.carrier` by
    metis_tac[bls12381_g2_curve, ShortWeierstrassCurve_def] >>
  asm_simp_tac std_ss
    [bls12381_g2_group_def, sw_group_carrier, sw_points_member,
     sw_on_curve_def, sw_curve_rhs_def, bls12381_g2_codec_field,
     field_zero_element, field_zero_exp, field_mult_rzero,
     field_add_lzero] >>
  simp[bls12381_g2_codec_zero, bls12381_g2_b_def]
QED

Theorem bls12381_g2_wire_coordinate_zero[local]:
  fx IN bls12381_fp2.carrier ==>
  ((poly_coeff (GF bls12381_p) fx 0 = 0 /\
    poly_coeff (GF bls12381_p) fx 1 = 0) <=> fx = [])
Proof
  strip_tac >> eq_tac
  >- metis_tac[bls12381_g2_coordinate_canonical, fp2_of_pair_zero] >>
  simp[poly_coeff_def, GF_eval]
QED

Theorem bls12381_g2_fq_numeric[local]:
  num_of_be_bytes (encode_fq n) = n
Proof
  simp[encode_fq_def]
QED

Theorem bls12381_g2_wire_bytes_roundtrip:
  P IN bls12381_g2_group.carrier ==>
  bls12381_g2_wire_spec (bls12381_g2_bytes P) = SOME P
Proof
  Cases_on `P`
  >- simp[bls12381_g2_bytes_def, bls12381_g2_wire_infinity,
          bls_all_zeros_replicate] >>
  rename1 `ECAffine fx fy IN bls12381_g2_group.carrier` >> strip_tac >>
  `fx IN bls12381_fp2.carrier /\ fy IN bls12381_fp2.carrier` by
    fs[bls12381_g2_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def] >>
  imp_res_tac bls12381_g2_coordinate_canonical >>
  `~(poly_coeff (GF bls12381_p) fx 0 = 0 /\
     poly_coeff (GF bls12381_p) fx 1 = 0 /\
     poly_coeff (GF bls12381_p) fy 0 = 0 /\
     poly_coeff (GF bls12381_p) fy 1 = 0)` by
    metis_tac[bls12381_g2_wire_coordinate_zero,
              bls12381_g2_zero_affine_excluded, bls12381_g2_codec_zero] >>
  fs[bls12381_base_carrier] >>
  rewrite_tac[bls12381_g2_bytes_def, GSYM encode_fq_def] >>
  simp[bls12381_g2_wire_spec_def, LENGTH_encode_fq,
       TAKE_APPEND, DROP_APPEND, TAKE_LENGTH_TOO_LONG,
       DROP_LENGTH_TOO_LONG, bls12381_g2_fq_numeric, LET_THM,
       bls12381_base_carrier]
QED

Theorem bls_all_zeros_replicate_exact:
  !bs. all_zeros bs <=> bs = REPLICATE (LENGTH bs) 0w
Proof
  Induct >> simp[all_zeros_def, REPLICATE]
QED

Theorem bls12381_g2_bytes_reassemble[local]:
  LENGTH (bs:byte list) = 256 ==>
  PAD_LEFT 0w 64 (num_to_be_bytes (num_of_be_bytes (TAKE 64 (TAKE 128 bs)))) ++
  PAD_LEFT 0w 64 (num_to_be_bytes (num_of_be_bytes (DROP 64 (TAKE 128 bs)))) ++
  PAD_LEFT 0w 64 (num_to_be_bytes (num_of_be_bytes (TAKE 64 (DROP 128 bs)))) ++
  PAD_LEFT 0w 64 (num_to_be_bytes (num_of_be_bytes (DROP 64 (DROP 128 bs)))) = bs
Proof
  strip_tac >>
  `LENGTH (TAKE 64 (TAKE 128 bs)) = 64 /\
   LENGTH (DROP 64 (TAKE 128 bs)) = 64 /\
   LENGTH (TAKE 64 (DROP 128 bs)) = 64 /\
   LENGTH (DROP 64 (DROP 128 bs)) = 64` by simp[] >>
  simp[padded_be_bytes_decode_encode, TAKE_DROP] >>
  ACCEPT_TAC (SYM (REWRITE_RULE [TAKE_DROP]
    (Q.SPECL [`TAKE 128 bs`, `TAKE 64 (DROP 128 bs)`,
      `DROP 64 (DROP 128 bs)`]
      (INST_TYPE [alpha |-> ``:8 word``] APPEND_ASSOC))))
QED

Theorem bls12381_g2_wire_canonical_bytes:
  bls12381_g2_wire_spec bs = SOME P ==> bls12381_g2_bytes P = bs
Proof
  rw[bls12381_g2_wire_spec_def, LET_THM]
  >- (`all_zeros bs` by fs[bls_g2_all_zeros_coefficients] >>
      fs[bls12381_g2_bytes_def, bls_all_zeros_replicate_exact] >> metis_tac[]) >>
  simp[bls12381_g2_bytes_def, fp2_of_pair_coefficients,
       bls12381_g2_bytes_reassemble]
QED

(* Canonical bytes are a bijection on valid mathematical wire points. *)

Theorem bls12381_g2_wire_canonical:
  bls12381_g2_wire_spec bs = SOME P <=>
  P IN bls12381_g2_group.carrier /\ bs = bls12381_g2_bytes P
Proof
  metis_tac[bls12381_g2_wire_spec_valid, bls12381_g2_wire_canonical_bytes,
            bls12381_g2_wire_bytes_roundtrip]
QED

Theorem bls12381_g2_wire_injective:
  P IN bls12381_g2_group.carrier /\ Q IN bls12381_g2_group.carrier ==>
  (bls12381_g2_bytes P = bls12381_g2_bytes Q <=> P = Q)
Proof
  metis_tac[bls12381_g2_wire_bytes_roundtrip, optionTheory.SOME_11]
QED

Definition bls12381_g2_scalar_bytes_def:
  bls12381_g2_scalar_bytes (P,k) =
    bls12381_g2_bytes P ++ PAD_LEFT 0w 32 (num_to_be_bytes k)
End

Definition bls12381_g2_scalars_bytes_def:
  bls12381_g2_scalars_bytes ps = FLAT (MAP bls12381_g2_scalar_bytes ps)
End

Theorem bls12381_g2_scalar_bytes_length:
  P IN bls12381_g2_group.carrier /\ k < 256 ** 32 ==>
  LENGTH (bls12381_g2_scalar_bytes (P,k)) = 288
Proof
  simp[bls12381_g2_scalar_bytes_def, bls12381_g2_bytes_length,
       padded_be_bytes_length]
QED

Theorem bls12381_g2_scalar_wire_roundtrip:
  P IN bls12381_g2_group.carrier /\ k < 256 ** 32 ==>
  bls12381_g2_scalar_spec (bls12381_g2_scalar_bytes (P,k)) = SOME (P,k)
Proof
  strip_tac >>
  simp[bls12381_g2_scalar_spec_def, bls12381_g2_scalar_bytes_def,
       bls12381_g2_bytes_length, padded_be_bytes_length,
       TAKE_APPEND, DROP_APPEND, TAKE_LENGTH_TOO_LONG,
       DROP_LENGTH_TOO_LONG, bls12381_g2_wire_bytes_roundtrip]
QED

Theorem bls12381_g2_scalars_wire_roundtrip:
  !ps. EVERY (\(P,k). P IN bls12381_g2_group.carrier /\ k < 256 ** 32) ps ==>
  bls12381_g2_scalars_spec (bls12381_g2_scalars_bytes ps) = SOME ps
Proof
  Induct >- simp[bls12381_g2_scalars_bytes_def,
                 Once bls12381_g2_scalars_spec_def] >>
  gen_tac >> PairCases_on `h` >> simp[] >> strip_tac >>
  `LENGTH (bls12381_g2_scalar_bytes (h0,h1)) = 288` by
    (irule bls12381_g2_scalar_bytes_length >> simp[]) >>
  `bls12381_g2_scalar_bytes (h0,h1) <> []` by
    (CCONTR_TAC >> fs[]) >>
  `bls12381_g2_scalars_bytes ((h0,h1)::ps) =
   bls12381_g2_scalar_bytes (h0,h1) ++ bls12381_g2_scalars_bytes ps` by
    simp[bls12381_g2_scalars_bytes_def] >>
  asm_rewrite_tac[] >>
  simp[Once bls12381_g2_scalars_spec_def,
       bls12381_g2_scalar_wire_roundtrip, TAKE_APPEND, DROP_APPEND,
       TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG]
QED

Theorem bls12381_g2_api_is_group[local]:
  Group bls12381_g2_group
Proof
  metis_tac[bls12381_g2_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem bls12381_g2_api_identity[local]:
  bls12381_g2_group.id = ECInfinity
Proof
  simp[bls12381_g2_group_def, sw_group_id]
QED

Theorem bls12381_g2_msm_sum_member:
  !ps. EVERY (\(P,k). P IN bls12381_g2_group.carrier) ps ==>
  bls12381_g2_msm_sum ps IN bls12381_g2_group.carrier
Proof
  Induct
  >- metis_tac[bls12381_g2_msm_sum_def, bls12381_g2_api_is_group,
                bls12381_g2_api_identity, group_id_element] >>
  gen_tac >> PairCases_on `h` >> simp[bls12381_g2_msm_sum_def] >>
  strip_tac >>
  metis_tac[bls12381_g2_api_is_group, group_exp_element, group_op_element]
QED

Theorem bls12381_decode_g2_rejection:
  decode_g2 bs = NONE <=> bls12381_g2_wire_spec bs = NONE
Proof
  rw[bls12381_decode_g2_correct] >>
  Cases_on `bls12381_g2_wire_spec bs` >> simp[]
QED

Theorem bls12381_decode_g2_scalars_rejection:
  decode_g2_scalars bs = NONE <=> bls12381_g2_scalars_spec bs = NONE
Proof
  rw[bls12381_decode_g2_scalars_correct] >>
  Cases_on `bls12381_g2_scalars_spec bs` >> simp[]
QED

Theorem bls12381_g2_scalar_canonical_bytes:
  bls12381_g2_scalar_spec bs = SOME (P,k) ==>
  bls12381_g2_scalar_bytes (P,k) = bs
Proof
  simp[bls12381_g2_scalar_spec_success] >> strip_tac >>
  `bls12381_g2_bytes P = TAKE 256 bs` by
    metis_tac[bls12381_g2_wire_canonical_bytes] >>
  `LENGTH (DROP 256 bs) = 32` by simp[] >>
  simp[bls12381_g2_scalar_bytes_def, padded_be_bytes_decode_encode,
       TAKE_DROP]
QED

Theorem bls12381_g2_scalars_canonical_bytes:
  !bs ps. bls12381_g2_scalars_spec bs = SOME ps ==>
  bls12381_g2_scalars_bytes ps = bs
Proof
  ho_match_mp_tac bls12381_g2_scalars_spec_ind >> gen_tac >> strip_tac >>
  gen_tac >> ONCE_REWRITE_TAC [bls12381_g2_scalars_spec_def] >>
  Cases_on `bs = []` >> fs[bls12381_g2_scalars_bytes_def] >>
  Cases_on `LENGTH bs < 288` >> fs[] >>
  Cases_on `bls12381_g2_scalar_spec (TAKE 288 bs)` >> fs[] >>
  Cases_on `bls12381_g2_scalars_spec (DROP 288 bs)` >> fs[] >>
  PairCases_on `x` >>
  drule bls12381_g2_scalar_canonical_bytes >>
  fs[bls12381_g2_scalars_bytes_def, TAKE_DROP]
QED

Theorem bls12381_g2_scalar_wire_canonical:
  bls12381_g2_scalar_spec bs = SOME (P,k) <=>
  P IN bls12381_g2_group.carrier /\ k < 256 ** 32 /\
  bs = bls12381_g2_scalar_bytes (P,k)
Proof
  eq_tac
  >- (strip_tac >> imp_res_tac bls12381_g2_scalar_spec_bound >>
      metis_tac[bls12381_g2_scalar_canonical_bytes]) >>
  rw[] >> irule bls12381_g2_scalar_wire_roundtrip >> simp[]
QED

(* Exact list acceptance: full-curve points and arbitrary 32-byte scalars,
   with no missing, reordered or trailing bytes. *)

Theorem bls12381_g2_scalars_wire_canonical:
  bls12381_g2_scalars_spec bs = SOME ps <=>
  EVERY (\(P,k). P IN bls12381_g2_group.carrier /\ k < 256 ** 32) ps /\
  bs = bls12381_g2_scalars_bytes ps
Proof
  eq_tac
  >- (strip_tac >> imp_res_tac bls12381_g2_scalars_spec_valid >>
      metis_tac[bls12381_g2_scalars_canonical_bytes]) >>
  rw[] >> irule bls12381_g2_scalars_wire_roundtrip >> simp[]
QED

Theorem bls12381_g2add_spec_output_length:
  bls12381_g2add_spec input = SOME output ==> LENGTH output = 256
Proof
  rw[bls12381_g2add_spec_def, AllCaseEqs()] >>
  imp_res_tac bls12381_g2_wire_spec_valid >>
  irule bls12381_g2_bytes_length >>
  metis_tac[bls12381_g2_api_is_group, group_op_element]
QED

Theorem bls12381_g2msm_spec_output_length:
  bls12381_g2msm_spec input = SOME output ==> LENGTH output = 256
Proof
  rw[bls12381_g2msm_spec_def, AllCaseEqs()] >>
  imp_res_tac bls12381_g2_scalars_spec_valid >>
  irule bls12381_g2_bytes_length >>
  irule bls12381_g2_msm_sum_member >>
  fs[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]
QED

Theorem bls12381_g2_subgroup_exp_member[local]:
  P IN bls12381_g2_subgroup.carrier ==>
  bls12381_g2_group.exp P k IN bls12381_g2_subgroup.carrier
Proof
  metis_tac[bls12381_g2_subgroup_is_subgroup, subgroup_is_group,
            subgroup_exp, group_exp_element]
QED

Theorem bls12381_g2_subgroup_op_member[local]:
  P IN bls12381_g2_subgroup.carrier /\ Q IN bls12381_g2_subgroup.carrier ==>
  bls12381_g2_group.op P Q IN bls12381_g2_subgroup.carrier
Proof
  metis_tac[bls12381_g2_subgroup_is_subgroup, subgroup_is_group,
            subgroup_op, group_op_element]
QED

Theorem bls12381_g2_msm_sum_subgroup:
  !ps. EVERY (\(P,k). P IN bls12381_g2_subgroup.carrier) ps ==>
  bls12381_g2_msm_sum ps IN bls12381_g2_subgroup.carrier
Proof
  Induct
  >- metis_tac[bls12381_g2_msm_sum_def, bls12381_g2_subgroup_is_subgroup,
                subgroup_is_group, subgroup_id,
                bls12381_g2_api_identity, group_id_element] >>
  gen_tac >> PairCases_on `h` >> simp[bls12381_g2_msm_sum_def] >>
  metis_tac[bls12381_g2_subgroup_exp_member,
            bls12381_g2_subgroup_op_member]
QED

Theorem bls12381_g2msm_spec_rejection:
  bls12381_g2msm_spec input = NONE <=>
  input = [] \/ LENGTH input MOD 288 <> 0 \/
  bls12381_g2_scalars_spec input = NONE \/
  (?ps. bls12381_g2_scalars_spec input = SOME ps /\
        ~EVERY (\(P,k). P IN bls12381_g2_subgroup.carrier) ps)
Proof
  rw[bls12381_g2msm_spec_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem bls12381_g2_msm_sum_singleton:
  P IN bls12381_g2_group.carrier ==>
  bls12381_g2_msm_sum [(P,k)] = bls12381_g2_group.exp P k
Proof
  strip_tac >>
  simp[bls12381_g2_msm_sum_def, GSYM bls12381_g2_api_identity,
       bls12381_g2_api_is_group, group_rid, group_exp_element]
QED

Theorem bls12381_g2_msm_sum_zero_scalar:
  P IN bls12381_g2_group.carrier /\
  EVERY (\(Q,k). Q IN bls12381_g2_group.carrier) ps ==>
  bls12381_g2_msm_sum ((P,0)::ps) = bls12381_g2_msm_sum ps
Proof
  strip_tac >>
  `bls12381_g2_msm_sum ps IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_msm_sum_member] >>
  simp[bls12381_g2_msm_sum_def, bls12381_g2_api_is_group,
       group_exp_0, group_lid]
QED

Theorem bls12381_g2_msm_sum_cancellation:
  P IN bls12381_g2_group.carrier ==>
  bls12381_g2_msm_sum [(P,k);(bls12381_g2_group.inv P,k)] = ECInfinity
Proof
  strip_tac >>
  `bls12381_g2_group.inv P IN bls12381_g2_group.carrier /\
   bls12381_g2_group.exp P k IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_api_is_group, group_inv_element, group_exp_element] >>
  simp[Once bls12381_g2_msm_sum_def, bls12381_g2_msm_sum_singleton,
       GSYM group_exp_inv, bls12381_g2_api_is_group,
       group_rinv, bls12381_g2_api_identity]
QED

Theorem bls12381_g2add_spec_rejection:
  bls12381_g2add_spec input = NONE <=>
  LENGTH input <> 512 \/
  bls12381_g2_wire_spec (TAKE 256 input) = NONE \/
  bls12381_g2_wire_spec (DROP 256 input) = NONE
Proof
  Cases_on `bls12381_g2_wire_spec (TAKE 256 input)` >>
  Cases_on `bls12381_g2_wire_spec (DROP 256 input)` >>
  simp[bls12381_g2add_spec_def]
QED

Theorem bls12381_g2_scalars_wrong_length:
  LENGTH bs MOD 288 <> 0 ==> bls12381_g2_scalars_spec bs = NONE
Proof
  strip_tac >> Cases_on `bls12381_g2_scalars_spec bs` >> simp[] >>
  `LENGTH bs = 288 * LENGTH x` by
    metis_tac[bls12381_g2_scalars_spec_valid] >>
  `(288 * LENGTH x) MOD 288 = 0` by
    (once_rewrite_tac[MULT_COMM] >> simp_tac (srw_ss()) []) >>
  metis_tac[]
QED

Theorem bls12381_g2_canonical_rep:
  P IN bls12381_g2_group.carrier ==>
  bls12381_g2_rep (bls12381_g2_canonical P) P
Proof
  Cases_on `P`
  >- simp[bls12381_g2_canonical_def, bls12381_g2_rep_infinity,
          f2zero_def] >>
  rename1 `ECAffine fx fy IN bls12381_g2_group.carrier` >> strip_tac >>
  `fx IN bls12381_fp2.carrier /\ fy IN bls12381_fp2.carrier` by
    fs[bls12381_g2_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def] >>
  rewrite_tac[bls12381_g2_canonical_def, GSYM bls12381_g2_pair_def,
              GSYM f2one_def] >>
  irule bls12381_g2_affine_rep >>
  metis_tac[bls12381_g2_pair_rep]
QED

Theorem bls12381_decode_g2_rep:
  decode_g2 bs = SOME p ==>
  ?P. bls12381_g2_wire_spec bs = SOME P /\ bls12381_g2_rep p P
Proof
  rw[bls12381_decode_g2_correct] >>
  Cases_on `bls12381_g2_wire_spec bs` >> fs[] >>
  metis_tac[bls12381_g2_wire_spec_valid, bls12381_g2_canonical_rep]
QED

Theorem bls12381_encode_g2_correct:
  bls12381_g2_rep p P ==> encode_g2 p = bls12381_g2_bytes P
Proof
  strip_tac >>
  `g2_to_affine p = bls12381_g2_point_wire P /\
   (g2_is_inf p <=> P = ECInfinity)` by
    metis_tac[bls12381_g2_to_affine_correct, bls12381_g2_is_inf_correct] >>
  Cases_on `P` >>
  asm_simp_tac std_ss
    [encode_g2_def, bls12381_g2_bytes_def, bls12381_g2_point_wire_def,
     bls12381_g2_pair_def, encode_fq2_def, encode_fq_def, LET_THM,
     APPEND_ASSOC, sw_point_distinct]
QED

Theorem bls12381_encode_g2_decode:
  decode_g2 bs = SOME p ==> encode_g2 p = bs
Proof
  metis_tac[bls12381_decode_g2_rep, bls12381_encode_g2_correct,
            bls12381_g2_wire_canonical_bytes]
QED

Theorem bls12381_decode_encode_g2:
  bls12381_g2_rep p P ==>
  decode_g2 (encode_g2 p) = SOME (bls12381_g2_canonical P)
Proof
  strip_tac >>
  `P IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_rep_member] >>
  `encode_g2 p = bls12381_g2_bytes P` by
    metis_tac[bls12381_encode_g2_correct] >>
  asm_simp_tac std_ss
    [bls12381_decode_g2_correct, bls12381_g2_wire_bytes_roundtrip,
     optionTheory.OPTION_MAP_DEF]
QED

Theorem bls12381_decode_g2_exact_rejection:
  decode_g2 bs = NONE <=>
  LENGTH bs <> 256 \/
  (let x0 = num_of_be_bytes (TAKE 64 (TAKE 128 bs));
       x1 = num_of_be_bytes (DROP 64 (TAKE 128 bs));
       y0 = num_of_be_bytes (TAKE 64 (DROP 128 bs));
       y1 = num_of_be_bytes (DROP 64 (DROP 128 bs))
   in ~(x0 IN bls12381_base_field.carrier /\
        x1 IN bls12381_base_field.carrier /\
        y0 IN bls12381_base_field.carrier /\
        y1 IN bls12381_base_field.carrier) \/
      (~all_zeros bs /\
       ~(ECAffine (fp2_of_pair bls12381_p (x0,x1))
                   (fp2_of_pair bls12381_p (y0,y1)) IN
           bls12381_g2_group.carrier)))
Proof
  Cases_on `LENGTH bs = 256` >> Cases_on `all_zeros bs` >>
  fs[bls12381_decode_g2_rejection, bls12381_g2_wire_spec_def, LET_THM,
     bls_g2_all_zeros_coefficients, bls12381_base_carrier,
     bls12381_moduli_positive, bls12381_g2_group_def,
     sw_group_carrier, sw_points_member, sw_on_curve_def] >>
  metis_tac[]
QED

Theorem bls12381_decode_g2_infinity:
  decode_g2 bs = SOME g2_zero <=> LENGTH bs = 256 /\ all_zeros bs
Proof
  rewrite_tac[GSYM bls12381_g2_wire_infinity] >>
  Cases_on `bls12381_g2_wire_spec bs` >>
  simp[bls12381_decode_g2_correct] >>
  Cases_on `x` >>
  simp[bls12381_g2_canonical_def, g2_zero_def, f2one_def, f2zero_def]
QED

(* Full-curve addition has no subgroup check, including at the wire API. *)
Theorem bls_g2add_correct:
  bls_g2add input = bls12381_g2add_spec input
Proof
  rw[bls_g2add_def, bls12381_g2add_spec_def,
     bls12381_decode_g2_correct] >>
  Cases_on `bls12381_g2_wire_spec (TAKE 256 input)` >> fs[] >>
  Cases_on `bls12381_g2_wire_spec (DROP 256 input)` >> fs[] >>
  `bls12381_g2_rep (bls12381_g2_canonical x) x /\
   bls12381_g2_rep (bls12381_g2_canonical x') x'` by
    metis_tac[bls12381_g2_wire_spec_valid, bls12381_g2_canonical_rep] >>
  metis_tac[bls12381_g2_add_rep, bls12381_encode_g2_correct]
QED

Theorem bls12381_g2_msm_canonical_rep:
  !ps. EVERY (\(P,k). P IN bls12381_g2_group.carrier) ps ==>
  bls12381_g2_rep (g2_msm (MAP bls12381_g2_pair_canonical ps))
    (bls12381_g2_msm_sum ps)
Proof
  Induct
  >- simp[g2_msm_def, bls12381_g2_msm_sum_def, bls12381_g2_zero_rep] >>
  gen_tac >> PairCases_on `h` >>
  simp[bls12381_g2_pair_canonical_def, bls12381_g2_msm_sum_def,
       g2_msm_def] >> strip_tac >>
  `bls12381_g2_rep (g2_mul (bls12381_g2_canonical h0) h1)
     (bls12381_g2_group.exp h0 h1)` by
    metis_tac[bls12381_g2_canonical_rep, bls12381_g2_mul_rep] >>
  metis_tac[bls12381_g2_add_rep]
QED

(* This stronger refinement covers arbitrary represented inputs, every
   natural scalar, infinity, cancellation and zero-scalar terms. *)
Theorem bls12381_g2_msm_rep:
  !xs ys.
  LIST_REL (\pk qk. bls12381_g2_rep (FST pk) (FST qk) /\ SND pk = SND qk)
    xs ys ==>
  bls12381_g2_rep (g2_msm xs) (bls12381_g2_msm_sum ys)
Proof
  Induct
  >- (Cases >> simp[g2_msm_def, bls12381_g2_msm_sum_def,
                    bls12381_g2_zero_rep]) >>
  gen_tac >> gen_tac >> Cases_on `ys` >> simp[] >>
  Cases_on `h` >> Cases_on `h'` >>
  simp[g2_msm_def, bls12381_g2_msm_sum_def] >> strip_tac >>
  metis_tac[bls12381_g2_mul_rep, bls12381_g2_add_rep]
QED

Theorem bls12381_g2_all_subgroup_complete:
  !ps. EVERY (\(P,k). P IN bls12381_g2_group.carrier /\
                      P IN bls12381_g2_subgroup.carrier) ps ==>
  g2_all_in_subgroup (MAP bls12381_g2_pair_canonical ps)
Proof
  Induct >- simp[g2_all_in_subgroup_def] >>
  gen_tac >> PairCases_on `h` >>
  simp[bls12381_g2_pair_canonical_def, g2_all_in_subgroup_def] >>
  metis_tac[bls12381_g2_canonical_rep, bls12381_g2_in_subgroup_complete]
QED

Theorem bls_g2msm_complete:
  bls12381_g2msm_spec input = SOME output ==>
  bls_g2msm input = SOME output
Proof
  rw[bls12381_g2msm_spec_def, AllCaseEqs()] >>
  rename1 `bls12381_g2_scalars_spec input = SOME ps` >>
  `EVERY (\(P,k). P IN bls12381_g2_group.carrier) ps` by
    (drule bls12381_g2_scalars_spec_valid >>
     simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  `EVERY (\(P,k). P IN bls12381_g2_group.carrier /\
                     P IN bls12381_g2_subgroup.carrier) ps` by
    (fs[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  `g2_all_in_subgroup (MAP bls12381_g2_pair_canonical ps)` by
    metis_tac[bls12381_g2_all_subgroup_complete] >>
  `bls12381_g2_rep (g2_msm (MAP bls12381_g2_pair_canonical ps))
     (bls12381_g2_msm_sum ps)` by
    metis_tac[bls12381_g2_msm_canonical_rep] >>
  `encode_g2 (g2_msm (MAP bls12381_g2_pair_canonical ps)) =
   bls12381_g2_bytes (bls12381_g2_msm_sum ps)` by
    metis_tac[bls12381_encode_g2_correct] >>
  simp[bls_g2msm_def, bls12381_decode_g2_scalars_correct]
QED

Theorem bls_g2add_rejection:
  bls_g2add input = NONE <=>
  LENGTH input <> 512 \/
  bls12381_g2_wire_spec (TAKE 256 input) = NONE \/
  bls12381_g2_wire_spec (DROP 256 input) = NONE
Proof
  rewrite_tac[bls_g2add_correct] >>
  Cases_on `bls12381_g2_wire_spec (TAKE 256 input)` >>
  Cases_on `bls12381_g2_wire_spec (DROP 256 input)` >>
  simp[bls12381_g2add_spec_def]
QED

Theorem bls_g2add_canonical_inputs:
  P IN bls12381_g2_group.carrier /\ Q IN bls12381_g2_group.carrier ==>
  bls_g2add (bls12381_g2_bytes P ++ bls12381_g2_bytes Q) =
    SOME (bls12381_g2_bytes (bls12381_g2_group.op P Q))
Proof
  strip_tac >>
  simp[bls_g2add_correct, bls12381_g2add_spec_def,
       bls12381_g2_bytes_length, TAKE_APPEND, DROP_APPEND,
       TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG,
       bls12381_g2_wire_bytes_roundtrip]
QED

Theorem bls12381_g2_all_subgroup_torsion:
  !ps. EVERY (\(P,k). P IN bls12381_g2_group.carrier) ps ==>
  (g2_all_in_subgroup (MAP bls12381_g2_pair_canonical ps) <=>
   EVERY (\(P,k). bls12381_g2_group.exp P bls12381n = ECInfinity) ps)
Proof
  Induct >- simp[g2_all_in_subgroup_def] >>
  gen_tac >> PairCases_on `h` >>
  simp[bls12381_g2_pair_canonical_def, g2_all_in_subgroup_def] >>
  strip_tac >>
  metis_tac[bls12381_g2_canonical_rep, bls12381_g2_in_subgroup_torsion]
QED

Theorem bls_g2msm_canonical_inputs:
  !ps. ps <> [] /\
  EVERY (\(P,k). P IN bls12381_g2_group.carrier /\
                  P IN bls12381_g2_subgroup.carrier /\ k < 256 ** 32) ps ==>
  bls_g2msm (bls12381_g2_scalars_bytes ps) =
    SOME (bls12381_g2_bytes (bls12381_g2_msm_sum ps))
Proof
  rpt strip_tac >>
  `EVERY (\(P,k). P IN bls12381_g2_group.carrier /\ k < 256 ** 32) ps /\
   EVERY (\(P,k). P IN bls12381_g2_subgroup.carrier) ps` by
    (fs[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  `bls12381_g2_scalars_spec (bls12381_g2_scalars_bytes ps) = SOME ps` by
    (irule bls12381_g2_scalars_wire_roundtrip >> asm_rewrite_tac[]) >>
  `LENGTH (bls12381_g2_scalars_bytes ps) = 288 * LENGTH ps` by
    metis_tac[bls12381_g2_scalars_spec_valid] >>
  `bls12381_g2_scalars_bytes ps <> []` by
    (CCONTR_TAC >> fs[Once bls12381_g2_scalars_spec_def]) >>
  `LENGTH (bls12381_g2_scalars_bytes ps) MOD 288 = 0` by
    (qpat_x_assum `LENGTH (bls12381_g2_scalars_bytes ps) = _`
       (fn th => PURE_REWRITE_TAC [th]) >>
     once_rewrite_tac[MULT_COMM] >> simp_tac (srw_ss()) []) >>
  irule bls_g2msm_complete >>
  simp[bls12381_g2msm_spec_def]
QED

Theorem bls12381_g2_msm_cancellation:
  bls12381_g2_rep p P /\ bls12381_g2_rep q (bls12381_g2_group.inv P) ==>
  bls12381_g2_rep (g2_msm [(p,k);(q,k)]) ECInfinity
Proof
  strip_tac >>
  `P IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_rep_member] >>
  `bls12381_g2_rep (g2_msm [(p,k);(q,k)])
     (bls12381_g2_msm_sum [(P,k);(bls12381_g2_group.inv P,k)])` by
    (irule bls12381_g2_msm_rep >> simp[]) >>
  metis_tac[bls12381_g2_msm_sum_cancellation]
QED

Theorem bls12381_g2_msm_zero_scalar:
  bls12381_g2_rep (g2_msm [(p,0)]) ECInfinity
Proof
  simp[g2_msm_def, g2_mul_def, g2_add_def, g2_zero_def,
       bls12381_g2_rep_infinity]
QED

(* Full-cardinality and coprimality identify the actual annihilation test
   with the named generated subgroup, for every decoded curve point. *)
Theorem bls12381_g2_all_subgroup_correct:
  !ps. EVERY (\(P,k). P IN bls12381_g2_group.carrier) ps ==>
  (g2_all_in_subgroup (MAP bls12381_g2_pair_canonical ps) <=>
   EVERY (\(P,k). P IN bls12381_g2_subgroup.carrier) ps)
Proof
  Induct >- simp[g2_all_in_subgroup_def] >>
  gen_tac >> PairCases_on `h` >>
  simp[bls12381_g2_pair_canonical_def, g2_all_in_subgroup_def] >>
  strip_tac >>
  metis_tac[bls12381_g2_canonical_rep, bls12381_g2_in_subgroup_correct]
QED

Theorem bls_g2msm_correct:
  bls_g2msm input = bls12381_g2msm_spec input
Proof
  rw[bls_g2msm_def, bls12381_g2msm_spec_def,
     bls12381_decode_g2_scalars_correct] >>
  Cases_on `bls12381_g2_scalars_spec input` >> fs[] >>
  `EVERY (\(P,k). P IN bls12381_g2_group.carrier) x` by
    (drule bls12381_g2_scalars_spec_valid >>
     simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  asm_simp_tac std_ss [bls12381_g2_all_subgroup_correct] >>
  Cases_on `EVERY (\(P,k). P IN bls12381_g2_subgroup.carrier) x` >> fs[] >>
  `bls12381_g2_rep (g2_msm (MAP bls12381_g2_pair_canonical x))
     (bls12381_g2_msm_sum x)` by
    metis_tac[bls12381_g2_msm_canonical_rep] >>
  simp[combinTheory.o_DEF] >>
  metis_tac[bls12381_encode_g2_correct]
QED

Theorem bls_g2msm_sound:
  bls_g2msm input = SOME output ==>
  bls12381_g2msm_spec input = SOME output
Proof
  simp[bls_g2msm_correct]
QED

Theorem bls_g2msm_rejection:
  bls_g2msm input = NONE <=>
  input = [] \/ LENGTH input MOD 288 <> 0 \/
  bls12381_g2_scalars_spec input = NONE \/
  (?ps. bls12381_g2_scalars_spec input = SOME ps /\
        ~EVERY (\(P,k). P IN bls12381_g2_subgroup.carrier) ps)
Proof
  simp[bls_g2msm_correct, bls12381_g2msm_spec_rejection]
QED

Theorem bls_g2msm_output_length:
  bls_g2msm input = SOME output ==> LENGTH output = 256
Proof
  metis_tac[bls_g2msm_correct, bls12381_g2msm_spec_output_length]
QED

Theorem bls_g2add_output_length:
  bls_g2add input = SOME output ==> LENGTH output = 256
Proof
  metis_tac[bls_g2add_correct, bls12381_g2add_spec_output_length]
QED
