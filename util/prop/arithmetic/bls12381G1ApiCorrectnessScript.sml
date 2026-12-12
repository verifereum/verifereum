(* Byte-level EIP-2537 G1 addition and MSM correctness.
   bls12381_decode_g1_correct and bls12381_g1_wire_spec_canonical characterize
   canonical 128-byte full-curve points, with all-zero infinity.
   bls12381_g1add_correct and bls12381_g1msm_correct equate the APIs to their
   mathematical specifications; the rejection theorems characterize failures.
   MSM checks subgroup membership and accepts every 256-bit scalar, not just
   canonical scalar-field representatives (bls12381_g1_scalar_all_256bit).
   Direct inductions over the 160-byte stream establish wire order,
   accumulator reversal, element validity and exact chunk counts. *)

Theory bls12381G1ApiCorrectness
Ancestors
  bls12381G1Correctness bls12381EncodingCorrectness cryptoBytes cryptoField
  bls12381 bls12381FieldCorrectness bls12381G1Instance
  vfmTypes numposrep byte shortWeierstrassProjective
  shortWeierstrass shortWeierstrassGroup namedPrimeFields fieldInstances
  field group monoid arithmetic list rich_list option pair words
Libs
  wordsLib

(* EIP-2537: 64-byte canonical field coordinates, all-zero infinity,
   full-curve addition, subgroup MSM, and unrestricted 32-byte scalars.
   https://eips.ethereum.org/EIPS/eip-2537 *)
Definition bls12381_g1_bytes_def:
  (bls12381_g1_bytes ECInfinity = REPLICATE 128 (0w:word8)) /\
  (bls12381_g1_bytes (ECAffine x y) =
    PAD_LEFT 0w 64 (num_to_be_bytes x) ++
    PAD_LEFT 0w 64 (num_to_be_bytes y))
End

Definition bls12381_g1_wire_spec_def:
  bls12381_g1_wire_spec (bs:word8 list) =
    if LENGTH bs <> 128 then NONE
    else let x = num_of_be_bytes (TAKE 64 bs);
             y = num_of_be_bytes (DROP 64 bs);
             P = bls12381_g1_wire_point (x,y)
         in if x IN bls12381_base_field.carrier /\
               y IN bls12381_base_field.carrier /\
               P IN bls12381_g1_group.carrier
            then SOME P else NONE
End

(* This records the decoder's canonical implementation representative,
   not a mathematical equality test for arbitrary projective points. *)
Definition bls12381_g1_canonical_def:
  (bls12381_g1_canonical ECInfinity = (1n,1n,0n)) /\
  (bls12381_g1_canonical (ECAffine x y) = (x,y,1n))
End

Theorem bls12381_all_zeros_replicate:
  !bs. all_zeros bs <=> bs = REPLICATE (LENGTH bs) 0w
Proof
  Induct >> simp[all_zeros_def, REPLICATE]
QED

Theorem bls12381_all_zeros_every[local]:
  !bs. all_zeros bs <=> EVERY (\b. b = 0w) bs
Proof
  Induct >> simp[all_zeros_def]
QED

Theorem bls12381_all_zeros_number:
  all_zeros bs <=> num_of_be_bytes bs = 0
Proof
  simp[bls12381_all_zeros_every, num_of_be_bytes_eq_zero]
QED

Theorem bls12381_all_zeros_append:
  !xs ys. all_zeros (xs ++ ys) <=> all_zeros xs /\ all_zeros ys
Proof
  simp[bls12381_all_zeros_every, EVERY_APPEND]
QED

Theorem bls12381_all_zeros_split:
  all_zeros bs <=>
  num_of_be_bytes (TAKE n bs) = 0 /\ num_of_be_bytes (DROP n bs) = 0
Proof
  mp_tac (Q.SPECL [`TAKE n bs`, `DROP n bs`]
    bls12381_all_zeros_append) >>
  simp[TAKE_DROP, bls12381_all_zeros_number]
QED

Theorem bls12381_cube[local]:
  (x:num) ** 3 = x * (x * x)
Proof
  simp[EXP]
QED

Theorem bls12381_g1_on_curve_correct:
  x IN bls12381_base_field.carrier /\ y IN bls12381_base_field.carrier ==>
  (g1_on_curve x y <=> ECAffine x y IN bls12381_g1_group.carrier)
Proof
  strip_tac >>
  `x < bls12381p /\ y < bls12381p` by fs[bls12381_base_carrier] >>
  asm_simp_tac std_ss
    [g1_on_curve_def, bls12381_g1_group_def, sw_group_carrier,
     sw_points_member, sw_on_curve_def, sw_curve_rhs_def,
     bls12381_g1_a_def, bls12381_g1_b_def, bls12381b_def,
     bls12381_base_exp_residue,
     SIMP_RULE std_ss [bls12381_fields] bls12381_base_exp_residue,
     bls12381_fields, GF_eval,
     bls12381Theory.fmul_def, bls12381Theory.fadd_def,
     EXP_2, bls12381_cube,
     crypto_mod_mul_rreduce, crypto_mod_add_lreduce]
QED

Theorem bls12381_g1_wire_spec_success:
  bls12381_g1_wire_spec bs = SOME P <=>
  LENGTH bs = 128 /\
  num_of_be_bytes (TAKE 64 bs) IN bls12381_base_field.carrier /\
  num_of_be_bytes (DROP 64 bs) IN bls12381_base_field.carrier /\
  P = bls12381_g1_wire_point
    (num_of_be_bytes (TAKE 64 bs), num_of_be_bytes (DROP 64 bs)) /\
  P IN bls12381_g1_group.carrier
Proof
  rw[bls12381_g1_wire_spec_def, LET_THM] >> metis_tac[]
QED

Theorem bls12381_decode_g1_correct:
  decode_g1 bs = OPTION_MAP bls12381_g1_canonical
    (bls12381_g1_wire_spec bs)
Proof
  Cases_on `LENGTH bs = 128`
  >- (Cases_on `all_zeros bs`
      >- (`num_of_be_bytes (TAKE 64 bs) = 0 /\
           num_of_be_bytes (DROP 64 bs) = 0` by
            metis_tac[bls12381_all_zeros_split] >>
          asm_simp_tac std_ss
            [decode_g1_def, bls12381_g1_wire_spec_def, LET_THM,
             bls12381_g1_wire_point_def, bls12381_g1_canonical_def,
             g1_zero_def, bls12381_g1_group_def, sw_group_carrier,
             sw_points_member, sw_on_curve_def, bls12381_base_carrier,
             bls12381_moduli_positive, OPTION_MAP_DEF]) >>
      rw[decode_g1_def, bls12381_g1_wire_spec_def, decode_fq_def,
         LET_THM, bls12381_base_carrier, bls12381_g1_wire_point_def,
         bls12381_g1_canonical_def, OPTION_MAP_DEF] >>
      fs[GREATER_EQ, NOT_LESS_EQUAL, bls12381_base_carrier,
         Q.INST [`n` |-> `64`] bls12381_all_zeros_split] >>
      Cases_on `num_of_be_bytes (TAKE 64 bs) = 0` >>
      Cases_on `num_of_be_bytes (DROP 64 bs) = 0` >>
      fs[GSYM bls12381_base_carrier, bls12381_g1_on_curve_correct]) >>
  simp[decode_g1_def, bls12381_g1_wire_spec_def]
QED

Theorem bls12381_g1_canonical_rep:
  P IN bls12381_g1_group.carrier ==>
  bls12381_g1_rep (bls12381_g1_canonical P) P
Proof
  strip_tac >> Cases_on `P`
  >- simp[bls12381_g1_canonical_def, bls12381_g1_rep_infinity] >>
  rename1 `ECAffine x y IN bls12381_g1_group.carrier` >>
  mp_tac (Q.INST [`P` |-> `ECAffine x y`] bls12381_g1_encode_rep) >>
  fs[bls12381_g1_canonical_def, sw_point_to_projective_def,
     bls12381_fields, GF_eval]
QED

Theorem bls12381_decode_g1_rep:
  decode_g1 bs = SOME p ==>
  ?P. bls12381_g1_wire_spec bs = SOME P /\ bls12381_g1_rep p P
Proof
  rw[bls12381_decode_g1_correct] >>
  Cases_on `bls12381_g1_wire_spec bs` >> fs[] >>
  metis_tac[bls12381_g1_wire_spec_success, bls12381_g1_canonical_rep]
QED

Theorem bls12381_encode_g1_correct:
  bls12381_g1_rep p P ==> encode_g1 p = bls12381_g1_bytes P
Proof
  strip_tac >>
  `g1_to_affine p = bls12381_g1_point_wire P /\
   (g1_is_inf p <=> P = ECInfinity)` by
    metis_tac[bls12381_g1_to_affine_correct, bls12381_g1_is_inf_correct] >>
  Cases_on `P` >>
  asm_simp_tac std_ss
    [encode_g1_def, bls12381_g1_bytes_def,
     bls12381_g1_point_wire_def, encode_fq_def, LET_THM,
     sw_point_distinct]
QED

Theorem bls12381_encode_fq_length:
  n IN bls12381_base_field.carrier ==> LENGTH (encode_fq n) = 64
Proof
  metis_tac[decode_encode_fq, decode_fq_success]
QED

Theorem bls12381_g1_bytes_length:
  P IN bls12381_g1_group.carrier ==> LENGTH (bls12381_g1_bytes P) = 128
Proof
  strip_tac >> Cases_on `P`
  >- simp[bls12381_g1_bytes_def] >>
  rename1 `ECAffine x y IN bls12381_g1_group.carrier` >>
  `x IN bls12381_base_field.carrier /\
   y IN bls12381_base_field.carrier` by
    fs[bls12381_g1_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def] >>
  simp[bls12381_g1_bytes_def, GSYM encode_fq_def,
       bls12381_encode_fq_length]
QED

Definition bls12381_g1_scalar_spec_def:
  bls12381_g1_scalar_spec bs =
    if LENGTH bs <> 160 then NONE
    else OPTION_MAP (\P. (P,num_of_be_bytes (DROP 128 bs)))
      (bls12381_g1_wire_spec (TAKE 128 bs))
End

Definition bls12381_g1_pair_canonical_def:
  bls12381_g1_pair_canonical (P,k) = (bls12381_g1_canonical P,k)
End

Theorem bls12381_decode_g1_scalar_correct:
  decode_g1_scalar bs = OPTION_MAP bls12381_g1_pair_canonical
    (bls12381_g1_scalar_spec bs)
Proof
  rw[decode_g1_scalar_def, bls12381_g1_scalar_spec_def,
     bls12381_decode_g1_correct] >>
  Cases_on `bls12381_g1_wire_spec (TAKE 128 bs)` >>
  simp[bls12381_g1_pair_canonical_def]
QED

Theorem bls12381_g1_scalar_spec_success:
  bls12381_g1_scalar_spec bs = SOME (P,k) <=>
  LENGTH bs = 160 /\
  bls12381_g1_wire_spec (TAKE 128 bs) = SOME P /\
  k = num_of_be_bytes (DROP 128 bs)
Proof
  rw[bls12381_g1_scalar_spec_def] >>
  Cases_on `bls12381_g1_wire_spec (TAKE 128 bs)` >> simp[]
QED

Theorem bls12381_g1_scalar_spec_bound:
  bls12381_g1_scalar_spec bs = SOME (P,k) ==>
  P IN bls12381_g1_group.carrier /\ k < 256 ** 32
Proof
  simp[bls12381_g1_scalar_spec_success] >> strip_tac >>
  conj_tac
  >- fs[bls12381_g1_wire_spec_success] >>
  mp_tac (Q.INST [`bs` |-> `DROP 128 bs`]
    (INST_TYPE [alpha |-> ``:8``] num_of_be_bytes_lt)) >>
  fs[]
QED

(* Sequential fixed-width wire grammar. Unlike the implementation, the
   payloads are mathematical points; no accumulator or reversal is used. *)
Definition bls12381_g1_scalars_spec_def:
  bls12381_g1_scalars_spec bs =
    if bs = [] then SOME []
    else if LENGTH bs < 160 then NONE
    else case bls12381_g1_scalar_spec (TAKE 160 bs) of
      NONE => NONE
    | SOME ps => OPTION_MAP (CONS ps)
        (bls12381_g1_scalars_spec (DROP 160 bs))
Termination
  WF_REL_TAC `measure LENGTH` >> rw[] >> simp[]
End

Theorem bls12381_decode_g1_scalars_acc_correct:
  !acc bs.
  decode_g1_scalars_acc acc bs =
    OPTION_MAP (\ps. REVERSE acc ++ MAP bls12381_g1_pair_canonical ps)
      (bls12381_g1_scalars_spec bs)
Proof
  ho_match_mp_tac decode_g1_scalars_acc_ind >> rpt gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC [decode_g1_scalars_acc_def, bls12381_g1_scalars_spec_def] >>
  Cases_on `bs = []` >> fs[] >>
  Cases_on `LENGTH bs < 160` >> fs[] >>
  Cases_on `bls12381_g1_scalar_spec (TAKE 160 bs)` >>
  fs[bls12381_decode_g1_scalar_correct] >>
  Cases_on `bls12381_g1_scalars_spec (DROP 160 bs)` >>
  fs[REVERSE_APPEND, APPEND_ASSOC]
QED

Theorem bls12381_decode_g1_scalars_correct:
  decode_g1_scalars bs = OPTION_MAP (MAP bls12381_g1_pair_canonical)
    (bls12381_g1_scalars_spec bs)
Proof
  simp[decode_g1_scalars_def, bls12381_decode_g1_scalars_acc_correct] >>
  Cases_on `bls12381_g1_scalars_spec bs` >> simp[]
QED

Theorem bls12381_g1_scalars_spec_valid:
  !bs ps. bls12381_g1_scalars_spec bs = SOME ps ==>
  EVERY (\(P,k). P IN bls12381_g1_group.carrier /\ k < 256 ** 32) ps /\
  LENGTH bs = 160 * LENGTH ps
Proof
  ho_match_mp_tac bls12381_g1_scalars_spec_ind >> gen_tac >> strip_tac >>
  gen_tac >> ONCE_REWRITE_TAC [bls12381_g1_scalars_spec_def] >>
  Cases_on `bs = []` >> fs[] >>
  Cases_on `LENGTH bs < 160` >> fs[] >>
  Cases_on `bls12381_g1_scalar_spec (TAKE 160 bs)` >> fs[] >>
  Cases_on `bls12381_g1_scalars_spec (DROP 160 bs)` >> fs[] >>
  rename1 `bls12381_g1_scalar_spec _ = SOME head` >>
  PairCases_on `head` >>
  drule bls12381_g1_scalar_spec_bound >> fs[MULT_SUC] >> decide_tac
QED

Definition bls12381_g1_msm_sum_def:
  (bls12381_g1_msm_sum [] = ECInfinity) /\
  (bls12381_g1_msm_sum ((P,k)::ps) =
    bls12381_g1_group.op (bls12381_g1_group.exp P k)
      (bls12381_g1_msm_sum ps))
End

Theorem bls12381_g1_all_subgroup_correct:
  !ps. EVERY (\(P,k). P IN bls12381_g1_group.carrier) ps ==>
  (g1_all_in_subgroup (MAP bls12381_g1_pair_canonical ps) <=>
   EVERY (\(P,k). P IN bls12381_g1_subgroup.carrier) ps)
Proof
  Induct >> simp[g1_all_in_subgroup_def] >>
  gen_tac >> PairCases_on `h` >>
  simp[bls12381_g1_pair_canonical_def, g1_all_in_subgroup_def] >>
  strip_tac >>
  metis_tac[bls12381_g1_canonical_rep, bls12381_g1_in_subgroup_correct]
QED

Theorem bls12381_g1_msm_rep:
  !ps. EVERY (\(P,k). P IN bls12381_g1_group.carrier /\
                      P IN bls12381_g1_subgroup.carrier) ps ==>
  bls12381_g1_rep (g1_msm (MAP bls12381_g1_pair_canonical ps))
    (bls12381_g1_msm_sum ps)
Proof
  Induct >> simp[g1_msm_def, bls12381_g1_msm_sum_def,
                  bls12381_g1_zero_rep] >>
  gen_tac >> PairCases_on `h` >>
  simp[bls12381_g1_pair_canonical_def, bls12381_g1_msm_sum_def,
       g1_msm_def] >> strip_tac >>
  `bls12381_g1_rep (g1_mul (bls12381_g1_canonical h0) h1)
     (bls12381_g1_group.exp h0 h1)` by
    metis_tac[bls12381_g1_canonical_rep, bls12381_g1_subgroup_torsion,
              bls12381_g1_mul_exact_rep] >>
  metis_tac[bls12381_g1_add_rep]
QED

Definition bls12381_g1add_spec_def:
  bls12381_g1add_spec input =
    if LENGTH input <> 256 then NONE
    else case bls12381_g1_wire_spec (TAKE 128 input) of
      NONE => NONE
    | SOME P => case bls12381_g1_wire_spec (DROP 128 input) of
        NONE => NONE
      | SOME Q => SOME (bls12381_g1_bytes (bls12381_g1_group.op P Q))
End

Definition bls12381_g1msm_spec_def:
  bls12381_g1msm_spec input =
    if input = [] then NONE
    else if LENGTH input MOD 160 <> 0 then NONE
    else case bls12381_g1_scalars_spec input of
      NONE => NONE
    | SOME ps => if EVERY (\(P,k). P IN bls12381_g1_subgroup.carrier) ps
        then SOME (bls12381_g1_bytes (bls12381_g1_msm_sum ps))
        else NONE
End

Theorem bls12381_g1add_correct:
  bls_g1add input = bls12381_g1add_spec input
Proof
  rw[bls_g1add_def, bls12381_g1add_spec_def,
     bls12381_decode_g1_correct] >>
  Cases_on `bls12381_g1_wire_spec (TAKE 128 input)` >> fs[] >>
  Cases_on `bls12381_g1_wire_spec (DROP 128 input)` >> fs[] >>
  `bls12381_g1_rep (bls12381_g1_canonical x) x /\
   bls12381_g1_rep (bls12381_g1_canonical x') x'` by
    metis_tac[bls12381_g1_wire_spec_success, bls12381_g1_canonical_rep] >>
  metis_tac[bls12381_g1_add_rep, bls12381_encode_g1_correct]
QED

Theorem bls12381_g1msm_correct:
  bls_g1msm input = bls12381_g1msm_spec input
Proof
  rw[bls_g1msm_def, bls12381_g1msm_spec_def,
     bls12381_decode_g1_scalars_correct] >>
  Cases_on `bls12381_g1_scalars_spec input` >> fs[] >>
  `EVERY (\(P,k). P IN bls12381_g1_group.carrier) x` by
   (drule bls12381_g1_scalars_spec_valid >>
    simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  asm_simp_tac std_ss [bls12381_g1_all_subgroup_correct] >>
  Cases_on `EVERY (\(P,k). P IN bls12381_g1_subgroup.carrier) x` >> fs[] >>
  `EVERY (\(P,k). P IN bls12381_g1_group.carrier /\
                     P IN bls12381_g1_subgroup.carrier) x` by
   (fs[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  fs[combinTheory.o_DEF] >>
  metis_tac[bls12381_g1_msm_rep, bls12381_encode_g1_correct]
QED

Theorem bls12381_g1add_rejection:
  bls_g1add input = NONE <=>
  LENGTH input <> 256 \/
  bls12381_g1_wire_spec (TAKE 128 input) = NONE \/
  bls12381_g1_wire_spec (DROP 128 input) = NONE
Proof
  Cases_on `bls12381_g1_wire_spec (TAKE 128 input)` >>
  Cases_on `bls12381_g1_wire_spec (DROP 128 input)` >>
  rw[bls12381_g1add_correct, bls12381_g1add_spec_def, AllCaseEqs()]
QED

Theorem bls12381_g1msm_rejection:
  bls_g1msm input = NONE <=>
  input = [] \/ LENGTH input MOD 160 <> 0 \/
  bls12381_g1_scalars_spec input = NONE \/
  (?ps. bls12381_g1_scalars_spec input = SOME ps /\
        ~EVERY (\(P,k). P IN bls12381_g1_subgroup.carrier) ps)
Proof
  Cases_on `bls12381_g1_scalars_spec input` >>
  rw[bls12381_g1msm_correct, bls12381_g1msm_spec_def, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem bls12381_encode_fq_number[local]:
  num_of_be_bytes (encode_fq n) = n
Proof
  simp[encode_fq_def]
QED

Theorem bls12381_g1_wire_bytes_roundtrip:
  P IN bls12381_g1_group.carrier ==>
  bls12381_g1_wire_spec (bls12381_g1_bytes P) = SOME P
Proof
  strip_tac >>
  `bls12381_g1_wire_point (bls12381_g1_point_wire P) = P` by
    metis_tac[bls12381_g1_wire_roundtrip] >>
  Cases_on `P`
  >- EVAL_TAC >>
  rename1 `ECAffine x y IN bls12381_g1_group.carrier` >>
  `x IN bls12381_base_field.carrier /\
   y IN bls12381_base_field.carrier` by
    fs[bls12381_g1_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def] >>
  `LENGTH (encode_fq x) = 64 /\ LENGTH (encode_fq y) = 64` by
    metis_tac[bls12381_encode_fq_length] >>
  fs[bls12381_g1_point_wire_def] >>
  asm_simp_tac (srw_ss())
    [bls12381_g1_bytes_def, GSYM encode_fq_def,
     bls12381_g1_wire_spec_def, LET_THM, LENGTH_APPEND,
     TAKE_APPEND, DROP_APPEND, TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG,
     APPEND_NIL, bls12381_encode_fq_number]
QED

Theorem bls12381_g1_scalar_all_256bit:
  P IN bls12381_g1_group.carrier /\ k < 256 ** 32 ==>
  bls12381_g1_scalar_spec
    (bls12381_g1_bytes P ++ PAD_LEFT 0w 32 (num_to_be_bytes k)) =
  SOME (P,k)
Proof
  strip_tac >>
  `LENGTH (bls12381_g1_bytes P) = 128 /\
   LENGTH (PAD_LEFT 0w 32 (num_to_be_bytes k)) = 32` by
    metis_tac[bls12381_g1_bytes_length, padded_be_bytes_length] >>
  asm_simp_tac (srw_ss())
    [bls12381_g1_scalar_spec_def, LENGTH_APPEND, TAKE_APPEND,
     DROP_APPEND, TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG,
     APPEND_NIL, bls12381_g1_wire_bytes_roundtrip,
     num_of_be_bytes_padded_roundtrip, OPTION_MAP_DEF]
QED

Theorem bls12381_g1_msm_general_rep:
  !xs ys.
  LIST_REL (\(p,k) (P,s).
    bls12381_g1_rep p P /\ k = s /\
    P IN bls12381_g1_subgroup.carrier) xs ys ==>
  bls12381_g1_rep (g1_msm xs) (bls12381_g1_msm_sum ys)
Proof
  Induct >> rpt gen_tac >> Cases_on `ys` >>
  simp[LIST_REL_def, g1_msm_def, bls12381_g1_msm_sum_def,
       bls12381_g1_zero_rep] >>
  PairCases_on `h` >> PairCases_on `h'` >>
  simp[bls12381_g1_msm_sum_def, g1_msm_def] >> strip_tac >>
  `h'0 IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_rep_member] >>
  `bls12381_g1_rep (g1_mul (h0,h1,h2) h3)
     (bls12381_g1_group.exp h'0 h'1)` by
    metis_tac[bls12381_g1_mul_exact_rep, bls12381_g1_subgroup_torsion] >>
  metis_tac[bls12381_g1_add_rep]
QED

Theorem bls12381_encode_fq_zero[local]:
  encode_fq 0 = REPLICATE 64 0w
Proof
  EVAL_TAC
QED

Theorem bls12381_g1_bytes_wire_point[local]:
  bls12381_g1_bytes (bls12381_g1_wire_point (x,y)) =
  encode_fq x ++ encode_fq y
Proof
  Cases_on `x = 0` >> Cases_on `y = 0` >>
  simp[bls12381_g1_wire_point_def, bls12381_g1_bytes_def,
       GSYM encode_fq_def, bls12381_encode_fq_zero] >> EVAL_TAC
QED

Theorem bls12381_g1_bytes_wire_inverse:
  bls12381_g1_wire_spec bs = SOME P ==> bls12381_g1_bytes P = bs
Proof
  simp[bls12381_g1_wire_spec_success] >> strip_tac >>
  `decode_fq (TAKE 64 bs) =
     SOME (num_of_be_bytes (TAKE 64 bs)) /\
   decode_fq (DROP 64 bs) =
     SOME (num_of_be_bytes (DROP 64 bs))` by
    fs[decode_fq_success] >>
  `encode_fq (num_of_be_bytes (TAKE 64 bs)) = TAKE 64 bs /\
   encode_fq (num_of_be_bytes (DROP 64 bs)) = DROP 64 bs` by
    metis_tac[encode_decode_fq] >>
  fs[bls12381_g1_bytes_wire_point, TAKE_DROP]
QED

Theorem bls12381_g1_bytes_injective:
  P IN bls12381_g1_group.carrier /\ Q IN bls12381_g1_group.carrier ==>
  (bls12381_g1_bytes P = bls12381_g1_bytes Q <=> P = Q)
Proof
  metis_tac[bls12381_g1_wire_bytes_roundtrip, SOME_11]
QED

Theorem bls12381_g1_wire_spec_canonical:
  bls12381_g1_wire_spec bs = SOME P <=>
  P IN bls12381_g1_group.carrier /\ bs = bls12381_g1_bytes P
Proof
  metis_tac[bls12381_g1_wire_spec_success,
            bls12381_g1_bytes_wire_inverse, bls12381_g1_wire_bytes_roundtrip]
QED
