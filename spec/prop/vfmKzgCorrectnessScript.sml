(* EIP-4844 point-evaluation input, output and EVM wrapper correctness.
   precompile_point_eval_math_contract checks 192-byte length before the
   50000 gas charge and gives exact success/KZGProofError effects against
   the independent public opening equation. The concrete Miller-image
   theorem discharges the refinement premise of the conditional helpers.
   point_eval_output_prescribed identifies the 4096/modulus output;
   kzg_point_eval_math_honest_setup proves honest-opening completeness.
   Neither acceptance nor completeness claims knowledge or binding. *)

Theory vfmKzgCorrectness
Ancestors
  vfmCryptoContract vfmKzgHashCorrectness kzgVerificationCorrectness
  kzgHonestOpening
  vfmExecution vfmConstants cryptoHashInterface
  bls12381FieldCorrectness bls12381CompressedCorrectness
  namedPrimes list rich_list arithmetic words

(* Independent EIP-4844 wire predicate.  The hash is over the original
   commitment bytes, not a decoded/re-encoded curve point.  The opening
   predicate states the public equation, not polynomial knowledge/binding. *)
Definition kzg_point_eval_valid_def:
  kzg_point_eval_valid math_pairing input <=>
    LENGTH input = 192 /\
    TAKE 32 input = kzg_versioned_hash_spec (TAKE 48 (DROP 96 input)) /\
    kzg_bls_encoded_opening math_pairing (TAKE 48 (DROP 96 input))
      (num_of_be_bytes (TAKE 32 (DROP 32 input)))
      (num_of_be_bytes (TAKE 32 (DROP 64 input)))
      (TAKE 48 (DROP 144 input))
End

Definition kzg_point_eval_output_def:
  kzg_point_eval_output =
    PAD_LEFT 0w 32 (num_to_be_bytes 4096) ++
    PAD_LEFT 0w 32 (num_to_be_bytes bls12381_n)
End

Theorem point_eval_output_prescribed:
  point_eval_output = kzg_point_eval_output
Proof
  simp[point_eval_output_def, kzg_point_eval_output_def, bls12381_n_def]
QED

(* This predicate is explicitly operational: it is NOT the independent
   specification.  It exposes the actual verifier only for intermediate
   wrapper proofs; the conditional transport below removes it. *)
Definition kzg_point_eval_operational_valid_def:
  kzg_point_eval_operational_valid input <=>
    TAKE 32 input = kzg_versioned_hash_spec (TAKE 48 (DROP 96 input)) /\
    num_of_be_bytes (TAKE 32 (DROP 32 input)) < bls12381_n /\
    num_of_be_bytes (TAKE 32 (DROP 64 input)) < bls12381_n /\
    ?commitment proof.
      g1_decompress (TAKE 48 (DROP 96 input)) = SOME commitment /\
      g1_decompress (TAKE 48 (DROP 144 input)) = SOME proof /\
      verify_kzg_proof commitment
        (num_of_be_bytes (TAKE 32 (DROP 32 input)))
        (num_of_be_bytes (TAKE 32 (DROP 64 input))) proof
End

Theorem precompile_point_eval_wrong_length:
  st.contexts = (ctxt,rb)::rest /\
  LENGTH (buffer_to_list ctxt.msgParams.data) <> 192 ==>
  precompile_point_eval st = (INR (SOME KZGProofError),st)
Proof
  rw[precompile_point_eval_def, get_call_data_def, bind_def,
     ignore_bind_def, get_current_context_def, return_def, fail_def]
QED

Theorem precompile_point_eval_insufficient_gas:
  st.contexts = (ctxt,rb)::rest /\
  LENGTH (buffer_to_list ctxt.msgParams.data) = 192 /\
  ctxt.msgParams.gasLimit < ctxt.gasUsed + 50000 ==>
  precompile_point_eval st = (INR (SOME OutOfGas),st)
Proof
  rw[precompile_point_eval_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def]
QED

Theorem precompile_point_eval_operational_paid_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  LENGTH input = 192 /\
  ctxt.gasUsed + 50000 <= ctxt.msgParams.gasLimit ==>
  precompile_point_eval st =
    if kzg_point_eval_operational_valid input then
      (INR NONE, st with contexts :=
        ((ctxt with <| gasUsed := ctxt.gasUsed + 50000;
                       returnData := kzg_point_eval_output |>),rb)::rest)
    else
      (INR (SOME KZGProofError), st with contexts :=
        ((ctxt with gasUsed := ctxt.gasUsed + 50000),rb)::rest)
Proof
  strip_tac >>
  simp[precompile_point_eval_def,
     point_eval_output_prescribed, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def, DROP_DROP, bls12381_moduli,
     vfmConstantsTheory.versioned_hash_version_kzg_def,
     kzg_versioned_hash_interface] >>
  Cases_on `TAKE 32 input =
    kzg_versioned_hash_spec (TAKE 48 (DROP 96 input))` >>
  Cases_on `num_of_be_bytes (TAKE 32 (DROP 32 input)) < bls12381_n /\
    num_of_be_bytes (TAKE 32 (DROP 64 input)) < bls12381_n` >>
  Cases_on `g1_decompress (TAKE 48 (DROP 96 input))` >>
  Cases_on `g1_decompress (TAKE 48 (DROP 144 input))` >>
  fs[kzg_point_eval_operational_valid_def, bind_def, ignore_bind_def,
     get_current_context_def, return_def, assert_def, fail_def,
     set_current_context_def, finish_def] >>
  rpt CASE_TAC >> simp[]
QED

(* Length is a genuine preflight, before the gas-first reusable schema.
   Consequently even a gas-zero wrong-length call is uncharged KZGProofError. *)
Theorem precompile_point_eval_operational_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input ==>
  precompile_point_eval st =
    if LENGTH input <> 192 then (INR (SOME KZGProofError),st)
    else crypto_precompile_effect 50000
      (if kzg_point_eval_operational_valid input
       then INL (SOME kzg_point_eval_output) else INR KZGProofError)
      st ctxt rb rest
Proof
  strip_tac >> Cases_on `LENGTH input = 192`
  >- (Cases_on `ctxt.gasUsed + 50000 <= ctxt.msgParams.gasLimit`
      >- (drule_all precompile_point_eval_operational_paid_contract >>
          Cases_on `kzg_point_eval_operational_valid input` >>
          simp[crypto_precompile_effect_def]) >>
      `ctxt.msgParams.gasLimit < ctxt.gasUsed + 50000` by decide_tac >>
      simp[crypto_precompile_effect_def] >>
      metis_tac[precompile_point_eval_insufficient_gas]) >>
  simp[] >> metis_tac[precompile_point_eval_wrong_length]
QED

Theorem dispatch_point_eval:
  dispatch_precompiles (0xaw:address) = precompile_point_eval
Proof
  simp[dispatch_precompiles_def, wordsTheory.dimword_def,
       fcpLib.INDEX_CONV ``dimindex(:160)``]
QED

Theorem kzg_point_eval_valid_decode:
  kzg_point_eval_valid math_pairing input <=>
  LENGTH input = 192 /\
  TAKE 32 input = kzg_versioned_hash_spec (TAKE 48 (DROP 96 input)) /\
  ?commitment proof commitment_point proof_point.
    g1_decompress (TAKE 48 (DROP 96 input)) = SOME commitment /\
    bls12381_g1_rep commitment commitment_point /\
    g1_decompress (TAKE 48 (DROP 144 input)) = SOME proof /\
    bls12381_g1_rep proof proof_point /\
    kzg_bls_opening math_pairing commitment_point
      (num_of_be_bytes (TAKE 32 (DROP 32 input)))
      (num_of_be_bytes (TAKE 32 (DROP 64 input))) proof_point
Proof
  simp[kzg_point_eval_valid_def, kzg_bls_encoded_opening_decode]
QED

Theorem kzg_point_eval_scalar_hash_correspondence:
  LENGTH input = 192 ==>
  ((num_of_be_bytes (TAKE 32 (DROP 32 input)) < bls12381n /\
    num_of_be_bytes (TAKE 32 (DROP 32 (DROP 32 input))) < bls12381n /\
    TAKE 32 input =
      vfmConstants$versioned_hash_version_kzg :: DROP 1
        (word_to_bytes
          (SHA_256_bytes (TAKE 48 (DROP 32 (DROP 32 (DROP 32 input))))) T))
   <=>
   (num_of_be_bytes (TAKE 32 (DROP 32 input)) < bls12381_n /\
    num_of_be_bytes (TAKE 32 (DROP 64 input)) < bls12381_n /\
    TAKE 32 input = kzg_versioned_hash_spec (TAKE 48 (DROP 96 input))))
Proof
  simp[DROP_DROP, bls12381_moduli,
       vfmConstantsTheory.versioned_hash_version_kzg_def,
       kzg_versioned_hash_interface]
QED

(* Byte-facing composition interface. Its fixed independent-model instance
   is proved below from the actual universal raw Miller image theorem;
   no bilinearity or polynomial-knowledge assertion is used here. *)
Definition kzg_verifier_public_equation_refinement_def:
  kzg_verifier_public_equation_refinement math_pairing <=>
  !commitment_bytes proof_bytes commitment proof commitment_point proof_point z y.
    g1_decompress commitment_bytes = SOME commitment /\
    bls12381_g1_rep commitment commitment_point /\
    g1_decompress proof_bytes = SOME proof /\
    bls12381_g1_rep proof proof_point /\
    z < bls12381_n /\ y < bls12381_n ==>
    (verify_kzg_proof commitment z y proof <=>
     kzg_bls_public_equation bls12381_pairing_target math_pairing
       commitment_point z y proof_point)
End

Theorem kzg_encoded_opening_conditional_refinement:
  kzg_verifier_public_equation_refinement math_pairing ==>
  (kzg_bls_encoded_opening math_pairing commitment_bytes z y proof_bytes <=>
   z < bls12381_n /\ y < bls12381_n /\
   ?commitment proof.
     g1_decompress commitment_bytes = SOME commitment /\
     g1_decompress proof_bytes = SOME proof /\
     verify_kzg_proof commitment z y proof)
Proof
  strip_tac >>
  REWRITE_TAC[kzg_bls_encoded_opening_decode] >> eq_tac
  >- (strip_tac >> fs[kzg_bls_opening_def] >>
      qpat_x_assum `kzg_verifier_public_equation_refinement _`
        (mp_tac o
         REWRITE_RULE[kzg_verifier_public_equation_refinement_def]) >>
      disch_then (qspecl_then
        [`commitment_bytes`,`proof_bytes`,`commitment`,`proof`,
         `commitment_point`,`proof_point`,`z`,`y`] mp_tac) >> simp[]) >>
  strip_tac >>
  qpat_assum `g1_decompress commitment_bytes = SOME commitment`
    (mp_tac o MATCH_MP bls_g1_decompress_sound) >>
  disch_then (qx_choose_then `commitment_point` strip_assume_tac) >>
  qpat_assum `g1_decompress proof_bytes = SOME proof`
    (mp_tac o MATCH_MP bls_g1_decompress_sound) >>
  disch_then (qx_choose_then `proof_point` strip_assume_tac) >>
  qexistsl_tac [`commitment`,`proof`,`commitment_point`,`proof_point`] >>
  asm_rewrite_tac[kzg_bls_opening_def] >>
  `commitment_point IN bls12381_g1_subgroup.carrier /\
   proof_point IN bls12381_g1_subgroup.carrier`
    by metis_tac[bls_compressed_point_subgroup] >>
  asm_rewrite_tac[] >>
  qpat_x_assum `kzg_verifier_public_equation_refinement _`
    (mp_tac o REWRITE_RULE[kzg_verifier_public_equation_refinement_def]) >>
  disch_then (qspecl_then
    [`commitment_bytes`,`proof_bytes`,`commitment`,`proof`,
     `commitment_point`,`proof_point`,`z`,`y`] mp_tac) >> simp[]
QED

Theorem kzg_point_eval_conditional_refinement:
  kzg_verifier_public_equation_refinement math_pairing ==>
  (kzg_point_eval_valid math_pairing input <=>
   LENGTH input = 192 /\ kzg_point_eval_operational_valid input)
Proof
  strip_tac >>
  simp[kzg_point_eval_valid_def, kzg_point_eval_operational_valid_def,
       kzg_encoded_opening_conditional_refinement]
QED

(* Reusable mathematical state contract. The fixed-model theorem below
   discharges its refinement premise using the actual Miller development,
   retaining the length preflight and gas/error ordering unchanged. *)
Theorem precompile_point_eval_conditional_math_contract:
  kzg_verifier_public_equation_refinement math_pairing /\
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input ==>
  precompile_point_eval st =
    if LENGTH input <> 192 then (INR (SOME KZGProofError),st)
    else crypto_precompile_effect 50000
      (if kzg_point_eval_valid math_pairing input
       then INL (SOME kzg_point_eval_output) else INR KZGProofError)
      st ctxt rb rest
Proof
  strip_tac >>
  drule_all precompile_point_eval_operational_contract >>
  Cases_on `LENGTH input = 192` >>
  simp[kzg_point_eval_conditional_refinement]
QED

Theorem dispatch_point_eval_conditional_math_contract:
  kzg_verifier_public_equation_refinement math_pairing /\
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input ==>
  dispatch_precompiles (0xaw:address) st =
    if LENGTH input <> 192 then (INR (SOME KZGProofError),st)
    else crypto_precompile_effect 50000
      (if kzg_point_eval_valid math_pairing input
       then INL (SOME kzg_point_eval_output) else INR KZGProofError)
      st ctxt rb rest
Proof
  strip_tac >>
  drule_all precompile_point_eval_conditional_math_contract >>
  simp[dispatch_point_eval]
QED

Theorem kzg_point_eval_output_width:
  LENGTH kzg_point_eval_output = 64
Proof
  simp[kzg_point_eval_output_def, bls12381_n_def] >> EVAL_TAC
QED

Theorem precompile_point_eval_operational_paid_rejected:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  LENGTH input = 192 /\
  ctxt.gasUsed + 50000 <= ctxt.msgParams.gasLimit /\
  ~kzg_point_eval_operational_valid input ==>
  precompile_point_eval st =
    (INR (SOME KZGProofError), st with contexts :=
      ((ctxt with gasUsed := ctxt.gasUsed + 50000),rb)::rest)
Proof
  strip_tac >>
  drule_all precompile_point_eval_operational_paid_contract >> simp[]
QED

(* Exhaustive paid invalid classes: original-byte hash, either scalar,
   either compressed codec, or the actual verifier after both decode.
   The gas failure branch is separate and leaves the entire state intact. *)
Theorem precompile_point_eval_operational_paid_invalid_cases:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  LENGTH input = 192 /\
  ctxt.gasUsed + 50000 <= ctxt.msgParams.gasLimit /\
  (TAKE 32 input <> kzg_versioned_hash_spec (TAKE 48 (DROP 96 input)) \/
   bls12381_n <= num_of_be_bytes (TAKE 32 (DROP 32 input)) \/
   bls12381_n <= num_of_be_bytes (TAKE 32 (DROP 64 input)) \/
   g1_decompress (TAKE 48 (DROP 96 input)) = NONE \/
   g1_decompress (TAKE 48 (DROP 144 input)) = NONE \/
   (?commitment proof.
      g1_decompress (TAKE 48 (DROP 96 input)) = SOME commitment /\
      g1_decompress (TAKE 48 (DROP 144 input)) = SOME proof /\
      ~verify_kzg_proof commitment
        (num_of_be_bytes (TAKE 32 (DROP 32 input)))
        (num_of_be_bytes (TAKE 32 (DROP 64 input))) proof)) ==>
  precompile_point_eval st =
    (INR (SOME KZGProofError), st with contexts :=
      ((ctxt with gasUsed := ctxt.gasUsed + 50000),rb)::rest)
Proof
  strip_tac >>
  `~kzg_point_eval_operational_valid input` by
    (fs[kzg_point_eval_operational_valid_def] >>
     metis_tac[NOT_LESS, optionTheory.NOT_SOME_NONE, optionTheory.SOME_11]) >>
  drule_all precompile_point_eval_operational_paid_rejected >> simp[]
QED

Theorem precompile_point_eval_conditional_math_success:
  kzg_verifier_public_equation_refinement math_pairing /\
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + 50000 <= ctxt.msgParams.gasLimit /\
  kzg_point_eval_valid math_pairing input ==>
  precompile_point_eval st =
    (INR NONE, st with contexts :=
      ((ctxt with <| gasUsed := ctxt.gasUsed + 50000;
                     returnData := kzg_point_eval_output |>),rb)::rest)
Proof
  strip_tac >>
  `LENGTH input = 192` by fs[kzg_point_eval_valid_def] >>
  drule_all precompile_point_eval_conditional_math_contract >>
  simp[crypto_precompile_effect_def]
QED

Theorem precompile_point_eval_conditional_math_rejected:
  kzg_verifier_public_equation_refinement math_pairing /\
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  LENGTH input = 192 /\
  ctxt.gasUsed + 50000 <= ctxt.msgParams.gasLimit /\
  ~kzg_point_eval_valid math_pairing input ==>
  precompile_point_eval st =
    (INR (SOME KZGProofError), st with contexts :=
      ((ctxt with gasUsed := ctxt.gasUsed + 50000),rb)::rest)
Proof
  strip_tac >>
  drule_all precompile_point_eval_conditional_math_contract >>
  simp[crypto_precompile_effect_def]
QED

Theorem precompile_point_eval_empty_contexts:
  st.contexts = [] ==>
  precompile_point_eval st = (INR (SOME Impossible),st)
Proof
  rw[precompile_point_eval_def, get_call_data_def, bind_def,
     ignore_bind_def, get_current_context_def, fail_def]
QED

(* Derive the byte-facing refinement from a universal raw-representative
   Miller image, not from an assumed executable-verifier equivalence. *)
Theorem kzg_verifier_math_refinement_from_miller_image:
  kzg_bls_miller_image_refinement ==>
  kzg_verifier_public_equation_refinement bls12381_math_pair
Proof
  strip_tac >>
  REWRITE_TAC[kzg_verifier_public_equation_refinement_def] >>
  rpt strip_tac >>
  `bls_g1_compressed_relation commitment_bytes commitment_point /\
   bls_g1_compressed_relation proof_bytes proof_point`
    by metis_tac[bls_g1_decompress_correct] >>
  metis_tac[bls_compressed_point_subgroup,
            kzg_verify_math_equation_from_miller_image]
QED

Definition kzg_point_eval_math_valid_def:
  kzg_point_eval_math_valid = kzg_point_eval_valid bls12381_math_pair
End

Theorem kzg_point_eval_math_valid_from_miller_image:
  kzg_bls_miller_image_refinement ==>
  (kzg_point_eval_math_valid input <=>
   LENGTH input = 192 /\ kzg_point_eval_operational_valid input)
Proof
  simp[kzg_point_eval_math_valid_def] >>
  metis_tac[kzg_verifier_math_refinement_from_miller_image,
            kzg_point_eval_conditional_refinement]
QED

Theorem precompile_point_eval_math_contract_from_miller_image:
  kzg_bls_miller_image_refinement /\
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input ==>
  precompile_point_eval st =
    if LENGTH input <> 192 then (INR (SOME KZGProofError),st)
    else crypto_precompile_effect 50000
      (if kzg_point_eval_math_valid input
       then INL (SOME kzg_point_eval_output) else INR KZGProofError)
      st ctxt rb rest
Proof
  simp[kzg_point_eval_math_valid_def] >>
  metis_tac[kzg_verifier_math_refinement_from_miller_image,
            precompile_point_eval_conditional_math_contract]
QED

Theorem precompile_point_eval_math_success_from_miller_image:
  kzg_bls_miller_image_refinement /\
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + 50000 <= ctxt.msgParams.gasLimit /\
  kzg_point_eval_math_valid input ==>
  precompile_point_eval st =
    (INR NONE, st with contexts :=
      ((ctxt with <| gasUsed := ctxt.gasUsed + 50000;
                     returnData := kzg_point_eval_output |>),rb)::rest)
Proof
  strip_tac >>
  `kzg_verifier_public_equation_refinement bls12381_math_pair`
    by metis_tac[kzg_verifier_math_refinement_from_miller_image] >>
  `kzg_point_eval_valid bls12381_math_pair input`
    by fs[kzg_point_eval_math_valid_def] >>
  irule (Q.INST [`math_pairing` |-> `bls12381_math_pair`,
                 `input` |-> `input`]
    precompile_point_eval_conditional_math_success) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem precompile_point_eval_math_rejected_from_miller_image:
  kzg_bls_miller_image_refinement /\
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  LENGTH input = 192 /\
  ctxt.gasUsed + 50000 <= ctxt.msgParams.gasLimit /\
  ~kzg_point_eval_math_valid input ==>
  precompile_point_eval st =
    (INR (SOME KZGProofError), st with contexts :=
      ((ctxt with gasUsed := ctxt.gasUsed + 50000),rb)::rest)
Proof
  strip_tac >>
  `kzg_verifier_public_equation_refinement bls12381_math_pair`
    by metis_tac[kzg_verifier_math_refinement_from_miller_image] >>
  `~kzg_point_eval_valid bls12381_math_pair input`
    by fs[kzg_point_eval_math_valid_def] >>
  irule (Q.INST [`math_pairing` |-> `bls12381_math_pair`,
                 `input` |-> `input`]
    precompile_point_eval_conditional_math_rejected) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

(* Codec rejection includes bad compression, out-of-field coordinates,
   off-curve points and failure of the actual subgroup guard. These facts
   retain the supplied commitment bytes, including their sign and hash. *)
Theorem kzg_point_eval_math_invalid_cases:
  (LENGTH input <> 192 \/
   TAKE 32 input <> kzg_versioned_hash_spec (TAKE 48 (DROP 96 input)) \/
   bls12381_n <= num_of_be_bytes (TAKE 32 (DROP 32 input)) \/
   bls12381_n <= num_of_be_bytes (TAKE 32 (DROP 64 input)) \/
   g1_decompress (TAKE 48 (DROP 96 input)) = NONE \/
   g1_decompress (TAKE 48 (DROP 144 input)) = NONE \/
   ~(?C. bls_g1_compressed_relation (TAKE 48 (DROP 96 input)) C) \/
   ~(?P. bls_g1_compressed_relation (TAKE 48 (DROP 144 input)) P) \/
   (?C P.
      bls_g1_compressed_relation (TAKE 48 (DROP 96 input)) C /\
      bls_g1_compressed_relation (TAKE 48 (DROP 144 input)) P /\
      ~kzg_bls_public_equation bls12381_pairing_target bls12381_math_pair C
        (num_of_be_bytes (TAKE 32 (DROP 32 input)))
        (num_of_be_bytes (TAKE 32 (DROP 64 input))) P)) ==>
  ~kzg_point_eval_math_valid input
Proof
  REWRITE_TAC[kzg_point_eval_math_valid_def, kzg_point_eval_valid_def,
              kzg_bls_encoded_opening_def, kzg_bls_opening_def] >>
  metis_tac[bls_g1_decompress_correct, bls_compressed_relation_unique,
            optionTheory.NOT_SOME_NONE, NOT_LESS]
QED

(* Closed fixed-model public contracts. The refinement premise in the
   reusable helpers is discharged, not exposed to precompile/CALL callers. *)
Theorem kzg_verifier_math_refinement =
  MATCH_MP kzg_verifier_math_refinement_from_miller_image
    kzg_bls_miller_image_refinement_proved;

Theorem kzg_bls_math_encoded_opening_correct =
  REWRITE_RULE [GSYM kzg_bls_math_encoded_opening_def]
    (MATCH_MP
      (Q.INST [`math_pairing` |-> `bls12381_math_pair`]
        kzg_encoded_opening_conditional_refinement)
      kzg_verifier_math_refinement);

Theorem kzg_point_eval_math_valid_correct =
  MATCH_MP kzg_point_eval_math_valid_from_miller_image
    kzg_bls_miller_image_refinement_proved;

Theorem precompile_point_eval_math_contract =
  REWRITE_RULE [kzg_bls_miller_image_refinement_proved]
    precompile_point_eval_math_contract_from_miller_image;

Theorem dispatch_point_eval_math_contract =
  REWRITE_RULE [GSYM dispatch_point_eval]
    precompile_point_eval_math_contract;

Theorem precompile_point_eval_math_success =
  REWRITE_RULE [kzg_bls_miller_image_refinement_proved]
    precompile_point_eval_math_success_from_miller_image;

Theorem precompile_point_eval_math_rejected =
  REWRITE_RULE [kzg_bls_miller_image_refinement_proved]
    precompile_point_eval_math_rejected_from_miller_image;

(* Honest completeness for the selected setup and every supplied encoding.
   The hash remains over the original commitment bytes. Scalar y's range is
   derived from polynomial evaluation, not assumed by the caller. This is
   neither binding nor an acceptance-to-polynomial-knowledge statement. *)
Theorem kzg_point_eval_math_honest_setup:
  ?tau. tau < bls12381_n /\ kzg_setup_point = kzg_bls_g2_scalar tau /\
    !coeffs z input.
      Poly (GF bls12381_n) coeffs /\ z < bls12381_n /\
      LENGTH input = 192 /\
      TAKE 32 input = kzg_versioned_hash_spec (TAKE 48 (DROP 96 input)) /\
      num_of_be_bytes (TAKE 32 (DROP 32 input)) = z /\
      num_of_be_bytes (TAKE 32 (DROP 64 input)) =
        poly_eval (GF bls12381_n) coeffs z /\
      bls_g1_compressed_relation (TAKE 48 (DROP 96 input))
        (kzg_bls_g1_scalar (poly_eval (GF bls12381_n) coeffs tau)) /\
      bls_g1_compressed_relation (TAKE 48 (DROP 144 input))
        (kzg_bls_g1_scalar
          (poly_eval (GF bls12381_n)
            (kzg_quotient (GF bls12381_n) coeffs z) tau)) ==>
      kzg_point_eval_math_valid input /\
      !st ctxt rb rest.
        st.contexts = (ctxt,rb)::rest /\
        buffer_to_list ctxt.msgParams.data = input /\
        ctxt.gasUsed + 50000 <= ctxt.msgParams.gasLimit ==>
        precompile_point_eval st =
          (INR NONE, st with contexts :=
            ((ctxt with <|gasUsed := ctxt.gasUsed + 50000;
                          returnData := kzg_point_eval_output|>),rb)::rest)
Proof
  mp_tac kzg_bls_math_honest_setup >>
  disch_then (qx_choose_then `tau` strip_assume_tac) >>
  qexists_tac `tau` >> asm_rewrite_tac[] >>
  rpt gen_tac >> strip_tac >>
  `kzg_bls_math_opening
    (kzg_bls_g1_scalar (poly_eval (GF bls12381_n) coeffs tau))
    z (poly_eval (GF bls12381_n) coeffs z)
    (kzg_bls_g1_scalar
      (poly_eval (GF bls12381_n)
        (kzg_quotient (GF bls12381_n) coeffs z) tau))`
    by metis_tac[] >>
  `kzg_point_eval_math_valid input` by
    (REWRITE_TAC[kzg_point_eval_math_valid_def, kzg_point_eval_valid_def,
                 kzg_bls_encoded_opening_def] >>
     asm_rewrite_tac[] >>
     qexistsl_tac
       [`kzg_bls_g1_scalar (poly_eval (GF bls12381_n) coeffs tau)`,
        `kzg_bls_g1_scalar
          (poly_eval (GF bls12381_n)
            (kzg_quotient (GF bls12381_n) coeffs z) tau)`] >>
     asm_rewrite_tac[GSYM kzg_bls_math_opening_def]) >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  irule (Q.INST [`input` |-> `input`] precompile_point_eval_math_success) >>
  asm_rewrite_tac[] >> metis_tac[]
QED
