(* Exact point-evaluation precompile CALL behavior at address 10.
   step_kzg_success_exact and SPEC_Call_kzg return the prescribed 64-byte
   4096 || r output for mathematically valid input and 50000 forwarded gas.
   step_kzg_wrong_length_exact, step_kzg_rejected_exact and
   step_kzg_outofgas_exact distinguish length, mathematical rejection and
   gas errors with exceptional settlement. Closed rules discharge the Miller
   refinement premise; validity is the public pairing equation and encoding
   checks, not a binding, security or honest-polynomial claim. *)

Theory vfmKzgCall
Ancestors
  vfmProg vfmCryptoCall vfmCryptoDispatch vfmKzgCorrectness
  kzgVerificationCorrectness
  vfmExecution vfmExecutionProp vfmContext vfmConstants
  vfmWfState set_sep pred_set pair list
Libs
  vfmCryptoCallLib

(* KZG false equations are exceptional exits, unlike ECDSA false results.
   Instantiate the shared exceptional CALL settlement with KZGProofError
   itself, rather than pretending that the primitive raises OutOfGas.
   The shared rule retains flag zero, empty return data, full forwarded burn,
   rollback of the callee/value transfer, and access/delegation preparation. *)
Theorem step_precompile_kzg_error_exact =
  PURE_REWRITE_RULE [REFL_CLAUSE, OR_CLAUSES, AND_CLAUSES]
    (Q.INST [`err` |-> `KZGProofError`] step_precompile_exception_exact);

Theorem SPEC_Call_precompile_kzg_error =
  PURE_REWRITE_RULE [REFL_CLAUSE, OR_CLAUSES, IMP_CLAUSES]
    (Q.INST [`err` |-> `KZGProofError`] SPEC_Call_precompile_exception);

Theorem witness_precompile_kzg_success_from_miller_image:
  kzg_bls_miller_image_refinement /\
  kzg_point_eval_math_valid data /\ 50000 <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 10w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := 50000;
                     returnData := kzg_point_eval_output|>,crb)::rest)
Proof
  rpt strip_tac >>
  `buffer_to_list ctxt.msgParams.data = data /\
   ctxt.gasUsed + 50000 <= ctxt.msgParams.gasLimit` by simp[] >>
  drule_all (INST_TYPE [alpha |-> ``:unit``]
    precompile_point_eval_math_success_from_miller_image) >>
  simp[dispatch_point_eval]
QED

(* Bad length is checked before any charge, even with zero gas. *)
Theorem witness_precompile_kzg_wrong_length:
  LENGTH data <> 192 ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 10w st : unit execution_result) =
      (INR (SOME KZGProofError), st with contexts :=
        (ctxt with gasUsed := 0,crb)::rest)
Proof
  rpt strip_tac >>
  `LENGTH (buffer_to_list ctxt.msgParams.data) <> 192` by simp[] >>
  drule_all (INST_TYPE [alpha |-> ``:unit``]
    precompile_point_eval_wrong_length) >>
  simp[dispatch_point_eval, execution_state_component_equality,
       context_component_equality]
QED

Theorem witness_precompile_kzg_rejected_from_miller_image:
  kzg_bls_miller_image_refinement /\ LENGTH data = 192 /\
  ~kzg_point_eval_math_valid data /\ 50000 <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 10w st : unit execution_result) =
      (INR (SOME KZGProofError), st with contexts :=
        (ctxt with gasUsed := 50000,crb)::rest)
Proof
  rpt strip_tac >>
  `buffer_to_list ctxt.msgParams.data = data /\
   ctxt.gasUsed + 50000 <= ctxt.msgParams.gasLimit` by simp[] >>
  drule_all (INST_TYPE [alpha |-> ``:unit``]
    precompile_point_eval_math_rejected_from_miller_image) >>
  simp[dispatch_point_eval]
QED

(* The proper-length preflight precedes the gas check; therefore this
   witness deliberately excludes wrong lengths. Primitive charge is zero,
   while CALL settlement still burns the entire forwarded budget. *)
Theorem witness_precompile_kzg_outofgas:
  LENGTH data = 192 /\ stipend < 50000 ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 10w st : unit execution_result) =
      (INR (SOME OutOfGas), st with contexts :=
        (ctxt with gasUsed := 0,crb)::rest)
Proof
  rpt strip_tac >>
  `LENGTH (buffer_to_list ctxt.msgParams.data) = 192 /\
   ctxt.msgParams.gasLimit < ctxt.gasUsed + 50000` by simp[] >>
  drule_all (INST_TYPE [alpha |-> ``:unit``]
    precompile_point_eval_insufficient_gas) >>
  simp[dispatch_point_eval, execution_state_component_equality,
       context_component_equality]
QED

(* The witness premise remains an explicit implication in every client. *)
val kzg_call_rule = vfmCryptoCallLib.call_rule
  [crypto_precompile_available, DECIDE ``0 <= (stipend:num)``];

Theorem step_kzg_success_exact_from_miller_image =
  kzg_call_rule witness_precompile_kzg_success_from_miller_image
    [`addr` |-> `10w:address`, `pg` |-> `50000`,
     `out` |-> `kzg_point_eval_output`]
    step_precompile_success_exact;

Theorem SPEC_Call_kzg_from_miller_image =
  kzg_call_rule witness_precompile_kzg_success_from_miller_image
    [`addr` |-> `10w:address`, `pg` |-> `50000`,
     `out` |-> `kzg_point_eval_output`]
    SPEC_Call_precompile;

Theorem step_kzg_rejected_exact_from_miller_image =
  kzg_call_rule witness_precompile_kzg_rejected_from_miller_image
    [`addr` |-> `10w:address`, `pg` |-> `50000`]
    step_precompile_kzg_error_exact;

Theorem SPEC_Call_kzg_rejected_from_miller_image =
  kzg_call_rule witness_precompile_kzg_rejected_from_miller_image
    [`addr` |-> `10w:address`, `pg` |-> `50000`]
    SPEC_Call_precompile_kzg_error;

Theorem step_kzg_wrong_length_exact =
  kzg_call_rule witness_precompile_kzg_wrong_length
    [`addr` |-> `10w:address`, `pg` |-> `0`]
    step_precompile_kzg_error_exact;

Theorem SPEC_Call_kzg_wrong_length =
  kzg_call_rule witness_precompile_kzg_wrong_length
    [`addr` |-> `10w:address`, `pg` |-> `0`]
    SPEC_Call_precompile_kzg_error;

Theorem step_kzg_outofgas_exact =
  kzg_call_rule witness_precompile_kzg_outofgas
    [`addr` |-> `10w:address`, `pg` |-> `0`]
    step_precompile_outofgas_exact;

Theorem SPEC_Call_kzg_outofgas =
  kzg_call_rule witness_precompile_kzg_outofgas
    [`addr` |-> `10w:address`, `pg` |-> `0`]
    SPEC_Call_precompile_outofgas;

(* Rejection classes expose the original bytes and independent equation,
   with equivalent executable decoder failures also available. Absence of
   a compressed subgroup point includes flag, field, curve and subgroup failures. *)
Theorem witness_precompile_kzg_invalid_cases_from_miller_image:
  kzg_bls_miller_image_refinement /\ LENGTH data = 192 /\
  50000 <= stipend /\
  (TAKE 32 data <> kzg_versioned_hash_spec (TAKE 48 (DROP 96 data)) \/
   bls12381_n <= num_of_be_bytes (TAKE 32 (DROP 32 data)) \/
   bls12381_n <= num_of_be_bytes (TAKE 32 (DROP 64 data)) \/
   g1_decompress (TAKE 48 (DROP 96 data)) = NONE \/
   g1_decompress (TAKE 48 (DROP 144 data)) = NONE \/
   ~(?C. bls_g1_compressed_relation (TAKE 48 (DROP 96 data)) C) \/
   ~(?P. bls_g1_compressed_relation (TAKE 48 (DROP 144 data)) P) \/
   (?C P.
      bls_g1_compressed_relation (TAKE 48 (DROP 96 data)) C /\
      bls_g1_compressed_relation (TAKE 48 (DROP 144 data)) P /\
      ~kzg_bls_public_equation bls12381_pairing_target bls12381_math_pair C
        (num_of_be_bytes (TAKE 32 (DROP 32 data)))
        (num_of_be_bytes (TAKE 32 (DROP 64 data))) P)) ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 10w st : unit execution_result) =
      (INR (SOME KZGProofError), st with contexts :=
        (ctxt with gasUsed := 50000,crb)::rest)
Proof
  rpt strip_tac >>
  `~kzg_point_eval_math_valid data`
    by metis_tac[kzg_point_eval_math_invalid_cases] >>
  drule_all witness_precompile_kzg_rejected_from_miller_image >>
  simp[]
QED

Theorem step_kzg_invalid_cases_exact_from_miller_image =
  kzg_call_rule witness_precompile_kzg_invalid_cases_from_miller_image
    [`addr` |-> `10w:address`, `pg` |-> `50000`]
    step_precompile_kzg_error_exact;

Theorem SPEC_Call_kzg_invalid_cases_from_miller_image =
  kzg_call_rule witness_precompile_kzg_invalid_cases_from_miller_image
    [`addr` |-> `10w:address`, `pg` |-> `50000`]
    SPEC_Call_precompile_kzg_error;

(* Final independent-model rules have no Miller-refinement premise.
   Success returns the prescribed 64 bytes 4096 || r and refunds unused
   forwarded gas; all rejection classes use the actual exceptional exit
   and retain the full-forwarded-burn/rollback/flag-zero settlement above. *)
Theorem step_kzg_success_exact =
  REWRITE_RULE [kzg_bls_miller_image_refinement_proved]
    step_kzg_success_exact_from_miller_image;

Theorem SPEC_Call_kzg =
  REWRITE_RULE [kzg_bls_miller_image_refinement_proved]
    SPEC_Call_kzg_from_miller_image;

Theorem step_kzg_rejected_exact =
  REWRITE_RULE [kzg_bls_miller_image_refinement_proved]
    step_kzg_rejected_exact_from_miller_image;

Theorem SPEC_Call_kzg_rejected =
  REWRITE_RULE [kzg_bls_miller_image_refinement_proved]
    SPEC_Call_kzg_rejected_from_miller_image;

Theorem step_kzg_invalid_cases_exact =
  REWRITE_RULE [kzg_bls_miller_image_refinement_proved]
    step_kzg_invalid_cases_exact_from_miller_image;

Theorem SPEC_Call_kzg_invalid_cases =
  REWRITE_RULE [kzg_bls_miller_image_refinement_proved]
    SPEC_Call_kzg_invalid_cases_from_miller_image;
