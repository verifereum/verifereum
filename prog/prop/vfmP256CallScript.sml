(* Exact P-256 verification CALL clients at address 256.
   step_p256verify_paid_exact and SPEC_Call_p256verify_paid charge 6900 gas
   and return a 32-byte one exactly for p256_wire_valid, otherwise no bytes;
   both are normal CALL exits. step_p256verify_ecdsa_exact exposes the
   independent numeric ECDSA and affine-key conditions. Wrong length is a
   normal false result; step_p256verify_outofgas_exact covers insufficient
   gas with exceptional rollback, under the common caller-state premises. *)

Theory vfmP256Call
Ancestors
  vfmProg vfmCryptoCall vfmCryptoDispatch vfmP256Correctness
  vfmContext list
Libs
  vfmCryptoCallLib

(* A false verification result is a successful EVM call, not an exceptional
   callee exit. CALL supplies a fresh context with empty returnData; this is
   why the primitive's finish-only rejection branches return an empty buffer
   here, although its general contract preserves a preexisting buffer. *)
Theorem witness_precompile_p256verify:
  6900 <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 256w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := 6900;
          returnData := if p256_wire_valid data
            then PAD_LEFT 0w 32 [1w:byte] else []|>,crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``] precompile_p256verify_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  simp[crypto_precompile_dispatch]
QED

Theorem witness_precompile_p256verify_outofgas:
  stipend < 6900 ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 256w st : unit execution_result) =
      (INR (SOME OutOfGas), st with contexts :=
        (ctxt with gasUsed := 0,crb)::rest)
Proof
  rpt strip_tac >>
  `ctxt.msgParams.gasLimit < ctxt.gasUsed + 6900` by simp[] >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_p256verify_insufficient_gas) >>
  simp[crypto_precompile_dispatch, execution_state_component_equality,
       context_component_equality]
QED

(* Only specialization of the existing CALL framework: no new execution or
   separation-logic model. The entire dispatch premise is discharged using
   the mathematical primitive contract, and its budget premise is explicitly
   discharged into each public theorem. The inherited rules retain their
   call/frame, access/delegation, balance/depth, memory-expansion and charging
   conditions, including all four CALL-family instruction conventions. *)
val p256_call_rule = vfmCryptoCallLib.call_rule
  [crypto_precompile_available, DECIDE ``0 <= (stipend:num)``];

(* Paid calls always push one. The independent ECDSA predicate determines
   only the returned bytes, and those bytes are copied up to retSize into
   caller memory. The unused forwarded gas is refunded exactly. An ordinary
   CALL value transfer commits even when signature verification is false. *)
Theorem step_p256verify_paid_exact =
  p256_call_rule witness_precompile_p256verify
    [`addr` |-> `256w:address`, `pg` |-> `6900`, `out` |->
      `if p256_wire_valid data then PAD_LEFT 0w 32 [1w:byte] else []`]
    step_precompile_success_exact;

Theorem SPEC_Call_p256verify_paid =
  p256_call_rule witness_precompile_p256verify
    [`addr` |-> `256w:address`, `pg` |-> `6900`, `out` |->
      `if p256_wire_valid data then PAD_LEFT 0w 32 [1w:byte] else []`]
    SPEC_Call_precompile;

Theorem step_p256verify_true_exact =
  DISCH ``p256_wire_valid data``
    (REWRITE_RULE [ASSUME ``p256_wire_valid data``]
      step_p256verify_paid_exact);

Theorem SPEC_Call_p256verify_true =
  DISCH ``p256_wire_valid data``
    (REWRITE_RULE [ASSUME ``p256_wire_valid data``]
      SPEC_Call_p256verify_paid);

Theorem step_p256verify_false_exact =
  DISCH ``~p256_wire_valid data``
    (REWRITE_RULE [ASSUME ``~p256_wire_valid data``]
      step_p256verify_paid_exact);

Theorem SPEC_Call_p256verify_false =
  DISCH ``~p256_wire_valid data``
    (REWRITE_RULE [ASSUME ``~p256_wire_valid data``]
      SPEC_Call_p256verify_paid);

(* Numeric wire/point-facing forms expose the independent ECDSA predicate
   on the five 32-byte big-endian reads, including the affine public key.
   No executable p256verify, inverse or point-arithmetic assumption remains. *)
Theorem step_p256verify_ecdsa_exact =
  REWRITE_RULE [p256_wire_valid_numeric] step_p256verify_true_exact;

Theorem SPEC_Call_p256verify_ecdsa =
  REWRITE_RULE [p256_wire_valid_numeric] SPEC_Call_p256verify_true;

Theorem p256_call_wrong_length[local]:
  LENGTH (data:byte list) <> 160 ==> ~p256_wire_valid data
Proof
  simp[p256_wire_valid_def]
QED

Theorem step_p256verify_wrong_length_exact =
  IMP_TRANS p256_call_wrong_length step_p256verify_false_exact;

Theorem SPEC_Call_p256verify_wrong_length =
  IMP_TRANS p256_call_wrong_length SPEC_Call_p256verify_false;

(* Only an insufficient forwarded budget causes flag zero. Settlement burns
   that entire budget, clears returndata and rolls back any value transfer;
   the caller's access/delegation preparation and untouched fields remain. *)
Theorem step_p256verify_outofgas_exact =
  p256_call_rule witness_precompile_p256verify_outofgas
    [`addr` |-> `256w:address`, `pg` |-> `0`] step_precompile_outofgas_exact;

Theorem SPEC_Call_p256verify_outofgas =
  p256_call_rule witness_precompile_p256verify_outofgas
    [`addr` |-> `256w:address`, `pg` |-> `0`] SPEC_Call_precompile_outofgas;
