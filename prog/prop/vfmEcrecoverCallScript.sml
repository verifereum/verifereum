(* Exact ECRECOVER CALL behavior and mathematical recovery clients.
   step_ecrecover_paid_exact and SPEC_Call_ecrecover_paid charge 3000 gas
   and exit normally: rejected recovery returns no bytes, while success
   returns the full 32-byte address encoding (including address zero).
   step_ecrecover_address_exact exposes the recovery/Keccak-address relation
   on padded/truncated wire words. Insufficient forwarded gas instead uses
   exceptional settlement with rollback; all rules retain CALL premises. *)

Theory vfmEcrecoverCall
Ancestors
  vfmProg vfmCryptoCall vfmCryptoDispatch vfmEcrecoverCorrectness
  secp256k1RecoveryCorrectness
  vfmContext list option
Libs
  vfmCryptoCallLib

(* CALL creates an empty return buffer. Recovery rejection therefore finishes
   with an empty result, whereas a mathematical recovered address, including
   address zero, returns its full 32-byte encoding. Both are normal exits. *)
Theorem witness_precompile_ecrecover:
  3000 <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 1w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := 3000;
          returnData := case k1_ecrecover_wire data of
            NONE => []
          | SOME recovered => PAD_LEFT 0w 32 (word_to_bytes recovered T)
        |>,crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``] precompile_ecrecover_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  simp[crypto_precompile_dispatch]
QED

Theorem witness_precompile_ecrecover_outofgas:
  stipend < 3000 ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 1w st : unit execution_result) =
      (INR (SOME OutOfGas), st with contexts :=
        (ctxt with gasUsed := 0,crb)::rest)
Proof
  rpt strip_tac >>
  `ctxt.msgParams.gasLimit < ctxt.gasUsed + 3000` by simp[] >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_ecrecover_insufficient_gas) >>
  simp[crypto_precompile_dispatch, execution_state_component_equality,
       context_component_equality]
QED

(* This is only theorem specialization in the existing CALL framework. The
   mathematical option witness discharges its complete operational premise;
   the only extra premise retained is the explicit forwarded-gas budget.
   All existing call/frame, access/delegation, balance/depth, memory-expansion
   and charging invariants, and all four CALL-family conventions, remain. *)
val ecrecover_call_rule = vfmCryptoCallLib.call_rule
  [crypto_precompile_available, DECIDE ``0 <= (stipend:num)``];

(* Paid calls push one even on malformed signatures. Exact memory copying,
   refund of unused forwarded gas, and value-transfer commitment are inherited
   from the proved CALL execution, not assumed for the primitive. *)
Theorem step_ecrecover_paid_exact =
  ecrecover_call_rule witness_precompile_ecrecover
    [`addr` |-> `1w:address`, `pg` |-> `3000`, `out` |->
      `case k1_ecrecover_wire data of NONE => []
       | SOME recovered => PAD_LEFT 0w 32 (word_to_bytes recovered T)`]
    step_precompile_success_exact;

Theorem SPEC_Call_ecrecover_paid =
  ecrecover_call_rule witness_precompile_ecrecover
    [`addr` |-> `1w:address`, `pg` |-> `3000`, `out` |->
      `case k1_ecrecover_wire data of NONE => []
       | SOME recovered => PAD_LEFT 0w 32 (word_to_bytes recovered T)`]
    SPEC_Call_precompile;

Theorem step_ecrecover_recovered_exact =
  DISCH ``k1_ecrecover_wire data = SOME recovered``
    (REWRITE_RULE [ASSUME ``k1_ecrecover_wire data = SOME recovered``,
                   option_CLAUSES] step_ecrecover_paid_exact);

Theorem SPEC_Call_ecrecover_recovered =
  DISCH ``k1_ecrecover_wire data = SOME recovered``
    (REWRITE_RULE [ASSUME ``k1_ecrecover_wire data = SOME recovered``,
                   option_CLAUSES] SPEC_Call_ecrecover_paid);

(* The recovered address is specified by the independent group-recovery and
   Keccak-address relation on the padded/truncated four wire words. *)
Theorem step_ecrecover_address_exact =
  REWRITE_RULE [k1_ecrecover_wire_some] step_ecrecover_recovered_exact;

Theorem SPEC_Call_ecrecover_address =
  REWRITE_RULE [k1_ecrecover_wire_some] SPEC_Call_ecrecover_recovered;

Theorem step_ecrecover_rejected_exact =
  DISCH ``k1_ecrecover_wire data = NONE``
    (REWRITE_RULE [ASSUME ``k1_ecrecover_wire data = NONE``, option_CLAUSES]
      step_ecrecover_paid_exact);

Theorem SPEC_Call_ecrecover_rejected =
  DISCH ``k1_ecrecover_wire data = NONE``
    (REWRITE_RULE [ASSUME ``k1_ecrecover_wire data = NONE``, option_CLAUSES]
      SPEC_Call_ecrecover_paid);

(* These rejection facts inspect only the mathematical domain. In particular
   there is no transaction-style low-s restriction: every 0 < s < n remains
   admissible, subject to the recovery relation's point/key conditions. *)
Theorem ecrecover_call_wrong_v[local]:
  ~(k1_input_word 32 data = 27 \/ k1_input_word 32 data = 28) ==>
  k1_ecrecover_wire data = NONE
Proof
  simp[k1_ecrecover_wire_def, k1_ecrecover_option_none,
       k1_ecrecover_spec_def]
QED

Theorem ecrecover_call_bad_scalars[local]:
  ~(0 < k1_input_word 64 data /\ k1_input_word 64 data < secp256k1_n /\
    0 < k1_input_word 96 data /\ k1_input_word 96 data < secp256k1_n) ==>
  k1_ecrecover_wire data = NONE
Proof
  simp[k1_ecrecover_wire_def, k1_ecrecover_option_none,
       k1_ecrecover_spec_def, k1_recovery_key_def, k1_recovery_value_def] >>
  metis_tac[]
QED

Theorem step_ecrecover_wrong_v_exact =
  IMP_TRANS ecrecover_call_wrong_v step_ecrecover_rejected_exact;

Theorem SPEC_Call_ecrecover_wrong_v =
  IMP_TRANS ecrecover_call_wrong_v SPEC_Call_ecrecover_rejected;

Theorem step_ecrecover_bad_scalars_exact =
  IMP_TRANS ecrecover_call_bad_scalars step_ecrecover_rejected_exact;

Theorem SPEC_Call_ecrecover_bad_scalars =
  IMP_TRANS ecrecover_call_bad_scalars SPEC_Call_ecrecover_rejected;

(* Only insufficient forwarded gas causes an exceptional exit: flag zero,
   empty returndata, the whole forwarded budget consumed, and value transfer
   rolled back. Access/delegation preparation and untouched fields remain. *)
Theorem step_ecrecover_outofgas_exact =
  ecrecover_call_rule witness_precompile_ecrecover_outofgas
    [`addr` |-> `1w:address`, `pg` |-> `0`] step_precompile_outofgas_exact;

Theorem SPEC_Call_ecrecover_outofgas =
  ecrecover_call_rule witness_precompile_ecrecover_outofgas
    [`addr` |-> `1w:address`, `pg` |-> `0`] SPEC_Call_precompile_outofgas;
