(* Fix the supported precompile address table and its call routing.
   crypto_precompile_available and crypto_precompile_dispatch enumerate
   addresses 1..17 and 256; crypto_precompile_unavailable gives Impossible
   elsewhere. witness_precompile_ecadd_points and
   witness_precompile_ecmul_points give group-valued success for fresh
   contexts with enough stipend; proceed_call_unavailable describes the
   ordinary call path. This is one supported table, not a fork history. *)

Theory vfmCryptoDispatch
Ancestors
  vfmExecution vfmContext vfmCryptoGas vfmBn254Correctness
  finite_set words

(* This is the single supported-fork table, not a configurable historical
   fork model. P256 is at 0x100, independently of the BLS address interval. *)
Theorem crypto_precompile_addresses:
  precompile_addresses = fset_ABS
    ([256w;1w;2w;3w;4w;5w;6w;7w;8w;9w;10w;11w;12w;13w;14w;15w;
      16w;17w] : address list)
Proof
  simp[precompile_addresses_def] >> EVAL_TAC
QED

Theorem crypto_precompile_available:
  fIN (a:address) precompile_addresses <=>
    a = 1w \/ a = 2w \/ a = 3w \/ a = 4w \/ a = 5w \/
    a = 6w \/ a = 7w \/ a = 8w \/ a = 9w \/ a = 10w \/
    a = 11w \/ a = 12w \/ a = 13w \/ a = 14w \/ a = 15w \/
    a = 16w \/ a = 17w \/ a = 256w
Proof
  simp[crypto_precompile_addresses, fIN_fset_ABS] >> metis_tac[]
QED

Theorem crypto_precompile_dispatch:
  dispatch_precompiles 1w = precompile_ecrecover /\
  dispatch_precompiles 2w = precompile_sha2_256 /\
  dispatch_precompiles 3w = precompile_ripemd_160 /\
  dispatch_precompiles 4w = precompile_identity /\
  dispatch_precompiles 5w = precompile_modexp /\
  dispatch_precompiles 6w = precompile_ecadd /\
  dispatch_precompiles 7w = precompile_ecmul /\
  dispatch_precompiles 8w = precompile_ecpairing /\
  dispatch_precompiles 9w = precompile_blake2f /\
  dispatch_precompiles 10w = precompile_point_eval /\
  dispatch_precompiles 11w = precompile_bls_g1add /\
  dispatch_precompiles 12w = precompile_bls_g1msm /\
  dispatch_precompiles 13w = precompile_bls_g2add /\
  dispatch_precompiles 14w = precompile_bls_g2msm /\
  dispatch_precompiles 15w = precompile_bls_pairing /\
  dispatch_precompiles 16w = precompile_bls_map_fp_to_g1 /\
  dispatch_precompiles 17w = precompile_bls_map_fp2_to_g2 /\
  dispatch_precompiles 256w = precompile_p256verify
Proof
  simp[dispatch_precompiles_def, dimword_def,
       fcpLib.INDEX_CONV ``dimindex(:160)``]
QED

Theorem crypto_precompile_unavailable:
  ~fIN a precompile_addresses ==>
  dispatch_precompiles a = fail Impossible
Proof
  simp[crypto_precompile_available, dispatch_precompiles_def] >>
  metis_tac[]
QED

(* These witnesses discharge the operational premise of the existing CALL
   rules. Their only arithmetic premises are the independent full-group
   specification and the primitive gas budget; callers never see add/dbl/mul. *)
Theorem witness_precompile_ecadd:
  bn254_ecadd_spec (FST (bn254_ecadd_input data))
    (SND (bn254_ecadd_input data)) = SOME point /\ 150 <= stipend ==>
  !s ctxt crb rest.
    s.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    dispatch_precompiles 6w s =
      (INR NONE, s with contexts :=
        (ctxt with <|gasUsed := 150;
                     returnData := bn254_wire_bytes point|>,crb)::rest)
Proof
  rpt strip_tac >> simp[crypto_precompile_dispatch] >>
  drule precompile_ecadd_contract >>
  disch_then (qspec_then `data` mp_tac) >> simp[]
QED

Theorem witness_precompile_ecmul:
  bn254_ecmul_spec (FST (bn254_ecmul_input data))
    (SND (bn254_ecmul_input data)) = SOME point /\ 6000 <= stipend ==>
  !s ctxt crb rest.
    s.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    dispatch_precompiles 7w s =
      (INR NONE, s with contexts :=
        (ctxt with <|gasUsed := 6000;
                     returnData := bn254_wire_bytes point|>,crb)::rest)
Proof
  rpt strip_tac >> simp[crypto_precompile_dispatch] >>
  drule precompile_ecmul_contract >>
  disch_then (qspec_then `data` mp_tac) >> simp[]
QED

Theorem witness_precompile_ecadd_points:
  bn254_ecadd_input data = (a,b) /\
  bn254_wire_point a = P /\ bn254_wire_point b = Q /\
  P IN bn254_g1_group.carrier /\ Q IN bn254_g1_group.carrier /\
  150 <= stipend ==>
  !s ctxt crb rest.
    s.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    dispatch_precompiles 6w s =
      (INR NONE, s with contexts :=
        (ctxt with <|gasUsed := 150; returnData := bn254_wire_bytes
          (bn254_point_wire (bn254_g1_group.op P Q))|>,crb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`point` |-> `bn254_point_wire (bn254_g1_group.op P Q)`]
    witness_precompile_ecadd) >>
  simp[bn254_ecadd_spec_def]
QED

Theorem witness_precompile_ecmul_points:
  bn254_ecmul_input data = (a,k) /\ bn254_wire_point a = P /\
  P IN bn254_g1_group.carrier /\ 6000 <= stipend ==>
  !s ctxt crb rest.
    s.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    dispatch_precompiles 7w s =
      (INR NONE, s with contexts :=
        (ctxt with <|gasUsed := 6000; returnData := bn254_wire_bytes
          (bn254_point_wire (bn254_g1_group.exp P k))|>,crb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`point` |-> `bn254_point_wire (bn254_g1_group.exp P k)`]
    witness_precompile_ecmul) >>
  simp[bn254_ecmul_spec_def]
QED

(* Both rejection and an insufficient forwarded budget become exceptional
   callee exits. The CALL settlement, not the primitive, burns the remainder
   of that budget and rolls back any value transfer. *)
Theorem witness_precompile_ecadd_failure:
  (bn254_ecadd_spec (FST (bn254_ecadd_input data))
     (SND (bn254_ecadd_input data)) = NONE \/ stipend < 150) ==>
  !s ctxt crb rest.
    s.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    dispatch_precompiles 6w s =
      (INR (SOME OutOfGas), s with contexts :=
        (ctxt with gasUsed := (if 150 <= stipend then 150 else 0),crb)::rest)
Proof
  rpt strip_tac >> simp[crypto_precompile_dispatch] >>
  drule precompile_ecadd_contract >>
  disch_then (qspec_then `data` mp_tac) >>
  Cases_on `150 <= stipend` >>
  gvs[execution_state_component_equality, context_component_equality]
QED

Theorem witness_precompile_ecmul_failure:
  (bn254_ecmul_spec (FST (bn254_ecmul_input data))
     (SND (bn254_ecmul_input data)) = NONE \/ stipend < 6000) ==>
  !s ctxt crb rest.
    s.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    dispatch_precompiles 7w s =
      (INR (SOME OutOfGas), s with contexts :=
        (ctxt with gasUsed := (if 6000 <= stipend then 6000 else 0),crb)::rest)
Proof
  rpt strip_tac >> simp[crypto_precompile_dispatch] >>
  drule precompile_ecmul_contract >>
  disch_then (qspec_then `data` mp_tac) >>
  Cases_on `6000 <= stipend` >>
  gvs[execution_state_component_equality, context_component_equality]
QED

(* Availability is tested at the original destination. In particular a
   delegation designator does not turn an ordinary-code destination into a
   precompile. CALLCODE and DELEGATECALL retain their distinct callee,
   caller, value and transfer conventions on the ordinary-code path. *)
Theorem proceed_call_unavailable:
  !es:execution_state.
  es.contexts = (c,cb)::cs /\ ~fIN addr precompile_addresses ==>
  proceed_call op sender addr value ao az code cg output es =
  let callee = if op = CallCode \/ op = DelegateCall then sender else addr;
      tx = <|from := if op = DelegateCall then c.msgParams.caller else sender;
             to := SOME callee;
             value := if op = DelegateCall then c.msgParams.value else value;
             gasLimit := cg; data := buffer_take ao az c.memory;
             nonce := 0; gasPrice := 0; accessList := [];
             blobVersionedHashes := []; maxFeePerGas := NONE;
             maxFeePerBlobGas := NONE; authorizationList := []|>
  in (INL (), es with <|
    contexts := (initial_context callee code
      (op = StaticCall \/ c.msgParams.static) output tx,es.rollback)::(c,cb)::cs;
    rollback := es.rollback with accounts updated_by
      (if op <> CallCode /\ 0 < value then transfer_value sender addr value else I)
  |>)
Proof
  rpt strip_tac >> Cases_on `op <> CallCode /\ 0 < value` >>
  simp[proceed_call_def, get_rollback_def, read_memory_def,
       get_current_context_def, update_accounts_def,
       get_caller_def, get_value_def, get_static_def, push_context_def,
       bind_def, ignore_bind_def, return_def] >>
  simp[execution_state_component_equality, rollback_state_component_equality]
QED
