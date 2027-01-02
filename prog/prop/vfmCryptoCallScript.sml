(* Exact CALL settlement rules for BN254 ECADD and ECMUL, and shared
   exceptional settlement for precompiles.
   step_ecadd_points_exact and step_ecmul_points_exact, with their SPEC_Call
   counterparts, return encodings of mathematical group addition and scalar
   multiplication under the wire, gas and caller-state premises; ECMUL keeps
   the decoded natural scalar unrestricted. step_precompile_exception_exact
   and SPEC_Call_precompile_exception share full forwarded-gas consumption,
   rollback and failure settlement for OutOfGas and KZGProofError only.
   The existing OutOfGas rules remain direct instances, also used for invalid
   primitive inputs. precompile_failure_charge_bound shares the exceptional
   primitive budget bound with the BLS and pairing clients. *)

Theory vfmCryptoCall
Ancestors
  vfmProg vfmCryptoDispatch vfmExecution vfmExecutionProp
  vfmContext vfmConstants vfmWfState vfmCallReturn vfmCallMeterBase
  set_sep pred_set pair list arithmetic
Libs
  vfmCryptoCallLib

Theorem precompile_failure_charge_bound:
  (if charge <= stipend then charge else 0) <= (stipend:num)
Proof
  rw[]
QED

(* Specialize the existing, kernel-proved CALL execution and program-logic
   rules, discharging their entire primitive premise. The remaining entry
   conditions are exactly the existing call/frame, access/delegation,
   balance/depth, memory-expansion and gas-charging conditions. In particular
   the original destination, not delegated code, selects the precompile.

   The mathematical premise is discharged before simplifying the rule, and
   is then explicitly discharged into the exported theorem. Thus no hidden
   HOL hypotheses or raw executable arithmetic premises remain. *)
val crypto_call_rule = vfmCryptoCallLib.call_rule
  [crypto_precompile_available, precompile_failure_charge_bound];

Theorem step_ecadd_success_exact =
  crypto_call_rule witness_precompile_ecadd
    [`addr` |-> `6w:address`, `pg` |-> `150`,
     `out` |-> `bn254_wire_bytes point`]
    step_precompile_success_exact;

Theorem step_ecmul_success_exact =
  crypto_call_rule witness_precompile_ecmul
    [`addr` |-> `7w:address`, `pg` |-> `6000`,
     `out` |-> `bn254_wire_bytes point`]
    step_precompile_success_exact;

Theorem SPEC_Call_ecadd =
  crypto_call_rule witness_precompile_ecadd
    [`addr` |-> `6w:address`, `pg` |-> `150`,
     `out` |-> `bn254_wire_bytes point`]
    SPEC_Call_precompile;

Theorem SPEC_Call_ecmul =
  crypto_call_rule witness_precompile_ecmul
    [`addr` |-> `7w:address`, `pg` |-> `6000`,
     `out` |-> `bn254_wire_bytes point`]
    SPEC_Call_precompile;

(* Point-facing forms take canonical wire decoding and full-group membership,
   not knowledge of any projective-coordinate algorithm or scalar reduction.
   ECMUL uses the unrestricted natural scalar decoded from the 256-bit wire. *)
Theorem step_ecadd_points_exact =
  crypto_call_rule witness_precompile_ecadd_points
    [`addr` |-> `6w:address`, `pg` |-> `150`,
     `out` |-> `bn254_wire_bytes
       (bn254_point_wire (bn254_g1_group.op P Q))`]
    step_precompile_success_exact;

Theorem step_ecmul_points_exact =
  crypto_call_rule witness_precompile_ecmul_points
    [`addr` |-> `7w:address`, `pg` |-> `6000`,
     `out` |-> `bn254_wire_bytes
       (bn254_point_wire (bn254_g1_group.exp P k))`]
    step_precompile_success_exact;

Theorem SPEC_Call_ecadd_points =
  crypto_call_rule witness_precompile_ecadd_points
    [`addr` |-> `6w:address`, `pg` |-> `150`,
     `out` |-> `bn254_wire_bytes
       (bn254_point_wire (bn254_g1_group.op P Q))`]
    SPEC_Call_precompile;

Theorem SPEC_Call_ecmul_points =
  crypto_call_rule witness_precompile_ecmul_points
    [`addr` |-> `7w:address`, `pg` |-> `6000`,
     `out` |-> `bn254_wire_bytes
       (bn254_point_wire (bn254_g1_group.exp P k))`]
    SPEC_Call_precompile;

(* Restrict this shared rule to the two exceptional exits used by the crypto
   clients: both discard returndata and burn gas, unlike REVERT settlement. *)
Theorem handle_step_precompile_exception_memory_exact[local]:
  !es:execution_state.
  es.contexts = (c,saved)::(parent,prb)::rest /\
  c.msgParams.outputTo = Memory mr /\
  c.gasUsed <= c.msgParams.gasLimit /\
  c.msgParams.gasLimit - (c.gasUsed - c.stateGasSpilled) <= parent.gasUsed /\
  LENGTH parent.stack < stack_limit /\
  (err = OutOfGas \/ err = KZGProofError) ==>
  handle_step (SOME err) es =
    (INL (), es with <|
      rollback := saved;
      contexts := (call_return_context (SOME err) c parent mr,prb)::rest |>)
Proof
  rpt strip_tac >>
  `handle_step (SOME err) es = handle_exception (SOME err) es` by
    gvs[handle_step_def, handle_create_def, handle_def, reraise_def,
        get_return_data_def, get_output_to_def, get_current_context_def,
        bind_def, return_def, fail_def, AllCaseEqs()] >>
  `handle_exception (SOME err) es =
     (INL (), es with <|
       contexts := (call_return_context (SOME err) c parent mr,prb)::rest;
       rollback := if SOME err = NONE then es.rollback else saved |>)` by
    (irule call_return_handle_exception_memory >> gvs[]) >>
  simp[]
QED

Theorem proceed_call_precompile_exception_meter[local]:
  s.contexts = (parent,prb)::rest /\ s.rollback = rb /\
  parent.msgParams.callee = sender /\
  data = buffer_take argsOffset argsSize parent.memory /\
  fIN addr precompile_addresses /\
  (!s ctxt crb rest.
    s.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles addr s : unit execution_result) =
      (INR (SOME err), s with contexts :=
        (ctxt with gasUsed := pg,crb)::rest)) ==>
  ?c. c.msgParams.outputTo = outputTo /\
      c.msgParams.gasLimit = stipend /\ c.gasUsed = pg /\
      c.msgParams.newAccountCharged =
        (op = Call /\ 0 < value /\
         account_empty (lookup_account addr rb.accounts)) /\
      c.returnData = [] /\
      c.logs = transfer_log sender
        (if op = CallCode \/ op = DelegateCall then sender else addr) value /\
      c.addRefund = 0 /\ c.subRefund = 0 /\
      c.stateGasLeft = parent.stateGasLeft /\ c.stateGasSpilled = 0 /\
      c.stateGasCommitted = 0 /\ c.stateGasBaseline = parent.stateGasLeft /\
      proceed_call op sender addr value argsOffset argsSize code stipend outputTo s =
        (INR (SOME err), s with <|
          rollback := rb with accounts updated_by
            (if op <> CallCode /\ 0 < value
             then transfer_value sender addr value else I);
          contexts := (c,rb)::(parent with <|stateGasLeft := 0|>,prb)::rest |> )
Proof
  strip_tac >>
  Cases_on `op <> CallCode /\ 0 < value` >>
  simp[proceed_call_def, drain_state_gas_reservoir_def,
       get_rollback_def, get_accounts_def, read_memory_def,
       update_accounts_def, get_caller_def, get_value_def, get_static_def,
       get_current_context_def, set_current_context_def, push_context_def,
       bind_def, ignore_bind_def, return_def] >>
  qmatch_goalsub_abbrev_tac `CONS (ctxt,rb)` >>
  qmatch_goalsub_abbrev_tac `dispatch_precompiles addr ds` >>
  `ds.contexts = (ctxt,rb)::(parent with stateGasLeft := 0,prb)::rest` by
    simp[Abbr `ds`] >>
  `ctxt.msgParams.data = buffer_of_list data /\
   ctxt.msgParams.gasLimit = stipend /\ ctxt.gasUsed = 0 /\
   ctxt.returnData = []` by
    simp[Abbr `ctxt`, initial_context_def, initial_msg_params_def] >>
  qpat_x_assum `!s ctxt crb rest. _` drule_all >>
  disch_then SUBST1_TAC >>
  qexists_tac `ctxt with gasUsed := pg` >>
  simp[Abbr `ctxt`, initial_context_def, initial_msg_params_def,
       Abbr `ds`, execution_state_component_equality,
       rollback_state_component_equality]
QED

(* An exceptional precompile exit is settled in the very same EVM step:
   the child's state gas rolls back to its baseline and its new-account
   charge is credited, then the caller's meter is merged and its stack,
   pc, memory and return data are updated. *)
Theorem step_precompile_exception_exact:
  !es:execution_state.
  wf_state es /\ es.contexts = (caller,cb)::cs /\
  es.rollback = rb /\ es.msdomain = d /\
  caller.stack = ss /\ caller.msgParams = p /\ caller.pc = pc /\
  caller.memory = m /\ caller.gasUsed = g /\
  FLOOKUP p.parsed pc = SOME op /\
  6 + vOff <= LENGTH ss /\
  vOff = (if call_has_value op then 1 else 0) /\
  gas = w2n (EL 0 ss) /\ addr = w2w (EL 1 ss) /\
  value = (if 0 < vOff then w2n (EL 2 ss) else 0) /\
  argsOffset = w2n (EL (vOff + 2) ss) /\
  argsSize = w2n (EL (vOff + 3) ss) /\
  retOffset = w2n (EL (vOff + 4) ss) /\
  retSize = w2n (EL (vOff + 5) ss) /\
  max_expansion_range (argsOffset,argsSize) (retOffset,retSize) = (offset,sz) /\
  em = expanded_memory m offset sz /\ access_check d addr /\
  toAccount = lookup_account addr rb.accounts /\
  vCost = (if 0 < value then call_value_cost else 0) /\
  newAccountCharged = (op = Call /\ 0 < value /\ account_empty toAccount) /\
  stateCost = (if newAccountCharged then new_account_state_gas else 0) /\
  (if newAccountCharged then new_account_state_gas else 0) <= caller.stateGasLeft /\
  delegate_check toAccount.code (msdomain_add addr d)
    (accesses_add addr rb) dCost newRb newDom /\
  mCost = memory_cost m offset sz /\
  call_gas value gas
    (p.gasLimit - (g + (static_gas op + access_cost rb addr + vCost + dCost + mCost)))
    0 0 = (dynamicGas,stipend) /\
  gasCost = static_gas op + access_cost rb addr + vCost + dCost + mCost +
            dynamicGas /\
  g + gasCost <= p.gasLimit /\
  is_call op /\ op <> Create /\ op <> Create2 /\
  (0 < value ==> ~p.static) /\
  value <= (lookup_account p.callee rb.accounts).balance /\ LENGTH cs < 1024 /\
  data = buffer_take argsOffset argsSize em /\
  fIN addr precompile_addresses /\ pg <= stipend /\
  (err = OutOfGas \/ err = KZGProofError) /\
  (!s ctxt crb rest.
    s.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles addr s : unit execution_result) =
      (INR (SOME err), s with contexts :=
        (ctxt with gasUsed := pg,crb)::rest)) /\
  merged = call_meter_settle F stateCost caller.logs caller.addRefund
    caller.subRefund
    (absorb_state_gas
      (caller with <|stack := DROP (6 + vOff) ss; memory := em;
                     returnData := []; stateGasLeft := 0;
                     gasUsed := g + gasCost|>)
      (caller.stateGasLeft - stateCost) 0 0) ==>
  step es =
    (INL (),es with <|
      rollback := newRb; msdomain := newDom;
      contexts := (caller with <|
        stack := 0w::DROP (6 + vOff) ss; pc := pc + 1;
        gasUsed := merged.gasUsed;
        stateGasLeft := merged.stateGasLeft;
        stateGasSpilled := merged.stateGasSpilled;
        stateGasBaseline := merged.stateGasBaseline;
        stateGasCommitted := merged.stateGasCommitted;
        memory := buffer_write retOffset [] em;
        returnData := []|>,cb)::cs|>)
Proof
  rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH ss <= stack_limit` by
    (qpat_x_assum `wf_state es` mp_tac >>
     simp[wf_state_def, wf_context_def]) >>
  `LENGTH (DROP (6 + vOff) ss) < stack_limit` by
    (qpat_x_assum `LENGTH ss <= stack_limit` mp_tac >>
     qpat_x_assum `6 + vOff <= LENGTH ss` mp_tac >>
     simp[stack_limit_def] >>
     Cases_on `call_has_value op` >> simp[] >> decide_tac) >>
  `stipend <= gasCost` by
    (qpat_assum `gasCost = _` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `vCost = _` (fn th => pure_rewrite_tac[th]) >>
     irule vfmProgTheory.call_gas_cost_covers_stipend >>
     qpat_x_assum `call_gas _ _ _ _ _ = _` mp_tac >>
     strip_tac >> goal_assum (drule_at Any)) >>
  `stipend - pg <= g + gasCost` by decide_tac >>
  drule_all (PURE_REWRITE_RULE [REFL_CLAUSE, AND_CLAUSES] (Q.INST
    [`calleeCode` |-> `case get_delegate toAccount.code of
      NONE => toAccount.code | SOME del => (lookup_account del rb.accounts).code`]
    step_call_prepared)) >>
  strip_tac >>
  qmatch_abbrev_tac `step es = final` >>
  qmatch_asmsub_abbrev_tac `proceed_call op _ _ _ _ _ code _ _ prepared` >>
  `prepared.contexts = (caller with <|stack := DROP (6 + vOff) ss;
    memory := em; gasUsed := g + gasCost; returnData := [];
    stateGasLeft := caller.stateGasLeft - stateCost|>,cb)::cs` by
    simp[Abbr `prepared`] >>
  `prepared.rollback = newRb` by simp[Abbr `prepared`] >>
  `(caller with <|stack := DROP (6 + vOff) ss;
    memory := em; gasUsed := g + gasCost; returnData := [];
    stateGasLeft := caller.stateGasLeft - stateCost|>).msgParams.callee = p.callee` by simp[] >>
  `data = buffer_take argsOffset argsSize
    (caller with <|stack := DROP (6 + vOff) ss;
    memory := em; gasUsed := g + gasCost; returnData := [];
    stateGasLeft := caller.stateGasLeft - stateCost|>).memory` by simp[] >>
  drule_all (Q.INST
    [`outputTo` |-> `Memory <|offset := retOffset; size := retSize|>`]
    proceed_call_precompile_exception_meter) >>
  disch_then (qspecl_then [`value`, `retSize`, `retOffset`, `op`, `code`] strip_assume_tac) >>
  qpat_x_assum `proceed_call _ _ _ _ _ _ _ _ _ _ = _` (fn th =>
    qpat_x_assum `step_call op es = _` (assume_tac o REWRITE_RULE [th])) >>
  qmatch_asmsub_abbrev_tac `step_call op es = (INR (SOME err), returned)` >>
  `returned.contexts = (c,newRb)::
    (caller with <|stack := DROP (6 + vOff) ss;
     memory := em; gasUsed := g + gasCost; returnData := [];
     stateGasLeft := 0|>,cb)::cs` by
    simp[Abbr `returned`] >>
  `newRb.accounts = rb.accounts` by
    (qpat_x_assum `delegate_check _ _ _ _ newRb newDom` mp_tac >>
     Cases_on `get_delegate toAccount.code` >>
     simp[delegate_check_def]) >>
  `c.msgParams.newAccountCharged = newAccountCharged` by
    (qpat_x_assum `c.msgParams.newAccountCharged = _` mp_tac >>
     qpat_x_assum `newAccountCharged = _` mp_tac >>
     qpat_x_assum `toAccount = _` mp_tac >>
     simp[]) >>
  `call_return_data (SOME err) c = []` by
    (qpat_x_assum `err = OutOfGas \/ err = KZGProofError` mp_tac >>
     rpt strip_tac >> simp[call_return_data_def]) >>
  `handle_step (SOME err) returned =
      (INL (), returned with <|
         rollback := if SOME err = NONE then returned.rollback else newRb;
         contexts := (call_return_context (SOME err) c
           (caller with <|stack := DROP (6 + vOff) ss; memory := em;
             gasUsed := g + gasCost; returnData := []; stateGasLeft := 0|>)
           <|offset := retOffset; size := retSize|>,cb)::cs |>)` by
    (irule (Q.INST [`es` |-> `returned`, `c` |-> `c`,
       `saved` |-> `newRb`,
       `parent` |-> `caller with <|stack := DROP (6 + vOff) ss;
         memory := em; gasUsed := g + gasCost; returnData := [];
         stateGasLeft := 0|>`,
       `prb` |-> `cb`, `rest` |-> `cs`,
       `mr` |-> `<|offset := retOffset; size := retSize|>`,
       `err` |-> `err`]
       (SPEC_ALL handle_step_precompile_exception_memory_exact)) >>
     simp[stack_limit_def] >>
     conj_tac >-
       (Cases_on `call_has_value op` >> simp[] >>
        qpat_x_assum `6 + vOff <= LENGTH ss` mp_tac >>
        qpat_x_assum `vOff = _` mp_tac >>
        qpat_x_assum `LENGTH ss <= stack_limit` mp_tac >>
        simp[stack_limit_def] >> decide_tac) >>
     qpat_x_assum `stipend - pg <= g + gasCost` mp_tac >>
     qpat_x_assum `gasCost = _` mp_tac >>
     qpat_x_assum `vCost = _` mp_tac >>
     qpat_x_assum `value = _` mp_tac >>
     simp[stack_limit_def] >> decide_tac) >>
  map_every (fn q => qpat_x_assum q kall_tac)
    [`gasCost = _`, `vCost = _`, `addr = _`, `value = _`,
     `vOff = _`, `mCost = _`, `retOffset = _`, `retSize = _`,
     `em = _`] >>
  `step_inst op = step_call op` by
    (map_every (fn q => qpat_x_assum q mp_tac)
       [`op <> Create`, `op <> Create2`, `is_call op`] >>
     rpt (pop_assum kall_tac) >>
     Cases_on `op` >> simp[is_call_def, step_inst_def]) >>
  simp[step_def, handle_def, bind_def, ignore_bind_def, return_def,
       get_current_context_def] >>
  qpat_x_assum `handle_step (SOME err) returned = _` (fn th =>
    pure_rewrite_tac[th]) >>
  simp[Abbr `final`, Abbr `returned`, Abbr `prepared`,
       execution_state_component_equality, context_component_equality,
       call_return_context_def, call_meter_settle_def, LET_THM,
       absorb_state_gas_def] >>
  qpat_x_assum `err = OutOfGas \/ err = KZGProofError` mp_tac >>
  rpt strip_tac >> simp[call_return_gas_def]
QED

Theorem step_precompile_outofgas_exact =
  PURE_REWRITE_RULE [REFL_CLAUSE, OR_CLAUSES, AND_CLAUSES]
    (Q.INST [`err` |-> `OutOfGas`] step_precompile_exception_exact);

Theorem step_ecadd_failure_exact =
  crypto_call_rule witness_precompile_ecadd_failure
    [`addr` |-> `6w:address`,
     `pg` |-> `if 150 <= stipend then 150 else 0`]
    step_precompile_outofgas_exact;

Theorem step_ecmul_failure_exact =
  crypto_call_rule witness_precompile_ecmul_failure
    [`addr` |-> `7w:address`,
     `pg` |-> `if 6000 <= stipend then 6000 else 0`]
    step_precompile_outofgas_exact;

Theorem SPEC_Call_precompile_exception:
  (err = OutOfGas \/ err = KZGProofError) ==>
  SPEC EVM_MODEL
  (evm_Stack ss * evm_PC pc * evm_GasUsed g *
   evm_StateGasLeft sg * evm_StateGasSpilled sp *
   evm_StateGasBaseline bsl * evm_StateGasCommitted cm * evm_MsgParams p *
   evm_Memory m * evm_Rollback rb * evm_Msdomain d * evm_ReturnData rd *
   evm_JumpDest j * evm_Exception e * evm_CachedRB cb * evm_Contexts cs *
   evm_AddRefund ar * evm_SubRefund sr * evm_Logs l *
   cond (merged = call_meter_settle F stateCost l ar sr
                    (absorb_state_gas
                       <|stack := DROP (6 + vOff) ss; memory := em; pc := pc;
                         jumpDest := j; returnData := []; gasUsed := g + gasCost;
                         addRefund := ar; subRefund := sr; stateGasLeft := 0;
                         stateGasSpilled := sp; stateGasBaseline := bsl;
                         stateGasCommitted := cm; logs := l; msgParams := p|>
                       (sg - stateCost) 0 0) /\
         6 + vOff <= LENGTH ss /\
         vOff = (if call_has_value call_inst then 1 else 0) /\
         ISL e /\
         gas = w2n (EL 0 ss) /\ addr = w2w (EL 1 ss) /\
         value = (if 0 < vOff then w2n (EL 2 ss) else 0) /\
         argsOffset = w2n (EL (vOff + 2) ss) /\
         argsSize = w2n (EL (vOff + 3) ss) /\
         retOffset = w2n (EL (vOff + 4) ss) /\
         retSize = w2n (EL (vOff + 5) ss) /\
         max_expansion_range (argsOffset,argsSize) (retOffset,retSize) = (offset,sz) /\
         em = expanded_memory m offset sz /\
         access_check d addr /\
         toAccount = lookup_account addr rb.accounts /\
         vCost = (if 0 < value then call_value_cost else 0) /\
         newAccountCharged = (call_inst = Call /\ 0 < value /\
                              account_empty toAccount) /\
         stateCost = (if newAccountCharged then new_account_state_gas else 0) /\
         (if newAccountCharged then new_account_state_gas else 0) <= sg /\
         delegate_check toAccount.code
           (msdomain_add addr d) (accesses_add addr rb) dCost newRb newDom /\
         mCost = memory_cost m offset sz /\
         call_gas value gas
           (p.gasLimit - (g + (static_gas call_inst +
              access_cost rb addr + vCost + dCost + mCost))) 0 0 =
             (dynamicGas,stipend) /\
         gasCost = static_gas call_inst + access_cost rb addr + vCost + dCost +
                   mCost + dynamicGas /\
         g + gasCost <= p.gasLimit /\
         is_call call_inst /\ call_inst <> Create /\ call_inst <> Create2 /\
         (0 < value ==> ~p.static) /\
         sender = lookup_account p.callee rb.accounts /\
         value <= sender.balance /\ LENGTH cs < 1024 /\
         data = buffer_take argsOffset argsSize em /\
         fIN addr precompile_addresses /\ pg <= stipend /\
         (!s ctxt crb rest.
            s.contexts = (ctxt,crb)::rest /\
            ctxt.msgParams.data = buffer_of_list data /\
            ctxt.msgParams.gasLimit = stipend /\
            ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
            (dispatch_precompiles addr s : unit execution_result) =
              (INR (SOME err),
               s with contexts := (ctxt with gasUsed := pg,crb)::rest))))
  {(pc,call_inst)}
  (evm_Stack (0w::DROP (6 + vOff) ss) * evm_PC (pc + 1) *
   evm_GasUsed merged.gasUsed *
   evm_StateGasLeft merged.stateGasLeft *
   evm_StateGasSpilled merged.stateGasSpilled *
   evm_StateGasBaseline merged.stateGasBaseline *
   evm_StateGasCommitted merged.stateGasCommitted * evm_MsgParams p *
   evm_Memory (buffer_write retOffset [] em) *
   evm_Rollback newRb * evm_Msdomain newDom * evm_ReturnData [] *
   evm_JumpDest j * evm_Exception e * evm_CachedRB cb * evm_Contexts cs *
   evm_AddRefund ar * evm_SubRefund sr * evm_Logs l)
Proof
  disch_then assume_tac >>
  irule IMP_EVM_SPEC >> rpt strip_tac >>
  rewrite_tac[STAR_evm2set, GSYM STAR_ASSOC, STAR_CODE_POOL_evm2set] >>
  qmatch_goalsub_abbrev_tac `b ==> _` >>
  reverse (Cases_on `b`) >- simp[] >>
  pop_assum (strip_assume_tac o REWRITE_RULE[markerTheory.Abbrev_def]) >>
  full_simp_tac pure_ss [CODE_POOL_evm2set] >>
  `~ISR (FST s)` by
    (qpat_x_assum `ISL e` mp_tac >> simp[] >>
     Cases_on `FST s` >> simp[]) >>
  `(SND s).contexts =
    (FST (HD (SND s).contexts), SND (HD (SND s).contexts))::cs` by
    (Cases_on `(SND s).contexts` >> fs[wf_state_def]) >>
  rename1 `evm2set_without dom r = _` >>
  mp_tac (Q.INST [`es` |-> `SND (r : (unit + exception option) # execution_state)`,
     `caller` |-> `FST (HD (SND (r : (unit + exception option) # execution_state)).contexts)`,
     `op` |-> `call_inst`]
      (SPEC_ALL step_precompile_exception_exact)) >>
  (impl_tac >- gvs[absorb_state_gas_def, execution_state_component_equality]) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `step (SND r) = result` >>
  `wf_state (SND result)` by
    (qpat_x_assum `step (SND r) = result` (fn th =>
       pure_rewrite_tac[GSYM th]) >>
     irule step_preserves_wf_state >> simp[]) >>
  qexists_tac `result` >>
  `ISR (FST r) = F` by
    (qpat_x_assum `~ISR _` mp_tac >> simp[]) >>
  qpat_x_assum `ISR (FST r) = F` (fn th => rewrite_tac[th]) >>
  qpat_assum `step (SND r) = result` (fn th => rewrite_tac[th]) >>
  qpat_assum `wf_state (SND result)` (fn th => rewrite_tac[th]) >>
  `FST r = INL ()` by
    (qpat_x_assum `ISL e` mp_tac >>
     qpat_assum `e = _` (fn th => pure_rewrite_tac[th]) >>
     Cases_on `FST r` >> simp[]) >>
  simp_tac bool_ss [COND_CLAUSES, REFL_CLAUSE, AND_CLAUSES] >>
  qunabbrev_tac `result` >>
  (conj_tac >-
    (simp_tac (srw_ss()) [] >>
     rpt conj_tac >>
     map_every (fn q => qpat_assum q (fn th => pure_rewrite_tac[th]))
       [`gasCost = _`, `stateCost = _`, `newAccountCharged = _`,
        `toAccount = _`, `vCost = _`, `mCost = _`, `em = _`,
        `retOffset = _`, `retSize = _`, `addr = _`, `value = _`, `vOff = _`,
        `ss = _`, `pc = _`, `g = _`, `sg = _`, `sp = _`,
        `bsl = _`, `cm = _`, `FST r = INL ()`, `p = _`, `m = _`, `rb = _`,
        `cb = _`, `cs = _`, `l = _`] >>
     qpat_assum `pc = _` (fn th =>
       rule_assum_tac (PURE_REWRITE_RULE [th])) >>
     asm_simp_tac bool_ss [GSYM arithmeticTheory.SUB_PLUS,
       arithmeticTheory.ADD_COMM])) >>
  qpat_x_assum `merged = _` (K ALL_TAC) >>
  simp[evm2set_without_def] >>
  simp[evm2set_def, EXTENSION] >>
  simp[evm2set_on_def] >>
  rpt (gen_tac >> Cases_on `x` >> simp[numberTheory.PUSH_IN_INTO_IF]) >>
  rw[Once EQ_IMP_THM] >> gvs[]
QED

Theorem SPEC_Call_precompile_outofgas =
  PURE_REWRITE_RULE [REFL_CLAUSE, OR_CLAUSES, IMP_CLAUSES]
    (Q.INST [`err` |-> `OutOfGas`] SPEC_Call_precompile_exception);

Theorem SPEC_Call_ecadd_failure =
  crypto_call_rule witness_precompile_ecadd_failure
    [`addr` |-> `6w:address`,
     `pg` |-> `if 150 <= stipend then 150 else 0`]
    SPEC_Call_precompile_outofgas;

Theorem SPEC_Call_ecmul_failure =
  crypto_call_rule witness_precompile_ecmul_failure
    [`addr` |-> `7w:address`,
     `pg` |-> `if 6000 <= stipend then 6000 else 0`]
    SPEC_Call_precompile_outofgas;
