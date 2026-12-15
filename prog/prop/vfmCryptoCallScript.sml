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
  vfmContext vfmConstants vfmWfState
  set_sep pred_set pair list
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
  LENGTH parent.stack < stack_limit /\
  (err = OutOfGas \/ err = KZGProofError) ==>
  handle_step (SOME err) es =
    (INL (), es with <|
      rollback := saved;
      contexts := (parent with <|
        pc := parent.pc + 1; returnData := [];
        stack := 0w::parent.stack;
        memory := buffer_write mr.offset [] parent.memory
      |>,prb)::rest|>)
Proof
  rpt strip_tac >>
  simp[handle_step_def, handle_create_def, handle_exception_def,
       vfm_abort_def, pop_and_incorporate_context_def, get_gas_left_def,
       get_return_data_def, get_output_to_def, get_num_contexts_def,
       pop_context_def, unuse_gas_def, consume_gas_def, set_rollback_def,
       inc_pc_def, set_return_data_def, push_stack_def, write_memory_def,
       get_current_context_def, set_current_context_def,
       handle_def, reraise_def, bind_def, ignore_bind_def, return_def,
       assert_def, stack_limit_def,
       execution_state_component_equality, context_component_equality]
QED

Theorem proceed_call_precompile_exception[local]:
  !es:execution_state.
  es.contexts = (parent,prb)::rest /\ es.rollback = rb /\
  parent.msgParams.callee = sender /\
  data = buffer_take argsOffset argsSize parent.memory /\
  fIN addr precompile_addresses /\
  (err = OutOfGas \/ err = KZGProofError) /\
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
      proceed_call op sender addr value argsOffset argsSize code stipend outputTo es =
        (INR (SOME err), es with <|
          rollback := rb with accounts updated_by
            (if op <> CallCode /\ 0 < value
             then transfer_value sender addr value else I);
          contexts := (c,rb)::(parent,prb)::rest|>)
Proof
  rpt strip_tac >>
  Cases_on `op <> CallCode /\ 0 < value` >>
  simp[proceed_call_def, get_rollback_def, read_memory_def,
       update_accounts_def, get_caller_def, get_value_def, get_static_def,
       get_current_context_def, push_context_def,
       bind_def, ignore_bind_def, return_def] >>
  qmatch_goalsub_abbrev_tac `CONS (ctxt,rb)` >>
  qmatch_goalsub_abbrev_tac `dispatch_precompiles addr ds` >>
  `ds.contexts = (ctxt,rb)::(parent,prb)::rest` by simp[Abbr `ds`] >>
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

(* An exceptional precompile exit is settled in the very same EVM step.
   The forwarded gas is all consumed, returndata is empty, the value
   transfer is rolled back, and the access/delegation preparation remains.
   Every other caller/state field is retained by the record-update equality. *)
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
  cCost = (if op = Call /\ 0 < value /\ account_empty toAccount
           then new_account_cost else 0) /\
  delegate_check toAccount.code (msdomain_add addr d)
    (accesses_add addr rb) dCost newRb newDom /\
  mCost = memory_cost m offset sz /\
  call_gas value gas (p.gasLimit - g) mCost
    (access_cost rb addr + vCost + cCost + dCost) = (dynamicGas,stipend) /\
  gasCost = static_gas op + dynamicGas + mCost /\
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
        (ctxt with gasUsed := pg,crb)::rest)) ==>
  step es =
    (INL (),es with <|
      rollback := newRb; msdomain := newDom;
      contexts := (caller with <|
        stack := 0w::DROP (6 + vOff) ss; pc := pc + 1;
        gasUsed := g + gasCost;
        memory := buffer_write retOffset [] em;
        returnData := []|>,cb)::cs|>)
Proof
  rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH ss <= stack_limit` by
    (qpat_x_assum `wf_state es` mp_tac >>
     simp[wf_state_def, wf_context_def]) >>
  `LENGTH (DROP (6 + vOff) ss) < stack_limit` by
    (simp[stack_limit_def] >> fs[stack_limit_def] >> decide_tac) >>
  drule_all (PURE_REWRITE_RULE [REFL_CLAUSE, AND_CLAUSES] (Q.INST
    [`calleeCode` |-> `case get_delegate toAccount.code of
      NONE => toAccount.code | SOME del => (lookup_account del rb.accounts).code`]
    step_call_prepared)) >>
  strip_tac >>
  qmatch_abbrev_tac `step es = final` >>
  qmatch_asmsub_abbrev_tac `proceed_call op _ _ _ _ _ code _ _ prepared` >>
  `prepared.contexts = (caller with <|stack := DROP (6 + vOff) ss;
    memory := em; gasUsed := g + gasCost; returnData := []|>,cb)::cs` by
    simp[Abbr `prepared`] >>
  `prepared.rollback = newRb` by simp[Abbr `prepared`] >>
  `(caller with <|stack := DROP (6 + vOff) ss;
    memory := em; gasUsed := g + gasCost; returnData := []|>).msgParams.callee = p.callee` by simp[] >>
  `data = buffer_take argsOffset argsSize
    (caller with <|stack := DROP (6 + vOff) ss;
    memory := em; gasUsed := g + gasCost; returnData := []|>).memory` by simp[] >>
  drule_all (Q.INST
    [`outputTo` |-> `Memory <|offset := retOffset; size := retSize|>`]
    proceed_call_precompile_exception) >>
  disch_then (qspecl_then [`value`, `retSize`, `retOffset`, `op`, `code`] strip_assume_tac) >>
  qpat_x_assum `proceed_call _ _ _ _ _ _ _ _ _ _ = _` (fn th =>
    qpat_x_assum `step_call op es = _` (assume_tac o REWRITE_RULE [th])) >>
  qmatch_asmsub_abbrev_tac `step_call op es = (INR (SOME err), returned)` >>
  `returned.contexts = (c,newRb)::
    (caller with <|stack := DROP (6 + vOff) ss;
     memory := em; gasUsed := g + gasCost; returnData := []|>,cb)::cs` by
    simp[Abbr `returned`] >>
  drule (Q.INST [`es` |-> `returned`]
    (SPEC_ALL handle_step_precompile_exception_memory_exact)) >>
  simp[] >>
  disch_then (qspec_then `err` mp_tac) >>
  simp[] >>
  (impl_tac >- (fs[stack_limit_def] >> decide_tac)) >>
  disch_then (assume_tac o REWRITE_RULE []) >>
  `step_inst op = step_call op` by
    (map_every (fn q => qpat_x_assum q mp_tac)
       [`op <> Create`, `op <> Create2`, `is_call op`] >>
     rpt (pop_assum kall_tac) >>
     Cases_on `op` >> simp[is_call_def, step_inst_def]) >>
  simp[step_def, handle_def, bind_def, ignore_bind_def, return_def,
       get_current_context_def] >>
  simp[Abbr `final`, Abbr `returned`, Abbr `prepared`,
       execution_state_component_equality, context_component_equality]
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
  (evm_Stack ss * evm_PC pc * evm_GasUsed g * evm_MsgParams p *
   evm_Memory m * evm_Rollback rb * evm_Msdomain d * evm_ReturnData rd *
   evm_JumpDest j * evm_Exception e * evm_CachedRB cb * evm_Contexts cs *
   evm_AddRefund ar * evm_SubRefund sr * evm_Logs l *
   cond (6 + vOff <= LENGTH ss /\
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
         cCost = (if call_inst = Call /\ 0 < value /\ account_empty toAccount
                  then new_account_cost else 0) /\
         delegate_check toAccount.code
           (msdomain_add addr d) (accesses_add addr rb) dCost newRb newDom /\
         mCost = memory_cost m offset sz /\
         call_gas value gas (p.gasLimit - g) mCost
           (access_cost rb addr + vCost + cCost + dCost) = (dynamicGas,stipend) /\
         gasCost = static_gas call_inst + dynamicGas + mCost /\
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
   evm_GasUsed (g + gasCost) * evm_MsgParams p *
   evm_Memory (buffer_write retOffset [] em) *
   evm_Rollback newRb * evm_Msdomain newDom * evm_ReturnData [] *
   evm_JumpDest j * evm_Exception e * evm_CachedRB cb * evm_Contexts cs *
   evm_AddRefund ar * evm_SubRefund sr * evm_Logs l)
Proof
  disch_then (fn exception_guard =>
  irule IMP_EVM_SPEC >> rpt strip_tac >>
  qmatch_goalsub_rename_tac `evm2set_without dom es0 = _` >>
  rewrite_tac[STAR_evm2set, GSYM STAR_ASSOC, STAR_CODE_POOL_evm2set] >>
  qmatch_goalsub_abbrev_tac `b ==> _` >>
  reverse (Cases_on `b`) >- simp[] >>
  pop_assum (strip_assume_tac o REWRITE_RULE[markerTheory.Abbrev_def]) >>
  full_simp_tac pure_ss [CODE_POOL_evm2set] >>
  `~ISR (FST es0)` by
    (qpat_x_assum `ISL _` mp_tac >> simp[] >>
     Cases_on `FST es0` >> simp[]) >>
  `(SND es0).contexts =
    (FST (HD (SND es0).contexts), SND (HD (SND es0).contexts))::cs` by
    (Cases_on `(SND es0).contexts` >> fs[wf_state_def]) >>
  mp_tac (Q.INST
    [`es` |-> `SND (es0 : (unit + exception option) # execution_state)`,
     `caller` |-> `FST (HD (SND (es0 : (unit + exception option) # execution_state)).contexts)`,
     `op` |-> `call_inst`]
    (PURE_REWRITE_RULE [EQT_INTRO exception_guard, AND_CLAUSES]
      (SPEC_ALL step_precompile_exception_exact))) >>
  (impl_tac >- gvs[]) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `step (SND es0) = result` >>
  `wf_state (SND result)` by
    (qpat_x_assum `step (SND es0) = result` (fn th =>
       pure_rewrite_tac[GSYM th]) >>
     irule step_preserves_wf_state >> simp[]) >>
  qexists_tac `result` >>
  simp[] >>
  conj_tac >-
    (simp[Abbr `result`] >> Cases_on `FST es0` >> gvs[]) >>
  simp[Abbr `result`, evm2set_without_def, evm2set_def, EXTENSION,
       evm2set_on_def] >>
  Cases >> simp[numberTheory.PUSH_IN_INTO_IF] >>
  rw[Once EQ_IMP_THM] >> gvs[])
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
