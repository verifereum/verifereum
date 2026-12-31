Theory vfmCallCollect
Ancestors
  arithmetic combin finite_map finite_set list option pair pred_set
  vfmTypes vfmBuffer vfmConstants vfmState vfmContext vfmExecution vfmExecutionProp
  vfmContextLength vfmDecreasesGas vfmDomainCollection vfmRunCall vfmRunWithinFrame
  vfmStepLength vfmWfState vfmCalldataBound

Theorem step_collect_not_outside:
  s.msdomain = Collect dd /\ step s = (r,s') ==>
  r <> INR (SOME (OutsideDomain x))
Proof
  strip_tac >>
  mp_tac step_computes_minimal_domain >>
  rewrite_tac[computes_minimal_domain_def] >>
  disch_then drule >> simp[]
QED

Theorem run_call_preserves_collect:
  es.msdomain = Collect dd /\ run_call es = SOME (r,es') ==>
  ?dd'. es'.msdomain = Collect dd'
Proof
  strip_tac >>
  `(\p. ?d. (SND p).msdomain = Collect d) (r,es')` suffices_by simp[] >>
  irule (MP_CANON WhileTheory.OWHILE_INV_IND) >>
  qexists_tac `\(r,s). ISL r /\ LENGTH es.contexts <= LENGTH s.contexts` >>
  qexists_tac `step o SND` >>
  qexists_tac `(INL () : unit + exception option,es)` >>
  simp[] >>
  reverse conj_tac >- fs[run_call_def, GREATER_EQ, UNCURRY] >>
  qx_gen_tac `st` >> PairCases_on `st` >> simp[] >> strip_tac >>
  Cases_on `step st1` >> simp[] >>
  irule step_preserves_collect >> metis_tac[]
QED

Definition call_exn_safe_def:
  call_exn_safe P m Q <=>
    !s r t. P s /\ m s = (r,t) ==>
      Q t /\ (!e. r = INR e ==> e <> SOME Impossible /\ e <> SOME Unimplemented)
End

Theorem call_exn_safe_consequence[local]:
  (!s. P' s ==> P s) /\ call_exn_safe P m Q /\ (!s. Q s ==> Q' s) ==>
  call_exn_safe P' m Q'
Proof
  simp[call_exn_safe_def] >> metis_tac[]
QED

Theorem call_exn_safe_bind[local]:
  call_exn_safe P g R /\ (!x. call_exn_safe R (f x) Q) /\
  (!s. R s ==> Q s) ==> call_exn_safe P (bind g f) Q
Proof
  rw[call_exn_safe_def, bind_def] >>
  Cases_on `g s` >> Cases_on `q` >> gvs[] >> metis_tac[]
QED

Theorem call_exn_safe_bind_invariant[local]:
  call_exn_safe P g Inv /\ (!x. call_exn_safe Inv (f x) Inv) ==>
  call_exn_safe P (bind g f) Inv
Proof
  strip_tac >> irule call_exn_safe_bind >> metis_tac[]
QED

Theorem call_exn_safe_return[local]:
  call_exn_safe P (return x) P
Proof
  simp[call_exn_safe_def, return_def]
QED

Theorem call_exn_safe_fail[local]:
  e <> Impossible /\ e <> Unimplemented ==> call_exn_safe P (fail e) P
Proof
  simp[call_exn_safe_def, fail_def]
QED

Theorem call_exn_safe_assert[local]:
  e <> Impossible /\ e <> Unimplemented ==>
  call_exn_safe P (assert b e) P
Proof
  Cases_on `b` >> simp[call_exn_safe_def, assert_def]
QED

Theorem call_exn_safe_finish[local]:
  call_exn_safe P finish P /\ call_exn_safe P revert P
Proof
  simp[call_exn_safe_def, finish_def, revert_def]
QED

Theorem call_exn_safe_get_current_context[local]:
  call_exn_safe (\s. s.contexts <> []) get_current_context
    (\s. s.contexts <> [])
Proof
  rw[call_exn_safe_def] >> gvs[get_current_context_def, return_def]
QED

Theorem call_exn_safe_set_current_context[local]:
  call_exn_safe (\s. s.contexts <> []) (set_current_context c)
    (\s. s.contexts <> [])
Proof
  rw[call_exn_safe_def] >> gvs[set_current_context_def, return_def]
QED

Theorem call_exn_safe_original[local]:
  call_exn_safe (\s. s.contexts <> []) get_original
    (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (set_original a)
    (\s. s.contexts <> [])
Proof
  rw[call_exn_safe_def] >> gvs[get_original_def, set_original_def, return_def]
QED

Theorem call_exn_safe_state_readers[local]:
  call_exn_safe P get_num_contexts P /\
  call_exn_safe P get_tx_params P /\
  call_exn_safe P get_accounts P /\
  call_exn_safe P get_tStorage P /\
  call_exn_safe P get_rollback P
Proof
  simp[call_exn_safe_def, get_num_contexts_def, get_tx_params_def,
       get_accounts_def, get_tStorage_def, get_rollback_def, return_def]
QED

Theorem call_exn_safe_state_updates[local]:
  call_exn_safe (\s. s.contexts <> []) (update_accounts f) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (set_tStorage ts) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (set_rollback rb) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (set_domain d) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (add_to_delete a) (\s. s.contexts <> [])
Proof
  rw[call_exn_safe_def] >>
  gvs[update_accounts_def, set_tStorage_def, set_rollback_def,
      set_domain_def, add_to_delete_def, return_def]
QED

Theorem call_exn_safe_context_readers[local]:
  call_exn_safe (\s. s.contexts <> []) get_gas_left (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) get_callee (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) get_caller (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) get_value (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) get_output_to (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) get_return_data (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) get_static (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) get_current_code (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) get_call_data (\s. s.contexts <> [])
Proof
  rewrite_tac[get_gas_left_def, get_callee_def, get_caller_def, get_value_def,
    get_output_to_def, get_return_data_def, get_static_def,
    get_current_code_def, get_call_data_def] >>
  rpt conj_tac >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_get_current_context, call_exn_safe_return]
QED

Theorem call_exn_safe_context_updates[local]:
  call_exn_safe (\s. s.contexts <> []) (set_return_data rd) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (set_jump_dest jd) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (push_logs ls) (\s. s.contexts <> [])
Proof
  rewrite_tac[set_return_data_def, set_jump_dest_def, push_logs_def] >>
  rpt conj_tac >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_get_current_context, call_exn_safe_set_current_context]
QED

Theorem call_exn_safe_consume_gas[local]:
  call_exn_safe (\s. s.contexts <> []) (consume_gas n) (\s. s.contexts <> [])
Proof
  rewrite_tac[consume_gas_def, ignore_bind_def] >>
  irule call_exn_safe_bind_invariant >>
  reverse conj_tac >- simp[call_exn_safe_get_current_context] >>
  gen_tac >> simp[] >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_assert, call_exn_safe_set_current_context]
QED

Theorem call_exn_safe_stack[local]:
  call_exn_safe (\s. s.contexts <> []) (pop_stack n) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (push_stack v) (\s. s.contexts <> [])
Proof
  rewrite_tac[pop_stack_def, push_stack_def, ignore_bind_def] >>
  conj_tac >> irule call_exn_safe_bind_invariant >>
  (reverse conj_tac >- simp[call_exn_safe_get_current_context]) >>
  gen_tac >> simp[] >> irule call_exn_safe_bind_invariant >>
  (reverse conj_tac >- simp[call_exn_safe_assert]) >>
  gen_tac >> simp[]
  >- (irule call_exn_safe_bind_invariant >>
      simp[call_exn_safe_set_current_context, call_exn_safe_return]) >>
  simp[call_exn_safe_set_current_context]
QED

Theorem call_exn_safe_inc_pc_or_jump[local]:
  call_exn_safe (\s. s.contexts <> []) (inc_pc_or_jump op) (\s. s.contexts <> [])
Proof
  rewrite_tac[inc_pc_or_jump_def] >>
  Cases_on `is_call op` >- simp[call_exn_safe_return] >>
  simp[] >> irule call_exn_safe_bind_invariant >>
  reverse conj_tac >- simp[call_exn_safe_get_current_context] >>
  qx_gen_tac `ctx` >> simp[] >>
  Cases_on `ctx.jumpDest` >- simp[call_exn_safe_set_current_context] >>
  simp[ignore_bind_def] >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_assert, call_exn_safe_set_current_context]
QED

Theorem call_exn_safe_step_binop[local]:
  call_exn_safe (\s. s.contexts <> []) (step_binop op f) (\s. s.contexts <> [])
Proof
  rewrite_tac[step_binop_def, ignore_bind_def] >>
  irule call_exn_safe_bind_invariant >>
  reverse conj_tac >- simp[call_exn_safe_stack] >>
  gen_tac >> simp[] >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_consume_gas, call_exn_safe_stack]
QED

Theorem call_exn_safe_step_monop[local]:
  call_exn_safe (\s. s.contexts <> []) (step_monop op f) (\s. s.contexts <> [])
Proof
  rewrite_tac[step_monop_def, ignore_bind_def] >>
  irule call_exn_safe_bind_invariant >>
  reverse conj_tac >- simp[call_exn_safe_stack] >>
  gen_tac >> simp[] >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_consume_gas, call_exn_safe_stack]
QED

Theorem call_exn_safe_step_modop[local]:
  call_exn_safe (\s. s.contexts <> []) (step_modop op f) (\s. s.contexts <> [])
Proof
  rewrite_tac[step_modop_def, ignore_bind_def] >>
  irule call_exn_safe_bind_invariant >>
  reverse conj_tac >- simp[call_exn_safe_stack] >>
  gen_tac >> simp[] >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_consume_gas, call_exn_safe_stack]
QED

Theorem call_exn_safe_step_context[local]:
  call_exn_safe (\s. s.contexts <> []) (step_context op f) (\s. s.contexts <> [])
Proof
  rewrite_tac[step_context_def, ignore_bind_def] >>
  irule call_exn_safe_bind_invariant >>
  reverse conj_tac >- simp[call_exn_safe_consume_gas] >>
  gen_tac >> simp[] >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_get_current_context, call_exn_safe_stack]
QED

Theorem call_exn_safe_drain_state_gas_reservoir[local]:
  call_exn_safe (\s. s.contexts <> []) drain_state_gas_reservoir
    (\s. s.contexts <> [])
Proof
  rewrite_tac[drain_state_gas_reservoir_def, ignore_bind_def] >>
  irule call_exn_safe_bind_invariant >>
  reverse conj_tac >- simp[call_exn_safe_get_current_context] >>
  gen_tac >> simp[] >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_set_current_context, call_exn_safe_return]
QED

Theorem call_exn_safe_step_txParams[local]:
  call_exn_safe (\s. s.contexts <> []) (step_txParams op f) (\s. s.contexts <> [])
Proof
  rewrite_tac[step_txParams_def, ignore_bind_def] >>
  irule call_exn_safe_bind_invariant >>
  reverse conj_tac >- simp[call_exn_safe_consume_gas] >>
  gen_tac >> simp[] >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_state_readers, call_exn_safe_stack]
QED

Theorem call_exn_safe_step_dupn[local]:
  call_exn_safe (\s. s.contexts <> []) step_dupn (\s. s.contexts <> [])
Proof
  rewrite_tac[step_dupn_def, ignore_bind_def] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_consume_gas,
         call_exn_safe_get_current_context, call_exn_safe_assert] >>
       gen_tac >> simp[]) >>
  simp[call_exn_safe_stack]
QED

Theorem call_exn_safe_step_swapn[local]:
  call_exn_safe (\s. s.contexts <> []) step_swapn (\s. s.contexts <> [])
Proof
  rewrite_tac[step_swapn_def, ignore_bind_def] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_consume_gas,
         call_exn_safe_get_current_context, call_exn_safe_assert] >>
       gen_tac >> simp[]) >>
  simp[call_exn_safe_set_current_context]
QED

Theorem call_exn_safe_step_exchange[local]:
  call_exn_safe (\s. s.contexts <> []) step_exchange (\s. s.contexts <> [])
Proof
  rewrite_tac[step_exchange_def, ignore_bind_def] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_consume_gas,
         call_exn_safe_get_current_context, call_exn_safe_assert] >>
       gen_tac >> simp[]) >>
  simp[call_exn_safe_set_current_context]
QED

Theorem call_exn_safe_domain_check[local]:
  call_exn_safe (\s. s.contexts <> []) cont (\s. s.contexts <> []) ==>
  call_exn_safe (\s. s.contexts <> []) (domain_check err check dom_add cont)
    (\s. s.contexts <> [])
Proof
  pure_rewrite_tac[call_exn_safe_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  Cases_on `s.msdomain`
  >- (gvs[domain_check_def] >> Cases_on `check d` >>
      gvs[fail_def] >> metis_tac[]) >>
  gvs[domain_check_def, ignore_bind_def, bind_def, set_domain_def, return_def] >>
  first_x_assum (qspec_then `s with msdomain := Collect (dom_add d)` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem call_exn_safe_memory[local]:
  call_exn_safe (\s. s.contexts <> []) (memory_expansion_info offset sz)
    (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (expand_memory n) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (read_memory offset sz) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (write_memory offset bytes) (\s. s.contexts <> [])
Proof
  rewrite_tac[memory_expansion_info_def, expand_memory_def,
    read_memory_def, write_memory_def] >>
  rpt conj_tac >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_get_current_context, call_exn_safe_return,
    call_exn_safe_set_current_context]
QED

Theorem call_exn_safe_access[local]:
  call_exn_safe (\s. s.contexts <> []) (access_address a) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (access_slot x) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (ensure_storage_in_domain a) (\s. s.contexts <> [])
Proof
  rewrite_tac[access_address_def, access_slot_def, ensure_storage_in_domain_def] >>
  rpt conj_tac >> irule call_exn_safe_domain_check >>
  rw[call_exn_safe_def] >> gvs[return_def]
QED

Theorem call_exn_safe_get_code[local]:
  call_exn_safe P (get_code a) P
Proof
  rewrite_tac[get_code_def] >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_state_readers, call_exn_safe_return]
QED

Theorem call_exn_safe_storage_updates[local]:
  call_exn_safe (\s. s.contexts <> []) (write_storage a k v) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (write_transient_storage a k v) (\s. s.contexts <> [])
Proof
  rewrite_tac[write_storage_def, write_transient_storage_def] >>
  conj_tac >- simp[call_exn_safe_state_updates] >>
  irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_state_readers, call_exn_safe_state_updates]
QED

Theorem call_exn_safe_get_return_data_check[local]:
  call_exn_safe (\s. s.contexts <> []) (get_return_data_check off sz) (\s. s.contexts <> [])
Proof
  rewrite_tac[get_return_data_check_def, ignore_bind_def] >>
  irule call_exn_safe_bind_invariant >>
  reverse conj_tac >- simp[call_exn_safe_context_readers] >>
  gen_tac >> simp[] >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_assert, call_exn_safe_return]
QED

Theorem call_exn_safe_update_gas_refund[local]:
  call_exn_safe (\s. s.contexts <> []) (update_gas_refund deltas) (\s. s.contexts <> [])
Proof
  Cases_on `deltas` >> rewrite_tac[update_gas_refund_def] >>
  irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_get_current_context, call_exn_safe_set_current_context]
QED

Theorem call_exn_safe_credit_state_gas_refund[local]:
  call_exn_safe (\s. s.contexts <> []) (credit_state_gas_refund n)
    (\s. s.contexts <> [])
Proof
  rewrite_tac[credit_state_gas_refund_def, LET_THM] >> BETA_TAC >>
  irule call_exn_safe_bind_invariant >>
  reverse conj_tac >- simp[call_exn_safe_get_current_context] >>
  gen_tac >> simp[call_exn_safe_set_current_context]
QED

Theorem call_exn_safe_charge_state_gas[local]:
  call_exn_safe (\s. s.contexts <> []) (charge_state_gas n)
    (\s. s.contexts <> [])
Proof
  rewrite_tac[charge_state_gas_def] >>
  irule call_exn_safe_bind_invariant >>
  reverse conj_tac >- simp[call_exn_safe_get_current_context] >>
  gen_tac >> simp[] >>
  IF_CASES_TAC >- simp[call_exn_safe_set_current_context] >>
  IF_CASES_TAC
  >- (simp[ignore_bind_def, LET_THM] >>
      rpt (irule call_exn_safe_bind_invariant >>
           reverse conj_tac >- simp[call_exn_safe_set_current_context,
             call_exn_safe_get_current_context, call_exn_safe_consume_gas] >>
           gen_tac >> simp[]) >>
      simp[call_exn_safe_set_current_context]) >>
  simp[call_exn_safe_fail]
QED

Theorem call_exn_safe_state_gas_refund_branch[local]:
  call_exn_safe (\s. s.contexts <> [])
    (if c = 0 then return () else credit_state_gas_refund c)
    (\s. s.contexts <> [])
Proof
  Cases_on `c = 0` >> simp[call_exn_safe_return,
    call_exn_safe_credit_state_gas_refund]
QED

Theorem call_exn_safe_charge_new_account[local]:
  call_exn_safe (\s. s.contexts <> []) (charge_new_account b)
    (\s. s.contexts <> [])
Proof
  Cases_on `b` >> simp[charge_new_account_def, call_exn_safe_return,
    call_exn_safe_charge_state_gas]
QED

Theorem call_exn_safe_credit_new_account[local]:
  call_exn_safe (\s. s.contexts <> []) (credit_new_account b)
    (\s. s.contexts <> [])
Proof
  Cases_on `b` >> simp[credit_new_account_def, call_exn_safe_return,
    call_exn_safe_credit_state_gas_refund]
QED

Theorem call_exn_safe_assert_not_static[local]:
  call_exn_safe (\s. s.contexts <> []) assert_not_static (\s. s.contexts <> [])
Proof
  rewrite_tac[assert_not_static_def] >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_context_readers, call_exn_safe_assert]
QED

Theorem call_exn_safe_simple_opcodes[local]:
  call_exn_safe (\s. s.contexts <> []) step_exp (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) step_balance (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) step_call_data_load (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) step_ext_code_size (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) step_ext_code_hash (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) step_keccak256 (\s. s.contexts <> [])
Proof
  rewrite_tac[step_exp_def, step_balance_def, step_call_data_load_def,
    step_ext_code_size_def, step_ext_code_hash_def, step_keccak256_def, ignore_bind_def] >>
  rpt conj_tac >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_stack, call_exn_safe_consume_gas,
         call_exn_safe_state_readers, call_exn_safe_access,
         call_exn_safe_context_readers, call_exn_safe_memory] >>
       gen_tac >> simp[]) >>
  simp[call_exn_safe_stack]
QED

Theorem call_exn_safe_environment_memory_stack[local]:
  call_exn_safe (\s. s.contexts <> []) step_block_hash (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) step_blob_hash (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) step_self_balance (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) step_mload (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (step_mstore op) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) step_jump (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) step_jumpi (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (step_push n ws) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) step_pop (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (step_dup n) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (step_swap n) (\s. s.contexts <> []) /\
  call_exn_safe (\s. s.contexts <> []) (step_log n) (\s. s.contexts <> [])
Proof
  rewrite_tac[step_block_hash_def, step_blob_hash_def, step_self_balance_def,
    step_mload_def, step_mstore_def, step_jump_def, step_jumpi_def, step_push_def,
    step_pop_def, step_dup_def, step_swap_def, step_log_def, ignore_bind_def] >>
  rpt conj_tac >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_stack, call_exn_safe_consume_gas,
         call_exn_safe_state_readers, call_exn_safe_context_readers,
         call_exn_safe_memory, call_exn_safe_get_current_context,
         call_exn_safe_assert, call_exn_safe_assert_not_static] >>
       gen_tac >> simp[]) >>
  simp[call_exn_safe_stack, call_exn_safe_consume_gas, call_exn_safe_memory,
    call_exn_safe_context_updates, call_exn_safe_set_current_context]
QED

Theorem call_exn_safe_step_return[local]:
  call_exn_safe (\s. s.contexts <> []) (step_return b) (\s. s.contexts <> [])
Proof
  rewrite_tac[step_return_def, ignore_bind_def] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_stack, call_exn_safe_consume_gas,
         call_exn_safe_memory, call_exn_safe_context_updates] >>
       gen_tac >> simp[]) >>
  Cases_on `b` >> simp[call_exn_safe_finish]
QED

Theorem call_exn_safe_copy_to_memory[local]:
  (!reader. src = SOME reader ==>
    call_exn_safe (\s. s.contexts <> []) reader (\s. s.contexts <> [])) ==>
  call_exn_safe (\s. s.contexts <> []) (copy_to_memory gas off srcOff sz src)
    (\s. s.contexts <> [])
Proof
  strip_tac >> Cases_on `src`
  >- (Cases_on `max_expansion_range (off,sz) (srcOff,sz)` >>
      simp[copy_to_memory_def, ignore_bind_def] >>
      rpt (irule call_exn_safe_bind_invariant >>
           reverse conj_tac >- simp[call_exn_safe_memory, call_exn_safe_consume_gas] >>
           gen_tac >> simp[]) >> simp[call_exn_safe_memory]) >>
  gvs[] >> simp[copy_to_memory_def, ignore_bind_def] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_memory, call_exn_safe_consume_gas] >>
       gen_tac >> simp[]) >>
  simp[call_exn_safe_memory]
QED

Theorem call_exn_safe_step_copy_to_memory[local]:
  (!reader. src = SOME reader ==>
    call_exn_safe (\s. s.contexts <> []) reader (\s. s.contexts <> [])) ==>
  call_exn_safe (\s. s.contexts <> []) (step_copy_to_memory op src) (\s. s.contexts <> [])
Proof
  strip_tac >> rewrite_tac[step_copy_to_memory_def] >>
  irule call_exn_safe_bind_invariant >> reverse conj_tac >- simp[call_exn_safe_stack] >>
  gen_tac >> simp[] >> irule call_exn_safe_copy_to_memory >> simp[]
QED

Theorem call_exn_safe_step_return_data_copy[local]:
  call_exn_safe (\s. s.contexts <> []) step_return_data_copy (\s. s.contexts <> [])
Proof
  rewrite_tac[step_return_data_copy_def] >>
  irule call_exn_safe_bind_invariant >> reverse conj_tac >- simp[call_exn_safe_stack] >>
  gen_tac >> simp[] >> irule call_exn_safe_copy_to_memory >>
  simp[call_exn_safe_get_return_data_check]
QED

Theorem call_exn_safe_step_ext_code_copy[local]:
  call_exn_safe (\s. s.contexts <> []) step_ext_code_copy (\s. s.contexts <> [])
Proof
  rewrite_tac[step_ext_code_copy_def] >>
  irule call_exn_safe_bind_invariant >> reverse conj_tac >- simp[call_exn_safe_stack] >>
  gen_tac >> simp[] >> irule call_exn_safe_bind_invariant >>
  reverse conj_tac >- simp[call_exn_safe_access] >>
  gen_tac >> simp[] >> irule call_exn_safe_copy_to_memory >> simp[call_exn_safe_get_code]
QED

Theorem call_exn_safe_step_sstore_gas_consumption[local]:
  call_exn_safe (\s. s.contexts <> []) (step_sstore_gas_consumption a k v)
    (\s. s.contexts <> [])
Proof
  rewrite_tac[step_sstore_gas_consumption_def, ignore_bind_def] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_context_readers, call_exn_safe_assert,
         call_exn_safe_state_readers, call_exn_safe_original, call_exn_safe_access,
         call_exn_safe_update_gas_refund, call_exn_safe_state_gas_refund_branch,
         call_exn_safe_consume_gas] >> gen_tac >> simp[]) >>
  simp[call_exn_safe_charge_state_gas]
QED

Theorem call_exn_safe_step_sstore[local]:
  call_exn_safe (\s. s.contexts <> []) (step_sstore transient) (\s. s.contexts <> [])
Proof
  Cases_on `transient` >> rewrite_tac[step_sstore_def, ignore_bind_def] >> simp[] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_stack, call_exn_safe_context_readers,
         call_exn_safe_consume_gas, call_exn_safe_step_sstore_gas_consumption,
         call_exn_safe_assert_not_static] >> gen_tac >> simp[]) >>
  simp[call_exn_safe_storage_updates]
QED

Theorem call_exn_safe_step_sload[local]:
  call_exn_safe (\s. s.contexts <> []) (step_sload transient) (\s. s.contexts <> [])
Proof
  Cases_on `transient` >> rewrite_tac[step_sload_def, ignore_bind_def] >> simp[] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_stack, call_exn_safe_context_readers,
         call_exn_safe_return, call_exn_safe_access, call_exn_safe_consume_gas,
         call_exn_safe_state_readers] >> gen_tac >> simp[]) >>
  simp[call_exn_safe_stack]
QED

Theorem call_exn_safe_step_self_destruct[local]:
  call_exn_safe (\s. s.contexts <> []) step_self_destruct (\s. s.contexts <> [])
Proof
  rewrite_tac[step_self_destruct_def, ignore_bind_def] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_stack, call_exn_safe_access,
         call_exn_safe_context_readers, call_exn_safe_context_updates,
         call_exn_safe_state_readers, call_exn_safe_consume_gas,
         call_exn_safe_assert_not_static, call_exn_safe_state_updates,
         call_exn_safe_original, call_exn_safe_charge_new_account] >>
       gen_tac >> simp[]) >>
  irule call_exn_safe_bind_invariant >> reverse conj_tac
  >- (IF_CASES_TAC >> simp[call_exn_safe_return, call_exn_safe_state_updates]) >>
  simp[call_exn_safe_finish]
QED

Theorem call_exn_safe_step_inst_noncall[local]:
  ~is_call op ==>
  call_exn_safe (\s. s.contexts <> []) (step_inst op) (\s. s.contexts <> [])
Proof
  Cases_on `op` >> simp[is_call_def, step_inst_def, step_msgParams_def,
    call_exn_safe_step_binop, call_exn_safe_step_monop, call_exn_safe_step_modop,
    call_exn_safe_step_context, call_exn_safe_step_txParams, call_exn_safe_simple_opcodes,
    call_exn_safe_environment_memory_stack, call_exn_safe_step_return,
    call_exn_safe_step_return_data_copy, call_exn_safe_step_ext_code_copy,
    call_exn_safe_step_sstore, call_exn_safe_step_sload, call_exn_safe_step_self_destruct,
    call_exn_safe_step_dupn, call_exn_safe_step_swapn, call_exn_safe_step_exchange,
    call_exn_safe_fail, call_exn_safe_consume_gas] >>
  rpt strip_tac
  >- (rewrite_tac[ignore_bind_def] >> irule call_exn_safe_bind_invariant >>
      simp[call_exn_safe_context_updates, call_exn_safe_finish]) >>
  irule call_exn_safe_step_copy_to_memory >> simp[call_exn_safe_context_readers]
QED

Theorem call_exn_safe_unuse_gas[local]:
  call_exn_safe (\s. s.contexts <> [] /\ n <= (FST (HD s.contexts)).gasUsed)
    (unuse_gas n) (\s. s.contexts <> [])
Proof
  rw[call_exn_safe_def] >>
  gvs[unuse_gas_def, get_current_context_def, bind_def, return_def,
      ignore_bind_def, assert_def, set_current_context_def]
QED

Theorem call_exn_safe_inc_pc[local]:
  call_exn_safe (\s. s.contexts <> []) inc_pc (\s. s.contexts <> [])
Proof
  rewrite_tac[inc_pc_def] >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_get_current_context, call_exn_safe_set_current_context]
QED

Theorem call_exn_safe_abort_unuse[local]:
  call_exn_safe (\s. s.contexts <> [] /\ n <= (FST (HD s.contexts)).gasUsed)
    (abort_unuse n) (\s. s.contexts <> [])
Proof
  rewrite_tac[abort_unuse_def, ignore_bind_def] >>
  irule call_exn_safe_bind_invariant >> reverse conj_tac
  >- simp[call_exn_safe_unuse_gas] >>
  gen_tac >> simp[] >> irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_stack, call_exn_safe_inc_pc]
QED

Theorem call_exn_safe_push_context[local]:
  call_exn_safe P (push_context crb) (\s. s.contexts <> [])
Proof
  rw[call_exn_safe_def] >> gvs[push_context_def, return_def]
QED

Theorem call_exn_safe_abort_create_exists[local]:
  call_exn_safe (\s. s.contexts <> []) (abort_create_exists a) (\s. s.contexts <> [])
Proof
  rewrite_tac[abort_create_exists_def, ignore_bind_def] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_state_updates, call_exn_safe_stack] >>
       gen_tac >> simp[]) >> simp[call_exn_safe_inc_pc]
QED

Theorem call_exn_safe_abort_create[local]:
  call_exn_safe (\s. s.contexts <> []) abort_create (\s. s.contexts <> [])
Proof
  rewrite_tac[abort_create_def, ignore_bind_def] >>
  irule call_exn_safe_bind_invariant >>
  simp[call_exn_safe_stack, call_exn_safe_inc_pc]
QED

Theorem call_exn_safe_withhold_create_gas[local]:
  call_exn_safe (\s. s.contexts <> []) withhold_create_gas
    (\s. s.contexts <> [])
Proof
  rewrite_tac[withhold_create_gas_def, ignore_bind_def] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_context_readers,
         call_exn_safe_consume_gas, call_exn_safe_return] >>
       gen_tac >> simp[]) >>
  simp[call_exn_safe_return]
QED

Theorem call_exn_safe_proceed_create[local]:
  call_exn_safe (\s. s.contexts <> []) (proceed_create sender addr value code gas)
    (\s. s.contexts <> [])
Proof
  rewrite_tac[proceed_create_def, ignore_bind_def] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_state_updates, call_exn_safe_state_readers,
         call_exn_safe_original, call_exn_safe_drain_state_gas_reservoir] >>
       gen_tac >> simp[]) >>
  simp[call_exn_safe_push_context]
QED

Theorem call_exn_safe_abort_call_value[local]:
  call_exn_safe (\s. s.contexts <> [] /\ n <= (FST (HD s.contexts)).gasUsed)
    (abort_call_value n) (\s. s.contexts <> [])
Proof
  rw[call_exn_safe_def] >>
  gvs[abort_call_value_def, push_stack_def, set_return_data_def,
    unuse_gas_def, inc_pc_def, get_current_context_def, set_current_context_def,
    bind_def, ignore_bind_def, return_def, assert_def, AllCaseEqs()]
QED

Theorem call_exn_safe_dispatch_precompiles[local]:
  fIN a precompile_addresses ==>
  call_exn_safe (\s. s.contexts <> []) (dispatch_precompiles a) (\s. s.contexts <> [])
Proof
  rw[call_exn_safe_def]
  >- metis_tac[dispatch_precompiles_preserves_nonempty_contexts, SND] >>
  drule_all dispatch_precompiles_inr_not_reverted_not_abort >>
  Cases_on `e` >> simp[vfm_abort_def] >> Cases_on `x` >> simp[vfm_abort_def]
QED

Theorem call_exn_safe_proceed_call[local]:
  call_exn_safe (\s. s.contexts <> [])
    (proceed_call op sender addr value argsOff argsSz code gas output)
    (\s. s.contexts <> [])
Proof
  rewrite_tac[proceed_call_def, ignore_bind_def] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_state_readers, call_exn_safe_memory,
         call_exn_safe_drain_state_gas_reservoir] >>
       gen_tac >> simp[]) >>
  irule call_exn_safe_bind_invariant >> reverse conj_tac
  >- (IF_CASES_TAC >> simp[call_exn_safe_state_updates, call_exn_safe_return]) >>
  gen_tac >> simp[] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_context_readers, call_exn_safe_push_context] >>
       gen_tac >> simp[]) >>
  IF_CASES_TAC >> simp[call_exn_safe_dispatch_precompiles, call_exn_safe_return]
QED

Definition call_success_safe_def:
  call_success_safe P m Q <=>
    call_exn_safe P m (\s. s.contexts <> []) /\
    (!s x t. P s /\ m s = (INL x,t) ==> Q x t)
End

Theorem call_success_safe_lift[local]:
  call_exn_safe P m R /\ (!s. R s ==> s.contexts <> []) ==>
  call_success_safe P m (\x s. R s)
Proof
  simp[call_success_safe_def, call_exn_safe_def] >> metis_tac[]
QED

Theorem call_success_safe_consequence[local]:
  (!s. P' s ==> P s) /\ call_success_safe P m Q /\
  (!x s. Q x s ==> Q' x s) ==> call_success_safe P' m Q'
Proof
  simp[call_success_safe_def, call_exn_safe_def] >> metis_tac[]
QED

Theorem call_success_safe_bind_exn[local]:
  call_success_safe P m R /\
  (!x. call_exn_safe (R x) (f x) (\s. s.contexts <> [])) ==>
  call_exn_safe P (bind m f) (\s. s.contexts <> [])
Proof
  rw[call_success_safe_def, call_exn_safe_def, bind_def] >>
  Cases_on `m s` >> Cases_on `q` >> gvs[] >> metis_tac[]
QED

Theorem call_success_safe_consume_gas[local]:
  call_success_safe (\s. s.contexts <> []) (consume_gas n)
    (\x s. s.contexts <> [] /\ n <= (FST (HD s.contexts)).gasUsed)
Proof
  rewrite_tac[call_success_safe_def] >>
  conj_tac >- simp[call_exn_safe_consume_gas] >>
  rw[] >> gvs[consume_gas_def, bind_def, ignore_bind_def, assert_def,
    get_current_context_def, set_current_context_def, return_def, AllCaseEqs()]
QED

Theorem call_exn_safe_backed_get_current_context[local]:
  call_exn_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    get_current_context
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
Proof
  rw[call_exn_safe_def, get_current_context_def, return_def] >> gvs[]
QED

Theorem call_exn_safe_backed_get_accounts[local]:
  call_exn_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    get_accounts
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
Proof
  rw[call_exn_safe_def, get_accounts_def, return_def]
QED

Theorem call_exn_safe_backed_memory_expansion_info[local]:
  call_exn_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    (memory_expansion_info offset sz)
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
Proof
  rw[call_exn_safe_def, memory_expansion_info_def, get_current_context_def,
     bind_def, ignore_bind_def, return_def] >> gvs[]
QED

Theorem call_exn_safe_backed_access_address[local]:
  call_exn_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    (access_address a)
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
Proof
  rw[call_exn_safe_def] >> Cases_on `s.msdomain` >>
  gvs[access_address_def, domain_check_def, fail_def, ignore_bind_def, bind_def,
      set_domain_def, return_def, LET_THM, AllCaseEqs()]
QED

Theorem call_exn_safe_backed_pop_stack[local]:
  call_exn_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    (pop_stack n)
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
Proof
  rw[call_exn_safe_def, pop_stack_def, get_current_context_def, bind_def,
     ignore_bind_def, assert_def, set_current_context_def, return_def,
     AllCaseEqs()] >> gvs[]
QED

Definition call_spill_backed_def[local]:
  call_spill_backed k s <=>
    s.contexts <> [] /\
    k + (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed
End

Theorem call_success_safe_credit_readers[local]:
  call_success_safe (\s. call_spill_backed n s) get_accounts (\x s. call_spill_backed n s) /\
  call_success_safe (\s. call_spill_backed n s) get_num_contexts (\x s. call_spill_backed n s) /\
  call_success_safe (\s. call_spill_backed n s) get_gas_left (\x s. call_spill_backed n s)
Proof
  rpt conj_tac >> ho_match_mp_tac call_success_safe_lift >>
  (conj_tac >- (rw[call_exn_safe_def] >>
    gvs[call_spill_backed_def, get_accounts_def, get_num_contexts_def,
        get_gas_left_def, bind_def, get_current_context_def, return_def,
        AllCaseEqs()]) >> simp[call_spill_backed_def])
QED

Theorem call_success_safe_credit_return[local]:
  call_success_safe (\s. call_spill_backed n s) (return v) (\x s. call_spill_backed n s)
Proof
  rewrite_tac[call_success_safe_def] >>
  conj_tac >- simp[call_exn_safe_def, return_def, call_spill_backed_def] >>
  simp[return_def, call_spill_backed_def]
QED

Theorem call_success_safe_credit_context_effects[local]:
  call_success_safe (\s. call_spill_backed n s) assert_not_static (\x s. call_spill_backed n s) /\
  call_success_safe (\s. call_spill_backed n s) (expand_memory amount) (\x s. call_spill_backed n s) /\
  call_success_safe (\s. call_spill_backed n s) (read_memory off sz) (\x s. call_spill_backed n s) /\
  call_success_safe (\s. call_spill_backed n s) get_callee (\x s. call_spill_backed n s) /\
  call_success_safe (\s. call_spill_backed n s) (set_return_data rd) (\x s. call_spill_backed n s)
Proof
  rpt conj_tac >> ho_match_mp_tac call_success_safe_lift >>
  (conj_tac >- (rw[call_exn_safe_def] >>
    gvs[call_spill_backed_def, assert_not_static_def, get_static_def,
        expand_memory_def, read_memory_def, get_callee_def,
        set_return_data_def, bind_def, ignore_bind_def,
        get_current_context_def, set_current_context_def, assert_def,
        return_def, AllCaseEqs()]) >> simp[call_spill_backed_def])
QED

Theorem call_success_safe_consume_gas_gain[local]:
  k <= n ==>
  call_success_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    (consume_gas n) (\x s. call_spill_backed k s)
Proof
  strip_tac >> rewrite_tac[call_success_safe_def] >>
  conj_tac >- (irule call_exn_safe_consequence >>
    qexistsl_tac [`\s. s.contexts <> []`, `\s. s.contexts <> []`] >>
    simp[call_exn_safe_consume_gas]) >>
  rpt strip_tac >>
  qpat_x_assum `consume_gas n s = _` mp_tac >>
  simp[call_spill_backed_def, consume_gas_def, get_current_context_def,
       bind_def, ignore_bind_def, assert_def, set_current_context_def,
       return_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[call_spill_backed_def] >> decide_tac
QED

Theorem call_success_safe_consume_gas_stipend[local]:
  call_success_safe (\s. call_spill_backed k s) (consume_gas n)
    (\x s. call_spill_backed (n + k) s)
Proof
  rewrite_tac[call_success_safe_def] >>
  conj_tac >- (irule call_exn_safe_consequence >>
    qexistsl_tac [`\s. s.contexts <> []`, `\s. s.contexts <> []`] >>
    simp[call_exn_safe_consume_gas, call_spill_backed_def]) >>
  rpt strip_tac >>
  qpat_x_assum `consume_gas n s = _` mp_tac >>
  simp[call_spill_backed_def, consume_gas_def, get_current_context_def,
       bind_def, ignore_bind_def, assert_def, set_current_context_def,
       return_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[call_spill_backed_def] >> decide_tac
QED

Theorem call_success_safe_diff_charge_state_gas[local]:
  call_success_safe (\s. call_spill_backed k s) (charge_state_gas n) (\x s. call_spill_backed k s)
Proof
  rewrite_tac[call_success_safe_def] >>
  conj_tac >- (irule call_exn_safe_consequence >>
    qexistsl_tac [`\s. s.contexts <> []`, `\s. s.contexts <> []`] >>
    simp[call_exn_safe_charge_state_gas, call_spill_backed_def]) >>
  rw[call_spill_backed_def, charge_state_gas_def, bind_def, ignore_bind_def,
     get_current_context_def, set_current_context_def, consume_gas_def,
     assert_def, return_def, fail_def, COND_RATOR, LET_THM, AllCaseEqs()] >>
  rpt IF_CASES_TAC >>
  gvs[AllCaseEqs()] >>
  decide_tac
QED

Theorem call_success_safe_diff_credit_state_gas_refund[local]:
  call_success_safe (\s. call_spill_backed k s) (credit_state_gas_refund n) (\x s. call_spill_backed k s)
Proof
  rewrite_tac[call_success_safe_def] >>
  conj_tac >- (irule call_exn_safe_consequence >>
    qexistsl_tac [`\s. s.contexts <> []`, `\s. s.contexts <> []`] >>
    simp[call_exn_safe_credit_state_gas_refund, call_spill_backed_def]) >>
  rw[] >> qpat_x_assum `credit_state_gas_refund n s = _` mp_tac >>
  simp[call_spill_backed_def, credit_state_gas_refund_def, LET_THM,
       get_current_context_def, bind_def, set_current_context_def,
       return_def, MIN_DEF] >>
  rpt strip_tac >> gvs[call_spill_backed_def] >> decide_tac
QED

Theorem call_success_safe_diff_charge_new_account[local]:
  call_success_safe (\s. call_spill_backed k s) (charge_new_account b) (\x s. call_spill_backed k s)
Proof
  Cases_on `b`
  >- simp[charge_new_account_def, call_success_safe_diff_charge_state_gas] >>
  simp[charge_new_account_def, call_success_safe_credit_return]
QED

Theorem call_success_safe_diff_credit_new_account[local]:
  call_success_safe (\s. call_spill_backed k s) (credit_new_account b) (\x s. call_spill_backed k s)
Proof
  Cases_on `b`
  >- simp[credit_new_account_def, call_success_safe_diff_credit_state_gas_refund] >>
  simp[credit_new_account_def, call_success_safe_credit_return]
QED

Theorem call_success_safe_backed_pop_stack[local]:
  call_success_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    (pop_stack n)
    (\x s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
Proof
  ho_match_mp_tac call_success_safe_lift >>
  simp[call_exn_safe_backed_pop_stack]
QED

Theorem call_success_safe_backed_memory_expansion_info[local]:
  call_success_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    (memory_expansion_info off sz)
    (\x s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
Proof
  ho_match_mp_tac call_success_safe_lift >>
  simp[call_exn_safe_backed_memory_expansion_info]
QED

Theorem call_success_safe_backed_access_address[local]:
  call_success_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    (access_address a)
    (\x s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
Proof
  ho_match_mp_tac call_success_safe_lift >>
  simp[call_exn_safe_backed_access_address]
QED

Theorem call_success_safe_backed_get_accounts[local]:
  call_success_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    get_accounts
    (\x s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
Proof
  ho_match_mp_tac call_success_safe_lift >>
  simp[call_exn_safe_backed_get_accounts]
QED

Theorem call_success_safe_bind_gen[local]:
  call_success_safe P m R /\ (!x. call_success_safe (R x) (f x) Q) ==>
  call_success_safe P (bind m f) Q
Proof
  rw[call_success_safe_def, call_exn_safe_def, bind_def] >>
  Cases_on `m s` >> Cases_on `q` >> gvs[] >> metis_tac[]
QED

Theorem call_success_safe_backed_delegate_resolution[local]:
  !accounts code.
  call_success_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    (case get_delegate code of
       NONE => return (code, 0)
     | SOME delegate => do
         cost <- access_address delegate;
         return ((lookup_account delegate accounts).code, cost)
       od)
    (\x s. s.contexts <> [] /\
           (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
Proof
  rpt gen_tac >>
  Cases_on `get_delegate code` >|
  [ (simp[] >> ho_match_mp_tac call_success_safe_lift >>
     simp[call_exn_safe_return]),
    (simp[] >>
     irule call_success_safe_bind_gen >>
     qexists_tac `\x s. s.contexts <> [] /\
       (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed` >>
     reverse conj_tac >- simp[call_success_safe_backed_access_address] >>
     gen_tac >> ho_match_mp_tac call_success_safe_lift >>
     simp[call_exn_safe_return]) ]
QED

Theorem call_gas_zero_costs[local]:
  call_gas value gas gasLeft 0 0 = (callGas, stipend) ==>
  stipend = callGas + (if 0 < value then call_stipend else 0)
Proof
  simp[call_gas_def] >> rpt strip_tac >>
  Cases_on `value = 0` >> gvs[call_stipend_def] >> decide_tac
QED

Theorem call_exn_safe_step_call[local]:
  call_exn_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    (step_call op) (\s. s.contexts <> [])
Proof
  rewrite_tac[step_call_def, ignore_bind_def] >> simp[] >>
  rpt (irule call_success_safe_bind_exn >>
       qexists_tac `\x s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed` >>
       reverse conj_tac >- simp[call_success_safe_backed_pop_stack,
         call_success_safe_backed_memory_expansion_info,
         call_success_safe_backed_access_address,
         call_success_safe_backed_get_accounts] >>
       gen_tac >> simp[]) >>
  pairarg_tac >> simp[] >>
  rpt (irule call_success_safe_bind_exn >>
       qexists_tac `\x s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed` >>
       reverse conj_tac >- simp[call_success_safe_backed_pop_stack,
         call_success_safe_backed_memory_expansion_info,
         call_success_safe_backed_access_address,
         call_success_safe_backed_get_accounts] >>
       gen_tac >> simp[]) >>
  pop_assum kall_tac >>
  irule call_success_safe_bind_exn >>
  qexists_tac `\x s. s.contexts <> [] /\
    (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed` >>
  reverse conj_tac >- irule call_success_safe_backed_delegate_resolution >>
  qx_gen_tac `code_cost` >> PairCases_on `code_cost` >> simp[] >>
  qmatch_goalsub_abbrev_tac `if 0 < value then call_value_cost else 0` >>
  qmatch_goalsub_abbrev_tac `consume_gas charge` >>
  `(if 0 < value then call_stipend else 0) <= charge` by
    (simp[Abbr `charge`, Abbr `value`, call_stipend_def, call_value_cost_def] >>
     IF_CASES_TAC >> simp[] >> decide_tac) >>
  irule call_success_safe_bind_exn >>
  qexists_tac `\x s. call_spill_backed
    (if 0 < value then call_stipend else 0) s` >>
  reverse conj_tac >- (irule call_success_safe_consume_gas_gain >> simp[]) >>
  gen_tac >> simp[] >>
  irule call_success_safe_bind_exn >>
  qexists_tac `\x s. call_spill_backed
    (if 0 < value then call_stipend else 0) s` >>
  reverse conj_tac >- simp[call_success_safe_diff_charge_new_account] >>
  gen_tac >> simp[] >>
  irule call_success_safe_bind_exn >>
  qexists_tac `\x s. call_spill_backed
    (if 0 < value then call_stipend else 0) s` >>
  reverse conj_tac
  >- (Cases_on `op = Call ∧ 0 < value` >>
      simp[call_success_safe_credit_context_effects,
           call_success_safe_credit_return]) >>
  gen_tac >> simp[] >>
  rpt (irule call_success_safe_bind_exn >>
       qexists_tac `\x s. call_spill_backed
         (if 0 < value then call_stipend else 0) s` >>
       reverse conj_tac >- simp[call_success_safe_credit_context_effects,
         call_success_safe_credit_readers] >>
       gen_tac >> simp[]) >>
  pairarg_tac >> simp[] >>
  `callGas + (if 0 < value then call_stipend else 0) = stipend` by
    (`stipend = callGas + (if 0 < value then call_stipend else 0)` by
       (irule call_gas_zero_costs >> goal_assum (drule_at Any)) >>
     pop_assum (fn th => rw[GSYM th])) >>
  irule call_success_safe_bind_exn >>
  qexists_tac `\x s. call_spill_backed stipend s` >>
  reverse conj_tac
  >- (irule call_success_safe_consequence >>
      qexistsl_tac [`\s. call_spill_backed
          (if 0 < value then call_stipend else 0) s`,
        `\x s. call_spill_backed
          (callGas + (if 0 < value then call_stipend else 0)) s`] >>
      simp[call_success_safe_consume_gas_stipend] >>
      rpt strip_tac >> gvs[call_spill_backed_def] >> decide_tac) >>
  gen_tac >> simp[] >>
  rpt (irule call_success_safe_bind_exn >>
       qexists_tac `\x s. call_spill_backed stipend s` >>
       reverse conj_tac >- simp[call_success_safe_credit_context_effects] >>
       gen_tac >> simp[]) >>
  IF_CASES_TAC
  >- (irule call_success_safe_bind_exn >>
      qexists_tac `\x s. call_spill_backed stipend s` >>
      reverse conj_tac >- simp[call_success_safe_diff_credit_new_account] >>
      gen_tac >> simp[] >>
      irule call_exn_safe_consequence >>
      qexistsl_tac [`\s. s.contexts <> [] /\
          stipend <= (FST (HD s.contexts)).gasUsed`,
        `\s. s.contexts <> []`] >>
      simp[call_exn_safe_abort_call_value, call_spill_backed_def] >>
      rpt strip_tac >> decide_tac) >>
  rpt (irule call_success_safe_bind_exn >>
       qexists_tac `\x s. call_spill_backed stipend s` >>
       reverse conj_tac >- simp[call_success_safe_credit_context_effects,
         call_success_safe_credit_readers] >>
       gen_tac >> simp[]) >>
  IF_CASES_TAC
  >- (irule call_success_safe_bind_exn >>
      qexists_tac `\x s. call_spill_backed stipend s` >>
      reverse conj_tac >- simp[call_success_safe_diff_credit_new_account] >>
      gen_tac >> simp[] >>
      irule call_exn_safe_consequence >>
      qexistsl_tac [`\s. s.contexts <> [] /\
          stipend <= (FST (HD s.contexts)).gasUsed`,
        `\s. s.contexts <> []`] >>
      simp[call_exn_safe_abort_unuse, call_spill_backed_def] >>
      rpt strip_tac >> decide_tac) >>
  irule call_exn_safe_consequence >>
  qexistsl_tac [`\s. s.contexts <> []`, `\s. s.contexts <> []`] >>
  simp[call_exn_safe_proceed_call, call_spill_backed_def]
QED

Theorem call_exn_safe_step_create[local]:
  call_exn_safe (\s. s.contexts <> []) (step_create two) (\s. s.contexts <> [])
Proof
  rewrite_tac[step_create_def, ignore_bind_def] >> simp[] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_stack, call_exn_safe_memory,
         call_exn_safe_consume_gas, call_exn_safe_context_readers,
         call_exn_safe_state_readers, call_exn_safe_assert,
         call_exn_safe_assert_not_static, call_exn_safe_context_updates] >>
       gen_tac >> simp[]) >>
  IF_CASES_TAC >- simp[call_exn_safe_abort_create] >>
  rpt (irule call_exn_safe_bind_invariant >>
       reverse conj_tac >- simp[call_exn_safe_access,
         call_exn_safe_charge_new_account, call_exn_safe_withhold_create_gas] >>
       gen_tac >> simp[]) >>
  IF_CASES_TAC >> simp[call_exn_safe_abort_create_exists,
    call_exn_safe_proceed_create]
QED

Theorem call_exn_safe_backed_step_create[local]:
  call_exn_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    (step_create two) (\s. s.contexts <> [])
Proof
  irule call_exn_safe_consequence >>
  qexistsl_tac [`\s. s.contexts <> []`, `\s. s.contexts <> []`] >>
  simp[call_exn_safe_step_create]
QED

Theorem call_exn_safe_step_inst[local]:
  call_exn_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    (step_inst op) (\s. s.contexts <> [])
Proof
  Cases_on `is_call op`
  >- (Cases_on `op` >>
      gvs[is_call_def, step_inst_def, call_exn_safe_step_call,
        call_exn_safe_backed_step_create]) >>
  irule call_exn_safe_consequence >>
  qexistsl_tac [`\s. s.contexts <> []`, `\s. s.contexts <> []`] >>
  simp[call_exn_safe_step_inst_noncall]
QED

Theorem call_exn_safe_step_inner[local]:
  call_exn_safe
    (\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed)
    step_inner (\s. s.contexts <> [])
Proof
  rewrite_tac[step_inner_def] >>
  irule call_exn_safe_bind >>
  qexists_tac `\s. s.contexts <> [] /\
         (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed` >>
  simp[call_exn_safe_backed_get_current_context] >>
  qx_gen_tac `ctx` >> simp[] >> BasicProvers.TOP_CASE_TAC
  >- (IF_CASES_TAC >> simp[call_exn_safe_step_inst]) >>
  rewrite_tac[ignore_bind_def] >> irule call_exn_safe_bind >>
  qexists_tac `\s. s.contexts <> []` >>
  simp[call_exn_safe_step_inst, call_exn_safe_inc_pc_or_jump]
QED

Theorem step_inner_not_impossible_unimplemented:
  s.contexts <> [] /\
  (FST (HD s.contexts)).stateGasSpilled <= (FST (HD s.contexts)).gasUsed /\
  step_inner s = (INR e,t) ==>
  e <> SOME Impossible /\ e <> SOME Unimplemented
Proof
  mp_tac call_exn_safe_step_inner >> simp[call_exn_safe_def] >> metis_tac[]
QED

Theorem step_inner_handler_state[local]:
  wf_state s /\ 2 <= LENGTH s.contexts /\ step_inner s = (r,t) ==>
  2 <= LENGTH t.contexts /\ EVERY (wf_context o FST) t.contexts /\
  stack_room_ok t /\ gas_stack_ok t
Proof
  rpt strip_tac
  >- (`s.contexts <> []` by (strip_tac >> gvs[]) >>
      `LENGTH s.contexts <= LENGTH t.contexts` by
        (`same_frame_or_grow step_inner` by simp[] >>
         drule_all same_frame_or_grow_length >> simp[]) >> decide_tac)
  >- (mp_tac decreases_gas_cred_step_inner >>
      simp[decreases_gas_cred_def] >>
      disch_then (qspec_then `s` mp_tac) >> gvs[wf_state_def])
  >- metis_tac[step_inner_preserves_stack_room_gas_ok]
  >> metis_tac[step_inner_preserves_stack_room_gas_ok]
QED

Theorem step_collect_ge2_inl:
  wf_state s /\ calldata_bounded s /\ s.msdomain = Collect dd /\
  2 <= LENGTH s.contexts /\ step s = (r,t) ==> ISL r
Proof
  strip_tac >>
  `s.contexts <> []` by (strip_tac >> gvs[]) >>
  `(FST (HD s.contexts)).stateGasSpilled <=
     (FST (HD s.contexts)).gasUsed` by
    (Cases_on `s.contexts` >> gvs[calldata_bounded_def, EVERY_DEF]) >>
  `!x. r <> INR (SOME (OutsideDomain x))` by
    metis_tac[step_collect_not_outside] >>
  qpat_x_assum `step s = _` mp_tac >>
  simp[step_eq_handle_step_inner, handle_def] >>
  Cases_on `step_inner s` >> Cases_on `q` >> gvs[] >>
  rename1 `step_inner s = (INR err, mid)` >> strip_tac >>
  `err <> SOME Impossible /\ err <> SOME Unimplemented` by
    metis_tac[step_inner_not_impossible_unimplemented] >>
  Cases_on `vfm_abort err`
  >- (gvs[handle_step_def, reraise_def] >>
      Cases_on `err` >> gvs[vfm_abort_def] >>
      Cases_on `x` >> gvs[vfm_abort_def] >> metis_tac[]) >>
  drule_all step_inner_handler_state >> strip_tac >>
  irule handle_step_not_abort_returns_inl >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Theorem run_call_collect_inl:
  wf_state es /\ calldata_bounded es /\ es.msdomain = Collect dd /\
  2 <= LENGTH es.contexts /\ run_call es = SOME (r,t) ==> ISL r
Proof
  strip_tac >>
  `(\p. ISL (FST p) /\ wf_state (SND p) /\ calldata_bounded (SND p) /\
      ?d. (SND p).msdomain = Collect d) (r,t)` suffices_by simp[] >>
  irule (MP_CANON WhileTheory.OWHILE_INV_IND) >>
  qexists_tac `\(r,s). ISL r /\ LENGTH es.contexts <= LENGTH s.contexts` >>
  qexists_tac `step o SND` >>
  qexists_tac `(INL () : unit + exception option,es)` >> simp[] >>
  reverse conj_tac >- fs[run_call_def, GREATER_EQ, UNCURRY] >>
  qx_gen_tac `st` >> PairCases_on `st` >> simp[] >> strip_tac >>
  Cases_on `step st1` >> simp[] >>
  `2 <= LENGTH st1.contexts` by decide_tac >>
  conj_tac >- metis_tac[step_collect_ge2_inl] >>
  conj_tac >- (drule step_preserves_wf_state >> simp[]) >>
  conj_tac >- (drule_all step_calldata_bounded >> simp[]) >>
  irule step_preserves_collect >> metis_tac[]
QED

Theorem run_call_collect_returns:
  wf_state es /\ calldata_bounded es /\ es.msdomain = Collect dd /\
  2 <= LENGTH es.contexts ==>
  ?es' dd'. run_call es = SOME (INL (),es') /\
    LENGTH es'.contexts + 1 = LENGTH es.contexts /\ es'.msdomain = Collect dd'
Proof
  strip_tac >>
  Cases_on `run_call_tr (LENGTH es.contexts) (step es)` >>
  `run_call es = SOME (q,r)` by simp[run_call_eq_tr] >>
  `ISL q` by metis_tac[run_call_collect_inl] >>
  Cases_on `q` >> gvs[] >>
  drule_all run_call_inl_length >>
  drule_all run_call_preserves_collect >> metis_tac[]
QED
