Theory vfmRunFrame
Ancestors
  arithmetic combin list option pair sum While
  vfmExecution vfmExecutionProp vfmDecreasesGas vfmStepLength
  vfmHandleStep vfmContextLength vfmWfState
  vfmSameFrame vfmOperation vfmConstants
Libs
  BasicProvers

Theorem step_with_frame_inl_eq_step[local]:
  step_with (handle_step_frame n) s = (INL (),t) ==>
  step s = (INL (),t)
Proof
  simp[step_with_def, GSYM step_inner_def,
       step_eq_handle_step_inner, handle_def] >>
  Cases_on `step_inner s` >> Cases_on `q` >> simp[] >>
  rename1 `step_inner s = (INR e,u)` >>
  Cases_on `vfm_abort e` >> simp[handle_step_frame_def, reraise_def] >>
  simp[bind_def, get_num_contexts_def, return_def] >>
  Cases_on `LENGTH u.contexts = n` >> simp[] >>
  simp[handle_step_def, handle_def] >>
  metis_tac[handle_create_INR, sumTheory.INL_11, sumTheory.INR_neq_INL,
            pairTheory.PAIR_EQ]
QED

Theorem step_with_frame_inl_length[local]:
  wf_state s /\ 0 < n /\ n <= LENGTH s.contexts /\
  step_with (handle_step_frame n) s = (INL (),t) ==>
  n <= LENGTH t.contexts
Proof
  strip_tac >>
  `s.contexts <> []` by gvs[wf_state_def] >>
  drule step_with_frame_inl_eq_step >> strip_tac >>
  qpat_x_assum `step_with _ _ = _` mp_tac >>
  simp[step_with_def, GSYM step_inner_def, handle_def] >>
  Cases_on `step_inner s` >> Cases_on `q` >> simp[]
  >- (strip_tac >> gvs[] >>
      drule_at (Pat `m s = _`) same_frame_or_grow_length >> simp[]) >>
  rename1 `step_inner s = (INR e,u)` >>
  Cases_on `vfm_abort e` >>
  simp[handle_step_frame_def, reraise_def, bind_def,
       get_num_contexts_def, return_def] >>
  Cases_on `LENGTH u.contexts = n`
  >- metis_tac[handle_create_INR, sumTheory.INR_neq_INL,
               pairTheory.PAIR_EQ] >>
  strip_tac >>
  `handle_step e u = (INL (),t)` by
    gvs[step_eq_handle_step_inner, handle_def] >>
  `LENGTH s.contexts <= LENGTH u.contexts` by
    (qpat_assum `step_inner s = _`
       (mp_then (Pat `m s = _`) mp_tac same_frame_or_grow_length) >> simp[]) >>
  `u.contexts <> []` by (strip_tac >> gvs[]) >>
  drule_at (Pat `handle_step`) handle_step_shrinks_by_one >> simp[]
QED

Theorem step_with_frame_nonabort_boundary[local]:
  wf_state s /\ 0 < n /\ n <= LENGTH s.contexts /\
  step_with (handle_step_frame n) s = (INR e,t) /\ ~vfm_abort e ==>
  LENGTH t.contexts = n /\
  step s = handle_exception e t /\
  ~(ISL (FST (handle_exception e t)) /\
    LENGTH (SND (handle_exception e t)).contexts >= n)
Proof
  strip_tac >>
  `s.contexts <> []` by gvs[wf_state_def] >>
  qpat_x_assum `step_with _ _ = _` mp_tac >>
  simp[step_with_def, GSYM step_inner_def, handle_def] >>
  Cases_on `step_inner s` >> Cases_on `q` >> simp[] >>
  rename1 `step_inner s = (INR err,u)` >>
  Cases_on `vfm_abort err`
  >- (simp[handle_step_frame_def, reraise_def] >> rpt strip_tac >> gvs[]) >>
  simp[handle_step_frame_def, bind_def, get_num_contexts_def, return_def] >>
  `LENGTH s.contexts <= LENGTH u.contexts` by
    (drule_at (Pat `m s = _`) same_frame_or_grow_length >> simp[]) >>
  `u.contexts <> []` by (strip_tac >> gvs[]) >>
  `EVERY (wf_context o FST) u.contexts` by
    (mp_tac decreases_gas_cred_step_inner >>
     simp[decreases_gas_cred_def] >>
     disch_then (qspec_then `s` mp_tac) >> gvs[wf_state_def]) >>
  `stack_room_ok u /\ gas_stack_ok u` by
    (irule vfmRunCallTheory.step_inner_preserves_stack_room_gas_ok >>
     metis_tac[]) >>
  Cases_on `LENGTH u.contexts = n`
  >- (simp[] >> strip_tac >>
      `LENGTH t.contexts = n` by
        metis_tac[handle_create_preserves_length] >>
      simp[] >> conj_tac
      >- simp[step_eq_handle_step_inner, handle_def, handle_step_def] >>
      `t.contexts <> []` by (strip_tac >> gvs[]) >>
      Cases_on `handle_exception e t` >> Cases_on `q` >> simp[] >>
      drule_all vfmRunCallTheory.handle_exception_inl_pops >> simp[]) >>
  simp[] >> strip_tac >>
  `handle_step err u = (INR e,t)` by
    simp[handle_step_def, handle_def] >>
  `LENGTH u.contexts >= 2` by decide_tac >>
  drule handle_step_not_abort_returns_inl >> simp[]
QED

Theorem frame_loop_terminates_if_continuations_agree[local]:
  (!s. ISL (FST ((f:'a -> (unit + 'b) # 'a) s)) ==> f s = g s) /\
  OWHILE (ISL o FST) (g o SND) p = SOME z ==>
  ?w. OWHILE (ISL o FST) (f o SND) p = SOME w
Proof
  strip_tac >>
  qpat_x_assum `OWHILE _ _ _ = _` mp_tac >>
  map_every qid_spec_tac [`z`, `p`] >>
  ho_match_mp_tac OWHILE_IND >> conj_tac
  >- (rpt strip_tac >> simp[Once OWHILE_THM]) >>
  rpt strip_tac >>
  rename1 `(ISL o FST) q` >>
  Cases_on `ISL (FST (f (SND q)))`
  >- (simp[Once OWHILE_THM] >> gvs[]) >>
  simp[Once OWHILE_THM] >>
  qexists_tac `f (SND q)` >> simp[Once OWHILE_THM]
QED

Theorem run_frame_loop_boundary[local]:
  !n p z.
  OWHILE (ISL o FST)
    (step_with (handle_step_frame n) o SND)
    p = SOME z ==>
  (~ISL (FST p) ==> p = z) /\
  !s e t. p = (INL (),s) /\ z = (INR e,t) /\
    wf_state s /\ 0 < n /\ n <= LENGTH s.contexts /\ ~vfm_abort e ==>
    LENGTH t.contexts = n /\
    OWHILE (\(r,u). ISL r /\ LENGTH u.contexts >= n)
      (step o SND) (INL (),s) = SOME (handle_exception e t)
Proof
  gen_tac >> ho_match_mp_tac OWHILE_IND >> conj_tac
  >- (rpt strip_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (Cases_on `FST p` >> gvs[]) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  Cases_on `step_with (handle_step_frame n) s` >> Cases_on `q` >> gvs[]
  >- (rename1 `step_with (handle_step_frame n) s = (INL a,u)` >>
      Cases_on `a` >>
      drule_all step_with_frame_inl_length >> strip_tac >>
      drule step_with_frame_inl_eq_step >> strip_tac >>
      `wf_state u` by metis_tac[step_preserves_wf_state, SND] >>
      simp[Once OWHILE_THM] >> first_x_assum irule >> simp[]) >>
  drule_all step_with_frame_nonabort_boundary >> strip_tac >>
  Cases_on `handle_exception e r` >> Cases_on `q` >> gvs[] >>
  simp[Once OWHILE_THM] >> simp[Once OWHILE_THM]
QED

Theorem run_frame_inr:
  run_frame es = SOME (r, es1) ⇒ ISR r
Proof
  simp[run_frame_def] >> strip_tac >>
  drule OWHILE_ENDCOND >> Cases_on `r` >> simp[]
QED

Theorem run_frame_length:
  wf_state es ∧ run_frame es = SOME (INR e, es1) ∧ ¬vfm_abort e ⇒
  LENGTH es1.contexts = LENGTH es.contexts
Proof
  simp[run_frame_def] >> strip_tac >>
  `0 < LENGTH es.contexts` by
    (Cases_on `es.contexts` >> gvs[wf_state_def]) >>
  drule (cj 2 run_frame_loop_boundary) >> simp[]
QED

Theorem run_frame_call:
  wf_state es ∧ run_frame es = SOME (INR e, es1) ∧ ¬vfm_abort e ⇒
  run_call es = SOME (handle_exception e es1)
Proof
  simp[run_frame_def, run_call_def] >> strip_tac >>
  `0 < LENGTH es.contexts` by
    (Cases_on `es.contexts` >> gvs[wf_state_def]) >>
  drule (cj 2 run_frame_loop_boundary) >> simp[]
QED

Theorem run_frame_terminates:
  ∃e es1. run_frame es = SOME (INR e, es1)
Proof
  `?z. OWHILE (ISL o FST) (step o SND) (INL (),es) = SOME z` by
    (mp_tac (Q.SPEC `es` (GEN_ALL run_eq_tr)) >>
     Cases_on `run_tr (step es)` >> simp[run_def]) >>
  `?w. OWHILE (ISL o FST)
    (step_with (handle_step_frame (LENGTH es.contexts)) o SND)
    (INL (),es) = SOME w` by
    (irule frame_loop_terminates_if_continuations_agree >>
     qexistsl_tac [`step`, `z`] >> simp[] >>
     gen_tac >> Cases_on `step_with (handle_step_frame (LENGTH es.contexts)) s` >>
     Cases_on `q` >> simp[] >>
     rename1 `step_with _ s = (INL a,t)` >>
     Cases_on `a` >> drule step_with_frame_inl_eq_step >> simp[]) >>
  `?w. run_frame es = SOME w` by
    (gvs[run_frame_def, o_DEF, ELIM_UNCURRY]) >>
  rename1 `run_frame es = SOME out` >>
  Cases_on `out` >> drule run_frame_inr >>
  Cases_on `q` >> simp[] >> metis_tac[]
QED

(* Keep a suspended suffix below the active prefix. The two bounds are the
   minimum active depths before and after the operation, including on failure. *)
Definition append_callers_def:
  append_callers tail (s:execution_state) =
    s with contexts := s.contexts ++ tail
End

Definition preserves_caller_suffix_def:
  preserves_caller_suffix n k (m:'a execution) ⇔
    ∀tail s. n ≤ LENGTH s.contexts ⇒
      m (append_callers tail s) =
        (FST (m s), append_callers tail (SND (m s))) ∧
      k ≤ LENGTH (SND (m s)).contexts
End

Theorem suffix_bind[local]:
  preserves_caller_suffix n k f ∧ l ≤ k ∧
  (∀x. preserves_caller_suffix k l (g x)) ⇒
  preserves_caller_suffix n l (bind f g)
Proof
  rw[preserves_caller_suffix_def] >>
  first_x_assum (qspecl_then [`tail`, `s`] mp_tac) >> simp[] >>
  Cases_on `f s` >> Cases_on `q` >> simp[bind_def] >>
  rpt strip_tac >> res_tac >> decide_tac
QED

Theorem suffix_same_bind[local]:
  preserves_caller_suffix n n f ∧
  (∀x. preserves_caller_suffix n n (g x)) ⇒
  preserves_caller_suffix n n (bind f g)
Proof
  metis_tac[suffix_bind, LESS_EQ_REFL]
QED

Theorem suffix_ignore_bind[local]:
  preserves_caller_suffix n n f ∧ preserves_caller_suffix n n g ⇒
  preserves_caller_suffix n n (ignore_bind f g)
Proof
  strip_tac >> simp[ignore_bind_def] >> irule suffix_same_bind >> simp[]
QED

Theorem suffix_trivial[local,simp]:
  preserves_caller_suffix n n (return x) ∧
  preserves_caller_suffix n n (fail e) ∧
  preserves_caller_suffix n n (assert b e) ∧
  preserves_caller_suffix n n (reraise r) ∧
  preserves_caller_suffix n n finish ∧
  preserves_caller_suffix n n revert
Proof
  Cases_on `b` >>
  simp[preserves_caller_suffix_def, return_def, fail_def, assert_def,
       reraise_def, finish_def, revert_def]
QED

Theorem suffix_fields[local,simp]:
  preserves_caller_suffix n n get_accounts ∧
  preserves_caller_suffix n n (update_accounts f) ∧
  preserves_caller_suffix n n get_rollback ∧
  preserves_caller_suffix n n (set_rollback rb) ∧
  preserves_caller_suffix n n get_tx_params ∧
  preserves_caller_suffix n n get_tStorage ∧
  preserves_caller_suffix n n (set_tStorage ts) ∧
  preserves_caller_suffix n n (add_to_delete a) ∧
  preserves_caller_suffix n n (set_domain d)
Proof
  simp[preserves_caller_suffix_def, append_callers_def, get_accounts_def,
       update_accounts_def, get_rollback_def, set_rollback_def,
       get_tx_params_def, get_tStorage_def, set_tStorage_def,
       add_to_delete_def, set_domain_def, return_def]
QED

Theorem suffix_current_context[local,simp]:
  preserves_caller_suffix (SUC n) (SUC n) get_current_context ∧
  preserves_caller_suffix (SUC n) (SUC n) (set_current_context c) ∧
  preserves_caller_suffix (SUC n) (SUC n) get_original ∧
  preserves_caller_suffix (SUC n) (SUC n) (set_original a)
Proof
  rw[preserves_caller_suffix_def, append_callers_def] >>
  Cases_on `s.contexts` >> gvs[get_current_context_def, set_current_context_def,
    get_original_def, set_original_def, return_def]
QED

Theorem suffix_push[local,simp]:
  preserves_caller_suffix n n (push_context crb)
Proof
  rw[preserves_caller_suffix_def, append_callers_def, push_context_def,
     return_def] >> decide_tac
QED

Theorem suffix_pop[local]:
  preserves_caller_suffix (SUC n) n pop_context
Proof
  rw[preserves_caller_suffix_def, append_callers_def] >>
  Cases_on `s.contexts` >> gvs[pop_context_def, return_def]
QED

Theorem suffix_cond[local,simp]:
  preserves_caller_suffix n k (if b then p else q) ⇔
  (b ⇒ preserves_caller_suffix n k p) ∧
  (¬b ⇒ preserves_caller_suffix n k q)
Proof
  Cases_on `b` >> simp[]
QED

Theorem suffix_pair[local,simp]:
  (∀x y. preserves_caller_suffix n k (f x y)) ⇒
  preserves_caller_suffix n k (case xy of (x,y) => f x y)
Proof
  Cases_on `xy` >> simp[]
QED

val suffix_compose =
  simp[] >> rpt (FIRST [irule suffix_same_bind, irule suffix_ignore_bind,
              gen_tac, disch_tac, conj_tac, pairarg_tac, CASE_TAC] >> simp[]);

Theorem suffix_context_operations[local,simp]:
  preserves_caller_suffix (SUC n) (SUC n) get_gas_left ∧
  preserves_caller_suffix (SUC n) (SUC n) get_callee ∧
  preserves_caller_suffix (SUC n) (SUC n) get_caller ∧
  preserves_caller_suffix (SUC n) (SUC n) get_value ∧
  preserves_caller_suffix (SUC n) (SUC n) get_output_to ∧
  preserves_caller_suffix (SUC n) (SUC n) get_return_data ∧
  preserves_caller_suffix (SUC n) (SUC n) (set_return_data data) ∧
  preserves_caller_suffix (SUC n) (SUC n) get_static ∧
  preserves_caller_suffix (SUC n) (SUC n) (get_code a) ∧
  preserves_caller_suffix (SUC n) (SUC n) get_current_code ∧
  preserves_caller_suffix (SUC n) (SUC n) get_call_data ∧
  preserves_caller_suffix (SUC n) (SUC n) (set_jump_dest dest) ∧
  preserves_caller_suffix (SUC n) (SUC n) (push_logs logs) ∧
  preserves_caller_suffix (SUC n) (SUC n) (update_gas_refund (refundAdd, refundSub)) ∧
  preserves_caller_suffix (SUC n) (SUC n) (consume_gas gas) ∧
  preserves_caller_suffix (SUC n) (SUC n) (unuse_gas gas) ∧
  preserves_caller_suffix (SUC n) (SUC n) repay_state_gas_spill ∧
  preserves_caller_suffix (SUC n) (SUC n) (credit_new_account b) ∧
  preserves_caller_suffix (SUC n) (SUC n) (charge_state_gas amount) ∧
  preserves_caller_suffix (SUC n) (SUC n) (credit_state_gas_refund refund) ∧
  preserves_caller_suffix (SUC n) (SUC n) restore_state_gas ∧
  preserves_caller_suffix (SUC n) (SUC n) commit_state_gas ∧
  preserves_caller_suffix (SUC n) (SUC n) (restore_state_gas_to_entry sg) ∧
  preserves_caller_suffix (SUC n) (SUC n) forfeit_remaining_gas ∧
  preserves_caller_suffix (SUC n) (SUC n) withhold_create_gas ∧
  preserves_caller_suffix (SUC n) (SUC n) drain_state_gas_reservoir ∧
  preserves_caller_suffix (SUC n) (SUC n) (restore_child_gas gas reservoir) ∧
  preserves_caller_suffix (SUC n) (SUC n) (charge_new_account charged) ∧
  preserves_caller_suffix (SUC n) (SUC n) (pop_stack amount) ∧
  preserves_caller_suffix (SUC n) (SUC n) (push_stack word) ∧
  preserves_caller_suffix (SUC n) (SUC n) (memory_expansion_info off len) ∧
  preserves_caller_suffix (SUC n) (SUC n) (expand_memory len) ∧
  preserves_caller_suffix (SUC n) (SUC n) (read_memory off len) ∧
  preserves_caller_suffix (SUC n) (SUC n) (write_memory off data) ∧
  preserves_caller_suffix (SUC n) (SUC n) inc_pc
Proof
  rpt conj_tac >>
  simp[get_gas_left_def, get_callee_def, get_caller_def, get_value_def,
    get_output_to_def, get_return_data_def, set_return_data_def,
    get_static_def, get_code_def, get_current_code_def, get_call_data_def,
    set_jump_dest_def, push_logs_def, update_gas_refund_def, consume_gas_def,
    unuse_gas_def, repay_state_gas_spill_def, repay_state_gas_spill_context_def,
    credit_new_account_def, credit_state_gas_refund_def,
    charge_state_gas_def, restore_state_gas_def, commit_state_gas_def,
    restore_state_gas_to_entry_def, forfeit_remaining_gas_def,
    withhold_create_gas_def, drain_state_gas_reservoir_def,
    restore_child_gas_def, charge_new_account_def,
    pop_stack_def, push_stack_def, memory_expansion_info_def,
    expand_memory_def, read_memory_def, write_memory_def, inc_pc_def] >>
  suffix_compose
QED

Theorem suffix_bind_pop[local]:
  preserves_caller_suffix (SUC n) n f ∧
  (∀x. preserves_caller_suffix n n (g x)) ⇒
  preserves_caller_suffix (SUC n) n (bind f g)
Proof
  metis_tac[suffix_bind, LESS_EQ_REFL]
QED

Theorem suffix_before_pop[local]:
  preserves_caller_suffix (SUC n) (SUC n) f ∧
  (∀x. preserves_caller_suffix (SUC n) n (g x)) ⇒
  preserves_caller_suffix (SUC n) n (bind f g)
Proof
  metis_tac[suffix_bind, DECIDE “n ≤ SUC n”]
QED

Theorem suffix_pop_bind[local]:
  preserves_caller_suffix (SUC (SUC n)) (SUC n) f ∧
  (∀x. preserves_caller_suffix (SUC n) (SUC n) (g x)) ⇒
  preserves_caller_suffix (SUC (SUC n)) (SUC n) (bind f g)
Proof
  metis_tac[suffix_bind, LESS_EQ_REFL]
QED

Theorem suffix_pop_and_incorporate[local,simp]:
  preserves_caller_suffix (SUC (SUC n)) (SUC n)
    (pop_and_incorporate_context success)
Proof
  simp[pop_and_incorporate_context_def] >>
  irule suffix_before_pop >> simp[] >> gen_tac >>
  irule suffix_bind_pop >> simp[suffix_pop] >> gen_tac >>
  simp[] >> suffix_compose
QED

Theorem suffix_handle_create[local,simp]:
  preserves_caller_suffix (SUC n) (SUC n) (handle_create e)
Proof
  simp[handle_create_def] >> irule suffix_same_bind >> simp[] >>
  gen_tac >> irule suffix_same_bind >> simp[] >>
  qx_gen_tac `destination` >> Cases_on `e` >> Cases_on `destination` >> simp[] >>
  suffix_compose
QED

Theorem suffix_inner_depth[local]:
  preserves_caller_suffix (SUC (SUC n)) (SUC n) settle ⇒
  preserves_caller_suffix (SUC (SUC n)) (SUC n)
    (bind get_num_contexts (λdepth.
       if depth ≤ 1 then reraise e else settle))
Proof
  rw[preserves_caller_suffix_def] >>
  first_x_assum (qspecl_then [`tail`, `s`] mp_tac) >> simp[] >>
  `¬(LENGTH s.contexts ≤ 1) ∧ ¬(LENGTH s.contexts + LENGTH tail ≤ 1)`
    by decide_tac >>
  simp[get_num_contexts_def, return_def, bind_def, append_callers_def]
QED

val suffix_prefix_step =
  irule suffix_before_pop >> conj_tac >> simp[] >> rpt gen_tac;

val suffix_settle_tac =
  (irule suffix_before_pop >> conj_tac >> simp[] >> rpt gen_tac) >>
  (irule suffix_before_pop >> conj_tac >> simp[] >> rpt gen_tac) >>
  (irule suffix_pop_bind >> conj_tac >> simp[] >> rpt gen_tac) >>
  suffix_compose;

Theorem suffix_handle_exception[local,simp]:
  preserves_caller_suffix (SUC (SUC n)) (SUC n) (handle_exception e)
Proof
  simp[handle_exception_def, ignore_bind_def] >> suffix_compose
  >- (irule suffix_inner_depth >> suffix_settle_tac)
  >- (suffix_prefix_step >> suffix_prefix_step >> suffix_prefix_step >>
      irule suffix_inner_depth >> suffix_settle_tac)
  >- (suffix_prefix_step >> irule suffix_inner_depth >> suffix_settle_tac)
QED

Theorem suffix_domain_check[local]:
  preserves_caller_suffix (SUC n) (SUC n) action ⇒
  preserves_caller_suffix (SUC n) (SUC n) (domain_check err check addAccess action)
Proof
  rewrite_tac[preserves_caller_suffix_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `s.msdomain`
  >- (rename1 `s.msdomain = Enforce scope` >>
      Cases_on `check scope` >>
      simp[domain_check_def, append_callers_def, fail_def] >>
      first_x_assum (qspecl_then [`tail`, `s`] mp_tac) >>
      simp[append_callers_def]) >>
  rename1 `s.msdomain = Collect scope` >>
  simp[domain_check_def, append_callers_def, ignore_bind_def, bind_def,
       set_domain_def, return_def] >>
  first_x_assum (qspecl_then
    [`tail`, `s with msdomain := Collect (addAccess scope)`] mp_tac) >>
  simp[append_callers_def]
QED

Theorem suffix_access[local,simp]:
  preserves_caller_suffix (SUC n) (SUC n) (access_address a) ∧
  preserves_caller_suffix (SUC n) (SUC n) (access_slot x) ∧
  preserves_caller_suffix (SUC n) (SUC n) (ensure_storage_in_domain a)
Proof
  simp[access_address_def, access_slot_def, ensure_storage_in_domain_def] >>
  rpt conj_tac >> irule suffix_domain_check >>
  simp[preserves_caller_suffix_def, append_callers_def, return_def]
QED

Theorem suffix_operations[local,simp]:
  preserves_caller_suffix (SUC n) (SUC n) assert_not_static ∧
  preserves_caller_suffix (SUC n) (SUC n) (get_return_data_check off len) ∧
  preserves_caller_suffix (SUC n) (SUC n) (write_storage a key value) ∧
  preserves_caller_suffix (SUC n) (SUC n) (write_transient_storage a key value) ∧
  preserves_caller_suffix (SUC n) (SUC n) (abort_unuse gas) ∧
  preserves_caller_suffix (SUC n) (SUC n) (abort_call_value gas) ∧
  preserves_caller_suffix (SUC n) (SUC n) abort_create ∧
  preserves_caller_suffix (SUC n) (SUC n) (abort_create_exists a)
Proof
  rpt conj_tac >>
  simp[assert_not_static_def, get_return_data_check_def,
       write_storage_def, write_transient_storage_def, abort_unuse_def,
       abort_call_value_def, abort_create_def, abort_create_exists_def] >>
  suffix_compose
QED

Theorem suffix_copy_to_memory[local,simp]:
  (∀f. src = SOME f ⇒ preserves_caller_suffix (SUC n) (SUC n) f) ⇒
  preserves_caller_suffix (SUC n) (SUC n)
    (copy_to_memory gas dst off len src)
Proof
  Cases_on `src` >> simp[copy_to_memory_def] >>
  suffix_compose
QED

Theorem suffix_precompiles[local]:
  preserves_caller_suffix (SUC n) (SUC n) precompile_ecrecover ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_identity ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_modexp ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_sha2_256 ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_ripemd_160 ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_ecadd ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_ecmul ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_ecpairing ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_blake2f ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_point_eval ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_bls_g1add ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_bls_g1msm ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_bls_g2add ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_bls_g2msm ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_bls_pairing ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_bls_map_fp_to_g1 ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_bls_map_fp2_to_g2 ∧
  preserves_caller_suffix (SUC n) (SUC n) precompile_p256verify
Proof
  rpt conj_tac >>
  simp[precompile_ecrecover_def, precompile_identity_def, precompile_modexp_def,
       precompile_sha2_256_def, precompile_ripemd_160_def, precompile_ecadd_def,
       precompile_ecmul_def, precompile_ecpairing_def, precompile_blake2f_def,
       precompile_point_eval_def, precompile_bls_g1add_def,
       precompile_bls_g1msm_def, precompile_bls_g2add_def,
       precompile_bls_g2msm_def, precompile_bls_pairing_def,
       precompile_bls_map_fp_to_g1_def, precompile_bls_map_fp2_to_g2_def,
       precompile_p256verify_def] >>
  suffix_compose
QED

Theorem suffix_dispatch_precompiles[local,simp]:
  preserves_caller_suffix (SUC n) (SUC n) (dispatch_precompiles a)
Proof
  simp[dispatch_precompiles_def, suffix_precompiles]
QED

Theorem suffix_proceed[local,simp]:
  preserves_caller_suffix (SUC n) (SUC n)
    (proceed_call op sender a value off len code gas dst) ∧
  preserves_caller_suffix (SUC n) (SUC n)
    (proceed_create sender a value code gas)
Proof
  simp[proceed_call_def, proceed_create_def] >> suffix_compose
QED

Theorem suffix_at_one[local,simp] =
  LIST_CONJ (map (SIMP_RULE arith_ss [] o Q.SPEC `0` o Q.GEN `n`)
    [suffix_current_context, suffix_context_operations, suffix_access,
     suffix_operations, suffix_copy_to_memory, suffix_proceed]);

(* CALL and CREATE inspect the full stack depth after charging gas. Keep the
   depth/gas premise through same-frame operations up to that charge. *)
Definition preserves_caller_suffix_when_def:
  preserves_caller_suffix_when P (m:'a execution) ⇔
    ∀tail s. s.contexts ≠ [] ∧
      P (LENGTH s.contexts + LENGTH tail) (FST (HD s.contexts)).msgParams.gasLimit ⇒
      m (append_callers tail s) =
        (FST (m s), append_callers tail (SND (m s))) ∧
      (SND (m s)).contexts ≠ []
End

Theorem suffix_when_of_suffix[local,simp]:
  preserves_caller_suffix 1 1 m ⇒ preserves_caller_suffix_when P m
Proof
  rw[preserves_caller_suffix_when_def, preserves_caller_suffix_def] >>
  first_x_assum (qspecl_then [`tail`, `s`] mp_tac) >>
  Cases_on `s.contexts` >> Cases_on `(SND (m s)).contexts` >> gvs[]
QED

Theorem suffix_when_cond[local,simp]:
  preserves_caller_suffix_when P (if b then m else k) ⇔
  (b ⇒ preserves_caller_suffix_when P m) ∧
  (¬b ⇒ preserves_caller_suffix_when P k)
Proof
  Cases_on `b` >> simp[]
QED

Theorem suffix_prefix_bind_when[local]:
  preserves_caller_suffix 1 1 f ∧ preserves_same_frame f ∧
  (∀s x t. f s = (INL x,t) ∧ s.contexts ≠ [] ⇒ R x) ∧
  (∀x. R x ⇒ preserves_caller_suffix_when P (g x)) ⇒
  preserves_caller_suffix_when P (bind f g)
Proof
  rewrite_tac[preserves_caller_suffix_when_def, preserves_caller_suffix_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `1 ≤ LENGTH s.contexts` by (Cases_on `s.contexts` >> gvs[]) >>
  qpat_x_assum `∀tail s. _` (qspecl_then [`tail`, `s`] mp_tac) >> simp[] >>
  Cases_on `f s` >> Cases_on `q` >> simp[bind_def] >>
  strip_tac >> gvs[]
  >- (rename1 `f s = (INL result,nextState)` >>
      `R result` by metis_tac[] >>
      `same_frame_rel s nextState` by metis_tac[preserves_same_frame_def] >>
      fs[same_frame_rel_def] >>
      qpat_x_assum `∀x. R x ⇒ _` (qspec_then `result` mp_tac) >>
      simp[] >>
      disch_then (qspecl_then [`tail`, `nextState`] mp_tac) >>
      Cases_on `s.contexts` >> Cases_on `nextState.contexts` >> gvs[]) >>
  rename1 `f s = (INR _,nextState)` >>
  Cases_on `nextState.contexts` >> gvs[]
QED

Theorem suffix_prefix_bind[local]:
  preserves_caller_suffix 1 1 f ∧ preserves_same_frame f ∧
  (∀x. preserves_caller_suffix_when P (g x)) ⇒
  preserves_caller_suffix_when P (bind f g)
Proof
  strip_tac >> irule suffix_prefix_bind_when >> simp[] >> qexists_tac `K T` >> simp[]
QED

Theorem suffix_prefix_ignore_bind[local]:
  preserves_caller_suffix 1 1 f ∧ preserves_same_frame f ∧
  preserves_caller_suffix_when P g ⇒
  preserves_caller_suffix_when P (ignore_bind f g)
Proof
  strip_tac >> simp[ignore_bind_def] >> irule suffix_prefix_bind >> simp[]
QED

Theorem suffix_test_depth[local]:
  (∀depth. depth ≤ 1024 ⇒ m depth = m 0) ∧
  preserves_caller_suffix 1 1 (m 0) ⇒
  preserves_caller_suffix_when (λdepth gas. depth ≤ 1024)
    (bind get_num_contexts m)
Proof
  simp[preserves_caller_suffix_def, preserves_caller_suffix_when_def,
       get_num_contexts_def, return_def, bind_def, append_callers_def] >>
  rpt strip_tac >>
  `LENGTH s.contexts ≤ 1024` by decide_tac >>
  `1 ≤ LENGTH s.contexts` by (Cases_on `s.contexts` >> gvs[]) >>
  `m (LENGTH s.contexts) = m 0 ∧
   m (LENGTH tail + LENGTH s.contexts) = m 0` by metis_tac[] >>
  gvs[] >>
  qpat_x_assum `∀tail s. _` (qspecl_then [`tail`, `s`] mp_tac) >>
  Cases_on `(SND (m 0 s)).contexts` >> gvs[]
QED

Theorem suffix_charge[local]:
  warm_access_cost ≤ charge ∧
  preserves_caller_suffix_when (λdepth gas. depth ≤ 1024) next ⇒
  preserves_caller_suffix_when (λdepth gas. depth ≤ 1024 ∨ gas < warm_access_cost)
    (ignore_bind (consume_gas charge) next)
Proof
  simp[preserves_caller_suffix_when_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `s.contexts` >> gvs[] >>
  rename1 `s.contexts = crb::rest` >> Cases_on `crb` >>
  gvs[consume_gas_def, get_current_context_def, set_current_context_def,
      ignore_bind_def, bind_def, return_def, assert_def, fail_def,
      append_callers_def, SF CONJ_ss] >>
  IF_CASES_TAC >> gvs[] >>
  `SUC (LENGTH rest + LENGTH tail) ≤ 1024` by decide_tac >>
  first_x_assum (qspecl_then
    [`tail`, `s with contexts := (q with gasUsed := q.gasUsed + charge,r)::rest`]
     mp_tac) >> simp[]
QED

val suffix_prefix =
  rpt (FIRST [irule suffix_test_depth, irule suffix_prefix_bind, irule suffix_prefix_ignore_bind,
              gen_tac, disch_tac, conj_tac, pairarg_tac, CASE_TAC]
       >> gvs[]);

Theorem access_address_min_cost:
  access_address a s = (INL cost,t) ⇒ warm_access_cost ≤ cost
Proof
  rw[access_address_def, domain_check_def, return_def, fail_def,
     ignore_bind_def, bind_def, set_domain_def] >>
  every_case_tac >> gvs[warm_access_cost_def, cold_access_cost_def]
QED

Theorem suffix_access_charge_bind[local]:
  (∀cost. warm_access_cost ≤ cost ⇒ preserves_caller_suffix_when P (next cost)) ⇒
  preserves_caller_suffix_when P (bind (access_address a) next)
Proof
  strip_tac >> irule suffix_prefix_bind_when >> simp[] >>
  qexists_tac `λcost. warm_access_cost ≤ cost` >>
  simp[] >> metis_tac[access_address_min_cost]
QED

Theorem suffix_call_code_selection[local,simp]:
  preserves_caller_suffix (SUC n) (SUC n)
    (case get_delegate code of
     | NONE => return (code, 0)
     | SOME delegate => do
         cost <- access_address delegate;
         return ((lookup_account delegate accounts).code, cost)
       od) ∧
  preserves_same_frame
    (case get_delegate code of
     | NONE => return (code, 0)
     | SOME delegate => do
         cost <- access_address delegate;
         return ((lookup_account delegate accounts).code, cost)
       od)
Proof
  Cases_on `get_delegate code` >> simp[] >> suffix_compose
QED

Theorem suffix_call_code_selection_one[local,simp] =
  SIMP_RULE arith_ss [] (Q.SPEC `0` (Q.GEN `n` suffix_call_code_selection));

Theorem call_gas_charged_ge_other[local]:
  call_gas value requested available memory other = (charged, supplied) ⇒
  other ≤ charged
Proof
  simp[call_gas_def, LET_THM]
QED

Theorem suffix_step_call[local]:
  preserves_caller_suffix_when (λdepth gas. depth ≤ 1024 ∨ gas < warm_access_cost)
    (step_call op)
Proof
  simp[step_call_def] >>
  irule suffix_prefix_bind >> simp[] >> gen_tac >>
  pairarg_tac >> gvs[] >>
  irule suffix_prefix_bind >> simp[] >> gen_tac >>
  irule suffix_access_charge_bind >> rpt strip_tac >> simp[] >>
  irule suffix_prefix_bind >> simp[] >> gen_tac >>
  irule suffix_prefix_bind >> simp[] >> gen_tac >>
  pairarg_tac >> gvs[] >>
  irule suffix_charge >>
  conj_tac
  >- (qpat_x_assum `warm_access_cost ≤ _` mp_tac >> strip_tac >> decide_tac) >>
  suffix_prefix >> gvs[]
QED

Theorem suffix_step_create[local]:
  preserves_caller_suffix_when (λdepth gas. depth ≤ 1024 ∨ gas < warm_access_cost)
    (step_create two)
Proof
  simp[step_create_def] >>
  irule suffix_prefix_bind >> simp[] >> gen_tac >>
  irule suffix_prefix_bind >> simp[] >> gen_tac >>
  irule suffix_charge >>
  conj_tac
  >- (Cases_on `two` >> simp[static_gas_def, warm_access_cost_def, create_cost_def]) >>
  suffix_prefix >> suffix_compose
QED

Theorem suffix_update_refund[local,simp]:
  preserves_caller_suffix (SUC n) (SUC n) (update_gas_refund refund)
Proof
  Cases_on `refund` >> simp[]
QED

Theorem suffix_step_inst_non_call[local]:
  ¬is_call op ⇒ preserves_caller_suffix (SUC n) (SUC n) (step_inst op)
Proof
  Cases_on `op` >> simp[is_call_def, step_inst_def] >>
  simp[step_binop_def, step_monop_def, step_modop_def, step_context_def,
       step_msgParams_def, step_txParams_def, step_exp_def, step_keccak256_def,
       step_sload_def, step_sstore_def, step_sstore_gas_consumption_def,
       step_balance_def, step_call_data_load_def, step_copy_to_memory_def,
       step_return_data_copy_def, step_ext_code_size_def, step_ext_code_copy_def,
       step_ext_code_hash_def, step_block_hash_def, step_blob_hash_def,
       step_self_balance_def, step_mload_def, step_mstore_def, step_jump_def,
       step_jumpi_def, step_push_def, step_pop_def, step_dup_def,
       step_swap_def, step_dupn_def, step_swapn_def, step_exchange_def,
       step_log_def, step_return_def, step_self_destruct_def] >>
  suffix_compose
QED

Theorem suffix_step_inst[local,simp]:
  preserves_caller_suffix_when (λdepth gas. depth ≤ 1024 ∨ gas < warm_access_cost)
    (step_inst op)
Proof
  Cases_on `is_call op`
  >- (Cases_on `op` >> gvs[is_call_def, step_inst_def,
                           suffix_step_call, suffix_step_create]) >>
  irule suffix_when_of_suffix >>
  mp_tac (Q.SPEC `0` (Q.GEN `n` suffix_step_inst_non_call)) >> simp[]
QED

Theorem suffix_when_ignore_bind[local]:
  preserves_caller_suffix_when P f ∧ preserves_caller_suffix 1 1 g ⇒
  preserves_caller_suffix_when P (ignore_bind f g)
Proof
  rewrite_tac[preserves_caller_suffix_def, preserves_caller_suffix_when_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `∀tail s. s.contexts ≠ [] ∧ _ ⇒ _`
    (qspecl_then [`tail`, `s`] mp_tac) >> simp[] >>
  Cases_on `f s` >> Cases_on `q` >> simp[ignore_bind_def, bind_def] >>
  strip_tac >> gvs[] >>
  rename1 `f s = (INL _,nextState)` >>
  qpat_x_assum `∀tail s. 1 ≤ LENGTH s.contexts ⇒ _`
    (qspecl_then [`tail`, `nextState`] mp_tac) >>
  Cases_on `nextState.contexts` >> Cases_on `(SND (g nextState)).contexts` >> gvs[]
QED

Theorem suffix_pc_or_jump[local,simp]:
  preserves_caller_suffix 1 1 (inc_pc_or_jump op)
Proof
  simp[inc_pc_or_jump_def] >> suffix_compose
QED

Theorem suffix_step_inner[local]:
  preserves_caller_suffix_when (λdepth gas. depth ≤ 1024 ∨ gas < warm_access_cost)
    step_inner
Proof
  simp[step_inner_def] >> irule suffix_prefix_bind >> simp[] >>
  qx_gen_tac `ctxt` >>
  Cases_on `FLOOKUP ctxt.msgParams.parsed ctxt.pc` >> simp[] >>
  irule suffix_when_ignore_bind >> simp[]
QED

Theorem suffix_create_then_exception[local]:
  preserves_caller_suffix (SUC (SUC n)) (SUC n)
    (handle (handle_create e) handle_exception)
Proof
  simp[preserves_caller_suffix_def, handle_def] >> rpt strip_tac >>
  `∃err mid. handle_create e s = (INR err,mid) : unit execution_result`
    by metis_tac[handle_create_INR] >>
  mp_tac (Q.SPECL [`tail`, `s`]
    (REWRITE_RULE[preserves_caller_suffix_def]
      (INST_TYPE [alpha |-> oneSyntax.one_ty]
        (Q.INST [`n` |-> `SUC n`] suffix_handle_create)))) >>
  simp[] >> strip_tac >> simp[] >>
  mp_tac (Q.SPECL [`tail`, `mid`]
    (REWRITE_RULE[preserves_caller_suffix_def]
      (Q.INST [`e` |-> `err`] suffix_handle_exception))) >>
  simp[]
QED

Theorem suffix_handle_step_frame[local]:
  0 < n ∧ n ≤ LENGTH s.contexts ⇒
  handle_step_frame (n + LENGTH tail) e (append_callers tail s) =
    (FST (handle_step_frame n e s),
     append_callers tail (SND (handle_step_frame n e s)))
Proof
  strip_tac >>
  Cases_on `vfm_abort e` >> simp[handle_step_frame_def, reraise_def] >>
  simp[get_num_contexts_def, return_def, bind_def, append_callers_def] >>
  Cases_on `LENGTH s.contexts = n` >> simp[]
  >- (mp_tac (Q.SPECL [`tail`, `s`]
        (REWRITE_RULE[preserves_caller_suffix_def]
          (INST_TYPE [alpha |-> oneSyntax.one_ty]
            (Q.INST [`n` |-> `0`] suffix_handle_create)))) >>
      simp[append_callers_def] >>
      Cases_on `s.contexts` >> gvs[]) >>
  mp_tac (Q.SPECL [`tail`, `s`]
    (REWRITE_RULE[preserves_caller_suffix_def]
      (Q.INST [`n` |-> `0`] suffix_create_then_exception))) >>
  simp[append_callers_def] >>
  `2 ≤ LENGTH s.contexts` by decide_tac >> simp[]
QED

Theorem step_with_frame_append_callers[local]:
  0 < n ∧ n ≤ LENGTH s.contexts ∧
  (LENGTH s.contexts + LENGTH tail ≤ 1024 ∨
   (FST (HD s.contexts)).msgParams.gasLimit < warm_access_cost) ⇒
  step_with (handle_step_frame (n + LENGTH tail)) (append_callers tail s) =
    (FST (step_with (handle_step_frame n) s),
     append_callers tail (SND (step_with (handle_step_frame n) s)))
Proof
  strip_tac >>
  `s.contexts ≠ []` by (strip_tac >> gvs[]) >>
  mp_tac (Q.SPECL [`tail`, `s`]
    (REWRITE_RULE[preserves_caller_suffix_when_def] suffix_step_inner)) >>
  simp[] >>
  Cases_on `step_inner s` >> Cases_on `q` >>
  simp[step_with_def, GSYM step_inner_def, handle_def] >>
  strip_tac >>
  rename1 `step_inner s = (INR err,mid)` >>
  `LENGTH s.contexts ≤ LENGTH mid.contexts`
    by (mp_tac (Q.SPECL [`step_inner`, `s`, `INR err : unit + exception option`, `mid`]
          (INST_TYPE [alpha |-> oneSyntax.one_ty] same_frame_or_grow_length)) >>
        simp[GREATER_EQ]) >>
  irule suffix_handle_step_frame >> decide_tac
QED

Theorem frame_loop_append_callers[local]:
  0 < n ∧
  (∀s t. P s ∧ step s = (INL (),t) ⇒ P t) ∧
  (∀s. P s ⇒ LENGTH s.contexts ≤ 1024 ∨
              (FST (HD s.contexts)).msgParams.gasLimit < warm_access_cost) ⇒
  ∀p z.
    OWHILE (ISL o FST) (step_with (handle_step_frame n) o SND) p = SOME z ⇒
    (ISL (FST p) ⇒ n ≤ LENGTH (SND p).contexts ∧ wf_state (SND p) ∧
                    P (append_callers tail (SND p))) ⇒
    OWHILE (ISL o FST) (step_with (handle_step_frame (n + LENGTH tail)) o SND)
      (FST p, append_callers tail (SND p)) =
    SOME (FST z, append_callers tail (SND z))
Proof
  strip_tac >> ho_match_mp_tac OWHILE_IND >> conj_tac
  >- (simp[o_DEF] >> rpt strip_tac >>
      Cases_on `FST p` >> gvs[Once OWHILE_THM]) >>
  simp[] >> rpt gen_tac >> strip_tac >> strip_tac >>
  rename1 `ISL (FST p)` >>
  rename1 `wf_state s` >>
  `LENGTH s.contexts + LENGTH tail ≤ 1024 ∨
    (FST (HD s.contexts)).msgParams.gasLimit < warm_access_cost` by
    (qpat_x_assum `∀s. P s ⇒ _`
      (qspec_then `append_callers tail s` mp_tac) >>
     Cases_on `s.contexts` >> gvs[wf_state_def, append_callers_def]) >>
  `step_with (handle_step_frame (n + LENGTH tail)) (append_callers tail s) =
    (FST (step_with (handle_step_frame n) s),
     append_callers tail (SND (step_with (handle_step_frame n) s)))` by
    (irule step_with_frame_append_callers >> simp[]) >>
  simp[Once OWHILE_THM] >>
  qpat_x_assum `_ ⇒ OWHILE _ _ _ = _` irule >>
  Cases_on `step_with (handle_step_frame n) s` >>
  Cases_on `q` >> simp[] >>
  rename1 `step_with (handle_step_frame n) s = (INL u,nextState)` >>
  Cases_on `u` >> gvs[] >>
  drule_all step_with_frame_inl_length >> strip_tac >>
  drule step_with_frame_inl_eq_step >> strip_tac >>
  `wf_state nextState` by metis_tac[step_preserves_wf_state, SND] >>
  `step (append_callers tail s) = (INL (),append_callers tail nextState)`
    by metis_tac[step_with_frame_inl_eq_step] >>
  metis_tac[]
QED

Theorem run_frame_append_callers:
  wf_state s ∧ P (s with contexts := s.contexts ++ tail) ∧
  (∀a b. P a ∧ step a = (INL (),b) ⇒ P b) ∧
  (∀a. P a ⇒ LENGTH a.contexts ≤ 1024 ∨
              (FST (HD a.contexts)).msgParams.gasLimit < warm_access_cost) ∧
  run_frame s = SOME (r,t) ⇒
  run_frame (s with contexts := s.contexts ++ tail) =
    SOME (r,t with contexts := t.contexts ++ tail)
Proof
  strip_tac >>
  `0 < LENGTH s.contexts` by (Cases_on `s.contexts` >> gvs[wf_state_def]) >>
  fs[run_frame_def] >>
  mp_tac (Q.INST [`n` |-> `LENGTH s.contexts`] frame_loop_append_callers) >>
  simp[append_callers_def] >>
  impl_tac >- (rpt strip_tac >> res_tac) >>
  disch_then (qspecl_then [`(INL (),s)`, `(r,t)`] mp_tac) >>
  simp[]
QED

Theorem handle_create_nonabort[local]:
  s.contexts ≠ [] ∧ ¬vfm_abort e ∧ handle_create e s = (INR err,t) ⇒
  ¬vfm_abort err
Proof
  Cases_on `s.contexts` >> simp[] >> PairCases_on `h` >>
  rename1 `s.contexts = (ctxt,rb)::rest` >>
  Cases_on `ctxt.msgParams.outputTo` >> Cases_on `e` >>
  simp[handle_create_def, get_return_data_def, get_output_to_def,
       consume_gas_def, charge_state_gas_def, get_current_context_def,
       set_current_context_def, update_accounts_def, reraise_def, assert_def,
       fail_def, return_def, bind_def, ignore_bind_def, AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[handle_create_def, get_return_data_def, get_output_to_def,
      consume_gas_def, charge_state_gas_def, get_current_context_def,
      set_current_context_def, update_accounts_def, reraise_def, assert_def,
      fail_def, return_def, bind_def, ignore_bind_def, AllCaseEqs()] >>
  every_case_tac >>
  gvs[charge_state_gas_def, consume_gas_def, get_current_context_def,
      set_current_context_def, update_accounts_def, reraise_def, assert_def,
      fail_def, return_def, bind_def, ignore_bind_def]
QED

Theorem step_with_frame_abort_eq_step[local]:
  wf_state s ∧ step_with (handle_step_frame n) s = (INR e,t) ∧ vfm_abort e ⇒
  step s = (INR e,t)
Proof
  strip_tac >>
  `s.contexts ≠ []` by fs[wf_state_def] >>
  qpat_x_assum `step_with _ _ = _` mp_tac >>
  simp[step_with_def, step_eq_handle_step_inner, GSYM step_inner_def, handle_def] >>
  Cases_on `step_inner s` >> Cases_on `q` >> simp[] >>
  rename1 `step_inner s = (INR err,u)` >>
  Cases_on `vfm_abort err`
  >- simp[handle_step_frame_def, handle_step_def] >>
  simp[handle_step_frame_def, handle_step_def, bind_def, get_num_contexts_def,
       return_def] >>
  Cases_on `LENGTH u.contexts = n` >> simp[] >>
  `LENGTH s.contexts ≤ LENGTH u.contexts` by
    (drule_at (Pat `m s = _`) same_frame_or_grow_length >> simp[]) >>
  `u.contexts ≠ []` by (strip_tac >> gvs[]) >>
  metis_tac[handle_create_nonabort]
QED

Theorem frame_loop_abort_run[local]:
  ∀n p z.
  OWHILE (ISL o FST) (step_with (handle_step_frame n) o SND) p = SOME z ⇒
  (¬ISL (FST p) ⇒ p = z) ∧
  (wf_state (SND p) ∧ (∃e. FST z = INR e ∧ vfm_abort e) ⇒
   OWHILE (ISL o FST) (step o SND) p = SOME z)
Proof
  gen_tac >> ho_match_mp_tac OWHILE_IND >> conj_tac
  >- (rpt strip_tac >> simp[Once OWHILE_THM]) >>
  rpt gen_tac >> strip_tac >> conj_tac >- (Cases_on `FST p` >> gvs[]) >>
  strip_tac >>
  rename1 `(ISL o FST) p` >>
  Cases_on `step_with (handle_step_frame n) (SND p)` >> Cases_on `q` >> gvs[]
  >- (rename1 `step_with (handle_step_frame n) (SND p) = (INL a,u)` >>
      Cases_on `a` >> drule step_with_frame_inl_eq_step >> strip_tac >>
      `wf_state u` by metis_tac[step_preserves_wf_state, SND] >>
      simp[Once OWHILE_THM] >> first_x_assum irule >> simp[]) >>
  rename1 `step_with (handle_step_frame n) (SND p) = (INR err,u)` >>
  gvs[] >>
  drule_all step_with_frame_abort_eq_step >>
  strip_tac >> simp[Once OWHILE_THM] >> simp[Once OWHILE_THM]
QED

Theorem run_frame_abort_run:
  wf_state s ∧ run_frame s = SOME (INR e,t) ∧ vfm_abort e ⇒
  run s = SOME (INR e,t)
Proof
  simp[run_frame_def, run_def] >> strip_tac >>
  drule (cj 2 frame_loop_abort_run) >> simp[]
QED
