(*
 * Installed code survives a call frame and its descendants. Only a creation
 * frame can deposit code, and a newly pushed creation frame cannot target an
 * address with installed code.
 *)
Theory vfmCodeFrame
Ancestors
  vfmState vfmContext vfmExecution vfmExecutionProp vfmRunCall vfmAccountFrame
  vfmHandleStep vfmStepLength vfmSameFrame vfmRunWithinFrame vfmWfState
  vfmStoragePredicates
  list pair arithmetic

Theorem handle_step_code_sources[local]:
  s.contexts <> [] /\ handle_step e s = (r,t) /\
  (FST (HD s.contexts)).msgParams.outputTo <> Code a ==>
  (lookup_account a t.rollback.accounts).code =
    (lookup_account a s.rollback.accounts).code \/
  (2 <= LENGTH s.contexts /\
   (lookup_account a t.rollback.accounts).code =
     (lookup_account a (SND (HD s.contexts)).accounts).code)
Proof
  strip_tac >>
  qhdtm_x_assum `handle_step` mp_tac >>
  simp[handle_step_def] >> IF_CASES_TAC
  >- (simp[reraise_def] >> strip_tac >> gvs[]) >>
  simp[handle_def] >>
  strip_assume_tac (INST_TYPE [alpha |-> ``:unit``] handle_create_INR) >>
  simp[] >> strip_tac >>
  drule_all handle_create_preserves_tl_and_snd_hd >> strip_tac >>
  drule_all handle_create_preserves_length >> strip_tac >>
  drule_all handle_create_code_other >> strip_tac >>
  drule_all handle_exception_rollback_sources >> strip_tac >> gvs[]
QED

val code_step_inner = ``do
  context <- get_current_context;
  case FLOOKUP context.msgParams.parsed context.pc of
  | SOME op => ignore_bind (step_inst op) (inc_pc_or_jump op)
  | NONE => if LENGTH context.msgParams.code <= context.pc
            then step_inst Stop else step_inst Invalid
  od``;

Theorem step_inner_inr_grow_saved_accounts[local]:
  wf_state s /\ ^code_step_inner s = (INR e,u) /\
  LENGTH s.contexts < LENGTH u.contexts ==>
  (SND (HD u.contexts)).accounts = s.rollback.accounts
Proof
  strip_tac >>
  `s.contexts <> []` by gvs[wf_state_def] >>
  gvs[bind_def, get_current_context_def, return_def, fail_def,
      COND_RATOR, vfmTypesTheory.option_CASE_rator, AllCaseEqs(),
      ignore_bind_def]
  >~ [`step_inst Stop`]
  >- (`preserves_same_frame (step_inst Stop)` by simp[] >>
      imp_res_tac psf_imp_length_contexts_preserved >> gvs[])
  >~ [`step_inst Invalid`]
  >- (`preserves_same_frame (step_inst Invalid)` by simp[] >>
      imp_res_tac psf_imp_length_contexts_preserved >> gvs[])
  >- (`preserves_same_frame (inc_pc_or_jump op)` by simp[] >>
      drule_then drule psf_imp_length_contexts_preserved >>
      (impl_tac >-
        (strip_tac >>
         gvs[inc_pc_or_jump_def, COND_RATOR, AllCaseEqs(), return_def] >>
         gvs[bind_def, AllCaseEqs(), get_current_context_def, fail_def])) >>
      strip_tac >> drule step_inst_inl_grew_is_call >> gvs[] >>
      strip_tac >> gvs[inc_pc_or_jump_def, return_def]) >>
  rename1 `step_inst op s = (INR e,u)` >>
  drule step_inst_inr_grew_is_call_family >>
  (impl_tac >- gvs[]) >>
  reverse (Cases_on `step_inst op s = step_call op s`)
  >- (strip_tac >> gvs[step_inst_def]) >>
  gvs[] >> strip_tac >>
  irule step_call_grow_saved_accounts >> metis_tac[]
QED

Theorem step_installed_code_current[local]:
  wf_state s /\ c <> [] /\
  (lookup_account a s.rollback.accounts).code = c /\
  (2 <= LENGTH s.contexts ==>
    (lookup_account a (SND (HD s.contexts)).accounts).code = c) /\
  (FST (HD s.contexts)).msgParams.outputTo <> Code a /\
  step s = (r,t) ==>
  (lookup_account a t.rollback.accounts).code = c
Proof
  strip_tac >>
  `s.contexts <> []` by gvs[wf_state_def] >>
  qhdtm_x_assum `step` mp_tac >> simp[step_def, handle_def] >>
  Cases_on `^code_step_inner s` >>
  rename1 `^code_step_inner s = (q,u)` >>
  `(lookup_account a u.rollback.accounts).code = c` by
    (drule_all step_inner_nonce_code >> simp[]) >>
  `same_frame_or_grow ^code_step_inner` by simp[] >>
  `LENGTH s.contexts <= LENGTH u.contexts` by
    (drule_all same_frame_or_grow_length >> simp[]) >>
  `u.contexts <> []` by (strip_tac >> gvs[]) >>
  Cases_on `q` >> simp[] >> strip_tac
  >- gvs[] >>
  rename1 `handle_step e u = (r,t)` >>
  Cases_on `LENGTH u.contexts = LENGTH s.contexts`
  >- (`same_frame_rel s u` by
        (drule_all same_frame_or_grow_eq_length >> simp[]) >>
      `(FST (HD u.contexts)).msgParams.outputTo <> Code a /\
       (2 <= LENGTH u.contexts ==>
        (lookup_account a (SND (HD u.contexts)).accounts).code = c)` by
        gvs[same_frame_rel_def] >>
      drule_all handle_step_code_sources >> strip_tac >> gvs[]) >>
  `LENGTH s.contexts < LENGTH u.contexts` by decide_tac >>
  drule_at (Pat `bind _ _ _ = _`) step_inner_inr_grow_protected_head >>
  disch_then (qspec_then `a` mp_tac) >> simp[NULL_EQ] >> strip_tac >>
  drule_all step_inner_inr_grow_saved_accounts >> strip_tac >>
  `(FST (HD u.contexts)).msgParams.outputTo <> Code a` by simp[] >>
  drule_all handle_step_code_sources >> strip_tac >> gvs[]
QED

Theorem active_rollbacks_zero_head_refunds[local]:
  s.contexts <> [] ==>
  active_rollbacks d (s with contexts :=
    (FST (HD s.contexts) with <|addRefund := 0; subRefund := 0|>,
     SND (HD s.contexts)) :: TL s.contexts) = active_rollbacks d s
Proof
  Cases_on `s.contexts` >> gvs[active_rollbacks_def] >>
  Cases_on `h` >> gvs[active_rollbacks_def] >>
  Cases_on `SUC (SUC (LENGTH t)) - MAX 2 d` >> simp[]
QED

Theorem same_frame_saved_prefix_zero_head_refunds[local]:
  s.contexts <> [] /\
  same_frame_rel
    (s with contexts :=
      (FST (HD s.contexts) with <|addRefund := 0; subRefund := 0|>,
       SND (HD s.contexts)) :: TL s.contexts) t ==>
  !n. MAP SND (TAKE n t.contexts) = MAP SND (TAKE n s.contexts) /\
      MAP (\p. (FST p).msgParams) (TAKE n t.contexts) =
      MAP (\p. (FST p).msgParams) (TAKE n s.contexts)
Proof
  strip_tac >> drule same_frame_saved_prefix >> strip_tac >>
  Cases_on `s.contexts` >> gvs[] >>
  Cases_on `n` >> gvs[]
QED

Theorem step_installed_code_rollbacks[local]:
  0 < d /\ d <= LENGTH s.contexts /\ wf_state s /\ c <> [] /\
  EVERY (\rb. (lookup_account a rb.accounts).code = c)
    (active_rollbacks d s) /\
  (FST (HD s.contexts)).msgParams.outputTo <> Code a /\
  step s = (r,t) ==>
  EVERY (\rb. (lookup_account a rb.accounts).code = c)
    (active_rollbacks d t)
Proof
  strip_tac >>
  `s.contexts <> [] /\ outputTo_consistent_stack s /\
   EVERY (wf_context o FST) s.contexts` by gvs[wf_state_def] >>
  `(lookup_account a s.rollback.accounts).code = c` by
    gvs[active_rollbacks_def] >>
  `(2 <= LENGTH s.contexts ==>
     (lookup_account a (SND (HD s.contexts)).accounts).code = c)` by
    (strip_tac >>
     `MEM (SND (HD s.contexts)) (active_rollbacks d s)` by
       (irule (cj 2 active_rollbacks_pop_sources) >> simp[]) >>
     gvs[EVERY_MEM]) >>
  `(lookup_account a t.rollback.accounts).code = c` by
    (drule_all step_installed_code_current >> simp[]) >>
  Cases_on `LENGTH t.contexts = LENGTH s.contexts`
  >- (irule active_rollbacks_same_frame_transport >> simp[] >>
      qexists_tac `s with contexts :=
        (FST (HD s.contexts) with <|addRefund := 0; subRefund := 0|>,
         SND (HD s.contexts)) :: TL s.contexts` >>
      simp[active_rollbacks_zero_head_refunds] >>
      irule step_same_frame >>
      metis_tac[outputTo_consistent_stack_imp_consistent]) >>
  Cases_on `LENGTH t.contexts < LENGTH s.contexts`
  >- (drule_all step_pop_structure >> strip_tac >>
      irule active_rollbacks_pop_transport >> simp[] >> metis_tac[]) >>
  `LENGTH s.contexts < LENGTH t.contexts` by decide_tac >>
  `LENGTH t.contexts > LENGTH s.contexts` by simp[] >>
  drule_all step_push_structure >> strip_tac >>
  irule active_rollbacks_push_transport >> simp[] >>
  qexistsl_tac [
    `\rb. (lookup_account a rb.accounts).code = c`,
    `\x y. (lookup_account a y.accounts).code =
            (lookup_account a x.accounts).code`, `s`] >>
  simp[ADD1] >>
  qx_gen_tac `i` >> strip_tac >>
  Cases_on `i`
  >- (simp[] >> drule_all step_growth_saved_head_nonce_code >>
      disch_then (qspec_then `a` mp_tac) >> simp[]) >>
  rename1 `SUC n < LENGTH s.contexts` >> simp[] >>
  `lookup_account a (SND (EL (SUC n) t.contexts)).accounts =
   lookup_account a (SND (EL n s.contexts)).accounts` by
    (irule step_growth_old_snapshot_lookup >> simp[NULL_EQ] >>
     metis_tac[]) >> simp[]
QED

(* Only the entry frame and its descendants can execute in this run. *)
Theorem step_excludes_installed_code_frame[local]:
  0 < d /\ d <= LENGTH s.contexts /\ wf_state s /\
  (lookup_account a s.rollback.accounts).code <> [] /\
  EVERY (\mp. mp.outputTo <> Code a)
    (MAP (\p. (FST p).msgParams) (TAKE (SUC (LENGTH s.contexts) - d) s.contexts)) /\
  step s = (r,t) ==>
  EVERY (\mp. mp.outputTo <> Code a)
    (MAP (\p. (FST p).msgParams) (TAKE (SUC (LENGTH t.contexts) - d) t.contexts))
Proof
  strip_tac >>
  `s.contexts <> [] /\ outputTo_consistent_stack s /\
   EVERY (wf_context o FST) s.contexts` by gvs[wf_state_def] >>
  Cases_on `LENGTH t.contexts = LENGTH s.contexts`
  >- (`same_frame_rel
        (s with contexts :=
          (FST (HD s.contexts) with <|addRefund := 0; subRefund := 0|>,
           SND (HD s.contexts)) :: TL s.contexts) t` by
        (irule step_same_frame >>
         metis_tac[outputTo_consistent_stack_imp_consistent]) >>
      drule same_frame_saved_prefix_zero_head_refunds >> simp[]) >>
  Cases_on `LENGTH t.contexts < LENGTH s.contexts`
  >- (drule_all step_pop_structure >> strip_tac >>
      `LENGTH s.contexts = SUC (LENGTH t.contexts)` by
        (qpat_assum `s.contexts = _::_::_`
           (mp_tac o AP_TERM ``LENGTH : (context # rollback_state) list -> num``) >>
         simp[]) >>
      `SUC (LENGTH s.contexts) - d = SUC (SUC (LENGTH t.contexts) - d)`
        by decide_tac >>
      Cases_on `SUC (LENGTH t.contexts) - d` >>
      Cases_on `s.contexts` >> gvs[]) >>
  `LENGTH s.contexts < LENGTH t.contexts` by decide_tac >>
  `(FST (HD t.contexts)).msgParams.outputTo <> Code a` by
    (strip_tac >>
     `~account_already_created (lookup_account a s.rollback.accounts)` by
       (irule (SRULE [] step_growth_code_provenance) >>
        qexistsl_tac [`r`, `s`, `t`] >> simp[]) >>
     gvs[account_already_created_def, listTheory.NULL_EQ]) >>
  drule step_push_structure >> (impl_tac >- simp[]) >> strip_tac >>
  `SUC (LENGTH t.contexts) - d = SUC (SUC (LENGTH s.contexts) - d)`
    by decide_tac >>
  `0 < SUC (LENGTH s.contexts) - d` by decide_tac >>
  Cases_on `SUC (LENGTH s.contexts) - d` >> gvs[] >>
  Cases_on `s.contexts` >> gvs[] >>
  Cases_on `t.contexts` >> gvs[] >>
  rename1 `t.contexts = child :: tail` >>
  Cases_on `tail` >> gvs[] >>
  rename1 `MAP FST new_tail = MAP FST old_tail` >>
  `MAP (\p. (FST p).msgParams) new_tail =
   MAP (\p. (FST p).msgParams) old_tail` by
    (qpat_assum `MAP FST new_tail = _`
       (mp_tac o AP_TERM ``MAP (\ctx:context. ctx.msgParams)``) >>
     simp[MAP_MAP_o, combinTheory.o_DEF]) >>
  metis_tac[MAP_TAKE]
QED

Theorem run_call_preserves_installed_code_at_depth:
  wf_state es /\
  (lookup_account a es.rollback.accounts).code <> [] /\
  (FST (HD es.contexts)).msgParams.outputTo <> Code a /\
  (2 <= LENGTH es.contexts ==>
   (lookup_account a (SND (HD es.contexts)).accounts).code =
   (lookup_account a es.rollback.accounts).code) /\
  run_call es = SOME (r, es') ==>
  (lookup_account a es'.rollback.accounts).code =
  (lookup_account a es.rollback.accounts).code
Proof
  strip_tac >>
  `es.contexts <> []` by fs[wf_state_def] >>
  qpat_x_assum `run_call es = _` mp_tac >> simp[run_call_def] >> strip_tac >>
  qabbrev_tac `d = LENGTH es.contexts` >>
  `0 < d` by simp[Abbr `d`, LENGTH_NON_NIL] >>
  `(\p. wf_state (SND p) /\
     EVERY (\rb. (lookup_account a rb.accounts).code =
                    (lookup_account a es.rollback.accounts).code)
       (active_rollbacks d (SND p)) /\
     EVERY (\mp. mp.outputTo <> Code a)
       (MAP (\cr. (FST cr).msgParams)
         (TAKE (SUC (LENGTH (SND p).contexts) - d) (SND p).contexts))) (r,es')`
    suffices_by simp[active_rollbacks_def] >>
  irule (MP_CANON WhileTheory.OWHILE_INV_IND) >>
  goal_assum $ drule_at Any >>
  simp[] >> conj_tac
  >- (simp[Abbr `d`] >>
      conj_tac
      >- (irule vfmAccountFrameTheory.active_rollbacks_initial >> simp[]) >>
      Cases_on `es.contexts` >> gvs[]) >>
  qx_gen_tac `p` >> PairCases_on `p` >> simp[] >> strip_tac >>
  rename1 `LENGTH state.contexts >= d` >>
  Cases_on `step state` >> simp[] >>
  conj_tac
  >- (drule step_preserves_wf_state >> simp[]) >>
  rename1 `step state = (q,next)` >>
  `(lookup_account a state.rollback.accounts).code =
   (lookup_account a es.rollback.accounts).code` by fs[active_rollbacks_def] >>
  `SUC (LENGTH state.contexts) - d <> 0` by decide_tac >>
  `state.contexts <> []` by fs[wf_state_def] >>
  `(FST (HD state.contexts)).msgParams.outputTo <> Code a` by
    (qpat_x_assum `EVERY (\mp. mp.outputTo <> Code a) _` mp_tac >>
     Cases_on `state.contexts` >> fs[] >>
     Cases_on `SUC (SUC (LENGTH t)) - d` >> fs[]) >>
  conj_tac
  >- (irule step_installed_code_rollbacks >> simp[] >>
      qexistsl_tac [`q`, `state`] >> simp[]) >>
  irule step_excludes_installed_code_frame >> simp[] >>
  qexistsl_tac [`q`, `state`] >> simp[]
QED

Theorem run_call_preserves_installed_code:
  wf_state es /\ LENGTH es.contexts = 1 /\
  (lookup_account a es.rollback.accounts).code <> [] /\
  (FST (HD es.contexts)).msgParams.outputTo <> Code a /\
  run_call es = SOME (r, es') ==>
  (lookup_account a es'.rollback.accounts).code =
  (lookup_account a es.rollback.accounts).code
Proof
  strip_tac >> irule run_call_preserves_installed_code_at_depth >>
  goal_assum $ drule_at Any >> simp[]
QED

Triviality handle_step_memory_rollback:
  s.contexts = [(ctxt, rb)] /\ ctxt.msgParams.outputTo = Memory r ==>
  (SND (handle_step e s)).rollback = s.rollback
Proof
  strip_tac >>
  Cases_on `vfm_abort e` >> gvs[handle_step_def, reraise_def] >>
  gvs[handle_def, handle_create_def,
       get_return_data_def, get_output_to_def, bind_def, get_current_context_def,
       return_def, reraise_def] >>
  gvs[handle_exception_def, ignore_bind_def, bind_def, get_gas_left_def,
       get_current_context_def, consume_gas_def, assert_def, fail_def,
       set_current_context_def, set_return_data_def, get_num_contexts_def,
       return_def, reraise_def, restore_state_gas_def,
       forfeit_remaining_gas_def, repay_state_gas_spill_def] >>
  rw[] >>
  gvs[bind_def, get_current_context_def, set_current_context_def,
      assert_def, return_def, fail_def, reraise_def,
      restore_state_gas_def, forfeit_remaining_gas_def] >>
  COND_CASES_TAC >> gvs[reraise_def]
QED

Theorem root_precompile_rollback:
  s.contexts = [(ctxt, rb)] /\ ctxt.msgParams.outputTo = Memory r ==>
  (SND (handle (dispatch_precompiles addr) handle_step s)).rollback = s.rollback
Proof
  strip_tac >>
  Cases_on `dispatch_precompiles addr s : unit execution_result` >>
  rename1 `dispatch_precompiles addr s = (res, mid)` >>
  `mid.rollback = s.rollback` by
    metis_tac[preserves_rollback_def, preserves_rollback_dispatch_precompiles] >>
  `same_frame_rel s mid` by
    metis_tac[preserves_same_frame_def, preserves_same_frame_dispatch_precompiles,
              NOT_CONS_NIL] >>
  `?c saved. mid.contexts = [(c, saved)] /\ c.msgParams.outputTo = Memory r` by
    (gvs[same_frame_rel_def, LENGTH_EQ_NUM_compute] >>
     rename1 `mid.contexts = [head]` >>
     PairCases_on `head` >> gvs[]) >>
  Cases_on `res` >> gvs[handle_def] >>
  metis_tac[handle_step_memory_rollback]
QED
