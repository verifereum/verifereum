(*
 * Head-stack preservation facts.
 *
 * This theory instantiates the generic vfmPreserves framework with the
 * relation saying that an execution preserves the current/head stack.
 * It is intended for CALL/CREATE prefix proofs: after the initial
 * pop_stack creates strict stack room, the remaining prefix operations
 * preserve the head stack until proceed_call/proceed_create pushes the
 * child frame.
 *)
Theory vfmHeadStack
Ancestors
  arithmetic combin list pair pred_set finite_set rich_list
  vfmState vfmContext vfmExecution vfmExecutionProp vfmPreserves
  vfmSameFrame
Libs
  BasicProvers

val _ = Parse.hide "add"
val _ = Parse.hide "from"

Definition head_stack_rel_def:
  head_stack_rel s s' ⇔
    s.contexts ≠ [] ⇒
      s'.contexts ≠ [] ∧
      (FST (HD s'.contexts)).stack = (FST (HD s.contexts)).stack
End

Definition preserves_head_stack_def:
  preserves_head_stack m ⇔ preserves head_stack_rel m
End

Theorem head_stack_rel_refl[simp]:
  head_stack_rel s s
Proof
  rw[head_stack_rel_def]
QED

Theorem head_stack_rel_trans:
  head_stack_rel s1 s2 ∧ head_stack_rel s2 s3 ⇒ head_stack_rel s1 s3
Proof
  rw[head_stack_rel_def] >> metis_tac[]
QED

Theorem preserves_head_stack_pure[simp]:
    preserves_head_stack (return x)
  ∧ preserves_head_stack (fail e)
  ∧ preserves_head_stack (assert b e)
  ∧ (∀e. preserves_head_stack (reraise e))
Proof
  rpt conj_tac
  \\ simp[preserves_head_stack_def, preserves_snd, head_stack_rel_refl, return_def,
     fail_def, assert_def, reraise_def]
  \\ CASE_TAC \\ simp[head_stack_rel_refl]
QED

Theorem preserves_head_stack_bind:
  preserves_head_stack g ∧ (∀x. preserves_head_stack (f x)) ⇒
  preserves_head_stack (bind g f)
Proof
  rw[preserves_head_stack_def]
  >> irule preserves_bind
  >> rw[] >> metis_tac[head_stack_rel_trans]
QED

Theorem preserves_head_stack_ignore_bind:
  preserves_head_stack g ∧ preserves_head_stack f ⇒
  preserves_head_stack (ignore_bind g f)
Proof
  rw[preserves_head_stack_def]
  >> irule preserves_ignore_bind
  >> rw[] >> metis_tac[head_stack_rel_trans]
QED

Theorem preserves_head_stack_cond[simp]:
  preserves_head_stack m1 ∧ preserves_head_stack m2 ⇒
  preserves_head_stack (if b then m1 else m2)
Proof
  rw[preserves_head_stack_def]
QED

Theorem preserves_head_stack_case_option[simp]:
  preserves_head_stack m_none ∧ (∀x. preserves_head_stack (m_some x)) ⇒
  preserves_head_stack (case opt of NONE => m_none | SOME x => m_some x)
Proof
  Cases_on `opt` >> rw[]
QED

Theorem preserves_head_stack_case_sum[simp]:
  (∀x. preserves_head_stack (f x)) ∧ (∀y. preserves_head_stack (g y)) ⇒
  preserves_head_stack (case sm of INL x => f x | INR y => g y)
Proof
  Cases_on `sm` >> rw[]
QED

Theorem preserves_head_stack_case_pair[simp]:
  (∀x y. preserves_head_stack (f x y)) ⇒
  preserves_head_stack (case p of (x,y) => f x y)
Proof
  Cases_on `p` >> rw[]
QED

Theorem preserves_head_stack_let[simp]:
  (∀x. preserves_head_stack (f x)) ⇒
  preserves_head_stack (let x = v in f x)
Proof
  rw[]
QED

(* ------------------------------------------------------------------------- *)
(* Primitive operations used in CALL/CREATE prefixes after the initial pop.  *)
(* ------------------------------------------------------------------------- *)

Theorem preserves_head_stack_unchanged_contexts[simp]:
    preserves_head_stack get_current_context
  ∧ preserves_head_stack get_gas_left
  ∧ preserves_head_stack get_return_data
  ∧ preserves_head_stack get_output_to
  ∧ preserves_head_stack get_num_contexts
  ∧ preserves_head_stack get_rollback
  ∧ preserves_head_stack get_original
  ∧ (∀a. preserves_head_stack (set_original a))
  ∧ preserves_head_stack get_accounts
  ∧ preserves_head_stack (update_accounts f)
  ∧ preserves_head_stack get_callee
  ∧ preserves_head_stack get_caller
  ∧ preserves_head_stack get_value
  ∧ preserves_head_stack get_static
  ∧ preserves_head_stack (read_memory offset sz)
  ∧ preserves_head_stack (memory_expansion_info offset sz)
  ∧ preserves_head_stack (access_address a)
  ∧ preserves_head_stack (access_slot k)
  ∧ preserves_head_stack (ensure_storage_in_domain a)
  ∧ preserves_head_stack (get_code a)
  ∧ preserves_head_stack get_tx_params
  ∧ preserves_head_stack get_tStorage
  ∧ preserves_head_stack (set_tStorage x)
  ∧ preserves_head_stack (set_rollback r)
  ∧ preserves_head_stack (get_return_data_check offset sz)
  ∧ preserves_head_stack get_current_code
  ∧ preserves_head_stack get_call_data
  ∧ preserves_head_stack (set_domain d)
  ∧ preserves_head_stack assert_not_static
Proof
  rpt conj_tac
  \\ simp[preserves_head_stack_def, preserves_snd,
          head_stack_rel_def, SND_readers, SND_contexts_update]
QED

Theorem set_current_context_preserves_head_stack_when_stack_same:
  (∀s. s.contexts ≠ [] ⇒ c.stack = (FST (HD s.contexts)).stack) ⇒
  preserves_head_stack (set_current_context c)
Proof
  rw[preserves_head_stack_def, preserves_def, head_stack_rel_def,
     set_current_context_def, return_def, fail_def]
  >> gvs[]
QED

Theorem preserves_head_stack_head_context_ops[simp]:
    preserves_head_stack (consume_gas n)
  ∧ preserves_head_stack (set_return_data bytes)
  ∧ preserves_head_stack (write_memory offset bytes)
  ∧ preserves_head_stack (expand_memory by)
  ∧ preserves_head_stack (set_jump_dest jumpDest)
Proof
  rpt conj_tac
  \\ rw[preserves_head_stack_def, preserves_def, head_stack_rel_def, consume_gas_def,
     set_return_data_def, write_memory_def, expand_memory_def, set_jump_dest_def,
     bind_def, get_current_context_def, return_def, fail_def, set_current_context_def,
     assert_def, ignore_bind_def]
  \\ gvs[AllCaseEqs()]
QED


Theorem preserves_head_stack_state_gas_meter[simp]:
  preserves_head_stack get_state_gas_left ∧
  preserves_head_stack (charge_state_gas n) ∧
  preserves_head_stack (credit_state_gas_refund n) ∧
  preserves_head_stack restore_state_gas ∧
  preserves_head_stack commit_state_gas ∧
  preserves_head_stack (restore_state_gas_to_entry sg) ∧
  preserves_head_stack repay_state_gas_spill ∧
  preserves_head_stack forfeit_remaining_gas ∧
  preserves_head_stack withhold_create_gas ∧
  preserves_head_stack drain_state_gas_reservoir ∧
  preserves_head_stack (restore_child_gas gas reservoir)
Proof
  rw[preserves_head_stack_def, preserves_def, head_stack_rel_def,
     get_state_gas_left_def, charge_state_gas_def,
     credit_state_gas_refund_def, restore_state_gas_def,
     commit_state_gas_def, restore_state_gas_to_entry_def,
     repay_state_gas_spill_def, repay_state_gas_spill_context_def,
     forfeit_remaining_gas_def, withhold_create_gas_def,
     drain_state_gas_reservoir_def, restore_child_gas_def,
     get_gas_left_def, consume_gas_def, unuse_gas_def,
     bind_def, ignore_bind_def, get_current_context_def,
     set_current_context_def, return_def, fail_def, assert_def]
  >> gvs[AllCaseEqs()]
  >> gvs[COND_RATOR, AllCaseEqs(), bind_def, ignore_bind_def,
         set_current_context_def, get_current_context_def,
         return_def, fail_def, assert_def]
QED

Theorem preserves_head_stack_imp:
  preserves_head_stack m ∧ s.contexts ≠ [] ∧ m s = (q, s') ⇒
  s'.contexts ≠ [] ∧
  (FST (HD s'.contexts)).stack = (FST (HD s.contexts)).stack
Proof
  rw[preserves_head_stack_def, preserves_def, head_stack_rel_def] >>
  first_x_assum drule >> rw[]
QED

Theorem bind_psf_phs_grows_extract:
  preserves_same_frame g ∧ preserves_head_stack g ∧
  bind g f s = (r, s') ∧ s.contexts ≠ [] ∧
  LENGTH s'.contexts > LENGTH s.contexts ⇒
  ∃x sm.
    g s = (INL x, sm) ∧ same_frame_rel s sm ∧
    (FST (HD sm.contexts)).stack = (FST (HD s.contexts)).stack ∧
    f x sm = (r, s')
Proof
  strip_tac
  >> drule_all bind_psf_grows_extract
  >> strip_tac >> gvs[]
  >> drule_all preserves_head_stack_imp
  >> strip_tac >> gvs[]
QED
