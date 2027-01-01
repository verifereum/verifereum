Theory vfmExecutionProp
Ancestors
  arithmetic combin pair list finite_map While vfmPreserves
  vfmConstants vfmOperation vfmState vfmContext vfmBuffer vfmExecution
Libs
  BasicProvers wordsLib

Theorem FLOOKUP_parse_code_SOME_less_LENGTH:
  ∀pc fm code x i.
    FLOOKUP (parse_code pc fm code) x = SOME i ⇒
    x ∈ FDOM fm ∨ x < pc + LENGTH code
Proof
  ho_match_mp_tac parse_code_ind
  \\ rpt gen_tac \\ strip_tac
  \\ rpt gen_tac \\ strip_tac
  \\ Cases_on`NULL code` \\ gvs[NULL_EQ]
  >- gvs[Once parse_code_def, TO_FLOOKUP]
  \\ qhdtm_x_assum`FLOOKUP`mp_tac
  \\ rw[Once parse_code_def, NULL_EQ]
  \\ first_x_assum drule
  \\ strip_tac \\ gvs[]
  \\ gvs[NULL_EQ, FLOOKUP_UPDATE]
  >- (Cases_on`code` \\ gs[])
  \\ qmatch_asmsub_abbrev_tac`pc + l`
  \\ Cases_on`l < LENGTH code` \\ gvs[]
  \\ Cases_on`parse_opcode code`  \\ gvs[]
  >- (gvs[opcode_def,Abbr`l`] \\ Cases_on`code` \\ gvs[])
  \\ gvs[DROP_LENGTH_TOO_LONG]
  \\ gs[Once parse_code_def]
  \\ gs[FLOOKUP_UPDATE]
  \\ Cases_on`pc = x` \\ gvs[]
  >- (Cases_on`code` \\ gs[])
  \\ gs[TO_FLOOKUP]
QED

(* TODO: move to another theory? *)

Type execution = “:execution_state -> α execution_result”;

Definition step_inner_def:
  step_inner =
    do
      context <- get_current_context;
      code <<- context.msgParams.code;
      parsed <<- context.msgParams.parsed;
      case FLOOKUP parsed context.pc of
      | SOME op => do step_inst op; inc_pc_or_jump op od
      | NONE =>
          if LENGTH code ≤ context.pc
          then step_inst Stop
          else step_inst Invalid
    od
End

Theorem step_eq_handle_step_inner:
  step = handle step_inner handle_step
Proof
  rw[FUN_EQ_THM, step_def, step_inner_def]
QED

Theorem return_bind[simp]:
  bind (return x) f = f x
Proof
  rw[bind_def, return_def, FUN_EQ_THM]
QED

Theorem return_ignore_bind[simp]:
  ignore_bind (return x) f = f
Proof
  rw[ignore_bind_def, return_def]
QED

Theorem bind_assoc[simp]:
  bind (bind x f) g =
  bind x (λa. bind (f a) g)
Proof
  rw[bind_def, FUN_EQ_THM]
  \\ CASE_TAC \\ rw[]
  \\ CASE_TAC \\ rw[]
QED

(* TODO: this probably needs to depend on block number (for hardforks) *)
(* The code bound is max_code_size, which EIP-7954 raises to 64 KiB from
   EIP-170's 2 ** 14 + 2 ** 13. *)
Definition wf_account_state_def:
  wf_account_state a
  ⇔ a.nonce < 2 ** 64                  (* https://eips.ethereum.org/EIPS/eip-2681 *)
  ∧ LENGTH a.code <= 2 ** 16           (* https://eips.ethereum.org/EIPS/eip-7954 *)
End

Theorem wf_empty_account_state[simp]:
  wf_account_state empty_account_state
Proof
  rw[empty_account_state_def, wf_account_state_def]
QED

Definition wf_accounts_def:
  wf_accounts a ⇔ ∀x. wf_account_state (a x)
End

Theorem wf_accounts_transfer_value[simp]:
  wf_accounts a ⇒
  wf_accounts (transfer_value x y z a)
Proof
  rw[wf_accounts_def, wf_account_state_def, transfer_value_def,
     update_account_def, APPLY_UPDATE_THM]
  \\ rw[lookup_account_def]
QED

Theorem wf_accounts_update_account:
  wf_accounts a ∧ wf_account_state x ⇒
  wf_accounts (update_account addr x a)
Proof
  rw[wf_accounts_def, update_account_def, APPLY_UPDATE_THM]
  \\ rw[]
QED

Definition wf_context_def:
  wf_context c ⇔
    LENGTH c.stack ≤ stack_limit ∧
    c.gasUsed ≤ c.msgParams.gasLimit ∧
    c.msgParams.parsed = parse_code 0 FEMPTY c.msgParams.code
End

(* Only current and restorable accounts need live-state nonce/code bounds. *)
Definition all_accounts_def:
  all_accounts s =
  s.rollback.accounts ::
    FRONT (MAP (λcr. (SND cr).accounts) s.contexts)
End

Definition outputTo_consistent_ctx_def:
  outputTo_consistent_ctx c ⇔
    ∀a. c.msgParams.outputTo = Code a ⇒ c.msgParams.callee = a
End

Definition outputTo_consistent_stack_def:
  outputTo_consistent_stack s ⇔
    s.contexts ≠ [] ∧
    EVERY outputTo_consistent_ctx (MAP FST s.contexts)
End

Definition stack_room_ok_def:
  stack_room_ok s ⇔
    EVERY (λc. LENGTH c.stack < stack_limit) (MAP FST (TL s.contexts))
End

(* EIP-8037: the execution gas a frame still holds is what its grant is
   short of what it has spent -- and a state charge that spilled into the
   frame's execution gas spent it just as any other charge does, so the
   spill counts here too.  The reservoir does not: it is a separate pool
   that rides down into a child and back, and a state-gas credit raises
   it, which would make this measure grow.  Counting the spill instead
   makes a state charge and its credit both leave the measure alone. *)
Definition frame_unused_gas_def:
  frame_unused_gas c =
    c.msgParams.gasLimit - c.gasUsed + c.stateGasSpilled
End

Definition unused_gas_def:
  unused_gas ctxs = SUM (MAP frame_unused_gas ctxs)
End

Definition gas_stack_ok_def:
  gas_stack_ok s ⇔
    ∀i. SUC i < LENGTH s.contexts ⇒
      (FST (EL (SUC i) s.contexts)).gasUsed ≥
      unused_gas (MAP FST (TAKE (SUC i) s.contexts))
End

Definition wf_state_def:
  wf_state s ⇔
    s.contexts ≠ [] ∧
    LENGTH s.contexts ≤ SUC context_limit ∧
    EVERY (wf_context o FST) s.contexts ∧
    EVERY wf_accounts (all_accounts s) ∧
    stack_room_ok s ∧
    gas_stack_ok s ∧
    outputTo_consistent_stack s
End

Theorem wf_initial_context[simp]:
  wf_context (initial_context callee c s rd ch sg t)
Proof
  rw[wf_context_def, initial_msg_params_def]
QED

Theorem wf_context_apply_intrinsic_cost:
  apply_intrinsic_cost a n c = SOME c' ⇒
  wf_context c' =
  (wf_context c ∧
   c.gasUsed ≤ c.msgParams.gasLimit - intrinsic_cost a n c.msgParams)
Proof
  rw[apply_intrinsic_cost_def, wf_context_def] \\ rw[EQ_IMP_THM]
QED

(* The intrinsic is charged against the frame's gas limit alone, so what
   the frame has spent and every other field are left where they were. *)
Theorem context_gasUsed_with_msgParams[simp]:
  (c:context with msgParams updated_by f).gasUsed = c.gasUsed
Proof
  Cases_on `c` \\ simp[]
QED

Theorem apply_intrinsic_cost_gasUsed:
  apply_intrinsic_cost a n c = SOME c' ⇒
  c'.gasUsed = c.gasUsed
Proof
  rw[apply_intrinsic_cost_def] \\ simp[]
QED

Theorem wf_context_with_addRefund[simp]:
  wf_context (ctxt with addRefund updated_by f) = wf_context ctxt
Proof
  rw[wf_context_def]
QED

Theorem wf_context_with_logs[simp]:
  wf_context (ctxt with logs := l) = wf_context ctxt
Proof
  rw[wf_context_def]
QED

Theorem LENGTH_make_delegation[simp]:
  LENGTH (make_delegation x) = 23
Proof
  rw[make_delegation_def, delegation_prefix_def]
QED

Theorem wf_accounts_process_authorizations:
  ∀chainId paid preAccs authList a accesses pw ds ch x y pw' ds' ch'.
    wf_accounts a ∧
    process_authorizations chainId paid preAccs authList a accesses pw ds ch =
      (x,y,pw',ds',ch') ⇒
    wf_accounts x
Proof
  Induct_on `authList` \\ rw[process_authorizations_def] \\ simp[]
  \\ pop_assum mp_tac
  \\ CONV_TAC(PATH_CONV"lrlr"(ONCE_REWRITE_CONV[GSYM LET_THM]))
  \\ LET_ELIM_TAC
  \\ first_x_assum irule
  \\ goal_assum $ drule_at(Pos(Lib.first is_eq))
  \\ gvs[process_authorization_def]
  \\ gvs[wf_accounts_def, wf_account_state_def, CaseEq"bool",
         update_account_def, APPLY_UPDATE_THM, lookup_account_def]
  \\ rw[]
QED

Theorem wf_accounts_pre_transaction_updates:
  wf_accounts a ∧ pre_transaction_updates a b c = SOME e ⇒
  wf_accounts e
Proof
  rw[pre_transaction_updates_def, update_account_def,
     lookup_account_def, APPLY_UPDATE_THM, wf_accounts_def,
     wf_account_state_def]
  \\ gvs[APPLY_UPDATE_THM] \\ rw[]
QED

Theorem outputTo_consistent_ctx_initial_context:
  (∀a. rd = Code a ⇒ a = callee) ⇒
  outputTo_consistent_ctx (initial_context callee code st rd ch sg t)
Proof
  rw[outputTo_consistent_ctx_def, initial_context_def,
     initial_msg_params_def]
QED

Theorem outputTo_consistent_ctx_apply_intrinsic_cost:
  apply_intrinsic_cost x y c1 = SOME ctxt ∧
  outputTo_consistent_ctx c1 ⇒
  outputTo_consistent_ctx ctxt
Proof
  rw[apply_intrinsic_cost_def] >>
  gvs[outputTo_consistent_ctx_def]
QED

Theorem outputTo_consistent_ctx_with_logs[simp]:
  outputTo_consistent_ctx (ctxt with logs := l) = outputTo_consistent_ctx ctxt
Proof
  rw[outputTo_consistent_ctx_def]
QED

Theorem wf_initial_state:
  wf_accounts a ∧ initial_state d st c h b a t = SOME s
  ⇒
  wf_state s
Proof
  strip_tac
  \\ gvs[initial_state_def, CaseEq"option"]
  \\ pairarg_tac \\ gvs[]
  \\ pairarg_tac
  \\ gvs[CaseEq"option"]
  \\ simp[wf_state_def]
  \\ simp[all_accounts_def]
  \\ conj_tac
  >- ( (* EIP-8037: the split caps the frame's execution gas below the
         intrinsic-reduced limit, so `wf_context`'s `gasUsed ≤ gasLimit`
         needs the top frame's untouched `gasUsed = 0`, not just the
         limit dropping. *)
       `ctxt.gasUsed = 0` by
         (drule apply_intrinsic_cost_gasUsed \\ simp[initial_context_simp])
       \\ `wf_context ctxt` by
            (drule wf_context_apply_intrinsic_cost \\ simp[wf_context_def])
       \\ fs[wf_context_def] )
  \\ simp[initial_rollback_def]
  >> simp[gas_stack_ok_def, stack_room_ok_def]
  >> simp[outputTo_consistent_stack_def]
  >> reverse conj_tac
  >- (
    `outputTo_consistent_ctx ctxt` by (
      drule_at_then Any irule outputTo_consistent_ctx_apply_intrinsic_cost >>
      irule outputTo_consistent_ctx_initial_context >>
      Cases_on`t.to` >> simp[] >>
      EVAL_TAC >> rw[] ) >>
    qpat_x_assum `outputTo_consistent_ctx ctxt` mp_tac >>
    rw[outputTo_consistent_ctx_def] )
  \\ qspecl_then
       [`c`, `authorization_paid_writes t (callee_from_tx_to t.from t.nonce t.to)`,
        `accounts`, `t.authorizationList`, `accounts`,
        `initial_access_sets b.coinBase (callee_from_tx_to t.from t.nonce t.to) t`,
        `fEMPTY`, `fEMPTY`, `[]`, `postAuthAccounts`, `postAuthAccesses`,
        `authPaidWrites`, `authDelegations`, `authCharges`]
       mp_tac wf_accounts_process_authorizations
  \\ imp_res_tac wf_accounts_pre_transaction_updates
  \\ gvs[]
QED

Theorem pop_and_incorporate_context_preserves:
  LENGTH st.contexts > 1 ⇒
  (SND (pop_and_incorporate_context b st)).contexts ≠ []
Proof
  strip_tac
  \\ `TL st.contexts ≠ []` by (
       strip_tac \\ pop_assum (strip_assume_tac o Q.AP_TERM `LENGTH`) \\ gvs[])
  \\ Cases_on `b`
  \\ rw [pop_and_incorporate_context_def, bind_def, ignore_bind_def,
         get_gas_left_def, get_current_context_def, set_current_context_def,
         pop_context_def, unuse_gas_def, assert_def, fail_def, return_def,
         credit_new_account_def,
         absorb_state_gas_def, repay_state_gas_spill_def,
         push_logs_def, update_gas_refund_def, set_rollback_def]
  \\ rpt (CASE_TAC \\ gvs [AllCaseEqs(), bind_def, ignore_bind_def,
          get_current_context_def, set_current_context_def, assert_def,
          fail_def, return_def, absorb_state_gas_def,
          credit_state_gas_refund_def, charge_state_gas_def,
          repay_state_gas_spill_def, push_logs_def, update_gas_refund_def,
          set_rollback_def])
  \\ gvs [AllCaseEqs()]
QED

(* The same fact in the shape the simplifier can use to rule out a
   contradiction, for the goals where the pop has already happened. *)
Theorem pop_and_incorporate_context_contexts_nonempty[simp]:
  2 ≤ LENGTH st.contexts ⇒ (SND (pop_and_incorporate_context b st)).contexts ≠ []
Proof
  rw[] \\ irule pop_and_incorporate_context_preserves \\ simp[]
QED

(* ... and in the equation shape that lets `full_simp` turn an
   empty-contexts hypothesis on a pop's result into `F`. *)
Theorem pop_and_incorporate_context_contexts_nil[simp]:
  ∀b st. 2 ≤ LENGTH st.contexts ⇒
    ((SND (pop_and_incorporate_context b st)).contexts = []) = F
Proof
  rpt strip_tac
  \\ `(SND (pop_and_incorporate_context b st)).contexts ≠ []` by
       (irule pop_and_incorporate_context_preserves \\ simp[])
  \\ fs[]
QED

(* --------------------------------------------------------------------------
   Preservation of non-empty contexts
   -------------------------------------------------------------------------- *)

(* Layer 1: Primitives *)

Theorem pure_preserve_nonempty_contexts[simp]:
    (s.contexts ≠ [] ⇒ (SND (return x s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (fail e s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (assert b e s)).contexts ≠ [])
  ∧ (∀e. (s.contexts ≠ [] ⇒ (SND (reraise e s)).contexts ≠ []))
  ∧ (s.contexts ≠ [] ⇒ (SND (finish s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (revert s)).contexts ≠ [])
Proof
  rpt conj_tac
  \\ rw[return_def, fail_def, assert_def, reraise_def, finish_def, revert_def]
QED

(* Layer 2: Core state operations *)

Theorem unchanged_contexts_preserve_nonempty[simp]:
    (s.contexts ≠ [] ⇒ (SND (get_current_context s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_gas_left s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_num_contexts s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_return_data s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_output_to s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (update_accounts f s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_tx_params s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_accounts s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_tStorage s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (set_tStorage x s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_rollback s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_original s)).contexts ≠ [])
  ∧ (∀a. (s.contexts ≠ [] ⇒ (SND (set_original a s)).contexts ≠ []))
  ∧ (s.contexts ≠ [] ⇒ (SND (get_callee s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_caller s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_value s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_static s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_code addr s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_call_data s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_current_code s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (get_return_data_check off sz s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (read_memory off sz s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (add_to_delete addr s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (set_domain d s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (access_address addr s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (access_slot sk s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (ensure_storage_in_domain a s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (memory_expansion_info off sz s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (assert_not_static s)).contexts ≠ [])
Proof
  rpt conj_tac
  \\ simp[SND_readers, SND_contexts_update]
QED

Theorem set_current_context_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (set_current_context c s)).contexts ≠ []
Proof
  rw[set_current_context_def, return_def, fail_def]
QED

(* Layer 3: Monad composition *)

Theorem bind_preserves_nonempty_contexts:
  (∀s. s.contexts ≠ [] ⇒ (SND (g s)).contexts ≠ []) ∧
  (∀x s. s.contexts ≠ [] ⇒ (SND (f x s)).contexts ≠ [])
  ⇒
  s.contexts ≠ [] ⇒ (SND (bind g f s)).contexts ≠ []
Proof
  strip_tac \\ strip_tac \\ simp[bind_def] \\ CASE_TAC \\ Cases_on `q`
  >- (
    simp[]
    \\ `r.contexts ≠ []` by (first_x_assum (qspec_then `s` mp_tac) \\ simp[])
    \\ first_x_assum drule \\ simp[])
  >- (simp[] \\ first_x_assum (qspec_then `s` mp_tac) \\ simp[])
QED

Theorem this_bind_preserves_nonempty_contexts:
  ((SND (g s)).contexts ≠ []) ∧
  (∀x s. s.contexts ≠ [] ⇒ (SND (f x s)).contexts ≠ [])
  ⇒
  (SND (bind g f s)).contexts ≠ []
Proof
  strip_tac \\ simp[bind_def] \\ CASE_TAC \\ CASE_TAC \\ gvs[]
QED

Theorem ignore_bind_preserves_nonempty_contexts:
  (∀s. s.contexts ≠ [] ⇒ (SND (g s)).contexts ≠ []) ∧
  (∀s. s.contexts ≠ [] ⇒ (SND (f s)).contexts ≠ [])
  ⇒
  s.contexts ≠ [] ⇒ (SND (ignore_bind g f s)).contexts ≠ []
Proof
  rw[ignore_bind_def]
  \\ irule bind_preserves_nonempty_contexts \\ rw[]
QED

(* Tactic for proving preservation through monadic composition *)
val preserves_nonempty_tac = rpt (
  (irule bind_preserves_nonempty_contexts \\ rw[]) ORELSE
  (irule ignore_bind_preserves_nonempty_contexts \\ rw[])
)

(* Extended tactic for step_call: also handles option case and uncurry *)
val option_case_preserves = prove(
  ``(s.contexts <> [] ==> (SND (f1 s)).contexts <> []) /\
    (!x. s.contexts <> [] ==> (SND (f2 x s)).contexts <> [])
    ==>
    s.contexts <> [] ==>
    (SND ((case opt of NONE => f1 | SOME x => f2 x) s)).contexts <> []``,
  Cases_on `opt` \\ rw[])

val extended_preserves_tac = rpt (
  (irule bind_preserves_nonempty_contexts \\ rw[]) ORELSE
  (irule ignore_bind_preserves_nonempty_contexts \\ rw[]) ORELSE
  (irule option_case_preserves \\ rw[])
)

(* Layer 4: Higher-level operations *)

Theorem head_context_ops_preserve_nonempty_contexts[simp]:
    (s.contexts ≠ [] ⇒ (SND (consume_gas n s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (set_return_data rd s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (inc_pc s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (push_stack w s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (write_memory off data s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (pop_stack n s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (set_jump_dest d s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (push_logs ls s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (unuse_gas n s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (expand_memory n s)).contexts ≠ [])
Proof
  rpt conj_tac
  \\ rw[consume_gas_def, set_return_data_def, inc_pc_def, push_stack_def,
        write_memory_def, pop_stack_def, set_jump_dest_def, push_logs_def,
        unuse_gas_def, expand_memory_def]
  \\ preserves_nonempty_tac
QED

(* `charge_state_gas`'s body branches on two gas bounds with an inline
   `if`, rather than through `assert`, so the chain has to be unpacked
   before the branches can be split: inside the `do` the test sits under
   the binder of the continuation, where `IF_CASES_TAC` will not reach
   it. *)
Theorem charge_state_gas_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (charge_state_gas n s)).contexts ≠ []
Proof
  rw [charge_state_gas_def, bind_def, ignore_bind_def, COND_RATOR,
      get_current_context_def, set_current_context_def, consume_gas_def,
      assert_def, fail_def, return_def]
  \\ rpt (IF_CASES_TAC \\ simp [])
QED

Theorem credit_state_gas_refund_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (credit_state_gas_refund n s)).contexts ≠ []
Proof
  rw[credit_state_gas_refund_def] \\ preserves_nonempty_tac
QED

Theorem charge_new_account_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (charge_new_account charged s)).contexts ≠ []
Proof
  Cases_on `charged` \\ rw[charge_new_account_def]
QED

Theorem credit_new_account_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (credit_new_account charged s)).contexts ≠ []
Proof
  Cases_on `charged` \\ rw[credit_new_account_def]
QED

Theorem abort_create_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (abort_create s)).contexts ≠ []
Proof
  rw[abort_create_def] \\ preserves_nonempty_tac
QED

Theorem handle_create_preserves_nonempty_contexts[simp]:
  st.contexts ≠ [] ⇒ (SND (handle_create e st)).contexts ≠ []
Proof
  rw[handle_create_def]
  \\ simp[Once bind_def, get_return_data_def, get_current_context_def,
          return_def, fail_def]
  \\ simp[bind_def, get_current_context_def, return_def, fail_def]
  \\ simp[get_output_to_def, bind_def, get_current_context_def,
          return_def, fail_def]
  \\ Cases_on `(FST (HD st.contexts)).msgParams.outputTo`
  >- simp[reraise_def]
  \\ simp[]
  \\ Cases_on `e`
  >- ( simp[ignore_bind_def] \\ preserves_nonempty_tac )
  \\ simp[reraise_def]
QED

Theorem push_context_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (push_context cr s)).contexts ≠ []
Proof
  rw[push_context_def, return_def]
QED

Theorem inc_pc_or_jump_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (inc_pc_or_jump op s)).contexts ≠ []
Proof
  rw[inc_pc_or_jump_def, bind_def, ignore_bind_def, get_current_context_def,
     set_current_context_def, return_def, fail_def, assert_def]
  \\ rpt CASE_TAC
  \\ simp[set_current_context_def, return_def, bind_def, ignore_bind_def,
          assert_def, fail_def]
  \\ rpt CASE_TAC \\ simp[]
QED

Theorem update_gas_refund_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (update_gas_refund r s)).contexts ≠ []
Proof
  Cases_on `r` \\ rw[update_gas_refund_def] \\ preserves_nonempty_tac
QED

(* EIP-8037: none of the state-gas meter operations touches the frame
   stack, so each leaves a non-empty one alone. *)

Theorem get_state_gas_left_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (get_state_gas_left s)).contexts ≠ []
Proof
  rw[get_state_gas_left_def] \\ preserves_nonempty_tac
QED

Theorem restore_state_gas_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (restore_state_gas s)).contexts ≠ []
Proof
  rw[restore_state_gas_def] \\ preserves_nonempty_tac
QED

Theorem commit_state_gas_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (commit_state_gas s)).contexts ≠ []
Proof
  rw[commit_state_gas_def] \\ preserves_nonempty_tac
QED

Theorem restore_state_gas_to_entry_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (restore_state_gas_to_entry sg s)).contexts ≠ []
Proof
  rw[restore_state_gas_to_entry_def] \\ preserves_nonempty_tac
QED

Theorem repay_state_gas_spill_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (repay_state_gas_spill s)).contexts ≠ []
Proof
  rw[repay_state_gas_spill_def] \\ preserves_nonempty_tac
QED

Theorem forfeit_remaining_gas_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (forfeit_remaining_gas s)).contexts ≠ []
Proof
  rw[forfeit_remaining_gas_def] \\ preserves_nonempty_tac
QED

Theorem withhold_create_gas_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (withhold_create_gas s)).contexts ≠ []
Proof
  rw[withhold_create_gas_def] \\ preserves_nonempty_tac
QED

Theorem drain_state_gas_reservoir_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (drain_state_gas_reservoir s)).contexts ≠ []
Proof
  rw[drain_state_gas_reservoir_def] \\ preserves_nonempty_tac
QED

Theorem restore_child_gas_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (restore_child_gas g r s)).contexts ≠ []
Proof
  rw[restore_child_gas_def] \\ preserves_nonempty_tac
QED

Theorem create_and_abort_preserve_nonempty_contexts[simp]:
    (s.contexts ≠ [] ⇒ (SND (abort_unuse n s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (abort_create_exists a s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (proceed_create a b c d e s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (abort_call_value n s)).contexts ≠ [])
Proof
  rpt conj_tac
  \\ rw[abort_unuse_def, abort_create_exists_def, proceed_create_def,
        abort_call_value_def]
  \\ preserves_nonempty_tac
QED

Theorem precompiles_preserve_nonempty_contexts[simp]:
    (s.contexts ≠ [] ⇒ (SND (precompile_ecrecover s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_sha2_256 s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_ripemd_160 s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_identity s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_modexp s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_ecadd s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_ecmul s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_ecpairing s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_blake2f s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_point_eval s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_bls_g1add s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_bls_g1msm s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_bls_g2add s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_bls_g2msm s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_bls_pairing s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_bls_map_fp_to_g1 s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_bls_map_fp2_to_g2 s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (precompile_p256verify s)).contexts ≠ [])
Proof
  rpt conj_tac
  \\ rw[precompile_ecrecover_def, precompile_sha2_256_def,
     precompile_ripemd_160_def, precompile_identity_def, precompile_modexp_def,
     precompile_ecadd_def, precompile_ecmul_def, precompile_ecpairing_def,
     precompile_blake2f_def, precompile_point_eval_def,
     precompile_bls_g1add_def, precompile_bls_g1msm_def,
     precompile_bls_g2add_def, precompile_bls_g2msm_def,
     precompile_bls_pairing_def, precompile_bls_map_fp_to_g1_def,
     precompile_bls_map_fp2_to_g2_def, precompile_p256verify_def]
  \\ preserves_nonempty_tac
  \\ rpt (CASE_TAC \\ rw[fail_def] \\ preserves_nonempty_tac)
  \\ rw[fail_def] \\ preserves_nonempty_tac
QED

Theorem dispatch_precompiles_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (dispatch_precompiles a s)).contexts ≠ []
Proof
  rw[dispatch_precompiles_def, fail_def]
QED

Theorem proceed_call_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (proceed_call a b c d e f g h i s)).contexts ≠ []
Proof
  rw[proceed_call_def] \\ preserves_nonempty_tac
QED

Theorem domain_check_preserves_nonempty_contexts[simp]:
  (∀s. s.contexts ≠ [] ⇒ (SND (cont s)).contexts ≠ []) ⇒
  s.contexts ≠ [] ⇒ (SND (domain_check err chk upd cont s)).contexts ≠ []
Proof
  rw[domain_check_def]
  \\ Cases_on `s.msdomain` \\ rw[]
  \\ rw[ignore_bind_def, bind_def, set_domain_def, return_def, fail_def]
QED

Theorem copy_to_memory_preserves_nonempty_contexts:
  (∀s. s.contexts ≠ [] ⇒ (SND (f s)).contexts ≠ []) ⇒
  s.contexts ≠ [] ⇒ (SND (copy_to_memory g off soff sz (SOME f) s)).contexts ≠ []
Proof
  rw[copy_to_memory_def] \\ preserves_nonempty_tac
QED

Theorem copy_to_memory_NONE_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (copy_to_memory g off soff sz NONE s)).contexts ≠ []
Proof
  rw[copy_to_memory_def]
  \\ Cases_on `max_expansion_range (off,sz) (soff,sz)`
  \\ rw[] \\ preserves_nonempty_tac
QED

Theorem storage_writes_preserve_nonempty_contexts[simp]:
    (s.contexts ≠ [] ⇒ (SND (write_storage addr key val s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (write_transient_storage addr key val s)).contexts ≠ [])
Proof
  rpt conj_tac
  \\ rw[write_storage_def, write_transient_storage_def]
  \\ preserves_nonempty_tac
QED

Theorem step_sstore_gas_consumption_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (step_sstore_gas_consumption a k v s)).contexts ≠ []
Proof
  rw[step_sstore_gas_consumption_def] \\ preserves_nonempty_tac
QED

Theorem step_copy_to_memory_preserves_nonempty_contexts:
  (∀s. s.contexts ≠ [] ⇒ (SND (f s)).contexts ≠ []) ⇒
  s.contexts ≠ [] ⇒ (SND (step_copy_to_memory op (SOME f) s)).contexts ≠ []
Proof
  rw[step_copy_to_memory_def]
  \\ irule bind_preserves_nonempty_contexts \\ rw[]
  \\ irule copy_to_memory_preserves_nonempty_contexts \\ rw[]
QED

Theorem step_copy_to_memory_NONE_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (step_copy_to_memory op NONE s)).contexts ≠ []
Proof
  rw[step_copy_to_memory_def] \\ preserves_nonempty_tac
QED

Theorem step_copy_getters_preserve_nonempty_contexts[simp]:
    (s.contexts ≠ [] ⇒ (SND (step_copy_to_memory op (SOME get_call_data) s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_copy_to_memory op (SOME get_current_code) s)).contexts ≠ [])
Proof
  rpt conj_tac
  \\ rw[] \\ irule step_copy_to_memory_preserves_nonempty_contexts \\ rw[]
QED

Theorem step_copy_external_preserve_nonempty_contexts[simp]:
    (s.contexts ≠ [] ⇒ (SND (step_return_data_copy s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_ext_code_copy s)).contexts ≠ [])
Proof
  rpt conj_tac
  \\ rw[step_return_data_copy_def, step_ext_code_copy_def]
  \\ preserves_nonempty_tac
  \\ irule copy_to_memory_preserves_nonempty_contexts \\ rw[]
  \\ preserves_nonempty_tac
QED

Theorem opcodes_preserve_nonempty_contexts[simp]:
    (s.contexts ≠ [] ⇒ (SND (step_create b s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_context op f s)).contexts ≠ [])
  ∧ (∀f. (s.contexts ≠ [] ⇒ (SND (step_txParams op f s)).contexts ≠ []))
  ∧ (∀f. (s.contexts ≠ [] ⇒ (SND (step_binop op f s)).contexts ≠ []))
  ∧ (∀f. (s.contexts ≠ [] ⇒ (SND (step_monop op f s)).contexts ≠ []))
  ∧ (∀f. (s.contexts ≠ [] ⇒ (SND (step_modop op f s)).contexts ≠ []))
  ∧ (s.contexts ≠ [] ⇒ (SND (step_exp s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_keccak256 s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_sload b s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_sstore b s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_balance s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_call_data_load s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_ext_code_size s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_ext_code_hash s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_block_hash s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_blob_hash s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_self_balance s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_mload s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_mstore op s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_jump s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_jumpi s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_push n ws s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_pop s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_dup n s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_swap n s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_log n s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_return b s)).contexts ≠ [])
  ∧ (s.contexts ≠ [] ⇒ (SND (step_self_destruct s)).contexts ≠ [])
Proof
  rpt conj_tac
  \\ rw[step_context_def, step_txParams_def, step_binop_def, step_monop_def,
        step_modop_def, step_exp_def, step_keccak256_def, step_sload_def,
        step_sstore_def, step_balance_def, step_call_data_load_def,
        step_ext_code_size_def, step_ext_code_hash_def, step_block_hash_def,
        step_blob_hash_def, step_self_balance_def, step_mload_def, step_mstore_def,
        step_jump_def, step_jumpi_def, step_push_def, step_pop_def, step_dup_def,
        step_swap_def, step_log_def, step_return_def, step_self_destruct_def,
        step_create_def]
  \\ preserves_nonempty_tac
QED

Theorem step_create_preserves_nonempty_contexts =
  CONJUNCT1 opcodes_preserve_nonempty_contexts;

Theorem step_msgParams_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (step_msgParams op f s)).contexts ≠ []
Proof
  rw[step_msgParams_def] \\ preserves_nonempty_tac
QED

Theorem step_dupn_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (step_dupn s)).contexts ≠ []
Proof
  rw[step_dupn_def] \\ preserves_nonempty_tac
QED

Theorem step_swapn_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (step_swapn s)).contexts ≠ []
Proof
  rw[step_swapn_def] \\ preserves_nonempty_tac
QED

Theorem step_exchange_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (step_exchange s)).contexts ≠ []
Proof
  rw[step_exchange_def] \\ preserves_nonempty_tac
QED

Theorem step_call_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (step_call op s)).contexts ≠ []
Proof
  rw[step_call_def, pairTheory.UNCURRY]
  \\ rpt (
    extended_preserves_tac
    \\ TRY (rw[pairTheory.UNCURRY] \\ extended_preserves_tac)
    \\ TRY (CASE_TAC \\ rw[return_def] \\ extended_preserves_tac)
  )
QED

(* Helper: handle_exception preserves non-empty contexts.
   Key insight: pop_and_incorporate_context is only called when n > 1,
   so we always have at least 1 context after. *)

(* The two shapes the frame count of the frame that reaches the tail takes:
   `n <= 1` false is what the branch tests, and the count is what the
   length bookkeeping below leaves behind. *)
Theorem one_le_sub_one_thm[simp]:
  ∀n:num. (1 ≤ n − 1) = (2 ≤ n)
Proof
  Induct \\ simp[]
QED

Theorem not_le_one_thm[simp]:
  ∀n:num. ¬(n ≤ 1) = (2 ≤ n)
Proof
  decide_tac
QED

(* A `pop`'s callers put back the frame it popped as `h::TL l`, so the
   frame count the tail sees is one plus the tail of the old one. *)
Theorem two_le_length_cons_tl[simp]:
  ∀x (l:'a list). 2 ≤ LENGTH l ⇒ 2 ≤ LENGTH (x::TL l)
Proof
  rw[] \\ Cases_on `l` \\ gvs[]
QED

Theorem guarded_bind_preserves_nonempty_contexts[local]:
  (!s. 2 <= LENGTH s.contexts ==> (SND (f s)).contexts <> []) /\
  (!x s. s.contexts <> [] ==> (SND (g x s)).contexts <> []) ==>
  2 <= LENGTH s.contexts ==> (SND (bind f g s)).contexts <> []
Proof
  ntac 2 strip_tac >> irule this_bind_preserves_nonempty_contexts >> simp[]
QED

Theorem exception_output_reads[local]:
  s.contexts <> [] ==>
  get_return_data s = (INL (FST (HD s.contexts)).returnData, s) /\
  get_output_to s = (INL (FST (HD s.contexts)).msgParams.outputTo, s)
Proof
  simp[get_return_data_def, get_output_to_def, get_current_context_def,
       bind_def, return_def]
QED

Theorem handle_exception_preserves_nonempty_contexts:
  st.contexts ≠ [] ⇒ (SND (handle_exception e st)).contexts ≠ []
Proof
  strip_tac >> simp[handle_exception_def, ignore_bind_def] >>
  ntac 2 (BETA_TAC >> irule bind_preserves_nonempty_contexts >>
    reverse conj_tac >- (rw[] >> preserves_nonempty_tac) >>
    rpt gen_tac >> disch_tac) >>
  simp[get_num_contexts_def, Once bind_def, return_def] >>
  IF_CASES_TAC >- simp[] >>
  simp[exception_output_reads, Ntimes bind_def 2] >>
  irule guarded_bind_preserves_nonempty_contexts >>
  simp[pop_and_incorporate_context_contexts_nonempty] >>
  rpt gen_tac >> strip_tac >>
  irule bind_preserves_nonempty_contexts >>
  reverse conj_tac >- simp[] >>
  rpt gen_tac >> disch_tac >> BETA_TAC >>
  Cases_on `e = NONE` >> Cases_on `(FST (HD s'.contexts)).msgParams.outputTo` >>
  simp[] >> preserves_nonempty_tac
QED

(* Helper: handle_step preserves non-empty contexts *)
Theorem handle_step_preserves_nonempty_contexts:
  st.contexts ≠ [] ⇒ (SND (handle_step e st)).contexts ≠ []
Proof
  rw[handle_step_def, handle_def, reraise_def]
  \\ rpt CASE_TAC
  \\ gvs[handle_create_preserves_nonempty_contexts,
         handle_exception_preserves_nonempty_contexts]
  >- metis_tac[handle_create_preserves_nonempty_contexts, pairTheory.SND]
  \\ metis_tac[handle_create_preserves_nonempty_contexts,
               handle_exception_preserves_nonempty_contexts, pairTheory.SND]
QED

Theorem step_inst_preserves_nonempty_contexts[simp]:
  s.contexts ≠ [] ⇒ (SND (step_inst op s)).contexts ≠ []
Proof
  Cases_on `op` \\ rw[step_inst_def]
  \\ preserves_nonempty_tac
QED

Theorem step_preserves_nonempty_contexts:
  s.contexts ≠ [] ⇒ (SND (step s)).contexts ≠ []
Proof
  strip_tac \\ simp[step_def, handle_def]
  \\ Cases_on `(do context <- get_current_context;
                  case FLOOKUP context.msgParams.parsed context.pc of
                  | SOME op => do step_inst op; inc_pc_or_jump op od
                  | NONE =>
                      if LENGTH context.msgParams.code ≤ context.pc
                      then step_inst Stop
                      else step_inst Invalid
                od) s`
  \\ Cases_on `q` \\ simp[]
  >- (
    (* INL case: inner computation succeeded *)
    pop_assum mp_tac
    \\ simp[bind_def, ignore_bind_def, get_current_context_def,
            return_def, fail_def]
    \\ rpt TOP_CASE_TAC
    >- (strip_tac \\ gvs[] \\ `r = SND (step_inst Stop s)` by gvs[PAIR] \\ gvs[])
    >- (strip_tac \\ `r = SND (step_inst Invalid s)` by gvs[PAIR] \\ gvs[])
    >- (strip_tac \\ pop_assum mp_tac \\ simp[bind_def, ignore_bind_def]
        \\ rpt TOP_CASE_TAC \\ strip_tac \\ gvs[]
        \\ `r' = SND (step_inst x s)` by gvs[PAIR]
        \\ `r = SND (inc_pc_or_jump x r')` by gvs[PAIR] \\ gvs[])
  )
  >- (
    (* INR case: inner computation raised exception *)
    irule handle_step_preserves_nonempty_contexts
    \\ pop_assum mp_tac
    \\ simp[bind_def, ignore_bind_def, get_current_context_def,
            return_def, fail_def]
    \\ rpt TOP_CASE_TAC \\ strip_tac \\ gvs[]
    >- (`r = SND (step_inst Stop s)` by gvs[PAIR] \\ gvs[])
    >- (`r = SND (step_inst Invalid s)` by gvs[PAIR] \\ gvs[])
    >- (pop_assum mp_tac \\ simp[bind_def, ignore_bind_def]
        \\ rpt TOP_CASE_TAC \\ strip_tac \\ gvs[]
        >- (`r' = SND (step_inst x s)` by gvs[PAIR]
            \\ `r = SND (inc_pc_or_jump x r')` by gvs[PAIR] \\ gvs[])
        >- (`r = SND (step_inst x s)` by gvs[PAIR] \\ gvs[]))
  )
QED

val owhile_contexts = OWHILE_INV_IND
  |> INST_TYPE [``:α`` |-> ``:(unit + exception option) # execution_state``]
  |> INST [``P:(unit + exception option) # execution_state -> bool`` |->
           ``λ(r:unit + exception option, s:execution_state). s.contexts ≠ []``];

Theorem run_preserves_nonempty_contexts:
  run s = SOME rs ∧ s.contexts ≠ []
  ⇒
  (SND rs).contexts ≠ []
Proof
  strip_tac
  \\ fs[run_def]
  \\ irule (SRULE [FORALL_PROD] owhile_contexts)
  \\ CONV_TAC (DEPTH_CONV BETA_CONV)
  \\ qexistsl_tac [`ISL o FST`, `step o SND`, `INL ()`, `FST rs`, `s`]
  \\ simp[o_THM]
  \\ rpt strip_tac
  \\ drule step_preserves_nonempty_contexts
  \\ Cases_on `step p_2`
  \\ gvs[]
QED

Theorem SND_return[simp]:
  SND (return x s) = s
Proof
  rw[return_def]
QED

Theorem SND_fail[simp]:
  SND (fail x y) = y
Proof
  rw[fail_def]
QED

(* -- *)

Definition preserves_wf_accounts_def:
  preserves_wf_accounts (m: α execution) =
  ∀s. EVERY wf_accounts (all_accounts s) ⇒
      EVERY wf_accounts (all_accounts $ SND (m s))
End

Theorem preserves_wf_accounts_bind:
  (∀x. preserves_wf_accounts (f x)) ∧
  preserves_wf_accounts g
  ⇒
  preserves_wf_accounts (bind g f)
Proof
  rw[preserves_wf_accounts_def, bind_def]
  \\ CASE_TAC \\ gs[]
  \\ CASE_TAC \\ gs[]
  \\ metis_tac[SND]
QED

Theorem preserves_wf_accounts_bind_pred:
  (∀x. p x ⇒ preserves_wf_accounts (f x)) ∧
  (∀s a. EVERY wf_accounts (all_accounts s) ∧ FST (g s) = (INL a) ⇒ p a) ∧
  preserves_wf_accounts g
  ⇒
  preserves_wf_accounts (bind g f)
Proof
  rw[preserves_wf_accounts_def, bind_def]
  \\ CASE_TAC \\ gs[]
  \\ CASE_TAC \\ gs[]
  \\ metis_tac[SND, FST]
QED

Theorem preserves_wf_accounts_ignore_bind:
  preserves_wf_accounts f ∧
  preserves_wf_accounts g
  ⇒
  preserves_wf_accounts (ignore_bind g f)
Proof
  rw[ignore_bind_def]
  \\ irule preserves_wf_accounts_bind
  \\ rw[]
QED

Theorem preserves_wf_accounts_readers[simp]:
    preserves_wf_accounts get_current_context
  ∧ preserves_wf_accounts get_tx_params
  ∧ preserves_wf_accounts (memory_expansion_info c e)
  ∧ preserves_wf_accounts (read_memory c e)
  ∧ preserves_wf_accounts get_accounts
  ∧ preserves_wf_accounts get_call_data
  ∧ preserves_wf_accounts get_return_data
  ∧ preserves_wf_accounts (get_return_data_check y x)
  ∧ preserves_wf_accounts get_callee
  ∧ preserves_wf_accounts get_tStorage
  ∧ preserves_wf_accounts get_rollback
  ∧ preserves_wf_accounts get_static
  ∧ preserves_wf_accounts assert_not_static
  ∧ preserves_wf_accounts get_original
  ∧ preserves_wf_accounts get_gas_left
  ∧ preserves_wf_accounts get_current_code
  ∧ preserves_wf_accounts get_num_contexts
  ∧ preserves_wf_accounts get_value
  ∧ preserves_wf_accounts get_caller
  ∧ preserves_wf_accounts get_output_to
  ∧ (∀x. preserves_wf_accounts (get_code x))
Proof
  rpt conj_tac
  \\ simp[preserves_wf_accounts_def, SND_readers]
QED

Theorem preserves_wf_accounts_pure[simp]:
    preserves_wf_accounts (assert b e)
  ∧ preserves_wf_accounts (return x)
  ∧ (∀x. preserves_wf_accounts (fail x))
  ∧ preserves_wf_accounts finish
  ∧ preserves_wf_accounts revert
  ∧ (∀e. preserves_wf_accounts (reraise e))
Proof
  rpt conj_tac
  \\ rw[preserves_wf_accounts_def, assert_def, return_def, fail_def, finish_def,
        revert_def, reraise_def]
QED

Theorem preserves_wf_accounts_set_current_context[simp]:
  preserves_wf_accounts (set_current_context c)
Proof
  rw[preserves_wf_accounts_def, set_current_context_def]
  \\ rw[fail_def, return_def]
  \\ gs[all_accounts_def]
  \\ Cases_on`s.contexts` \\ gs[]
QED

val tac =
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]));

Theorem preserves_wf_accounts_head_context_ops[simp]:
    preserves_wf_accounts (pop_stack n)
  ∧ preserves_wf_accounts (consume_gas n)
  ∧ (∀n. preserves_wf_accounts (push_stack n))
  ∧ preserves_wf_accounts (write_memory c e)
  ∧ preserves_wf_accounts (expand_memory c)
  ∧ (∀x. preserves_wf_accounts (set_jump_dest x))
  ∧ (∀x. preserves_wf_accounts (push_logs x))
  ∧ (∀x. preserves_wf_accounts (set_return_data x))
  ∧ preserves_wf_accounts (unuse_gas x)
  ∧ preserves_wf_accounts inc_pc
Proof
  rpt conj_tac
  \\ rw[pop_stack_def, consume_gas_def, push_stack_def, write_memory_def,
        expand_memory_def, set_jump_dest_def, push_logs_def, set_return_data_def,
        unuse_gas_def, inc_pc_def]
  \\ tac
QED

Theorem preserves_wf_accounts_copy_to_memory[simp]:
  (∀f. e = SOME f ⇒ preserves_wf_accounts f) ⇒
  preserves_wf_accounts (copy_to_memory a b c d e)
Proof
  rw[copy_to_memory_def, max_expansion_range_def]
  \\ irule preserves_wf_accounts_bind \\ rw[]
  \\ irule preserves_wf_accounts_ignore_bind \\ rw[]
  \\ irule preserves_wf_accounts_bind \\ rw[]
  \\ TRY(irule preserves_wf_accounts_ignore_bind \\ rw[])
  \\ CASE_TAC \\ gs[]
  \\ irule preserves_wf_accounts_bind \\ rw[]
  \\ irule preserves_wf_accounts_ignore_bind \\ rw[]
QED

Theorem preserves_wf_accounts_step_copy_to_memory[simp]:
  (∀f. y = SOME f ⇒ preserves_wf_accounts f) ⇒
  preserves_wf_accounts (step_copy_to_memory x y)
Proof
  rw[step_copy_to_memory_def]
  \\ irule preserves_wf_accounts_bind \\ rw[]
QED

Theorem preserves_wf_accounts_touch[simp]:
    preserves_wf_accounts (touch_address a)
  ∧ preserves_wf_accounts (touch_slot a k)
Proof
  simp[preserves_wf_accounts_def, all_accounts_def, touch_address_def, touch_slot_def, return_def]
QED

Theorem preserves_wf_accounts_access[simp]:
    preserves_wf_accounts (access_address a)
  ∧ (∀a. preserves_wf_accounts (access_slot a))
Proof
  rpt conj_tac
  \\ rw[access_address_def, access_slot_def, preserves_wf_accounts_def, return_def,
        fail_def, domain_check_def, bind_def, ignore_bind_def, set_domain_def]
  \\ rw[] \\ TOP_CASE_TAC \\ rw[] \\ gs[all_accounts_def]
QED

Theorem preserves_wf_accounts_opcodes[simp]:
    preserves_wf_accounts (step_binop x y)
  ∧ (∀x y. preserves_wf_accounts (step_modop x y))
  ∧ (∀x y. preserves_wf_accounts (step_monop x y))
  ∧ (∀x y. preserves_wf_accounts (step_txParams x y))
  ∧ (∀x y. preserves_wf_accounts (step_context x y))
  ∧ preserves_wf_accounts step_exp
  ∧ preserves_wf_accounts step_keccak256
  ∧ preserves_wf_accounts step_balance
  ∧ preserves_wf_accounts step_call_data_load
  ∧ preserves_wf_accounts step_ext_code_size
  ∧ preserves_wf_accounts step_ext_code_hash
  ∧ preserves_wf_accounts step_block_hash
  ∧ preserves_wf_accounts step_self_balance
  ∧ preserves_wf_accounts step_pop
  ∧ preserves_wf_accounts step_mload
  ∧ (∀x. preserves_wf_accounts (step_mstore x))
  ∧ (∀x. preserves_wf_accounts (step_sload x))
  ∧ preserves_wf_accounts step_jump
  ∧ preserves_wf_accounts step_jumpi
  ∧ (∀x y. preserves_wf_accounts (step_push x y))
  ∧ (∀x. preserves_wf_accounts (step_dup x))
  ∧ (∀x. preserves_wf_accounts (step_swap x))
  ∧ (∀x. preserves_wf_accounts (step_log x))
  ∧ (∀x. preserves_wf_accounts (step_return x))
  ∧ preserves_wf_accounts step_blob_hash
  ∧ (∀x. preserves_wf_accounts (abort_unuse x))
  ∧ (∀x. preserves_wf_accounts (abort_call_value x))
Proof
  rpt conj_tac
  \\ rw[step_binop_def, step_modop_def, step_monop_def, step_txParams_def,
        step_context_def, step_exp_def, step_keccak256_def, step_balance_def,
        step_call_data_load_def, step_ext_code_size_def, step_ext_code_hash_def,
        step_block_hash_def, step_self_balance_def, step_pop_def, step_mload_def,
        step_mstore_def, step_sload_def, step_jump_def, step_jumpi_def, step_push_def,
        step_dup_def, step_swap_def, step_log_def, step_return_def,
        step_blob_hash_def, abort_unuse_def, abort_call_value_def]
  \\ tac
QED

Theorem preserves_wf_accounts_step_msgParams[simp]:
  preserves_wf_accounts (step_msgParams x y)
Proof
  rw[step_msgParams_def]
QED

Theorem preserves_wf_accounts_step_ext_code_copy[simp]:
  preserves_wf_accounts step_ext_code_copy
Proof
  rw[step_ext_code_copy_def]
  \\ irule preserves_wf_accounts_bind \\ rw[]
  \\ irule preserves_wf_accounts_bind \\ rw[]
  \\ irule preserves_wf_accounts_copy_to_memory
  \\ rw[]
  \\ irule preserves_wf_accounts_ignore_bind \\ simp[]
QED

Theorem preserves_wf_accounts_step_return_data_copy[simp]:
  preserves_wf_accounts step_return_data_copy
Proof
  rw[step_return_data_copy_def]
  \\ irule preserves_wf_accounts_bind \\ rw[]
  \\ irule preserves_wf_accounts_copy_to_memory
  \\ rw[]
QED

Theorem preserves_wf_accounts_bind_get_rollback:
  (∀x. wf_accounts x.accounts ⇒ preserves_wf_accounts (f x))
  ⇒
  preserves_wf_accounts (bind get_rollback f)
Proof
  strip_tac
  \\ irule preserves_wf_accounts_bind_pred
  \\ rw[]
  \\ qexists_tac`λx. wf_accounts x.accounts`
  \\ rw[get_rollback_def, return_def, all_accounts_def]
  \\ gs[]
QED

val tac =
  rpt ((irule preserves_wf_accounts_bind_get_rollback \\ rw[]) ORELSE
       (irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]));

Theorem preserves_wf_accounts_rollback_updates[simp]:
    (∀x. preserves_wf_accounts (set_tStorage x))
  ∧ preserves_wf_accounts (add_to_delete x)
Proof
  rpt conj_tac
  \\ rw[set_tStorage_def, add_to_delete_def, preserves_wf_accounts_def, return_def,
        all_accounts_def]
QED

Theorem preserves_wf_accounts_step_dupn[simp]:
  preserves_wf_accounts step_dupn
Proof
  rw[step_dupn_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

Theorem preserves_wf_accounts_step_swapn[simp]:
  preserves_wf_accounts step_swapn
Proof
  rw[step_swapn_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

Theorem preserves_wf_accounts_step_exchange[simp]:
  preserves_wf_accounts step_exchange
Proof
  rw[step_exchange_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED


Theorem preserves_wf_accounts_write_storage[simp]:
  preserves_wf_accounts (write_storage x y z)
Proof
  rw[write_storage_def] >> tac
  \\ rw[preserves_wf_accounts_def, update_accounts_def, return_def]
  \\ rw[update_account_def, lookup_account_def]
  \\ gs[wf_accounts_def, APPLY_UPDATE_THM, all_accounts_def]
  \\ rw[] \\ gs[wf_account_state_def]
QED

Theorem preserves_wf_accounts_update_gas_refund_def[simp]:
  preserves_wf_accounts (update_gas_refund x)
Proof
  Cases_on`x` >>
  rw[update_gas_refund_def] >>
  tac
QED

(* The state-gas operations only move the current frame's meter, so none
   of them touches the account list. *)

Theorem preserves_wf_accounts_get_state_gas_left[simp]:
  preserves_wf_accounts get_state_gas_left
Proof
  rw[get_state_gas_left_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

Theorem preserves_wf_accounts_charge_state_gas[simp]:
  preserves_wf_accounts (charge_state_gas n)
Proof
  rw[charge_state_gas_def] >>
  irule preserves_wf_accounts_bind \\ rw[] >>
  rpt (IF_CASES_TAC \\ rw[]) >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

Theorem preserves_wf_accounts_credit_state_gas_refund[simp]:
  preserves_wf_accounts (credit_state_gas_refund n)
Proof
  rw[credit_state_gas_refund_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

Theorem preserves_wf_accounts_charge_new_account[simp]:
  preserves_wf_accounts (charge_new_account charged)
Proof
  Cases_on `charged` \\ rw[charge_new_account_def]
QED

Theorem preserves_wf_accounts_credit_new_account[simp]:
  preserves_wf_accounts (credit_new_account charged)
Proof
  Cases_on `charged` \\ rw[credit_new_account_def]
QED

Theorem preserves_wf_accounts_restore_state_gas[simp]:
  preserves_wf_accounts restore_state_gas
Proof
  rw[restore_state_gas_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

Theorem preserves_wf_accounts_commit_state_gas[simp]:
  preserves_wf_accounts commit_state_gas
Proof
  rw[commit_state_gas_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

Theorem preserves_wf_accounts_restore_state_gas_to_entry[simp]:
  preserves_wf_accounts (restore_state_gas_to_entry sg)
Proof
  rw[restore_state_gas_to_entry_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

Theorem preserves_wf_accounts_repay_state_gas_spill[simp]:
  preserves_wf_accounts repay_state_gas_spill
Proof
  rw[repay_state_gas_spill_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

Theorem preserves_wf_accounts_forfeit_remaining_gas[simp]:
  preserves_wf_accounts forfeit_remaining_gas
Proof
  rw[forfeit_remaining_gas_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

Theorem preserves_wf_accounts_withhold_create_gas[simp]:
  preserves_wf_accounts withhold_create_gas
Proof
  rw[withhold_create_gas_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

Theorem preserves_wf_accounts_drain_state_gas_reservoir[simp]:
  preserves_wf_accounts drain_state_gas_reservoir
Proof
  rw[drain_state_gas_reservoir_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

Theorem preserves_wf_accounts_restore_child_gas[simp]:
  preserves_wf_accounts (restore_child_gas gas reservoir)
Proof
  rw[restore_child_gas_def, unuse_gas_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

Theorem preserves_wf_accounts_sstore_helpers[simp]:
    preserves_wf_accounts (write_transient_storage x y z)
  ∧ preserves_wf_accounts (step_sstore_gas_consumption x y z)
Proof
  rpt conj_tac
  \\ rw[write_transient_storage_def, step_sstore_gas_consumption_def]
  \\ tac
QED

Theorem preserves_wf_accounts_step_sstore[simp]:
  preserves_wf_accounts (step_sstore x)
Proof
  rw[step_sstore_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[]))
QED

val defs = [bind_def, ignore_bind_def, access_address_def,
        get_callee_def, preserves_wf_accounts_def, pop_stack_def,
        get_current_context_def, assert_def, set_current_context_def,
        assert_not_static_def, add_to_delete_def, finish_def,
        set_return_data_def, get_num_contexts_def, get_rollback_def,
        get_static_def, update_accounts_def, get_gas_left_def,
        domain_check_def, set_domain_def, push_logs_def,
        get_original_def, get_accounts_def, consume_gas_def, return_def, fail_def,
        charge_new_account_def, charge_state_gas_def, get_state_gas_left_def]

Theorem wf_account_state_with_balance[simp]:
  wf_account_state (a with balance updated_by b) = wf_account_state a
Proof
  rw[wf_account_state_def]
QED

Theorem preserves_wf_accounts_update_accounts_transfer_value[simp]:
  preserves_wf_accounts (update_accounts (transfer_value x y z))
Proof
  rw[update_accounts_def, preserves_wf_accounts_def, return_def,
     all_accounts_def]
QED

Theorem preserves_wf_accounts_step_self_destruct[simp]:
  preserves_wf_accounts step_self_destruct
Proof
  rw[step_self_destruct_def] >>
  rpt ((irule preserves_wf_accounts_bind \\ rw[]) ORELSE
       (irule preserves_wf_accounts_ignore_bind \\ rw[])) >>
  (* the sweep's deletion flag, on the originator it kept its balance on *)
  IF_CASES_TAC >> rw[]
QED

Theorem preserves_wf_accounts_abort_create[simp]:
  preserves_wf_accounts abort_create
Proof
  rw[abort_create_def] >> tac
QED

Theorem preserves_wf_accounts_set_rollback:
  wf_accounts r.accounts ⇒
  preserves_wf_accounts (set_rollback r)
Proof
  rw[set_rollback_def, preserves_wf_accounts_def, return_def, all_accounts_def]
QED

Theorem preserves_wf_accounts_push_context[simp]:
  wf_accounts (SND x).accounts ⇒
  preserves_wf_accounts (push_context x)
Proof
  rw[push_context_def, preserves_wf_accounts_def, return_def, all_accounts_def]
  \\ Cases_on `s.contexts` \\ gvs[]
QED

Theorem preserves_wf_accounts_precompiles[simp]:
    preserves_wf_accounts precompile_ecrecover
  ∧ preserves_wf_accounts precompile_ecadd
  ∧ preserves_wf_accounts precompile_ecmul
  ∧ preserves_wf_accounts precompile_ecpairing
  ∧ preserves_wf_accounts precompile_blake2f
  ∧ preserves_wf_accounts precompile_modexp
  ∧ preserves_wf_accounts precompile_sha2_256
  ∧ preserves_wf_accounts precompile_identity
  ∧ preserves_wf_accounts precompile_ripemd_160
  ∧ preserves_wf_accounts precompile_point_eval
  ∧ preserves_wf_accounts precompile_bls_g1add
  ∧ preserves_wf_accounts precompile_bls_g1msm
  ∧ preserves_wf_accounts precompile_bls_g2add
  ∧ preserves_wf_accounts precompile_bls_g2msm
  ∧ preserves_wf_accounts precompile_bls_pairing
  ∧ preserves_wf_accounts precompile_bls_map_fp_to_g1
  ∧ preserves_wf_accounts precompile_bls_map_fp2_to_g2
  ∧ preserves_wf_accounts precompile_p256verify
Proof
  rpt conj_tac
  \\ rw[precompile_ecrecover_def, precompile_ecadd_def, precompile_ecmul_def,
     precompile_ecpairing_def, precompile_blake2f_def, precompile_modexp_def,
     precompile_sha2_256_def, precompile_identity_def,
     precompile_ripemd_160_def, precompile_point_eval_def,
     precompile_bls_g1add_def, precompile_bls_g1msm_def,
     precompile_bls_g2add_def, precompile_bls_g2msm_def,
     precompile_bls_pairing_def, precompile_bls_map_fp_to_g1_def,
     precompile_bls_map_fp2_to_g2_def, precompile_p256verify_def]
  \\ tac \\ rpt (CASE_TAC \\ rw[] \\ tac)
QED

Theorem preserves_wf_accounts_dispatch_precompiles[simp]:
  preserves_wf_accounts (dispatch_precompiles x)
Proof
  rw[dispatch_precompiles_def]
QED

Theorem preserves_wf_accounts_proceed_call[simp]:
  preserves_wf_accounts (proceed_call op sender address value
    argsOffset argsSize code stipend outputTo)
Proof
  simp[proceed_call_def]
  >> irule preserves_wf_accounts_bind
  >> CONJ_TAC
  >- (
    qx_gen_tac `accounts` >> simp[]
    >> irule preserves_wf_accounts_bind
    >> CONJ_TAC
    >- (
      strip_tac \\ simp[]
      >> irule preserves_wf_accounts_bind_pred
      >> simp[]
      >> qexists_tac `λrb. wf_accounts rb.accounts`
      >> rw[proceed_call_def, get_rollback_def, return_def, all_accounts_def]
      >> tac
      >> gvs[] )
    >> irule preserves_wf_accounts_drain_state_gas_reservoir )
  >> simp[]
QED

Theorem preserves_wf_accounts_step_call[simp]:
  preserves_wf_accounts (step_call x)
Proof
  rw[step_call_def, UNCURRY, get_delegate_def, is_delegation_def] >> tac
  >> rw[proceed_call_def] >> tac
QED

Definition preserves_wf_accounts_pred_def:
  preserves_wf_accounts_pred p m ⇔
  ∀s. p s ∧ EVERY wf_accounts (all_accounts s)
      ⇒ EVERY wf_accounts (all_accounts (SND (m s)))
End

Theorem preserves_wf_accounts_bind_get_accounts:
  (∀x. wf_accounts x ⇒ preserves_wf_accounts (f x))
  ⇒
  preserves_wf_accounts (bind get_accounts f)
Proof
  strip_tac
  \\ irule preserves_wf_accounts_bind_pred
  \\ rw[]
  \\ qexists_tac`wf_accounts`
  \\ rw[get_accounts_def, return_def, all_accounts_def]
  \\ rw[]
QED

Theorem preserves_wf_accounts_pred_bind_get_accounts:
  (∀x. preserves_wf_accounts_pred (λs. x = s.rollback.accounts) (f x))
  ⇒
  preserves_wf_accounts (bind get_accounts f)
Proof
  rw[preserves_wf_accounts_pred_def, preserves_wf_accounts_def, bind_def]
  \\ gs[all_accounts_def, get_accounts_def, return_def]
QED

Theorem preserves_wf_accounts_pred_bind_get_accounts_pred:
  (∀x. preserves_wf_accounts_pred p (f x)) ⇒
  preserves_wf_accounts_pred p (bind get_accounts f)
Proof
  rw[preserves_wf_accounts_pred_def, bind_def, get_accounts_def, return_def]
  \\ metis_tac[]
QED

Theorem preserves_wf_accounts_pred_pred_bind:
   (∀x. preserves_wf_accounts_pred q (f x)) ∧
   (∀s s'. p s ⇒ q (SND (g s))) ∧
   preserves_wf_accounts_pred p g ⇒
   preserves_wf_accounts_pred p (monad_bind g f)
Proof
  rw[preserves_wf_accounts_pred_def, bind_def]
  \\ CASE_TAC \\ gs[] \\ reverse CASE_TAC \\ gs[]
  >- metis_tac[SND]
  \\ first_x_assum drule \\ rw[]
  \\ first_x_assum drule \\ rw[]
QED

Theorem preserves_wf_accounts_imp_pred:
   preserves_wf_accounts g ⇒
   preserves_wf_accounts_pred p g
Proof
  rw[preserves_wf_accounts_pred_def, preserves_wf_accounts_def]
QED

(* The reservoir drain only moves the current frame's meter, so it leaves
   both the account list and any predicate over the rollback alone. *)
Theorem preserves_wf_accounts_pred_drain_state_gas_reservoir[simp]:
  preserves_wf_accounts_pred p drain_state_gas_reservoir
Proof
  irule preserves_wf_accounts_imp_pred
  \\ irule preserves_wf_accounts_drain_state_gas_reservoir
QED

Theorem wf_accounts_increment_nonce:
  wf_accounts a ∧ SUC (a x).nonce < 2 ** 64 ⇒
  wf_accounts (increment_nonce x a)
Proof
  rw[wf_accounts_def, wf_account_state_def, increment_nonce_def]
  \\ gs[update_account_def, lookup_account_def, APPLY_UPDATE_THM]
  \\ rw[] \\ rw[]
QED

(* The drain writes only the current frame's reservoir, so the rollback --
   and with it every account a CALL/CREATE predicate reads -- survives it. *)
Theorem drain_state_gas_reservoir_rollback[simp]:
  ∀st. (SND (drain_state_gas_reservoir st)).rollback = st.rollback
Proof
  rw[drain_state_gas_reservoir_def, bind_def, ignore_bind_def,
     get_current_context_def, set_current_context_def, return_def, fail_def]
  \\ rpt (CASE_TAC \\ gvs[])
QED

(* The withheld create gas touches the frame's execution meter only. *)
Theorem withhold_create_gas_rollback[simp]:
  ∀st. (SND (withhold_create_gas st)).rollback = st.rollback
Proof
  rw[withhold_create_gas_def, get_gas_left_def, consume_gas_def, assert_def,
     bind_def, ignore_bind_def, get_current_context_def, set_current_context_def,
     return_def, fail_def]
  \\ rpt (CASE_TAC \\ gvs[])
QED

(* So does the destination's creation charge. *)
Theorem charge_new_account_rollback[simp]:
  ∀st. (SND (charge_new_account charged st)).rollback = st.rollback
Proof
  rw[charge_new_account_def, charge_state_gas_def, bind_def, ignore_bind_def,
     get_current_context_def, set_current_context_def, consume_gas_def,
     assert_def, return_def, fail_def, COND_RATOR]
  \\ rpt (CASE_TAC \\ gvs[])
QED

Theorem clear_storage_apply:
  clear_storage x a y =
  if x = y then a x with storage := empty_storage else a y
Proof
  simp_tac std_ss [clear_storage_def, update_account_def,
                   lookup_account_def, LET_THM, APPLY_UPDATE_THM]
QED

Theorem clear_storage_nonce_code_balance[simp]:
  (lookup_account a (clear_storage b accounts)).nonce =
    (lookup_account a accounts).nonce ∧
  (lookup_account a (clear_storage b accounts)).code =
    (lookup_account a accounts).code ∧
  (lookup_account a (clear_storage b accounts)).balance =
    (lookup_account a accounts).balance
Proof
  simp_tac std_ss [lookup_account_def, clear_storage_apply]
  \\ IF_CASES_TAC \\ simp[]
QED

Theorem wf_accounts_clear_storage[simp]:
  wf_accounts a ⇒ wf_accounts (clear_storage x a)
Proof
  simp_tac std_ss [wf_accounts_def, clear_storage_apply]
  \\ rpt strip_tac
  \\ IF_CASES_TAC \\ gvs[wf_account_state_def]
QED

Theorem preserves_wf_accounts_pred_proceed_create:
  preserves_wf_accounts_pred (λs.
    SUC (s.rollback.accounts a).nonce < 2 ** 64 ∧
    (s.rollback.accounts b).nonce = 0)
  (proceed_create a b c d e)
Proof
  simp[proceed_create_def]
  \\ simp[ignore_bind_def]
  \\ irule preserves_wf_accounts_pred_bind_get_accounts_pred
  \\ qx_gen_tac `accounts`
  \\ simp[]
  \\ irule preserves_wf_accounts_pred_pred_bind
  \\ simp[]
  \\ qexists_tac`λs. SUC (s.rollback.accounts a).nonce < 2 ** 64 ∧
                    (s.rollback.accounts b).nonce = 0`
  \\ rpt conj_tac
  >- (
    strip_tac \\ simp[]
    \\ irule preserves_wf_accounts_pred_pred_bind
    \\ simp[]
    \\ reverse conj_tac
    >- (
      rw[preserves_wf_accounts_pred_def,update_accounts_def]
      \\ gvs[return_def, all_accounts_def]
      \\ rw[increment_nonce_def, lookup_account_def,
            update_account_def, APPLY_UPDATE_THM]
      \\ gvs[wf_accounts_def, APPLY_UPDATE_THM]
      \\ rw[]
      \\ gvs[wf_account_state_def] )
    \\ qexists_tac`λs. SUC (s.rollback.accounts b).nonce < 2 ** 64 ∧
                      (s.rollback.accounts a).nonce < 2 ** 64`
    >> reverse conj_tac
    >- (
      rw[increment_nonce_def, update_account_def,
         update_accounts_def, lookup_account_def, APPLY_UPDATE_THM] )
    \\ rw[preserves_wf_accounts_pred_def, set_original_def, set_last_accounts_def,
          get_original_def, get_rollback_def, update_accounts_def,
          push_context_def, bind_def, return_def]
    \\ rw[fail_def]
    \\ gs[all_accounts_def]
    \\ conj_tac
    >- (
      irule wf_accounts_transfer_value
      \\ irule wf_accounts_increment_nonce
      \\ gs[clear_storage_apply] )
    \\ Cases_on `s.contexts` \\ gvs[] )
  >- ( rw[drain_state_gas_reservoir_rollback] )
QED

Theorem preserves_wf_accounts_pred_mono:
  preserves_wf_accounts_pred p f ∧ (∀s. q s ⇒ p s)
  ⇒
  preserves_wf_accounts_pred q f
Proof
  rw[preserves_wf_accounts_pred_def]
QED

Theorem preserves_wf_accounts_ensure_storage_in_domain[simp]:
  preserves_wf_accounts (ensure_storage_in_domain _)
Proof
  rw[preserves_wf_accounts_def, ensure_storage_in_domain_def, assert_def,
     domain_check_def]
  \\ TOP_CASE_TAC \\ gvs[set_domain_def, bind_def, ignore_bind_def]
  \\ rw[return_def] \\ gs[all_accounts_def]
QED

Theorem preserves_wf_accounts_step_create[simp]:
  preserves_wf_accounts (step_create x)
Proof
  simp[step_create_def]
  \\ qpat_abbrev_tac`b1 = COND _ _ _`
  \\ qpat_abbrev_tac`b2 = COND _ _ _`
  \\ irule preserves_wf_accounts_bind \\ simp[] \\ gen_tac
  \\ irule preserves_wf_accounts_bind \\ simp[] \\ gen_tac
  \\ qpat_abbrev_tac`b3 = COND _ _ _`
  \\ irule preserves_wf_accounts_ignore_bind \\ rw[]
  \\ irule preserves_wf_accounts_ignore_bind \\ rw[]
  \\ irule preserves_wf_accounts_bind \\ simp[] \\ gen_tac
  \\ irule preserves_wf_accounts_bind \\ simp[] \\ gen_tac
  \\ irule preserves_wf_accounts_pred_bind_get_accounts
  \\ qx_gen_tac`accounts` \\ simp[]
  \\ simp[ignore_bind_def]
  \\ irule preserves_wf_accounts_pred_pred_bind \\ simp[]
  \\ reverse conj_tac
  >- ( irule preserves_wf_accounts_imp_pred \\ rw[] )
  \\ qexists_tac`λs. accounts = s.rollback.accounts`
  \\ reverse conj_tac
  >- rw[assert_def]
  \\ irule preserves_wf_accounts_pred_pred_bind \\ simp[]
  \\ reverse conj_tac
  >- ( irule preserves_wf_accounts_imp_pred \\ rw[] )
  \\ qexists_tac`λs. accounts = s.rollback.accounts`
  \\ reverse conj_tac
  >- (
    rw[assert_not_static_def, return_def, get_current_context_def, ignore_bind_def,
       bind_def, fail_def, assert_def, set_current_context_def, get_static_def])
  \\ irule preserves_wf_accounts_pred_pred_bind \\ simp[]
  \\ reverse conj_tac
  >- ( irule preserves_wf_accounts_imp_pred \\ rw[] )
  \\ qexists_tac`λs. accounts = s.rollback.accounts`
  \\ reverse conj_tac
  >- (
    rw[set_return_data_def, return_def, get_current_context_def, ignore_bind_def,
       bind_def, fail_def, assert_def, set_current_context_def, get_static_def])
  \\ irule preserves_wf_accounts_pred_pred_bind \\ simp[]
  \\ reverse conj_tac
  >- ( irule preserves_wf_accounts_imp_pred \\ rw[] )
  \\ qexists_tac`λs. accounts = s.rollback.accounts`
  \\ reverse conj_tac
  >- (
    rw[get_num_contexts_def, return_def, get_current_context_def, ignore_bind_def,
       bind_def, fail_def, assert_def, set_current_context_def, get_static_def])
  \\ gen_tac
  \\ IF_CASES_TAC
  >- ( irule preserves_wf_accounts_imp_pred \\ rw[] )
  \\ simp[ignore_bind_def]
  \\ irule preserves_wf_accounts_pred_pred_bind \\ simp[]
  \\ reverse conj_tac
  >- ( irule preserves_wf_accounts_imp_pred \\ rw[] )
  \\ qexists_tac`λs. accounts = s.rollback.accounts`
  \\ reverse conj_tac
  >- (
    rw[access_address_def, return_def, fail_def, domain_check_def]
    \\ Cases_on`s.msdomain` \\ gs[]
    \\ rw[set_domain_def, bind_def, ignore_bind_def, return_def] )
  \\ irule preserves_wf_accounts_pred_pred_bind \\ simp[]
  \\ reverse conj_tac
  >- ( irule preserves_wf_accounts_imp_pred \\ rw[] )
  \\ qexists_tac`λs. accounts = s.rollback.accounts`
  \\ reverse conj_tac
  >- rw[touch_address_def, return_def]
  \\ irule preserves_wf_accounts_pred_pred_bind \\ simp[]
  \\ reverse conj_tac
  >- ( irule preserves_wf_accounts_imp_pred \\ rw[] )
  \\ qexists_tac`λs. accounts = s.rollback.accounts`
  \\ reverse conj_tac
  >- (
    rw[ensure_storage_in_domain_def, return_def, ignore_bind_def,
       bind_def, fail_def, assert_def, get_static_def, domain_check_def]
    \\ Cases_on`s.msdomain` \\ gs defs \\ rw[])
  \\ irule preserves_wf_accounts_pred_pred_bind \\ simp[]
  \\ reverse conj_tac
  >- ( irule preserves_wf_accounts_imp_pred \\ rw[] )
  \\ qexists_tac`λs. accounts = s.rollback.accounts`
  \\ reverse conj_tac
  >- rw[charge_new_account_rollback]
  \\ irule preserves_wf_accounts_pred_pred_bind \\ simp[]
  \\ reverse conj_tac
  >- ( irule preserves_wf_accounts_imp_pred \\ rw[] )
  \\ qexists_tac`λs. accounts = s.rollback.accounts`
  \\ reverse conj_tac
  >- rw[withhold_create_gas_rollback]
  \\ gen_tac
  \\ IF_CASES_TAC
  >- (
    simp[abort_create_exists_def]
    \\ simp[ignore_bind_def]
    \\ irule preserves_wf_accounts_pred_pred_bind \\ simp[]
    \\ reverse conj_tac
    >- (
      rw[preserves_wf_accounts_pred_def, update_accounts_def, return_def]
      \\ gvs[all_accounts_def]
      \\ irule wf_accounts_increment_nonce
      \\ gs[lookup_account_def] )
    \\ qexists_tac`K T` \\ rw[]
    \\ irule preserves_wf_accounts_imp_pred
    \\ tac )
  \\ gs[account_already_created_def]
  \\ irule preserves_wf_accounts_pred_mono
  \\ irule_at Any preserves_wf_accounts_pred_proceed_create
  \\ simp[]
  \\ gen_tac \\ strip_tac
  \\ gvs[lookup_account_def]
QED

Theorem preserves_wf_accounts_step_inst[simp]:
  preserves_wf_accounts (step_inst op)
Proof
  Cases_on`op` \\ rw[step_inst_def]
  \\ irule preserves_wf_accounts_ignore_bind \\ rw[]
QED

Theorem preserves_wf_accounts_handle:
  preserves_wf_accounts f ∧
  (∀e. preserves_wf_accounts (g e))
  ⇒
  preserves_wf_accounts (handle f g)
Proof
  rw[handle_def, preserves_wf_accounts_def]
  \\ CASE_TAC \\ gs[]
  \\ CASE_TAC \\ gs[]
  \\ metis_tac[SND]
QED

Theorem preserves_wf_accounts_pop_and_incorporate_context[simp]:
  preserves_wf_accounts (pop_and_incorporate_context x)
Proof
  rw[pop_and_incorporate_context_def]
  \\ irule preserves_wf_accounts_bind \\ rw[]
  \\ rw[bind_def, ignore_bind_def, pop_context_def, unuse_gas_def,
        preserves_wf_accounts_def, fail_def, return_def, assert_def,
        get_current_context_def, set_current_context_def, update_gas_refund_def,
        absorb_state_gas_def, repay_state_gas_spill_def,
        push_logs_def]
  \\ rw[] \\ rw[]
  \\ rw[get_current_context_def, set_current_context_def, bind_def,
        ignore_bind_def, return_def, fail_def]
  \\ gs[all_accounts_def]
  \\ Cases_on`s.contexts` \\ gs[set_rollback_def, return_def]
  \\ Cases_on`t` \\ gs[]
  \\ rpt (CASE_TAC \\ gvs[])
  \\ Cases_on`(FST h).msgParams.newAccountCharged`
  \\ gvs[credit_new_account_def, credit_state_gas_refund_def, charge_state_gas_def,
         bind_def, ignore_bind_def, get_current_context_def, set_current_context_def,
         consume_gas_def, assert_def, return_def, fail_def, COND_RATOR]
QED

Theorem preserves_wf_accounts_step[simp]:
  preserves_wf_accounts step
Proof
  rw[step_def]
  \\ irule preserves_wf_accounts_handle
  \\ reverse conj_tac
  >- (
    irule preserves_wf_accounts_bind \\ rw[]
    \\ CASE_TAC \\ rw[]
    \\ irule preserves_wf_accounts_ignore_bind \\ rw[]
    \\ rw[inc_pc_or_jump_def]
    \\ irule preserves_wf_accounts_bind \\ rw[]
    \\ CASE_TAC \\ rw[]
    \\ irule preserves_wf_accounts_ignore_bind \\ rw[] )
  \\ rw[handle_step_def]
  \\ irule preserves_wf_accounts_handle
  \\ conj_tac
  >- (
    simp[handle_exception_def] \\ gen_tac
    \\ irule preserves_wf_accounts_ignore_bind
    \\ reverse conj_tac
    >- (
      rw[]
      \\ irule preserves_wf_accounts_bind \\ rw[]
      \\ irule preserves_wf_accounts_ignore_bind \\ rw[] )
    \\ rw[]
    \\ tac
    \\ rpt (CASE_TAC \\ tac)
    \\ rw[] )
  \\ rw[handle_create_def]
  \\ irule preserves_wf_accounts_bind \\ rw[]
  \\ irule preserves_wf_accounts_bind \\ rw[]
  \\ CASE_TAC \\ CASE_TAC \\ CASE_TAC \\ rw[]
  >- (
    tac
    \\ rw[preserves_wf_accounts_def, update_accounts_def, return_def]
    \\ gs[all_accounts_def, update_account_def]
    \\ gs[wf_accounts_def, APPLY_UPDATE_THM] \\ rw[]
    \\ gs[lookup_account_def, wf_account_state_def] )
  \\ irule preserves_wf_accounts_ignore_bind \\ rw[]
  \\ irule preserves_wf_accounts_ignore_bind \\ rw[]
  \\ rw[preserves_wf_accounts_def, assert_def, bind_def, update_accounts_def,
        ignore_bind_def, return_def, reraise_def, max_code_size_def,
        charge_state_gas_def, get_current_context_def, set_current_context_def,
        consume_gas_def, fail_def, COND_RATOR]
  \\ rpt (CASE_TAC \\ gvs[])
  \\ gs[all_accounts_def, update_account_def, lookup_account_def]
  \\ gs[wf_accounts_def, APPLY_UPDATE_THM] \\ rw[]
  \\ gs[wf_account_state_def]
  \\ Cases_on`s.contexts` \\ gvs[]
QED

Definition limits_num_contexts_def:
  limits_num_contexts n1 n2 (m: α execution) =
  ∀s. LENGTH s.contexts < n1 ⇒
      LENGTH (SND (m s)).contexts < n2
End

Theorem limits_num_contexts_bind:
  (∀x. limits_num_contexts n2 n3 (f x)) ∧
  limits_num_contexts n1 n2 g ∧
  n2 ≤ n3
  ⇒
  limits_num_contexts n1 n3 (bind g f)
Proof
  rw[limits_num_contexts_def, bind_def]
  \\ CASE_TAC \\ gs[]
  \\ CASE_TAC \\ gs[]
  \\ first_x_assum drule \\ rw[]
QED

Theorem limits_num_contexts_bind_same:
  (∀x. limits_num_contexts n n (f x)) ∧
  limits_num_contexts n n g
  ⇒
  limits_num_contexts n n (bind g f)
Proof
  strip_tac
  \\ irule limits_num_contexts_bind
  \\ goal_assum(first_assum o mp_then Any mp_tac)
  \\ rw[]
QED

Theorem limits_num_contexts_ignore_bind:
  limits_num_contexts n2 n3 f ∧
  limits_num_contexts n1 n2 g ∧
  n2 ≤ n3
  ⇒
  limits_num_contexts n1 n3 (ignore_bind g f)
Proof
  rw[ignore_bind_def]
  \\ irule limits_num_contexts_bind \\ rw[]
  \\ goal_assum (first_assum o mp_then Any mp_tac)
  \\ rw[]
QED

Theorem limits_num_contexts_ignore_bind_same:
  limits_num_contexts n n f ∧
  limits_num_contexts n n g
  ⇒
  limits_num_contexts n n (ignore_bind g f)
Proof
  strip_tac
  \\ irule limits_num_contexts_ignore_bind
  \\ goal_assum(first_assum o mp_then Any mp_tac)
  \\ rw[]
QED

Theorem limits_num_contexts_unchanged_contexts[simp]:
    limits_num_contexts n n get_current_context
  ∧ limits_num_contexts n n get_tx_params
  ∧ limits_num_contexts n n (memory_expansion_info c e)
  ∧ limits_num_contexts n n (read_memory c e)
  ∧ limits_num_contexts n n get_accounts
  ∧ limits_num_contexts n n (access_address a)
  ∧ (∀a. limits_num_contexts n n (access_slot a))
  ∧ limits_num_contexts n n get_call_data
  ∧ limits_num_contexts n n get_return_data
  ∧ (∀y x. limits_num_contexts n n (get_return_data_check y x))
  ∧ limits_num_contexts n n get_callee
  ∧ limits_num_contexts n n get_tStorage
  ∧ limits_num_contexts n n get_rollback
  ∧ limits_num_contexts n n get_static
  ∧ limits_num_contexts n n assert_not_static
  ∧ (∀x. limits_num_contexts n n (set_tStorage x))
  ∧ limits_num_contexts n n get_original
  ∧ limits_num_contexts n n get_gas_left
  ∧ limits_num_contexts n n get_current_code
  ∧ limits_num_contexts n n get_num_contexts
  ∧ limits_num_contexts n n get_value
  ∧ limits_num_contexts n n get_caller
  ∧ limits_num_contexts n n (add_to_delete x)
  ∧ limits_num_contexts n n (update_accounts (transfer_value x y z))
  ∧ limits_num_contexts n n (ensure_storage_in_domain _)
  ∧ (∀a. limits_num_contexts n n (set_original a))
  ∧ limits_num_contexts n n get_output_to
  ∧ limits_num_contexts n n (get_code x)
Proof
  rpt conj_tac
  \\ simp[limits_num_contexts_def, SND_readers, SND_contexts_update]
QED

Theorem limits_num_contexts_pure[simp]:
    limits_num_contexts n n (assert b e)
  ∧ limits_num_contexts n n (return x)
  ∧ (∀x. limits_num_contexts n n (fail x))
  ∧ limits_num_contexts n n finish
  ∧ limits_num_contexts n n revert
  ∧ (∀e. limits_num_contexts n n (reraise e))
Proof
  rpt conj_tac
  \\ rw[limits_num_contexts_def, assert_def, return_def, fail_def, finish_def,
        revert_def, reraise_def]
QED

Theorem limits_num_contexts_set_current_context[simp]:
  limits_num_contexts n n (set_current_context c)
Proof
  rw[limits_num_contexts_def, set_current_context_def]
  \\ rw[fail_def, return_def]
  \\ gs[all_accounts_def]
  \\ Cases_on`s.contexts` \\ gs[]
QED

val tac = rpt (
  (irule limits_num_contexts_bind_same \\ rw[]) ORELSE
  (irule limits_num_contexts_ignore_bind_same \\ rw[])
)

Theorem limits_num_contexts_head_context_ops[simp]:
    limits_num_contexts n n (pop_stack m)
  ∧ limits_num_contexts n n (consume_gas m)
  ∧ (∀m. limits_num_contexts n n (push_stack m))
  ∧ limits_num_contexts n n (write_memory c e)
  ∧ limits_num_contexts n n (expand_memory c)
  ∧ (∀x. limits_num_contexts n n (set_jump_dest x))
  ∧ (∀x. limits_num_contexts n n (push_logs x))
  ∧ (∀x. limits_num_contexts n n (set_return_data x))
  ∧ limits_num_contexts n n (unuse_gas x)
  ∧ limits_num_contexts n n inc_pc
Proof
  rpt conj_tac
  \\ rw[pop_stack_def, consume_gas_def, push_stack_def, write_memory_def,
        expand_memory_def, set_jump_dest_def, push_logs_def, set_return_data_def,
        unuse_gas_def, inc_pc_def]
  \\ tac
QED

Theorem limits_num_contexts_copy_to_memory[simp]:
  (∀f. e = SOME f ⇒ limits_num_contexts n n f) ⇒
  limits_num_contexts n n (copy_to_memory a b c d e)
Proof
  rw[copy_to_memory_def, max_expansion_range_def]
  \\ irule limits_num_contexts_bind_same \\ rw[]
  \\ irule limits_num_contexts_ignore_bind_same \\ rw[]
  \\ irule limits_num_contexts_bind_same \\ rw[]
  \\ TRY(irule limits_num_contexts_ignore_bind_same \\ rw[])
  \\ CASE_TAC \\ gs[]
  \\ irule limits_num_contexts_bind_same \\ rw[]
  \\ irule limits_num_contexts_ignore_bind_same \\ rw[]
QED

Theorem limits_num_contexts_step_copy_to_memory[simp]:
  (∀f. y = SOME f ⇒ limits_num_contexts n n f) ⇒
  limits_num_contexts n n (step_copy_to_memory x y)
Proof
  rw[step_copy_to_memory_def] \\ tac
QED

Theorem limits_num_contexts_touch[simp]:
    limits_num_contexts n n (touch_address a)
  ∧ limits_num_contexts n n (touch_slot a k)
Proof
  simp[limits_num_contexts_def]
QED

Theorem limits_num_contexts_opcodes[simp]:
    limits_num_contexts n n (step_binop x y)
  ∧ (∀x y. limits_num_contexts n n (step_modop x y))
  ∧ (∀x y. limits_num_contexts n n (step_monop x y))
  ∧ (∀x y. limits_num_contexts n n (step_txParams x y))
  ∧ (∀x y. limits_num_contexts n n (step_context x y))
  ∧ limits_num_contexts n n step_exp
  ∧ limits_num_contexts n n step_keccak256
  ∧ limits_num_contexts n n step_balance
  ∧ limits_num_contexts n n step_call_data_load
  ∧ limits_num_contexts n n step_ext_code_size
  ∧ limits_num_contexts n n step_ext_code_hash
  ∧ limits_num_contexts n n step_block_hash
  ∧ limits_num_contexts n n step_self_balance
  ∧ limits_num_contexts n n step_pop
  ∧ limits_num_contexts n n step_mload
  ∧ (∀x. limits_num_contexts n n (step_mstore x))
  ∧ (∀x. limits_num_contexts n n (step_sload x))
  ∧ limits_num_contexts n n step_jump
  ∧ limits_num_contexts n n step_jumpi
  ∧ (∀x y. limits_num_contexts n n (step_push x y))
  ∧ (∀x. limits_num_contexts n n (step_dup x))
  ∧ (∀x. limits_num_contexts n n (step_swap x))
  ∧ (∀x. limits_num_contexts n n (step_log x))
  ∧ (∀x. limits_num_contexts n n (step_return x))
  ∧ limits_num_contexts n n step_blob_hash
  ∧ (∀x. limits_num_contexts n n (abort_unuse x))
  ∧ (∀x. limits_num_contexts n n (abort_call_value x))
  ∧ limits_num_contexts n n step_ext_code_copy
  ∧ limits_num_contexts n n step_return_data_copy
Proof
  rpt conj_tac
  \\ rw[step_binop_def, step_modop_def, step_monop_def, step_txParams_def,
        step_context_def, step_exp_def, step_keccak256_def, step_balance_def,
        step_call_data_load_def, step_ext_code_size_def, step_ext_code_hash_def,
        step_block_hash_def, step_self_balance_def, step_pop_def, step_mload_def,
        step_mstore_def, step_sload_def, step_jump_def, step_jumpi_def, step_push_def,
        step_dup_def, step_swap_def, step_log_def, step_return_def,
        step_blob_hash_def, abort_unuse_def, abort_call_value_def,
        step_ext_code_copy_def, step_return_data_copy_def]
  \\ tac
  \\ irule limits_num_contexts_copy_to_memory \\ rw[] \\ tac
QED

Theorem limits_num_contexts_step_msgParams[simp]:
  limits_num_contexts n n (step_msgParams x y)
Proof
  rw[step_msgParams_def]
QED

Theorem limits_num_contexts_step_dupn[simp]:
  limits_num_contexts n n step_dupn
Proof
  rw[step_dupn_def] >> tac
QED

Theorem limits_num_contexts_step_swapn[simp]:
  limits_num_contexts n n step_swapn
Proof
  rw[step_swapn_def] >> tac
QED

Theorem limits_num_contexts_step_exchange[simp]:
  limits_num_contexts n n step_exchange
Proof
  rw[step_exchange_def] >> tac
QED


Theorem limits_num_contexts_write_storage[simp]:
  limits_num_contexts n n (write_storage x y z)
Proof
  rw[write_storage_def] >> tac
  \\ rw[limits_num_contexts_def, update_accounts_def, return_def]
QED

Theorem limits_num_contexts_update_gas_refund_def[simp]:
  limits_num_contexts n n (update_gas_refund x)
Proof
  Cases_on`x` >>
  rw[update_gas_refund_def] >>
  tac
QED

Theorem limits_num_contexts_get_state_gas_left[simp]:
  limits_num_contexts n n get_state_gas_left
Proof
  rw[get_state_gas_left_def] >> tac
QED

Theorem limits_num_contexts_charge_state_gas[simp]:
  limits_num_contexts n n (charge_state_gas x)
Proof
  rw[charge_state_gas_def] >> tac
QED

Theorem limits_num_contexts_charge_new_account[simp]:
  limits_num_contexts n n (charge_new_account charged)
Proof
  rw[charge_new_account_def] >> tac
QED

Theorem limits_num_contexts_credit_state_gas_refund[simp]:
  limits_num_contexts n n (credit_state_gas_refund x)
Proof
  rw[credit_state_gas_refund_def] >> tac
QED

Theorem limits_num_contexts_credit_new_account[simp]:
  limits_num_contexts n n (credit_new_account charged)
Proof
  rw[credit_new_account_def] >> tac
QED

Theorem limits_num_contexts_restore_state_gas[simp]:
  limits_num_contexts n n restore_state_gas
Proof
  rw[restore_state_gas_def] >> tac
QED

Theorem limits_num_contexts_commit_state_gas[simp]:
  limits_num_contexts n n commit_state_gas
Proof
  rw[commit_state_gas_def] >> tac
QED

Theorem limits_num_contexts_restore_state_gas_to_entry[simp]:
  limits_num_contexts n n (restore_state_gas_to_entry x)
Proof
  rw[restore_state_gas_to_entry_def] >> tac
QED

Theorem limits_num_contexts_repay_state_gas_spill[simp]:
  limits_num_contexts n n repay_state_gas_spill
Proof
  rw[repay_state_gas_spill_def] >> tac
QED

Theorem limits_num_contexts_forfeit_remaining_gas[simp]:
  limits_num_contexts n n forfeit_remaining_gas
Proof
  rw[forfeit_remaining_gas_def] >> tac
QED

Theorem limits_num_contexts_withhold_create_gas[simp]:
  limits_num_contexts n n withhold_create_gas
Proof
  rw[withhold_create_gas_def] >> tac
QED

Theorem limits_num_contexts_drain_state_gas_reservoir[simp]:
  limits_num_contexts n n drain_state_gas_reservoir
Proof
  rw[drain_state_gas_reservoir_def] >> tac
QED

Theorem limits_num_contexts_restore_child_gas[simp]:
  limits_num_contexts n n (restore_child_gas x y)
Proof
  rw[restore_child_gas_def, unuse_gas_def] >> tac
QED

Theorem limits_num_contexts_sstore_helpers[simp]:
    limits_num_contexts n n (write_transient_storage x y z)
  ∧ limits_num_contexts n n (step_sstore_gas_consumption x y z)
Proof
  rpt conj_tac
  \\ rw[write_transient_storage_def, step_sstore_gas_consumption_def]
  \\ tac
QED

Theorem limits_num_contexts_step_sstore[simp]:
  limits_num_contexts n n (step_sstore x)
Proof
  rw[step_sstore_def] >> tac
QED

Theorem limits_num_contexts_step_self_destruct[simp]:
  limits_num_contexts n n step_self_destruct
Proof
  rw[step_self_destruct_def] \\ tac
  \\ rw[update_accounts_def, limits_num_contexts_def,
        return_def]
QED

Theorem limits_num_contexts_abort_create[simp]:
  limits_num_contexts n n abort_create
Proof
  rw[abort_create_def] >> tac
QED

Theorem limits_num_contexts_push_context[simp]:
  limits_num_contexts n (SUC n) (push_context x)
Proof
  rw[push_context_def, limits_num_contexts_def, return_def, all_accounts_def]
QED

Theorem limits_num_contexts_precompiles[simp]:
    limits_num_contexts n n precompile_ecrecover
  ∧ limits_num_contexts n n precompile_ecadd
  ∧ limits_num_contexts n n precompile_ecmul
  ∧ limits_num_contexts n n precompile_ecpairing
  ∧ limits_num_contexts n n precompile_blake2f
  ∧ limits_num_contexts n n precompile_modexp
  ∧ limits_num_contexts n n precompile_sha2_256
  ∧ limits_num_contexts n n precompile_identity
  ∧ limits_num_contexts n n precompile_ripemd_160
  ∧ limits_num_contexts n n precompile_point_eval
  ∧ limits_num_contexts n n precompile_bls_g1add
  ∧ limits_num_contexts n n precompile_bls_g1msm
  ∧ limits_num_contexts n n precompile_bls_g2add
  ∧ limits_num_contexts n n precompile_bls_g2msm
  ∧ limits_num_contexts n n precompile_bls_pairing
  ∧ limits_num_contexts n n precompile_bls_map_fp_to_g1
  ∧ limits_num_contexts n n precompile_bls_map_fp2_to_g2
  ∧ limits_num_contexts n n precompile_p256verify
Proof
  rpt conj_tac
  \\ rw[precompile_ecrecover_def, precompile_ecadd_def, precompile_ecmul_def,
     precompile_ecpairing_def, precompile_blake2f_def, precompile_modexp_def,
     precompile_sha2_256_def, precompile_identity_def,
     precompile_ripemd_160_def, precompile_point_eval_def,
     precompile_bls_g1add_def, precompile_bls_g1msm_def,
     precompile_bls_g2add_def, precompile_bls_g2msm_def,
     precompile_bls_pairing_def, precompile_bls_map_fp_to_g1_def,
     precompile_bls_map_fp2_to_g2_def, precompile_p256verify_def]
  \\ tac \\ rpt (CASE_TAC \\ rw[] \\ tac)
QED

Theorem limits_num_contexts_dispatch_precompiles[simp]:
  limits_num_contexts n n (dispatch_precompiles x)
Proof
  rw[dispatch_precompiles_def]
QED

Theorem limits_num_contexts_mono:
  limits_num_contexts n1 n2 f ∧ n0 ≤ n1 ∧ n2 ≤ n3 ⇒
  limits_num_contexts n0 n3 f
Proof
  rw[limits_num_contexts_def]
  \\ first_x_assum(qspec_then`s`mp_tac)
  \\ rw[]
QED

Theorem limits_num_contexts_check:
  (n > m ⇒ limits_num_contexts n n2 f) ∧
  (∀n1. n1 ≤ (MIN (PRE n) m) ⇒ limits_num_contexts (SUC n1) n2 g)
  ⇒
  limits_num_contexts n n2 (do
    sd <- get_num_contexts;
    if sd > m then f else g
  od)
Proof
  rw[limits_num_contexts_def, bind_def, ignore_bind_def,
     get_num_contexts_def, return_def, ensure_storage_in_domain_def,
     assert_def]
  \\ rw[] \\ gvs[]
  \\ first_x_assum irule
  \\ Cases_on`n ≤ m` \\ gs[]
  >- (qexists_tac`PRE n` \\ gs[])
  \\ qexists_tac`m` \\ gs[]
QED

Theorem limits_num_contexts_step_call:
  0 < n ∧ n ≤ context_limit + 2 ⇒
  limits_num_contexts n (MIN (SUC n) (context_limit + 2)) (step_call x)
Proof
  strip_tac
  \\ gs[step_call_def, UNCURRY]
  \\ qpat_abbrev_tac`valueOffset = COND _ _ _`
  \\ irule limits_num_contexts_bind \\ qexists_tac`n` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n`
  \\ simp[] \\ reverse conj_tac >- (IF_CASES_TAC \\ simp[])
  \\ qmatch_goalsub_abbrev_tac`max_expansion_range p1 p2`
  \\ Cases_on`max_expansion_range p1 p2` \\ simp[]
  \\ irule limits_num_contexts_bind \\ qexists_tac`n` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_bind \\ qexists_tac`n` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_bind \\ qexists_tac`n` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
  \\ irule limits_num_contexts_bind \\ qexists_tac`n` \\ simp[] \\ gen_tac
  \\ qpat_abbrev_tac`delegate = get_delegate _`
  \\ irule limits_num_contexts_bind \\ qexists_tac`n` \\ simp[]
  \\ reverse conj_tac >- (Cases_on`delegate` \\ simp[] \\ tac)
  \\ Cases \\ simp[]
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
  \\ reverse conj_tac >- (Cases_on`delegate` \\ simp[])
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
  (* the gas left, the child's grant and the sender *)
  \\ irule limits_num_contexts_bind \\ qexists_tac`n` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
  \\ irule limits_num_contexts_bind \\ qexists_tac`n` \\ simp[] \\ gen_tac
  \\ qpat_abbrev_tac`value = if 0 < valueOffset then w2n _ else 0`
  (* not enough balance: the child is never entered *)
  \\ rw[]
  >- (
    irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
    \\ irule limits_num_contexts_mono \\ qexistsl_tac[`n`,`n`] \\ simp[] )
  (* otherwise the child's frame, which is where a context is pushed *)
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ rw[]
  \\ irule limits_num_contexts_check \\ simp[]
  \\ reverse conj_tac
  >- (
    strip_tac
    \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
    \\ irule limits_num_contexts_mono
    \\ qexistsl_tac[`n`,`n`] \\ simp[] )
  \\ gen_tac \\ strip_tac
  \\ simp[proceed_call_def]
  \\ irule limits_num_contexts_bind \\ qexists_tac`SUC n1` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_bind \\ qexists_tac`SUC n1` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_bind \\ qexists_tac`SUC n1` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_bind \\ qexists_tac`SUC n1` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`SUC n1` \\ simp[]
  \\ reverse conj_tac >- rw[]
  \\ irule limits_num_contexts_bind \\ qexists_tac`SUC n1` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_bind \\ qexists_tac`SUC n1` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_bind \\ qexists_tac`SUC n1` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_ignore_bind
  \\ qexists_tac`SUC (SUC n1)`
  \\ gs[]
  \\ irule limits_num_contexts_mono
  \\ qexistsl_tac[`n1 + 2`,`n1 + 2`] \\ rw[]
QED

Theorem limits_num_contexts_reorder_ensure_storage:
  limits_num_contexts x y
  do
    sucDepth <- get_num_contexts;
    ensure_storage_in_domain a;
    f sucDepth
  od ⇔
  limits_num_contexts x y
  do
    ensure_storage_in_domain a;
    sucDepth <- get_num_contexts;
    f sucDepth
  od
Proof
  rw[limits_num_contexts_def, bind_def, ignore_bind_def, get_num_contexts_def,
     ensure_storage_in_domain_def, assert_def, return_def, domain_check_def]
  \\ rw[EQ_IMP_THM] \\ first_x_assum drule
  \\ Cases_on`s.msdomain` \\ gs[fail_def, set_domain_def, return_def]
  \\ rw[]
QED

Theorem limits_num_contexts_step_create:
  0 < n ∧ n ≤ context_limit + 2 ⇒
  limits_num_contexts n (MIN (SUC n) (context_limit + 2)) (step_create x)
Proof
  strip_tac
  \\ gs[step_create_def]
  \\ qpat_abbrev_tac`b1 = COND _ _ _`
  \\ qpat_abbrev_tac`b2 = COND _ _ _`
  \\ irule limits_num_contexts_bind \\ qexists_tac`n` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_bind \\ qexists_tac`n` \\ simp[] \\ gen_tac
  \\ qpat_abbrev_tac`b3 = COND _ _ _`
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
  \\ irule limits_num_contexts_bind \\ qexists_tac`n` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_bind \\ qexists_tac`n` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_bind \\ qexists_tac`n` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`n` \\ simp[]
  \\ qpat_abbrev_tac`b4 = COND _ _ _`
  \\ qmatch_goalsub_abbrev_tac`b5 ∨ _`
  \\ Cases_on`b5` \\ gs[]
  >- (
    irule limits_num_contexts_mono \\ qexistsl_tac[`n`,`n`] \\ simp[]
    \\ tac )
  \\ qmatch_goalsub_abbrev_tac`b5 ∨ _`
  \\ Cases_on`b5` \\ gs[]
  >- (
    irule limits_num_contexts_mono \\ qexistsl_tac[`n`,`n`] \\ simp[]
    \\ tac )
  \\ irule limits_num_contexts_check
  \\ reverse conj_tac
  >- (
    strip_tac
    \\ irule limits_num_contexts_mono
    \\ qexistsl_tac[`n`,`n`] \\ simp[] )
  \\ gen_tac \\ strip_tac
  \\ simp[Abbr`b4`]
  \\ `SUC n1 ≤ n` by gs[]
  \\ `n ≤ MIN (SUC n) 1026` by gs[]
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`SUC n1` \\ simp[]
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`SUC n1` \\ simp[]
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`SUC n1` \\ simp[]
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`SUC n1` \\ simp[]
  \\ irule limits_num_contexts_bind \\ qexists_tac`SUC n1` \\ simp[] \\ gen_tac
  \\ IF_CASES_TAC
  >- (
    irule limits_num_contexts_mono
    \\ qexistsl_tac[`n`,`n`] \\ simp[]
    \\ rw[abort_create_exists_def]
    \\ tac
    \\ rw[limits_num_contexts_def, update_accounts_def, return_def])
  \\ simp[proceed_create_def]
  \\ qpat_abbrev_tac`b4 = COND _ _ _`
  \\ irule limits_num_contexts_bind \\ qexists_tac`SUC n1` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_bind \\ qexists_tac`SUC n1` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`SUC n1` \\ simp[]
  \\ reverse conj_tac >- rw[limits_num_contexts_def, update_accounts_def, return_def]
  \\ irule limits_num_contexts_bind \\ qexists_tac`SUC n1` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_bind \\ qexists_tac`SUC n1` \\ simp[] \\ gen_tac
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`SUC n1` \\ simp[]
  \\ irule limits_num_contexts_ignore_bind \\ qexists_tac`SUC n1` \\ simp[]
  \\ reverse conj_tac >- rw[limits_num_contexts_def, update_accounts_def, return_def]
  \\ irule limits_num_contexts_mono
  \\ qexistsl_tac[`SUC n1`,`SUC(SUC n1)`] \\ rw[]
  \\ gs[]
QED

Theorem limits_num_contexts_step_inst:
  n = context_limit + 2 ⇒
  limits_num_contexts n n (step_inst op)
Proof
  Cases_on`op` \\ rw[step_inst_def]
  >- (irule limits_num_contexts_ignore_bind_same \\ rw[])
  \\ `MIN (SUC 1026) (context_limit + 2) = 1026` by rw[]
  \\ `0 < 1026` by rw[]
  \\ `1026 ≤ context_limit + 2` by rw[]
  \\ drule_at Any limits_num_contexts_step_create \\ simp[]
  \\ drule_at Any limits_num_contexts_step_call \\ simp[]
QED

Theorem limits_num_contexts_handle:
  limits_num_contexts n n f ∧
  (∀e. limits_num_contexts n n (g e))
  ⇒
  limits_num_contexts n n (handle f g)
Proof
  rw[handle_def, limits_num_contexts_def]
  \\ CASE_TAC \\ gs[]
  \\ CASE_TAC \\ gs[]
  \\ metis_tac[SND]
QED

Theorem limits_num_contexts_pop_and_incorporate_context[simp]:
  limits_num_contexts n n (pop_and_incorporate_context x)
Proof
  rw[pop_and_incorporate_context_def]
  \\ tac
  \\ rw[bind_def, ignore_bind_def, pop_context_def, unuse_gas_def,
        limits_num_contexts_def, fail_def, return_def, assert_def,
        get_current_context_def, set_current_context_def, update_gas_refund_def,
        absorb_state_gas_def, repay_state_gas_spill_def,
        push_logs_def, set_rollback_def]
  \\ rw[] \\ rw[]
  \\ Cases_on`s.contexts` \\ gs[]
QED

Theorem limits_num_contexts_step[simp]:
  n = context_limit + 2 ⇒
  limits_num_contexts n n step
Proof
  rw[step_def]
  \\ irule limits_num_contexts_handle
  \\ reverse conj_tac
  >- (
    irule limits_num_contexts_bind_same \\ rw[]
    \\ CASE_TAC \\ rw[]
    >~ [`step_inst Stop`] >- ( irule limits_num_contexts_step_inst \\ rw[] )
    >~ [`step_inst Invalid`] >- ( irule limits_num_contexts_step_inst \\ rw[] )
    \\ irule limits_num_contexts_ignore_bind_same \\ rw[]
    \\ TRY ( irule limits_num_contexts_step_inst \\ rw[] )
    \\ rw[inc_pc_or_jump_def]
    \\ tac
    \\ CASE_TAC \\ rw[]
    \\ tac)
  \\ rw[handle_step_def]
  \\ irule limits_num_contexts_handle
  \\ conj_tac
  >- (
    simp[handle_exception_def] \\ gen_tac
    \\ irule limits_num_contexts_ignore_bind_same
    \\ reverse conj_tac
    >- ( rw[] \\ tac )
    \\ irule limits_num_contexts_ignore_bind_same
    \\ reverse conj_tac
    >- ( rw[] \\ tac )
    \\ irule limits_num_contexts_bind_same \\ rw[]
    \\ irule limits_num_contexts_bind_same \\ rw[]
    \\ irule limits_num_contexts_bind_same \\ rw[]
    \\ irule limits_num_contexts_ignore_bind_same \\ rw[]
    \\ irule limits_num_contexts_ignore_bind_same \\ rw[]
    \\ CASE_TAC \\ rw[] \\ CASE_TAC \\ rw[]
    \\ tac )
  \\ rw[handle_create_def]
  \\ tac
  \\ CASE_TAC \\ CASE_TAC \\ CASE_TAC \\ rw[]
  \\ tac
  >- rw[limits_num_contexts_def, update_accounts_def, return_def]
  \\ rw[limits_num_contexts_def, assert_def, bind_def, update_accounts_def,
        ignore_bind_def, return_def, reraise_def]
QED

(* handle_create always returns INR *)
Theorem handle_create_INR:
  ∃e' s'. handle_create e s = (INR e', s')
Proof
  simp[handle_create_def, bind_def,
          get_return_data_def, get_output_to_def,
          get_current_context_def, return_def]
  >> Cases_on `s.contexts` >> gvs[fail_def]
  >> PairCases_on `h` >> gvs[]
  >> Cases_on `e` >> gvs[reraise_def]
  >> Cases_on `h0.msgParams.outputTo` >> gvs[reraise_def]
  >> simp[ignore_bind_def, bind_def, assert_def, return_def, fail_def]
  (* Split the chain's outermost cases on terms that are already in the goal,
     then let `EVERY_CASE_TAC` do the rest: it caches the case rewrites across
     its iterations, and splitting a term named here costs under a millisecond
     where a `CASE_TAC` searching this unfolded chain costs ~300 ms of the
     2500 ms step budget. *)
  >> Cases_on `h0.returnData` >> gvs[return_def, reraise_def]
  >> Cases_on `consume_gas (keccak256_per_word_cost * word_size (LENGTH h0.returnData)) s`
  >> Cases_on `LENGTH h0.returnData ≤ max_code_size`
  >> gvs[return_def, reraise_def]
  >> EVERY_CASE_TAC
  >> gvs[return_def, reraise_def]
QED

(* update_accounts preserves contexts exactly *)
Theorem update_accounts_contexts[simp]:
  (SND (update_accounts f s)).contexts = s.contexts
Proof
  simp[SND_contexts_update]
QED

Theorem update_accounts_contexts_pair:
  update_accounts f s = (q, r) ⇒ r.contexts = s.contexts
Proof
  strip_tac
  >> `r = SND (update_accounts f s)` by gvs[]
  >> gvs[update_accounts_contexts]
QED

(* EIP-8037: `run_create` charges the transaction's creation of the callee
   before it hands its frame on, which rebuilds the frame's context.  The
   prelude builds exactly one frame, so a charge that is nought leaves the
   contexts where they were. *)
Theorem initial_state_contexts_length:
  initial_state dom static chainId prevHashes blk accounts tx = SOME s
  ⇒
  LENGTH s.contexts = 1
Proof
  rw[initial_state_def, CaseEq"option"]
  \\ pairarg_tac \\ gvs[]
  \\ pairarg_tac \\ gvs[CaseEq"option"]
QED

(* Lemma: initial_state sets callee correctly *)
Theorem initial_state_callee:
  initial_state dom static chainId prevHashes blk accounts tx = SOME s ∧
  tx.to = SOME callee
  ⇒
  (FST (HD s.contexts)).msgParams.callee = callee
Proof
  rw[initial_state_def,CaseEq"option"]
  \\ pairarg_tac \\ gvs[]
  \\ pairarg_tac \\ gvs[CaseEq"option"]
  \\ gvs[apply_intrinsic_cost_def]
  \\ rw[initial_msg_params_def]
  \\ rw[callee_from_tx_to_def]
QED

(* Lemma: run_create for message calls to non-precompiles *)
(* The frame returned to a bytecode call includes any authorization and
   delegated-code access charges. This equation covers calls with no extra
   state gas charge for creating the recipient. *)
Theorem run_create_call_with_charges:
  initial_state dom static chainId prevHashes blk accounts tx = SOME s ∧
  tx.to = SOME callee ∧
  ¬fIN callee precompile_addresses ∧
  authorization_and_delegation_charges chainId blk accounts tx =
    (authCharges, delegationCharges) ∧
  apply_authorization_charges (authCharges ++ delegationCharges)
    (FST (HD s.contexts)) = SOME ctxt ∧
  ¬(0 < tx.value ∧ account_empty (lookup_account callee s.rollback.accounts))
  ⇒
  run_create dom static chainId prevHashes blk accounts tx =
  SOME (INR (s.rollback.accounts,
             s with <| contexts := [(ctxt, SND (HD s.contexts))];
                       rollback updated_by (λr. r with accounts updated_by
                         transfer_value tx.from callee tx.value) |>,
             NONE))
Proof
  rw[run_create_def]
  \\ imp_res_tac initial_state_callee
  \\ gvs[charge_state_gas_context_def]
QED

Theorem run_create_call:
  initial_state dom static chainId prevHashes blk accounts tx = SOME s ∧
  tx.to = SOME callee ∧
  ¬fIN callee precompile_addresses ∧
  authorization_and_delegation_charges chainId blk accounts tx = ([], []) ∧
  ¬(0 < tx.value ∧ account_empty (lookup_account callee s.rollback.accounts))
  ⇒
  run_create dom static chainId prevHashes blk accounts tx =
  SOME (INR (s.rollback.accounts,
             s with rollback updated_by
               (λr. r with accounts updated_by
                  transfer_value tx.from callee tx.value),
             NONE))
Proof
  strip_tac
  \\ `apply_authorization_charges ([] ++ []) (FST (HD s.contexts)) =
       SOME (FST (HD s.contexts))` by simp[apply_authorization_charges_def]
  \\ drule_all_then mp_tac run_create_call_with_charges
  \\ imp_res_tac initial_state_contexts_length
  \\ Cases_on `s.contexts` \\ gvs[LENGTH_NIL]
  \\ Cases_on `h` \\ gvs[execution_state_component_equality]
QED

(* The transaction prelude leaves a contract's code and storage alone *)
(* The transaction prelude leaves a contract's code and storage alone *)
Theorem process_authorization_contract:
  process_authorization c paid preAccs auth (accs, acc, pw, ds, ch) =
    (accs', acc', pw', ds', ch') ∧
  ¬NULL (lookup_account a accs).code ∧
  ¬is_delegation (lookup_account a accs).code ⇒
  lookup_account a accs' = lookup_account a accs
Proof
  rw[process_authorization_def]
  \\ gvs[lookup_account_def, update_account_def, APPLY_UPDATE_THM]
  \\ rw[] \\ gvs[]
QED

Theorem process_authorizations_contract:
  ∀auths accs acc pw ds ch accs' acc' pw' ds' ch'.
    process_authorizations c paid preAccs auths accs acc pw ds ch =
      (accs', acc', pw', ds', ch') ∧
    ¬NULL (lookup_account a accs).code ∧
    ¬is_delegation (lookup_account a accs).code ⇒
    lookup_account a accs' = lookup_account a accs
Proof
  Induct \\ rw[process_authorizations_def]
  \\ pairarg_tac \\ gvs[]
  \\ drule_all process_authorization_contract \\ strip_tac
  \\ first_x_assum drule \\ gvs[]
QED

Theorem pre_transaction_updates_contract:
  pre_transaction_updates accs b t = SOME accs' ⇒
  (lookup_account a accs').code = (lookup_account a accs).code ∧
  (lookup_account a accs').storage = (lookup_account a accs).storage
Proof
  rw[pre_transaction_updates_def, CaseEq"bool"]
  \\ gvs[lookup_account_def, update_account_def, APPLY_UPDATE_THM]
  \\ rw[]
QED

(* the initial state of a message call to a contract (code that is not a
   delegation) *)
(* the initial state of a message call to a contract (code that is not a
   delegation)

   EIP-7708: the transaction's own transfer is the frame's first log, so the
   initial frame's logs are `transfer_log` of it rather than empty.  The log
   lives in the frame, so a transaction that fails takes it down with the rest
   of the frame's logs. *)
Theorem initial_state_call_code:
  initial_state dom static chainId prevHashes blk accounts tx = SOME s ∧
  tx.to = SOME addr ∧
  (lookup_account addr accounts).code = code ∧
  ¬NULL code ∧ ¬is_delegation code ⇒
  ∃ctxt.
    s.contexts = [(ctxt, s.rollback)] ∧ s.msdomain = dom ∧
    s.rollback.toDelete = [] ∧
    ctxt.stack = [] ∧ ctxt.memory = empty_buffer ∧ ctxt.pc = 0 ∧
    ctxt.jumpDest = NONE ∧ ctxt.returnData = [] ∧ ctxt.gasUsed = 0 ∧
    ctxt.addRefund = 0 ∧ ctxt.subRefund = 0 ∧
    (* EIP-8037: the frame starts with nothing spilled out of it and nothing
       committed, so its meter's only non-zero cell is the reservoir -- which
       is the transaction's state gas grant, handed to the top frame whole. *)
    ctxt.stateGasSpilled = 0 ∧ ctxt.stateGasCommitted = 0 ∧
    ctxt.stateGasLeft = s.txParams.stateGasReservoir ∧
    ctxt.logs = transfer_log tx.from addr tx.value ∧
    ctxt.msgParams.callee = addr ∧ ctxt.msgParams.code = code ∧
    ctxt.msgParams.parsed = parse_code 0 FEMPTY code ∧
    ctxt.msgParams.value = tx.value ∧
    ctxt.msgParams.data = buffer_of_list tx.data ∧
    ¬is_code_dest ctxt.msgParams.outputTo ∧
    LENGTH tx.data ≤ 2 ** 24 ∧
    (lookup_account addr s.rollback.accounts).storage =
    (lookup_account addr accounts).storage
Proof
  simp[initial_state_def, CaseEq"option"] \\ strip_tac
  \\ pairarg_tac \\ gvs[]
  \\ pairarg_tac \\ gvs[CaseEq"option"]
  \\ drule pre_transaction_updates_data_length \\ strip_tac
  \\ drule pre_transaction_updates_contract
  \\ disch_then (qspec_then `addr` strip_assume_tac)
  \\ `lookup_account addr postAuthAccounts = lookup_account addr accounts'`
  by (drule process_authorizations_contract \\ simp[])
  \\ gvs[apply_intrinsic_cost_def, initial_context_def,
         initial_msg_params_def, code_from_tx_def, get_delegate_def,
         callee_from_tx_to_def, initial_rollback_def,
         initial_tx_params_def,
         empty_return_destination_def, is_code_dest_def]
QED

(* Lemma: post_transaction_accounting extracts output and logs correctly on success *)
Theorem post_transaction_accounting_success:
  ¬NULL t.contexts ∧
  NULL (TL t.contexts)
  ⇒
  (FST (post_transaction_accounting blk tx NONE acc t)).result = NONE ∧
  (FST (post_transaction_accounting blk tx NONE acc t)).output =
    (FST (HD t.contexts)).returnData ∧
  (FST (post_transaction_accounting blk tx NONE acc t)).logs =
    (FST (HD t.contexts)).logs
Proof
  qmatch_goalsub_abbrev_tac`FST pta`
  \\ pop_assum mp_tac
  \\ rewrite_tac[post_transaction_accounting_def, transaction_gas_accounting_def]
  \\ qmatch_goalsub_abbrev_tac`_ ⇒ conc`
  \\ BasicProvers.LET_ELIM_TAC
  \\ gvs[Abbr`conc`, NULL_EQ, Abbr`pta`,Abbr`tr`]
  \\ strip_tac \\ gvs[]
QED

(* Lemma: initial_state produces a state with nonempty contexts *)
Theorem initial_state_nonempty_contexts:
  initial_state dom static chainId prevHashes blk accounts tx = SOME s
  ⇒
  s.contexts ≠ []
Proof
  rw[initial_state_def, CaseEq"option"]
  \\ pairarg_tac \\ gvs[]
  \\ pairarg_tac \\ gvs[CaseEq"option"]
QED

(* Lemma: lookup_account is preserved by update_account for other addresses *)
Theorem lookup_account_update_account_other:
  addr ≠ addr' ⇒
  lookup_account addr (update_account addr' v acc) = lookup_account addr acc
Proof
  rw[lookup_account_def, update_account_def, APPLY_UPDATE_THM]
QED

(* Lemma: lookup_account returns the updated value for the same address *)
Theorem lookup_account_update_account_same:
  lookup_account addr (update_account addr v acc) = v
Proof
  rw[lookup_account_def, update_account_def, APPLY_UPDATE_THM]
QED

Theorem lookup_account_two_credits:
  lookup_account addr
    (update_account recipient
      ((lookup_account recipient
        (update_account sender
          ((lookup_account sender accounts) with balance updated_by $+ refund)
          accounts)) with balance updated_by $+ fee)
      (update_account sender
        ((lookup_account sender accounts) with balance updated_by $+ refund)
        accounts)) =
    (lookup_account addr accounts) with balance :=
      (lookup_account addr accounts).balance +
      (if addr = sender then refund else 0) +
      (if addr = recipient then fee else 0)
Proof
  Cases_on `sender = recipient`
  >> Cases_on `addr = sender`
  >> Cases_on `addr = recipient`
  >> gvs[lookup_account_update_account_same,
         lookup_account_update_account_other, LET_THM]
  >> simp[account_state_component_equality, AC ADD_ASSOC ADD_COMM]
QED

(* Lemma: lookup_account is preserved by process_deletions for non-deleted addresses *)
Theorem lookup_account_process_deletions_other:
  ¬MEM addr toDelete ⇒
  lookup_account addr (process_deletions toDelete acc) = lookup_account addr acc
Proof
  qid_spec_tac `acc`
  \\ Induct_on `toDelete`
  >- rw[process_deletions_def]
  >- (rw[process_deletions_def] \\ simp[lookup_account_update_account_other])
QED

(* Lemma: deleted addresses become empty_account_state *)
(* EIP-8246: an address a transaction deleted is cleared, not emptied, so
   the account it leaves behind is its credited self with its nonce, code
   and storage cleared.  Only the accounting statements need to say this:
   the executor has already cleared it, by clearing it when it applies
   `process_deletions`. *)
Definition clear_deleted_def:
  clear_deleted deleted a = if deleted then clear_account a else a
End

Theorem clear_deleted_balance[simp]:
  (clear_deleted deleted a).balance = a.balance
Proof
  rw[clear_deleted_def, clear_account_def]
QED

(* Lemma: deleted addresses are cleared, keeping their balance (EIP-8246) *)
Theorem lookup_account_process_deletions_deleted:
  MEM addr toDelete ⇒
  lookup_account addr (process_deletions toDelete acc) =
  clear_account (lookup_account addr acc)
Proof
  qid_spec_tac `acc`
  \\ Induct_on `toDelete`
  >- rw[]
  >- (rw[process_deletions_def]
      >- (Cases_on `MEM addr toDelete`
          >- (first_assum (mp_tac o Q.SPEC
                `update_account addr (clear_account (lookup_account addr acc)) acc`)
              \\ simp[lookup_account_update_account_same])
          >- simp[lookup_account_process_deletions_other,
                  lookup_account_update_account_same, clear_account_def])
      >- (first_assum (mp_tac o Q.SPEC
            `update_account h (clear_account (lookup_account h acc)) acc`)
          \\ Cases_on `addr = h`
          \\ simp[lookup_account_update_account_other,
                  lookup_account_update_account_same]))
QED

Theorem lookup_account_process_deletions_cleared:
  MEM addr toDelete ⇒
  (lookup_account addr (process_deletions toDelete acc)).balance =
  (lookup_account addr acc).balance
Proof
  rw[lookup_account_process_deletions_deleted, clear_account_def]
QED

(* Lemma: post_transaction_accounting preserves accounts for addresses
   not involved in gas accounting *)
(* Lemma: post_transaction_accounting preserves accounts for addresses
   not involved in gas accounting *)
Theorem post_transaction_accounting_accounts:
  ¬NULL t.contexts ∧
  NULL (TL t.contexts) ∧
  addr ≠ tx.from ∧
  addr ≠ blk.coinBase ∧
  ¬MEM addr t.rollback.toDelete
  ⇒
  lookup_account addr (SND (post_transaction_accounting blk tx NONE acc t)) =
  lookup_account addr t.rollback.accounts
Proof
  strip_tac
  (* `std_ss`, not `simp`/`srw_ss`: the goal matches two copies of the
     settlement arithmetic against each other, and the arithmetic
     normaliser needs minutes over it now that the state dimension is in
     there.  Nothing here needs arithmetic, only the unfolding. *)
  \\ ASM_SIMP_TAC std_ss [post_transaction_accounting_def,
         transaction_gas_accounting_def, LET_THM, COND_CLAUSES,
         pairTheory.pair_case_thm, pairTheory.UNCURRY_DEF,
         lookup_account_process_deletions_other,
         lookup_account_update_account_other]
QED

Theorem transfer_value_zero:
  transfer_value f t 0 = I
Proof
  rw[FUN_EQ_THM, transfer_value_def]
QED

Theorem access_address_contexts_unchanged:
  access_address a s = (r,t) ⇒
  t.contexts = s.contexts
Proof
  rw[access_address_def, domain_check_def]
  \\ pop_assum mp_tac \\ CASE_TAC
  \\ rw[return_def, fail_def, set_domain_def, bind_def, ignore_bind_def]
  \\ rw[]
QED

Theorem sstore_base_gas_le:
  sstore_base_gas ov cv v ≤ 20000
Proof
  rw[sstore_base_gas_def, storage_write_cost_def]
QED

(* the first write to a slot that was nonzero, or that isn't changed *)
(* EIP-8038 prices the write itself, whether the slot was set or updated, so
   this is at most one `STORAGE_WRITE`, not the old
   `storage_update_cost - cold_sload_cost`; the slot's access is a separate
   term of the charge. *)
Theorem sstore_base_gas_same_le:
  (c = 0w ⇒ v = c) ⇒
  sstore_base_gas c c v ≤ storage_write_cost
Proof
  rw[sstore_base_gas_def, storage_write_cost_def]
  \\ gvs[]
QED

Theorem rollback_with_tStorage_simp:
  (rb with tStorage updated_by g =
   rb with tStorage := f rb.tStorage) =
  (g rb.tStorage = f rb.tStorage)
Proof
  rw[rollback_state_component_equality]
QED

Theorem witness_StackUnderflow_Add:
  ∃k. step_inst Add = bind (pop_stack 2) k
Proof
  simp[step_inst_def,step_binop_def]
  \\ irule_at Any EQ_REFL
QED

Theorem witness_OutOfGas_pop_Add:
  ∃k. step_inst Add =
      bind (pop_stack 2)
        (λargs. ignore_bind (consume_gas (K (static_gas Add) args)) (k args))
Proof
  simp[step_inst_def,step_binop_def]
  \\ qexists_tac`λargs. push_stack (word_add (EL 0 args) (EL 1 args))`
  \\ simp[]
QED

Theorem witness_OutOfGas_Push:
  ∃k. step_inst (Push n ws) = ignore_bind (consume_gas (static_gas (Push n ws))) k
Proof
  simp[step_inst_def,step_push_def]
  \\ irule_at Any EQ_REFL
QED

Theorem witness_StackOverflow_Push:
  ∃k. step_inst (Push n ws) =
      ignore_bind (consume_gas (static_gas (Push n ws))) k ∧
      ∀s. s.contexts ≠ [] ∧
          LENGTH (FST (HD s.contexts)).stack = stack_limit ⇒
          k s = (INR (SOME StackOverflow), s)
Proof
  qexists_tac`push_stack (word_of_bytes F 0w (REVERSE ws))`
  \\ rw[step_inst_def,step_push_def,push_stack_def,bind_def,ignore_bind_def,
        get_current_context_def,return_def,assert_def]
QED

Theorem proceed_call_unavailable:
  !es:execution_state callee tx.
  es.contexts = (c,cb)::cs /\ ~fIN addr precompile_addresses /\
  callee = (if op = CallCode \/ op = DelegateCall then sender else addr) /\
  tx = <|from := if op = DelegateCall then c.msgParams.caller else sender;
               to := SOME callee;
               value := if op = DelegateCall then c.msgParams.value else value;
               gasLimit := cg; data := buffer_take ao az c.memory;
               nonce := 0; gasPrice := 0; accessList := [];
               blobVersionedHashes := []; maxFeePerGas := NONE;
               maxFeePerBlobGas := NONE; authorizationList := []|> ==>
  proceed_call op sender addr value ao az code cg output es = (INL (), es with <|
      contexts := (initial_context callee code
        (op = StaticCall \/ c.msgParams.static) output
        (op = Call /\ 0 < value /\
         account_empty (lookup_account addr es.rollback.accounts))
        c.stateGasLeft tx with logs := transfer_log sender callee value,
        es.rollback) ::
        (c with stateGasLeft := 0,cb)::cs;
      rollback := es.rollback with accounts updated_by
        (if op <> CallCode /\ 0 < value then transfer_value sender addr value else I)
    |>)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `tx = _` SUBST_ALL_TAC >>
  qpat_x_assum `callee = _` SUBST_ALL_TAC >>
  Cases_on `op <> CallCode /\ 0 < value` >>
  simp[proceed_call_def, get_accounts_def, drain_state_gas_reservoir_def,
       get_rollback_def, read_memory_def,
       get_current_context_def, set_current_context_def, update_accounts_def,
       get_caller_def, get_value_def, get_static_def, push_context_def,
       bind_def, ignore_bind_def, return_def] >>
  simp[execution_state_component_equality, rollback_state_component_equality]
QED

Theorem proceed_call_precompile_success_meter[local]:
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
      (INR NONE, s with contexts :=
        (ctxt with <|gasUsed := pg; returnData := out|>,crb)::rest)) ==>
  ?c. c.msgParams.outputTo = outputTo /\
      c.msgParams.gasLimit = stipend /\ c.gasUsed = pg /\
      c.returnData = out /\
      c.logs = transfer_log sender
        (if op = CallCode \/ op = DelegateCall then sender else addr) value /\
      c.addRefund = 0 /\ c.subRefund = 0 /\
      c.stateGasLeft = parent.stateGasLeft /\ c.stateGasSpilled = 0 /\
      c.stateGasCommitted = 0 /\ c.stateGasBaseline = parent.stateGasLeft /\
      proceed_call op sender addr value argsOffset argsSize code stipend outputTo s =
        (INR NONE, s with <|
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
  qexists_tac `ctxt with <|gasUsed := pg; returnData := out|>` >>
  simp[Abbr `ctxt`, initial_context_def, initial_msg_params_def,
       Abbr `ds`, execution_state_component_equality,
       rollback_state_component_equality]
QED

Theorem proceed_call_precompile_success:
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
      (INR NONE, s with contexts :=
        (ctxt with <|gasUsed := pg; returnData := out|>,crb)::rest)) ==>
  ?c. c.msgParams.outputTo = outputTo /\
      c.msgParams.gasLimit = stipend /\ c.gasUsed = pg /\
      c.returnData = out /\
      c.logs = transfer_log sender
        (if op = CallCode ∨ op = DelegateCall then sender else addr) value /\
      c.addRefund = 0 /\ c.subRefund = 0 /\
      proceed_call op sender addr value argsOffset argsSize code stipend outputTo s =
        (INR NONE, s with <|
          rollback := rb with accounts updated_by
            (if op <> CallCode /\ 0 < value
             then transfer_value sender addr value else I);
          contexts := (c,rb)::(parent with <|stateGasLeft := 0|>,prb)::rest |> )
Proof
  strip_tac >>
  drule_all proceed_call_precompile_success_meter >>
  disch_then (qspecl_then [`value`, `outputTo`, `op`, `code`] strip_assume_tac) >>
  qexists_tac `c` >> simp[]
QED

Theorem handle_step_success_memory_exact:
  s.contexts = (c,crb)::(parent,prb)::rest /\
  c.msgParams.outputTo = Memory mr /\
  c.addRefund = 0 /\ c.subRefund = 0 /\
  c.msgParams.gasLimit - c.gasUsed <= parent.gasUsed /\
  LENGTH parent.stack < stack_limit /\
  merged = repay_state_gas_spill_context
             (absorb_state_gas
                (parent with gasUsed :=
                   parent.gasUsed - (c.msgParams.gasLimit - c.gasUsed))
                c.stateGasLeft c.stateGasSpilled c.stateGasCommitted) ==>
  handle_step NONE s =
    (INL (), s with contexts :=
      (merged with <|
         pc := parent.pc + 1; returnData := c.returnData;
         stack := 1w::parent.stack;
         memory := buffer_write mr.offset (TAKE mr.size c.returnData) parent.memory;
         logs := parent.logs ++ c.logs
       |>,prb)::rest)
Proof
  strip_tac >>
  qpat_x_assum `merged = _` SUBST1_TAC >>
  simp[repay_state_gas_spill_def, repay_state_gas_spill_context_def,
       absorb_state_gas_def,
       handle_step_def, handle_create_def, handle_exception_def,
       pop_and_incorporate_context_def, get_gas_left_def,
       get_return_data_def, get_output_to_def, get_num_contexts_def,
       pop_context_def, unuse_gas_def, push_logs_def, update_gas_refund_def,
       inc_pc_def, set_return_data_def, push_stack_def, write_memory_def,
       get_current_context_def, set_current_context_def,
       handle_def, reraise_def, bind_def, ignore_bind_def, return_def,
       assert_def, stack_limit_def,
       execution_state_component_equality, context_component_equality]
QED

Theorem witness_precompile_identity:
  fIN (4w:address) precompile_addresses ∧
  (pg = 15 + 3 * word_size (LENGTH data) ∧ pg ≤ stipend ⇒
   ∀s ctxt crb rest.
     s.contexts = (ctxt,crb)::rest ∧
     ctxt.msgParams.data = buffer_of_list data ∧
     ctxt.msgParams.gasLimit = stipend ∧
     ctxt.gasUsed = 0 ∧ ctxt.returnData = [] ⇒
     dispatch_precompiles 4w s =
     (INR NONE,
      s with contexts :=
        (ctxt with <|gasUsed := pg; returnData := data|>,crb)::rest))
Proof
  conj_tac >- (
    simp[precompile_addresses_def, finite_setTheory.fIN_fset_ABS] \\ EVAL_TAC)
  \\ rw[dispatch_precompiles_def,precompile_identity_def,get_call_data_def,
        bind_def,ignore_bind_def,get_current_context_def,return_def,
        consume_gas_def,assert_def,set_current_context_def,
        set_return_data_def,finish_def]
QED

(* the callee of a message call to a contract (code that is not a delegation)
   is untouched by the transaction's set-up *)
(* the callee of a message call to a contract (code that is not a delegation)
   is untouched by the transaction's set-up *)
Theorem initial_state_contract:
  initial_state dom F chainId prevHashes blk accounts tx = SOME s ∧
  ¬NULL (lookup_account a accounts).code ∧
  ¬is_delegation (lookup_account a accounts).code ⇒
  lookup_account a s.rollback.accounts = lookup_account a accounts ∧
  a ≠ tx.from ∧ s.rollback.toDelete = [] ∧
  (FST (HD s.contexts)).msgParams.caller = tx.from ∧
  ¬(FST (HD s.contexts)).msgParams.static ∧
  s.originalAccounts = s.rollback.accounts
Proof
  simp[initial_state_def, CaseEq"option"] \\ strip_tac
  \\ pairarg_tac \\ gvs[]
  \\ pairarg_tac \\ gvs[CaseEq"option"]
  \\ `lookup_account a accounts' = lookup_account a accounts ∧ a ≠ tx.from`
  by (gvs[pre_transaction_updates_def, CaseEq"bool", lookup_account_def,
          update_account_def, APPLY_UPDATE_THM]
      \\ Cases_on `a = tx.from` \\ gvs[])
  \\ drule process_authorizations_contract \\ simp[] \\ strip_tac
  \\ gvs[apply_intrinsic_cost_def, initial_context_def,
         initial_msg_params_def, initial_rollback_def]
QED
