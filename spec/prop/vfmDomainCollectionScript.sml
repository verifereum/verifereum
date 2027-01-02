Theory vfmDomainCollection
Ancestors
  pair pred_set finite_set
  vfmTypes vfmContext vfmExecution vfmDomainSeparation
Libs
  BasicProvers

Definition computes_minimal_domain_def:
  computes_minimal_domain m =
  ∀s r t d. m s = (r, t) ∧ s.msdomain = Collect d ⇒
  (* no outside domain errors when collecting *)
  (∀x. r ≠ INR (SOME (OutsideDomain x))) ∧
  (* collection always produces the same result and an extended domain *)
  (∀d'. ∃d''.
     m (s with msdomain := Collect d') =
     (r, t with msdomain := Collect d'') ∧
     subdomain d' d'') ∧
  (* the result of collection is enforceable *)
  (∀d' d''. t.msdomain = Collect d' ∧ subdomain d' d'' ⇒
     m (s with msdomain := Enforce d'') =
     (r, t with msdomain := Enforce d'')) ∧
  (* anything less than collection fails, i.e. it is minimal *)
  (∀d' d''. t.msdomain = Collect d' ∧ subdomain d d'' ∧ ¬subdomain d' d'' ⇒
           ∃x s'. m (s with msdomain := Enforce d'') =
                 (INR (SOME (OutsideDomain x)), s'))
End

Theorem fail_computes_minimal_domain[simp]:
  (∀x. e ≠ OutsideDomain x) ⇒
  computes_minimal_domain (fail e)
Proof
  rw[computes_minimal_domain_def, fail_def]
  \\ qexists_tac`d'` \\ simp[]
QED

Theorem return_computes_minimal_domain[simp]:
  computes_minimal_domain (return x)
Proof
  rw[computes_minimal_domain_def, return_def]
  \\ qexists_tac`d'` \\ simp[]
QED

Theorem get_current_context_computes_minimal_domain[simp]:
  computes_minimal_domain get_current_context
Proof
  rw[computes_minimal_domain_def, get_current_context_def]
  \\ rpt (pop_assum mp_tac)
  \\ rw[return_def, fail_def]
  \\ qexists_tac`d'` \\ rw[]
QED

Theorem with_same_msdomain[simp]:
  d = s.msdomain ⇒
  (s with msdomain := d) = s
Proof
  rw[execution_state_component_equality]
QED

Theorem eq_with_msdomain[simp]:
  (s = s with msdomain := d) ⇔
  s.msdomain = d
Proof
  rw[execution_state_component_equality]
QED

Theorem bind_computes_minimal_domain:
  computes_minimal_domain f ∧ (∀x. computes_minimal_domain (g x))
  ⇒
  computes_minimal_domain (bind f g)
Proof
  rw[bind_def, computes_minimal_domain_def, CaseEq"prod"]
  >- (
    Cases_on`v` \\ gvs[]
    \\ first_x_assum(drule_then drule) \\ rw[]
    \\ last_x_assum(qspec_then`d`mp_tac)
    \\ simp[] \\ strip_tac
    \\ first_x_assum(drule_then drule) \\ rw[]
    \\ first_x_assum(drule_then drule) \\ rw[] )
  >- (
    first_x_assum(drule_then drule) \\ rw[]
    \\ last_assum(qspec_then`d'`mp_tac)
    \\ strip_tac \\ gvs[]
    \\ reverse TOP_CASE_TAC \\ gvs[]
    >- rw[execution_state_component_equality]
    \\ first_x_assum(qspec_then`d`mp_tac)
    \\ rw[]
    \\ last_x_assum(drule_then drule) \\ rw[]
    \\ first_x_assum(qspec_then`d''`(fn th =>
         strip_assume_tac th \\ CHANGED_TAC(simp[])))
    \\ rw[execution_state_component_equality]
    \\ metis_tac[subdomain_trans] )
  >- (
    first_x_assum(drule_then drule) \\ strip_tac
    \\ last_assum(qspec_then`d`mp_tac)
    \\ strip_tac \\ gvs[]
    \\ Cases_on`v` \\ gvs[]
    \\ first_x_assum(drule_then drule) \\ strip_tac
    \\ qmatch_asmsub_rename_tac`s'.msdomain = Collect d1`
    \\ qpat_assum(`∀d. ∃d'. _`)(qspec_then`d1`strip_assume_tac)
    \\ gvs[]
    \\ `subdomain d1 d''` by metis_tac[subdomain_trans]
    \\ first_x_assum (drule_then(fn th =>
         strip_assume_tac th \\ CHANGED_TAC(simp[]))) )
  \\ first_x_assum(drule_then drule) \\ strip_tac
  \\ reverse (Cases_on`v`) \\ gvs[]
  >- ( first_x_assum (drule_then drule) \\ rw[] \\ rw[] )
  \\ first_assum(qspec_then`d`(qx_choose_then`d1`strip_assume_tac))
  \\ gvs[]
  \\ first_x_assum(drule_then drule) \\ strip_tac
  \\ reverse(Cases_on`subdomain d1 d''`)
  >- ( first_x_assum(drule_then drule) \\ rw[] \\ rw[] )
  \\ first_x_assum (drule_then (fn th =>
       strip_assume_tac th \\ CHANGED_TAC(simp[])))
QED

Theorem ignore_bind_computes_minimal_domain:
  computes_minimal_domain f ∧
  computes_minimal_domain g
  ⇒
  computes_minimal_domain (ignore_bind f g)
Proof
  rw[ignore_bind_def]
  \\ irule bind_computes_minimal_domain
  \\ rw[]
QED

Theorem handle_computes_minimal_domain:
  computes_minimal_domain f ∧
  (∀s t x. f s = (INR (SOME (OutsideDomain x)), t) ⇒
           FST $ g (SOME (OutsideDomain x)) t = INR (SOME (OutsideDomain x))) ∧
  (∀e. (∀x. e ≠ SOME (OutsideDomain x)) ⇒ computes_minimal_domain (g e))
  ⇒
  computes_minimal_domain (handle f g)
Proof
  rw[handle_def, computes_minimal_domain_def, CaseEq"prod"]
  >- (
    first_x_assum(drule_then drule) \\ rw[]
    \\ Cases_on`v2` \\ gvs[]
    \\ first_x_assum(qspec_then`d`(CHOOSE_THEN strip_assume_tac))
    \\ gvs[]
    \\ first_x_assum(drule_then drule) \\ rw[] )
  >- (
    first_x_assum(drule_then drule) \\ rw[]
    \\ first_assum(qspec_then`d'`(qx_choose_then`d1`strip_assume_tac))
    \\ gvs[]
    \\ TOP_CASE_TAC \\ gvs[]
    >- rw[execution_state_component_equality]
    \\ first_assum(qspec_then`d`(qx_choose_then`d2`strip_assume_tac))
    \\ gvs[]
    \\ first_x_assum(drule_then drule) \\ rw[]
    \\ first_x_assum(qspec_then`d1`(qx_choose_then`d3`strip_assume_tac))
    \\ rw[execution_state_component_equality]
    \\ metis_tac[subdomain_trans] )
  >- (
    first_x_assum(drule_then drule) \\ rw[]
    \\ first_assum(qspec_then`d`(CHOOSE_THEN strip_assume_tac))
    \\ gvs[]
    \\ Cases_on`v2` \\ gvs[]
    \\ first_x_assum(drule_then drule) \\ rw[]
    \\ qmatch_asmsub_rename_tac`s'.msdomain = Collect d1`
    \\ qpat_assum(`∀d. ∃d'. _`)(qspec_then`d1`strip_assume_tac)
    \\ gvs[]
    \\ `subdomain d1 d''` by metis_tac[subdomain_trans]
    \\ first_x_assum (drule_then(fn th =>
         strip_assume_tac th \\ CHANGED_TAC(simp[]))) )
  \\ first_x_assum(drule_then drule) \\ strip_tac
  \\ (Cases_on`v2`) \\ gvs[]
  >- ( first_x_assum (drule_then drule) \\ rw[] \\ rw[]
       \\ first_x_assum drule \\ metis_tac[PAIR])
  \\ first_assum(qspec_then`d`(qx_choose_then`d1`strip_assume_tac))
  \\ gvs[]
  \\ first_x_assum(drule_then drule) \\ strip_tac
  \\ reverse(Cases_on`subdomain d1 d''`)
  >- ( first_x_assum(drule_then drule) \\ rw[] \\ rw[]
       \\ first_x_assum drule \\ metis_tac[PAIR])
  \\ first_x_assum (drule_then (fn th =>
       strip_assume_tac th \\ CHANGED_TAC(simp[])))
QED

Theorem computes_minimal_domain_exceptions[simp]:
    ((∀x. e ≠ SOME (OutsideDomain x)) ⇒
       computes_minimal_domain (reraise e))
  ∧ (∀e. ((¬b ⇒ ∀x. e ≠ (OutsideDomain x)) ⇒
       computes_minimal_domain (assert b e)))
Proof
  rpt conj_tac
  \\ rw[reraise_def, assert_def, computes_minimal_domain_def]
  \\ rw[execution_state_component_equality]
QED

Theorem computes_minimal_domain_context_reads[simp]:
    computes_minimal_domain get_gas_left
  ∧ computes_minimal_domain get_return_data
  ∧ computes_minimal_domain get_output_to
  ∧ computes_minimal_domain (memory_expansion_info x y)
  ∧ computes_minimal_domain (read_memory x y)
  ∧ computes_minimal_domain get_call_data
  ∧ computes_minimal_domain get_current_code
  ∧ computes_minimal_domain get_callee
Proof
  rpt conj_tac
  \\ rw[get_gas_left_def, get_return_data_def, get_output_to_def, memory_expansion_info_def,
        read_memory_def, get_call_data_def, get_current_code_def, get_callee_def]
  \\ irule bind_computes_minimal_domain
  \\ rw[]
QED

Theorem set_current_context_computes_minimal_domain[simp]:
  computes_minimal_domain (set_current_context x)
Proof
  rw[set_current_context_def, computes_minimal_domain_def]
  \\ rpt(pop_assum mp_tac) \\ rw[return_def, fail_def]
  \\ rw[execution_state_component_equality] \\ gvs[]
QED

Theorem computes_minimal_domain_gas_stack_and_return_data[simp]:
    computes_minimal_domain (consume_gas n)
  ∧ computes_minimal_domain (unuse_gas x)
  ∧ (∀x. computes_minimal_domain (push_stack x))
  ∧ computes_minimal_domain (get_return_data_check x y)
Proof
  rpt conj_tac
  \\ rw[consume_gas_def, unuse_gas_def, push_stack_def, get_return_data_check_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
QED

Theorem computes_minimal_domain_context_updates[simp]:
    (∀x. computes_minimal_domain (set_return_data x))
  ∧ (∀x. computes_minimal_domain (push_logs x))
  ∧ computes_minimal_domain inc_pc
  ∧ computes_minimal_domain (write_memory x y)
  ∧ computes_minimal_domain (expand_memory x)
Proof
  rpt conj_tac
  \\ rw[set_return_data_def, push_logs_def, inc_pc_def, write_memory_def, expand_memory_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
QED

Theorem computes_minimal_domain_state_fields[simp]:
    computes_minimal_domain get_num_contexts
  ∧ computes_minimal_domain (update_accounts x)
  ∧ computes_minimal_domain finish
  ∧ computes_minimal_domain get_accounts
  ∧ computes_minimal_domain get_tx_params
  ∧ computes_minimal_domain get_tStorage
  ∧ (∀x. computes_minimal_domain (set_tStorage x))
  ∧ computes_minimal_domain get_rollback
  ∧ (∀x. computes_minimal_domain (push_context x))
  ∧ computes_minimal_domain revert
  ∧ (∀x. computes_minimal_domain (add_to_delete x))
Proof
  rpt conj_tac
  \\ rw[get_num_contexts_def, update_accounts_def, finish_def, get_accounts_def,
        get_tx_params_def, get_tStorage_def, set_tStorage_def, get_rollback_def,
        push_context_def, revert_def, add_to_delete_def, computes_minimal_domain_def,
        return_def]
  \\ rw[execution_state_component_equality]
QED

Theorem pop_context_computes_minimal_domain[simp]:
  computes_minimal_domain pop_context
Proof
  rw[computes_minimal_domain_def, pop_context_def]
  \\ rpt(pop_assum mp_tac) \\ rw[fail_def, return_def]
  \\ rw[execution_state_component_equality]
  \\ gvs[]
QED

Theorem state_gas_meter_computes_minimal_domain[simp]:
  computes_minimal_domain get_state_gas_left /\
  (!n. computes_minimal_domain (charge_state_gas n)) /\
  (!n. computes_minimal_domain (credit_state_gas_refund n)) /\
  computes_minimal_domain restore_state_gas /\
  computes_minimal_domain commit_state_gas /\
  (!sg. computes_minimal_domain (restore_state_gas_to_entry sg)) /\
  computes_minimal_domain repay_state_gas_spill /\
  computes_minimal_domain forfeit_remaining_gas /\
  computes_minimal_domain withhold_create_gas /\
  computes_minimal_domain drain_state_gas_reservoir /\
  (!gas reservoir. computes_minimal_domain (restore_child_gas gas reservoir))
Proof
  rw[get_state_gas_left_def, charge_state_gas_def,
     credit_state_gas_refund_def, restore_state_gas_def, commit_state_gas_def,
     restore_state_gas_to_entry_def, repay_state_gas_spill_def,
     forfeit_remaining_gas_def, withhold_create_gas_def,
     drain_state_gas_reservoir_def, restore_child_gas_def]
  \\ rpt ((irule bind_computes_minimal_domain ORELSE
            irule ignore_bind_computes_minimal_domain) \\ rw[])
QED

Theorem credit_new_account_computes_minimal_domain[simp]:
  computes_minimal_domain (credit_new_account charged)
Proof
  rw[credit_new_account_def]
  \\ rpt IF_CASES_TAC \\ rw[]
QED

Theorem set_rollback_computes_minimal_domain[simp]:
  computes_minimal_domain (set_rollback x)
Proof
  rw[computes_minimal_domain_def, set_rollback_def, return_def]
  \\ rw[execution_state_component_equality]
QED

Theorem update_gas_refund_computes_minimal_domain[simp]:
  computes_minimal_domain (update_gas_refund x)
Proof
  Cases_on`x`
  \\ rw[update_gas_refund_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
QED

Theorem pop_stack_computes_minimal_domain[simp]:
  computes_minimal_domain (pop_stack x)
Proof
  rw[pop_stack_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
QED

Theorem computes_minimal_domain_pop_context_and_mstore[simp]:
    computes_minimal_domain (pop_and_incorporate_context x)
  ∧ (∀x. computes_minimal_domain (step_mstore x))
Proof
  rpt conj_tac
  \\ rw[pop_and_incorporate_context_def, step_mstore_def]
  \\ rpt ((irule bind_computes_minimal_domain ORELSE
            irule ignore_bind_computes_minimal_domain) \\ rw[])
QED

Theorem handle_exception_computes_minimal_domain[simp]:
  (∀x. e ≠ SOME (OutsideDomain x)) ⇒
  computes_minimal_domain (handle_exception e)
Proof
  simp[handle_exception_def]
  \\ strip_tac
  \\ irule ignore_bind_computes_minimal_domain
  \\ conj_tac
  >- (
    rw[]
    \\ irule bind_computes_minimal_domain \\ rw[]
    \\ irule ignore_bind_computes_minimal_domain \\ rw[] )
  \\ irule ignore_bind_computes_minimal_domain
  \\ conj_tac >- (rw[] \\ irule ignore_bind_computes_minimal_domain \\ rw[])
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain
  \\ rw[computes_minimal_domain_pop_context_and_mstore]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
  \\ TOP_CASE_TAC \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
QED

Theorem handle_create_computes_minimal_domain[simp]:
  (∀x. e ≠ SOME (OutsideDomain x)) ⇒
  computes_minimal_domain (handle_create e)
Proof
  rw[handle_create_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ TOP_CASE_TAC \\ rw[]
  \\ TOP_CASE_TAC \\ rw[]
  (* The deposit path gained its state charge and its account update, so the
     peel repeats rather than counting the statements out. *)
  \\ rpt ((irule bind_computes_minimal_domain ORELSE
            irule ignore_bind_computes_minimal_domain) \\ rw[])
QED

(* The deposit's state charge, like the other meter operations, reports an
   outside-domain error to nobody: it either writes the meter back or fails
   with out-of-gas.  The case analysis in `handle_step_computes_minimal_domain`
   needs that fact about the charge the phase 3 deposit path adds. *)
Theorem charge_state_gas_not_outside_domain[local,simp]:
  charge_state_gas n s ≠ (INR (SOME (OutsideDomain x)), t)
Proof
  gvs[charge_state_gas_def, bind_def, ignore_bind_def, get_current_context_def,
      set_current_context_def, consume_gas_def, get_gas_left_def, assert_def,
      fail_def, return_def, LET_THM]
  \\ rpt (CASE_TAC
          \\ gvs[bind_def, ignore_bind_def, get_current_context_def,
                 set_current_context_def, consume_gas_def, get_gas_left_def,
                 assert_def, fail_def, return_def, LET_THM,
                 CaseEq"prod", CaseEq"sum", CaseEq"option", CaseEq"bool"])
QED

Theorem handle_step_computes_minimal_domain[simp]:
  (∀x. e ≠ SOME (OutsideDomain x)) ⇒
  computes_minimal_domain (handle_step e)
Proof
  rw[handle_step_def]
  \\ irule handle_computes_minimal_domain
  \\ rw[handle_exception_computes_minimal_domain]
  \\ gvs[handle_create_def, bind_def, get_return_data_def,
         get_current_context_def, CaseEq"prod", CaseEq"sum",
         CaseEq"bool", fail_def, return_def, get_output_to_def,
         CaseEq"return_destination", CaseEq"option",
         return_destination_CASE_rator, reraise_def,
         option_CASE_rator, assert_def, ignore_bind_def,
         consume_gas_def, set_current_context_def,
         update_accounts_def]
QED

Theorem inc_pc_or_jump_computes_minimal_domain[simp]:
  computes_minimal_domain (inc_pc_or_jump x)
Proof
  rw[inc_pc_or_jump_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ TOP_CASE_TAC \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
QED

Theorem computes_minimal_domain_arithmetic_steps[simp]:
    computes_minimal_domain (step_binop x y)
  ∧ (∀y. computes_minimal_domain (step_modop x y))
  ∧ computes_minimal_domain step_exp
  ∧ (∀y. computes_minimal_domain (step_monop x y))
Proof
  rpt conj_tac
  \\ rw[step_binop_def, step_modop_def, step_exp_def, step_monop_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
QED

Theorem computes_minimal_domain_memory_steps[simp]:
    computes_minimal_domain step_keccak256
  ∧ computes_minimal_domain step_mload
Proof
  rpt conj_tac
  \\ rw[step_keccak256_def, step_mload_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
QED

Theorem computes_minimal_domain_context_and_tx_params[simp]:
    computes_minimal_domain (step_context x y)
  ∧ (∀y. computes_minimal_domain (step_txParams x y))
Proof
  rpt conj_tac
  \\ rw[step_context_def, step_txParams_def]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
QED

Theorem step_msgParams_computes_minimal_domain[simp]:
  computes_minimal_domain (step_msgParams x y)
Proof
  rw[step_msgParams_def]
QED

Theorem domain_check_computes_minimal_domain:
  computes_minimal_domain f ∧
  (∀d. subdomain d (up d)) ∧
  (∀d. ch (up d)) ∧
  (∀d d'. ¬ch d ∧ subdomain d d' ∧ ¬subdomain (up d) d' ⇒ ¬ch d') ∧
  (∀d. ch d ⇒ up d = d) ∧
  (∀d d'. ch d ∧ subdomain d d' ⇒ ch d') ∧
  (∀s x. FST (f s) ≠ INR (SOME (OutsideDomain x)))
  ⇒
  computes_minimal_domain (domain_check err ch up f)
Proof
  rw[]
  \\ gs[computes_minimal_domain_def, domain_check_def,
        set_domain_def, ignore_bind_def, bind_def, return_def]
  \\ rpt gen_tac
  \\ strip_tac
  \\ conj_tac
  >- (
    gvs[CaseEq"domain_mode", CaseEq"bool", fail_def]
    \\ first_x_assum drule \\ rw[] )
  \\ conj_tac
  >- (
    rw[]
    \\ gvs[CaseEq"domain_mode", CaseEq"bool", fail_def]
    \\ first_x_assum drule \\ rw[]
    \\ first_x_assum(qspec_then`up d'`(CHOOSE_THEN strip_assume_tac))
    \\ rw[execution_state_component_equality]
    \\ metis_tac[subdomain_trans] )
  \\ conj_tac
  >- (
    rpt gen_tac \\ strip_tac
    \\ gvs[CaseEq"domain_mode", CaseEq"bool", fail_def]
    \\ first_x_assum drule \\ rw[]
    \\ first_x_assum(qspec_then`up d`(CHOOSE_THEN strip_assume_tac))
    \\ gvs[]
    \\ qpat_x_assum`_ = t`(assume_tac o SYM)
    \\ gvs[]
    \\ metis_tac[subdomain_trans] )
  \\ rpt gen_tac
  \\ strip_tac
  \\ gvs[CaseEq"domain_mode", CaseEq"bool", fail_def]
  \\ first_x_assum drule \\ rw[]
  \\ first_x_assum(qspec_then`up d`(CHOOSE_THEN strip_assume_tac))
  \\ gvs[]
  \\ qpat_x_assum`_ = t`(assume_tac o SYM)
  \\ gvs[]
  \\ `subdomain d d'` by metis_tac[subdomain_trans]
  \\ `ch d'` by metis_tac[]
  \\ Cases_on`ch d''` \\ gvs[]
  \\ Cases_on`ch d` \\ gvs[]
  \\ `subdomain (up d) d''` by metis_tac[]
  \\ metis_tac[]
QED

Theorem computes_minimal_domain_access[simp]:
    computes_minimal_domain (access_address x)
  ∧ (∀x. computes_minimal_domain (access_slot x))
Proof
  rpt conj_tac
  \\ rpt gen_tac
  \\ rw[access_address_def, access_slot_def]
  \\ irule domain_check_computes_minimal_domain
  \\ rw[computes_minimal_domain_def, return_def]
  \\ gvs[subdomain_def, fIN_IN, IN_toSet_fINSERT, SUBSET_DEF]
  \\ rw[domain_component_equality, execution_state_component_equality]
  \\ rw[finite_setTheory.EXTENSION, fIN_IN]
  \\ metis_tac[]
QED

Theorem computes_minimal_domain_account_queries[simp]:
    computes_minimal_domain step_balance
  ∧ computes_minimal_domain step_ext_code_size
  ∧ computes_minimal_domain step_ext_code_hash
Proof
  rpt conj_tac
  \\ rw[step_balance_def, step_ext_code_size_def, step_ext_code_hash_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
QED

Theorem computes_minimal_domain_data_and_block_queries[simp]:
    computes_minimal_domain step_call_data_load
  ∧ computes_minimal_domain step_block_hash
  ∧ computes_minimal_domain step_blob_hash
Proof
  rpt conj_tac
  \\ rw[step_call_data_load_def, step_block_hash_def, step_blob_hash_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
QED

Theorem copy_to_memory_computes_minimal_domain[simp]:
  (∀f. b = SOME f ⇒ computes_minimal_domain f) ⇒
  computes_minimal_domain (copy_to_memory x y z a b)
Proof
  rw[copy_to_memory_def, UNCURRY]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ TRY TOP_CASE_TAC \\ gvs[]
  \\ TRY (irule ignore_bind_computes_minimal_domain \\ rw[])
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
QED

Theorem computes_minimal_domain_code_and_memory_copy[simp]:
    computes_minimal_domain (get_code x)
  ∧ (∀x. ((∀f. b = SOME f ⇒ computes_minimal_domain f) ⇒
       computes_minimal_domain (step_copy_to_memory x b)))
  ∧ computes_minimal_domain step_return_data_copy
Proof
  rpt conj_tac
  \\ rw[get_code_def, step_copy_to_memory_def, step_return_data_copy_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
QED

Theorem step_ext_code_copy_computes_minimal_domain[simp]:
  computes_minimal_domain step_ext_code_copy
Proof
  rw[step_ext_code_copy_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule copy_to_memory_computes_minimal_domain \\ rw[]
QED

Theorem step_self_balance_computes_minimal_domain[simp]:
  computes_minimal_domain step_self_balance
Proof
  rw[step_self_balance_def]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
QED

Theorem step_pop_computes_minimal_domain[simp]:
  computes_minimal_domain step_pop
Proof
  rw[step_pop_def]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
QED

Theorem step_sload_computes_minimal_domain[simp]:
  computes_minimal_domain (step_sload x)
Proof
  rw[step_sload_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ TRY $ irule ignore_bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
  \\ irule bind_computes_minimal_domain \\ rw[]
QED

val tac = rpt (
  (irule ignore_bind_computes_minimal_domain \\ rw[])
  ORELSE
  (irule bind_computes_minimal_domain \\ rw[]));

Theorem get_original_computes_minimal_domain[simp]:
  computes_minimal_domain get_original
Proof
  rw[get_original_def, computes_minimal_domain_def, return_def]
  \\ rpt(pop_assum mp_tac) \\ rw[fail_def]
  \\ rw[execution_state_component_equality]
QED

Theorem computes_minimal_domain_storage_updates[simp]:
    computes_minimal_domain (step_sstore_gas_consumption x y z)
  ∧ computes_minimal_domain (write_storage x y z)
  ∧ computes_minimal_domain (write_transient_storage x y z)
Proof
  rpt conj_tac
  \\ rw[step_sstore_gas_consumption_def, write_storage_def, write_transient_storage_def]
  \\ tac
QED

Theorem computes_minimal_domain_message_reads_and_static_check[simp]:
    computes_minimal_domain get_static
  ∧ computes_minimal_domain assert_not_static
  ∧ computes_minimal_domain get_caller
  ∧ computes_minimal_domain get_value
Proof
  rpt conj_tac
  \\ rw[get_static_def, assert_not_static_def, get_caller_def, get_value_def] \\ tac
QED

Theorem computes_minimal_domain_stack_and_jumps[simp]:
    (∀x. computes_minimal_domain (set_jump_dest x))
  ∧ computes_minimal_domain step_jump
  ∧ computes_minimal_domain step_jumpi
  ∧ computes_minimal_domain (step_push x y)
  ∧ computes_minimal_domain (step_swap n)
  ∧ computes_minimal_domain (step_dup n)
Proof
  rpt conj_tac
  \\ rw[set_jump_dest_def, step_jump_def, step_jumpi_def, step_push_def, step_swap_def,
        step_dup_def] \\ tac
QED

Theorem computes_minimal_domain_aborts[simp]:
    computes_minimal_domain (abort_unuse x)
  ∧ (∀x. computes_minimal_domain (abort_create_exists x))
  ∧ computes_minimal_domain (abort_call_value x)
Proof
  rpt conj_tac
  \\ rw[abort_unuse_def, abort_create_exists_def, abort_call_value_def] \\ tac
QED

Theorem step_dupn_computes_minimal_domain[simp]:
  computes_minimal_domain step_dupn
Proof
  rw[step_dupn_def] \\ tac
QED

Theorem step_swapn_computes_minimal_domain[simp]:
  computes_minimal_domain step_swapn
Proof
  rw[step_swapn_def] \\ tac
QED

Theorem step_exchange_computes_minimal_domain[simp]:
  computes_minimal_domain step_exchange
Proof
  rw[step_exchange_def] \\ tac
QED

Theorem ensure_storage_in_domain_computes_minimal_domain[simp]:
  computes_minimal_domain (ensure_storage_in_domain x)
Proof
  rw[ensure_storage_in_domain_def]
  \\ irule domain_check_computes_minimal_domain
  \\ rw[]
  \\ gvs[subdomain_def, fIN_IN, IN_toSet_fINSERT, SUBSET_DEF]
  \\ rw[domain_component_equality, return_def]
  \\ rw[finite_setTheory.EXTENSION, fIN_IN]
  \\ metis_tac[]
QED

Theorem abort_create_computes_minimal_domain[simp]:
  computes_minimal_domain abort_create
Proof
  rw[abort_create_def] \\ tac
QED

Theorem charge_new_account_computes_minimal_domain[simp]:
  computes_minimal_domain (charge_new_account charged)
Proof
  rw[charge_new_account_def] \\ tac
QED
Theorem set_original_computes_minimal_domain[simp]:
  computes_minimal_domain (set_original a)
Proof
  rw[computes_minimal_domain_def, set_original_def]
  \\ gvs[CaseEq"bool", CaseEq"prod", fail_def, return_def]
  \\ gvs[execution_state_component_equality]
QED

Theorem precompiles_compute_minimal_domain[simp]:
  computes_minimal_domain precompile_sha2_256 ∧
  computes_minimal_domain precompile_ripemd_160 ∧
  computes_minimal_domain precompile_identity ∧
  computes_minimal_domain precompile_modexp ∧
  computes_minimal_domain precompile_ecadd ∧
  computes_minimal_domain precompile_ecmul ∧
  computes_minimal_domain precompile_ecpairing ∧
  computes_minimal_domain precompile_blake2f ∧
  computes_minimal_domain precompile_ecrecover ∧
  computes_minimal_domain precompile_point_eval ∧
  computes_minimal_domain precompile_bls_g1add ∧
  computes_minimal_domain precompile_bls_g1msm ∧
  computes_minimal_domain precompile_bls_g2add ∧
  computes_minimal_domain precompile_bls_g2msm ∧
  computes_minimal_domain precompile_bls_pairing ∧
  computes_minimal_domain precompile_bls_map_fp_to_g1 ∧
  computes_minimal_domain precompile_bls_map_fp2_to_g2 ∧
  computes_minimal_domain precompile_p256verify
Proof
  rw[precompile_sha2_256_def, precompile_ripemd_160_def,
     precompile_identity_def, precompile_modexp_def,
     precompile_ecadd_def, precompile_ecmul_def,
     precompile_ecpairing_def, precompile_blake2f_def,
     precompile_ecrecover_def, precompile_point_eval_def,
     precompile_bls_g1add_def, precompile_bls_g1msm_def,
     precompile_bls_g2add_def, precompile_bls_g2msm_def,
     precompile_bls_pairing_def, precompile_bls_map_fp_to_g1_def,
     precompile_bls_map_fp2_to_g2_def, precompile_p256verify_def]
  \\ tac
  \\ CASE_TAC \\ rw[]
  \\ TRY CASE_TAC \\ rw[]
  \\ tac
QED


Theorem dispatch_precompiles_computes_minimal_domain[simp]:
  computes_minimal_domain (dispatch_precompiles x)
Proof
  rw[dispatch_precompiles_def]
QED

Theorem computes_minimal_domain_proceed[simp]:
    (∀a b c d e. computes_minimal_domain (proceed_create a b c d e))
  ∧ computes_minimal_domain (proceed_call a b c d e f g h i)
Proof
  rpt conj_tac
  \\ rw[proceed_create_def, proceed_call_def] \\ tac
QED

Theorem step_call_computes_minimal_domain[simp]:
  computes_minimal_domain (step_call x)
Proof
  rw[step_call_def, UNCURRY] \\ tac
  \\ TRY CASE_TAC \\ rw[UNCURRY] \\ tac
QED

Theorem computes_minimal_domain_final_steps[simp]:
    computes_minimal_domain (step_log x)
  ∧ (∀x. computes_minimal_domain (step_return x))
  ∧ computes_minimal_domain step_self_destruct
  ∧ (∀x. computes_minimal_domain (step_sstore x))
  ∧ (∀x. computes_minimal_domain (step_create x))
Proof
  rpt conj_tac
  \\ rw[step_log_def, step_return_def, step_self_destruct_def,
        step_sstore_def, step_create_def] \\ tac
QED

Theorem step_inst_computes_minimal_domain[simp]:
  computes_minimal_domain (step_inst x)
Proof
  Cases_on`x` \\ rw[step_inst_def]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
QED

Theorem step_computes_minimal_domain[simp]:
  computes_minimal_domain step
Proof
  rw[step_def]
  \\ irule handle_computes_minimal_domain
  \\ rw[]
  >- rw[handle_step_def, reraise_def]
  \\ irule bind_computes_minimal_domain \\ rw[]
  \\ TOP_CASE_TAC \\ rw[]
  \\ irule ignore_bind_computes_minimal_domain \\ rw[]
QED

(* Domain collection mode is never left. *)
Theorem step_preserves_collect:
  (∃d. s.msdomain = Collect d) ∧ step s = (r, s') ⇒
  ∃d. s'.msdomain = Collect d
Proof
  strip_tac
  >> mp_tac (REWRITE_RULE [computes_minimal_domain_def]
       step_computes_minimal_domain)
  >> disch_then (qspecl_then [`s`,`r`,`s'`,`d`] mp_tac)
  >> simp[] >> strip_tac
  >> qpat_x_assum `∀d'. ∃d''. _` (qspec_then `d` mp_tac)
  >> simp[] >> strip_tac >> gvs[]
QED
