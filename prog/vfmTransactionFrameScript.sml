(* Transaction entry and settlement frame properties.
   run_create_wf_state and run_transaction_wf_accounts preserve well-formedness
   on successful runs. run_create_entry_bounds derives execution bounds from
   an initial total balance below 2^256. run_transaction_preserves_account
   lifts an invariant stable under balance/nonce changes, transient-storage
   reset and each entered call; run_transaction_preserves_installed_code preserves
   nonempty, non-delegation installed code. These are conditional execution
   invariants, not unconditional preservation of every account field. *)

(* Account invariants at transaction entry, execution and settlement. *)
Theory vfmTransactionFrame
Ancestors
  arithmetic list pair combin
  vfmState vfmContext vfmBuffer vfmConstants vfmExecution
  vfmExecutionProp vfmRunCall vfmTotalBalance vfmCalldataBound
  vfmReturndataBound vfmAccountFrame vfmSameFrame vfmStoragePredicates
  vfmAccountDeletion vfmCodeFrame vfmRunFrame
  vfmHeadGas vfmOperation vfmStaticCalls vfmStepLength vfmWfState
  vfmRunWithinFrame vfmDecreasesGas
Libs
  BasicProvers cv_transLib

Triviality initial_state_entry:
  initial_state dom static chainId ph blk accs tx = SOME s ==>
  ?ctxt accesses debited authAccesses authRefund.
    s.contexts = [(ctxt, s.rollback)] /\ s.msdomain = dom /\
    s.rollback = initial_rollback s.originalAccounts accesses /\
    pre_transaction_updates accs (base_fee_per_blob_gas blk.excessBlobGas) tx =
      SOME debited /\
    process_authorizations chainId tx.authorizationList debited
      (initial_access_sets blk.coinBase
        (callee_from_tx_to tx.from tx.nonce tx.to) tx) 0 =
      (s.originalAccounts, authAccesses, authRefund) /\
    s.txParams = initial_tx_params chainId ph blk tx authRefund /\
    (ctxt.msgParams.code, accesses) =
      code_from_tx s.originalAccounts authAccesses tx /\
    ctxt.msgParams.callee = callee_from_tx_to tx.from tx.nonce tx.to /\
    ctxt.msgParams.caller = tx.from /\ ctxt.msgParams.static = static /\
    ctxt.msgParams.value = tx.value /\
    ctxt.msgParams.data = buffer_of_list (if tx.to = NONE then [] else tx.data) /\
    ctxt.msgParams.outputTo =
      (if IS_SOME tx.to then empty_return_destination
       else Code (callee_from_tx_to tx.from tx.nonce tx.to)) /\
    ctxt.msgParams.gasLimit <= tx.gasLimit /\ tx.gasLimit <= 2 ** 24 /\
    ctxt.pc = 0 /\ ctxt.stack = [] /\ ctxt.logs = [] /\
    ctxt.returnData = [] /\ ctxt.memory = empty_buffer /\
    ctxt.jumpDest = NONE /\ ctxt.gasUsed = 0
Proof
  strip_tac >> gvs[initial_state_def, AllCaseEqs()] >>
  rpt (pairarg_tac >> gvs[]) >>
  gvs[apply_intrinsic_cost_def, AllCaseEqs(), initial_msg_params_def] >>
  `tx.gasLimit <= 2 ** 24` by
    (qpat_x_assum `pre_transaction_updates _ _ _ = SOME _` mp_tac >>
     rw[pre_transaction_updates_def, AllCaseEqs()]) >>
  Cases_on `tx.to` >> gvs[] >> metis_tac[]
QED

(* The snapshot precedes the value transfer, including on creation. *)
Theorem run_create_entry_fields:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) ==>
  ?start ctxt rb accesses debited authAccesses authRefund.
    initial_state dom static chainId ph blk accs tx = SOME start /\
    start.contexts = s.contexts /\ start.rollback = rb /\
    s.contexts = [(ctxt, rb)] /\ s.msdomain = dom /\
    rb = initial_rollback acc accesses /\
    pre_transaction_updates accs (base_fee_per_blob_gas blk.excessBlobGas) tx =
      SOME debited /\
    process_authorizations chainId tx.authorizationList debited
      (initial_access_sets blk.coinBase
        (callee_from_tx_to tx.from tx.nonce tx.to) tx) 0 =
      (acc, authAccesses, authRefund) /\
    s.txParams = initial_tx_params chainId ph blk tx authRefund /\
    (ctxt.msgParams.code, accesses) = code_from_tx acc authAccesses tx /\
    ctxt.msgParams.callee = callee_from_tx_to tx.from tx.nonce tx.to /\
    ctxt.msgParams.caller = tx.from /\ ctxt.msgParams.static = static /\
    ctxt.msgParams.value = tx.value /\
    ctxt.msgParams.data = buffer_of_list (if tx.to = NONE then [] else tx.data) /\
    ctxt.pc = 0 /\ ctxt.stack = [] /\ ctxt.logs = [] /\ ctxt.returnData = [] /\
    buffer_to_list ctxt.memory = [] /\ ctxt.jumpDest = NONE /\ ctxt.gasUsed = 0 /\
    rb.accounts = acc /\ rb.tStorage = empty_transient_storage /\ rb.toDelete = [] /\
    s.rollback.tStorage = rb.tStorage /\ s.rollback.toDelete = rb.toDelete /\
    unused_gas (MAP FST s.contexts) <= tx.gasLimit /\ tx.gasLimit <= 2 ** 24 /\
    (case tx.to of
     | SOME a =>
       ctxt.msgParams.outputTo = empty_return_destination /\
       p = (if fIN a precompile_addresses then SOME a else NONE) /\
       s.originalAccounts = acc /\
       s.rollback.accounts = transfer_value tx.from a tx.value acc
     | NONE =>
       ctxt.msgParams.outputTo = Code ctxt.msgParams.callee /\ p = NONE /\
       ctxt.msgParams.code = tx.data /\
       ~(account_already_created (lookup_account ctxt.msgParams.callee acc)) /\
       s.originalAccounts =
         update_account ctxt.msgParams.callee empty_account_state acc /\
       s.rollback.accounts = transfer_value tx.from ctxt.msgParams.callee tx.value
         (increment_nonce ctxt.msgParams.callee (clear_storage ctxt.msgParams.callee acc)))
Proof
  strip_tac >>
  Cases_on `initial_state dom static chainId ph blk accs tx` >>
  gvs[run_create_def] >>
  drule initial_state_entry >> strip_tac >>
  Cases_on `tx.to` >>
  gvs[AllCaseEqs(), initial_rollback_def, callee_from_tx_to_def, code_from_tx_def,
      unused_gas_def] >>
  metis_tac[]
QED

Theorem run_create_gas_budget:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) ==>
  LENGTH s.contexts = 1 /\ unused_gas (MAP FST s.contexts) < 2 ** 64
Proof
  strip_tac >> drule run_create_entry_fields >> strip_tac >> gvs[]
QED

Theorem run_create_wf_state:
  wf_accounts accs /\
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) ==>
  wf_accounts acc /\ wf_state s
Proof
  strip_tac >>
  drule run_create_entry_fields >> strip_tac >>
  drule_all wf_initial_state >> strip_tac >>
  gvs[wf_state_def, all_accounts_def, FRONT_DEF, stack_room_ok_def,
      gas_stack_ok_def, outputTo_consistent_stack_def, initial_rollback_def] >>
  Cases_on `tx.to` >> gvs[] >>
  irule wf_accounts_transfer_value >>
  irule wf_accounts_increment_nonce >>
  gvs[account_already_created_def, lookup_account_def, clear_storage_apply]
QED

Theorem run_create_entry_bounds:
  total_balance accs < 2 ** 256 /\
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) ==>
  balance_bounded (2 ** 256 - 1) s /\ calldata_bounded s /\
  returndata_bounded s /\ s.txParams.gasPrice < 2 ** 256 /\
  (FST (HD s.contexts)).msgParams.value < 2 ** 256 /\
  tx.value <= (lookup_account tx.from acc).balance /\
  total_balance acc <= total_balance accs
Proof
  strip_tac >>
  drule run_create_entry_fields >> strip_tac >>
  drule initial_state_total_balance >> strip_tac >>
  drule initial_state_calldata_bounded >> strip_tac >>
  drule initial_state_returndata_bounded >> strip_tac >>
  `tx.value <= (lookup_account tx.from acc).balance` by gvs[] >>
  `total_balance s.rollback.accounts = total_balance acc` by
    (Cases_on `tx.to` >> gvs[total_balance_transfer_value]) >>
  `0 < tx.gasLimit` by gvs[calldata_floor_cost_def, base_cost_def] >>
  assume_tac (Q.SPECL [`tx.from`, `acc`]
    (GEN_ALL lookup_balance_le_total_balance)) >>
  gvs[balance_bounded_one_context, calldata_bounded_def,
      memory_paid_def, returndata_bounded_def, initial_tx_params_def] >>
  irule LESS_EQ_LESS_TRANS >>
  qexists_tac `tx.gasLimit * tx.gasPrice` >>
  simp[LE_MULT_CANCEL_LBARE] >> decide_tac
QED

Triviality initial_state_contract_fields:
  initial_state dom static chainId ph blk accs tx = SOME start /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code ==>
  (lookup_account a start.rollback.accounts).code = (lookup_account a accs).code /\
  (lookup_account a start.rollback.accounts).storage = (lookup_account a accs).storage
Proof
  strip_tac >>
  drule initial_state_entry >> strip_tac >>
  drule vfmExecutionPropTheory.pre_transaction_updates_contract >>
  disch_then (qspec_then `a` strip_assume_tac) >>
  `lookup_account a start.originalAccounts = lookup_account a debited` by
    (drule vfmExecutionPropTheory.process_authorizations_contract >> simp[NULL_EQ]) >>
  gvs[initial_rollback_def]
QED

(* Nonempty installed code rules out creation at that address. *)
Theorem run_create_contract_fields:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code ==>
  (lookup_account a acc).code = (lookup_account a accs).code /\
  (lookup_account a acc).storage = (lookup_account a accs).storage /\
  (lookup_account a s.rollback.accounts).code = (lookup_account a accs).code /\
  (lookup_account a s.rollback.accounts).storage =
    (lookup_account a accs).storage /\
  ~account_empty (lookup_account a s.originalAccounts)
Proof
  strip_tac >>
  drule run_create_entry_fields >> strip_tac >>
  drule_all initial_state_contract_fields >> strip_tac >>
  gvs[initial_rollback_def] >>
  Cases_on `tx.to` >>
  gvs[transfer_value_preserves_code, transfer_value_preserves_storage,
      account_empty_def, NULL_EQ] >>
  `a <> ctxt.msgParams.callee` by
    (strip_tac >> gvs[account_already_created_def, NULL_EQ]) >>
  gvs[increment_nonce_def, update_account_def, lookup_account_def,
      APPLY_UPDATE_THM, clear_storage_apply]
QED

(* The entry frame's code agrees with installed non-delegation code. *)
Theorem run_create_contract_call:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) /\
  tx.to = SOME a /\ (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code ==>
  (lookup_account a acc).code = (lookup_account a accs).code /\
  (lookup_account a acc).storage = (lookup_account a accs).storage /\
  (lookup_account a s.rollback.accounts).code = (FST (HD s.contexts)).msgParams.code
Proof
  strip_tac >>
  drule_all run_create_contract_fields >> strip_tac >>
  drule run_create_entry_fields >> strip_tac >>
  gvs[code_from_tx_def, get_delegate_def]
QED

(* Settlement credits only balances and empties accounts in a successful
   frame's deletion queue. *)
Theorem post_transaction_accounting_lookup:
  post_transaction_accounting blk tx e acc s = (r,acc') ==>
  !a. ?balance.
    lookup_account a acc' =
    if e = NONE /\ MEM a s.rollback.toDelete then empty_account_state
    else
      (lookup_account a (if e = NONE then s.rollback.accounts else acc))
        with balance := balance
Proof
  simp[post_transaction_accounting_def] >> strip_tac >>
  rpt (pairarg_tac >> gvs[]) >>
  gen_tac >>
  Cases_on `e` >> Cases_on `MEM a s.rollback.toDelete` >>
  gvs[vfmExecutionPropTheory.lookup_account_two_credits, account_state_component_equality,
       vfmExecutionPropTheory.lookup_account_process_deletions_other,
       vfmExecutionPropTheory.lookup_account_process_deletions_deleted]
QED

Triviality wf_post_transaction_accounting:
  post_transaction_accounting blk tx e acc s = (r,acc') /\
  wf_accounts (if e = NONE then s.rollback.accounts else acc) ==>
  wf_accounts acc'
Proof
  strip_tac >> drule post_transaction_accounting_lookup >> strip_tac >>
  qmatch_asmsub_abbrev_tac `wf_accounts accounts` >>
  gvs[wf_accounts_def] >>
  gen_tac >> rename1 `wf_account_state (acc' a)` >>
  qpat_x_assum `!a. ?balance. lookup_account a acc' = _`
    (qspec_then `a` strip_assume_tac) >>
  qpat_x_assum `!x. wf_account_state (accounts x)` (qspec_then `a` assume_tac) >>
  Cases_on `e = NONE /\ MEM a s.rollback.toDelete` >>
  gvs[GSYM lookup_account_def, Abbr`accounts`, wf_account_state_def,
      empty_account_state_def]
QED

Triviality run_create_collision_accounting:
  run_create dom static chainId ph blk accs tx = SOME (INL (r,acc')) ==>
  ?start s.
    initial_state dom static chainId ph blk accs tx = SOME start /\
    post_transaction_accounting blk tx (SOME AddressCollision)
      start.rollback.accounts s = (r,acc')
Proof
  strip_tac >>
  gvs[run_create_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem run_create_collision_contract:
  run_create dom static chainId ph blk accs tx = SOME (INL (r,acc')) /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code ==>
  (lookup_account a acc').code = (lookup_account a accs).code /\
  (lookup_account a acc').storage = (lookup_account a accs).storage
Proof
  strip_tac >>
  drule run_create_collision_accounting >> strip_tac >>
  drule_all initial_state_contract_fields >> strip_tac >>
  drule post_transaction_accounting_lookup >>
  disch_then (qspec_then `a` strip_assume_tac) >> gvs[]
QED

Triviality run_create_precompile_rollback:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,SOME pre)) ==>
  (SND (handle (dispatch_precompiles pre) handle_step s)).rollback = s.rollback
Proof
  strip_tac >> drule run_create_entry_fields >> strip_tac >>
  Cases_on `tx.to` >> gvs[empty_return_destination_def, AllCaseEqs()] >>
  metis_tac[root_precompile_rollback]
QED

Theorem run_transaction_precompile_contract:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,SOME pre)) /\
  run_transaction dom static chainId ph blk accs tx = SOME (r,acc') /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code ==>
  (lookup_account a acc').code = (lookup_account a accs).code /\
  (lookup_account a acc').storage = (lookup_account a accs).storage
Proof
  strip_tac >>
  drule run_create_precompile_rollback >> strip_tac >>
  drule run_create_entry_fields >> strip_tac >>
  drule_all initial_state_contract_fields >> strip_tac >>
  gvs[run_transaction_def, AllCaseEqs(), initial_rollback_def] >>
  Cases_on `tx.to` >> gvs[] >>
  drule post_transaction_accounting_lookup >>
  disch_then (qspec_then `a` strip_assume_tac) >>
  rename1 `handle (dispatch_precompiles _) handle_step s = (INR exc, settled)` >>
  Cases_on `exc` >>
  gvs[transfer_value_preserves_code, transfer_value_preserves_storage]
QED

Theorem run_transaction_wf_accounts:
  wf_accounts accs /\
  run_transaction dom static chainId ph blk accs tx = SOME (r,acc') ==>
  wf_accounts acc'
Proof
  strip_tac >> gvs[run_transaction_def, AllCaseEqs()]
  >~ [`run_create _ _ _ _ _ _ _ = SOME (INL _)`]
  >- (
    drule run_create_collision_accounting >> strip_tac >>
    drule_all wf_initial_state >> strip_tac >>
    gvs[wf_state_def, all_accounts_def] >>
    drule wf_post_transaction_accounting >> simp[]) >>
  drule_all run_create_wf_state >> strip_tac
  >~ [`run _ = SOME _`]
  >- (
    drule_all run_preserves_wf_state >> strip_tac >>
    gvs[wf_state_def, all_accounts_def] >>
    drule wf_post_transaction_accounting >> CASE_TAC >> gvs[]) >>
  drule run_create_precompile_rollback >> strip_tac >>
  gvs[wf_state_def, all_accounts_def] >>
  drule wf_post_transaction_accounting >> CASE_TAC >> gvs[]
QED

(* The root if it runs a, or a writable call into a from another account
   while the root is running another account. *)
Definition entry_into_def:
  entry_into a s e <=>
    (FST (HD e.contexts)).msgParams.callee = a /\
    (e = s \/
     ?t u. (FST (HD s.contexts)).msgParams.callee <> a /\
           run_call_reaches s t /\ LENGTH s.contexts <= LENGTH t.contexts /\
           (FST (HD t.contexts)).msgParams.callee <> a /\
           step t = (INL u, e) /\ LENGTH t.contexts < LENGTH e.contexts /\
           ~(FST (HD e.contexts)).msgParams.static)
End

Theorem entry_into_reaches:
  entry_into a s e ==> run_call_reaches s e
Proof
  rw[entry_into_def] >> metis_tac[run_call_reaches_step, run_call_reaches_refl]
QED

Triviality run_call_history_entry:
  wf_state s /\ LENGTH s.contexts = 1 /\
  (FST (HD s.contexts)).msgParams.callee <> a /\
  (!account account' ts.
    P (account, ts) /\ foreign_account_change account account' ==>
    P (account', ts)) /\
  P (lookup_account a s.rollback.accounts, s.rollback.tStorage a) /\
  (!e res after.
    entry_into a s e /\ e <> s /\ wf_state e /\
    P (lookup_account a e.rollback.accounts, e.rollback.tStorage a) /\
    P (lookup_account a (SND (HD e.contexts)).accounts,
       (SND (HD e.contexts)).tStorage a) /\
    run_call e = SOME (res, after) ==>
    P (lookup_account a after.rollback.accounts, after.rollback.tStorage a)) /\
  run_call s = SOME (INR NONE, s') ==>
  P (lookup_account a s'.rollback.accounts, s'.rollback.tStorage a)
Proof
  strip_tac >>
  mp_tac (Q.INST [`es` |-> `s`, `es'` |-> `s'`, `a` |-> `a`,
    `P` |-> `P`, `r` |-> `INR NONE`] run_call_account_transient_frame) >>
  simp[] >> disch_then irule >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac
  >- gvs[] >>
  `2 <= LENGTH e.contexts` by decide_tac >>
  `e <> s` by (strip_tac >> gvs[]) >>
  rename1 `run_call e = SOME (res, after)` >>
  rename1 `step parent = (INL (), e)` >>
  qpat_x_assum `!e res after. entry_into _ _ _ /\ _ ==> _`
    (qspecl_then [`e`, `res`, `after`] mp_tac) >>
  simp[entry_into_def] >>
  disch_then irule >> qexists_tac `parent` >> simp[]
QED

Triviality run_transaction_success_preserves_account:
  wf_state s /\ LENGTH s.contexts = 1 /\
  post_transaction_accounting blk tx NONE acc s' = (tr, accs') /\
  run_call s = SOME (INR NONE, s') /\
  ~MEM a s'.rollback.toDelete /\
  (!account account' ts.
    P (account, ts) /\ account'.code = account.code /\
    account'.storage = account.storage ==> P (account', ts)) /\
  (!account ts. P (account, ts) ==> account.code <> []) /\
  (!account ts. P (account, ts) ==> P (account, empty_transient_storage a)) /\
  P (lookup_account a s.rollback.accounts, s.rollback.tStorage a) /\
  P (lookup_account a (SND (HD s.contexts)).accounts,
     (SND (HD s.contexts)).tStorage a) /\
  (!e res after.
    entry_into a s e /\ wf_state e /\
    (e = s ==> res = INR NONE) /\
    P (lookup_account a e.rollback.accounts, e.rollback.tStorage a) /\
    P (lookup_account a (SND (HD e.contexts)).accounts,
       (SND (HD e.contexts)).tStorage a) /\
    run_call e = SOME (res, after) ==>
    P (lookup_account a after.rollback.accounts,
       if e = s then empty_transient_storage a else after.rollback.tStorage a)) ==>
  P (lookup_account a accs', empty_transient_storage a)
Proof
  strip_tac >>
  `!account account' ts.
    P (account, ts) /\ foreign_account_change account account' ==>
    P (account', ts)` by
    (rw[foreign_account_change_def] >>
     metis_tac[account_already_created_def, NULL_EQ]) >>
  `P (lookup_account a s'.rollback.accounts, empty_transient_storage a)` by
    (Cases_on `(FST (HD s.contexts)).msgParams.callee = a`
     >- (qpat_x_assum `!e res after. entry_into _ _ _ /\ _ ==> _`
           (qspecl_then [`s`, `INR NONE`, `s'`] mp_tac) >>
         simp[entry_into_def]) >>
     `!e res after.
       entry_into a s e /\ e <> s /\ wf_state e /\
       P (lookup_account a e.rollback.accounts, e.rollback.tStorage a) /\
       P (lookup_account a (SND (HD e.contexts)).accounts,
          (SND (HD e.contexts)).tStorage a) /\ run_call e = SOME (res, after) ==>
       P (lookup_account a after.rollback.accounts, after.rollback.tStorage a)` by
       (rpt strip_tac >>
        qpat_x_assum `!e res after. entry_into _ _ _ /\ _ ==> P (_,if _ then _ else _)`
          (qspecl_then [`e`, `res`, `after`] mp_tac) >> simp[]) >>
     drule_all run_call_history_entry >> metis_tac[]) >>
  drule post_transaction_accounting_lookup >>
  disch_then (qspec_then `a` strip_assume_tac) >>
  qpat_x_assum `!account account' ts. _ ==> P (account', ts)` irule >>
  qexists_tac `lookup_account a s'.rollback.accounts` >>
  simp[foreign_account_change_def]
QED

(* Transaction settlement can change the protected account's balance and
   admission can change its nonce. Transient storage starts empty each time. *)
Theorem run_transaction_preserves_account:
  wf_accounts accs /\ total_balance accs < 2 ** 256 /\
  P (lookup_account a accs, empty_transient_storage a) /\
  (!account account' ts.
    P (account, ts) /\ account'.code = account.code /\
    account'.storage = account.storage ==> P (account', ts)) /\
  (!account ts. P (account, ts) ==> account.code <> [] /\ ~is_delegation account.code) /\
  (!account ts. P (account, ts) ==> P (account, empty_transient_storage a)) /\
  (!acc s e res after.
    run_create dom F chainId ph blk accs tx = SOME (INR (acc, s, NONE)) /\
    entry_into a s e /\ (e = s ==> res = INR NONE) /\
    P (lookup_account a e.rollback.accounts, e.rollback.tStorage a) /\
    P (lookup_account a (SND (HD e.contexts)).accounts,
       (SND (HD e.contexts)).tStorage a) /\
    run_call e = SOME (res, after) ==>
    P (lookup_account a after.rollback.accounts,
       if e = s then empty_transient_storage a else after.rollback.tStorage a)) /\
  run_transaction dom F chainId ph blk accs tx = SOME (tr, accs') ==>
  wf_accounts accs' /\ total_balance accs' < 2 ** 256 /\
  P (lookup_account a accs', empty_transient_storage a)
Proof
  strip_tac >>
  drule_all run_transaction_wf_accounts >> strip_tac >>
  drule run_transaction_total_balance >> strip_tac >>
  `total_balance accs' < 2 ** 256` by metis_tac[LESS_EQ_LESS_TRANS] >>
  `(lookup_account a accs).code <> [] /\ ~is_delegation (lookup_account a accs).code` by
    metis_tac[] >>
  simp[] >>
  Cases_on `run_create dom F chainId ph blk accs tx`
  >- fs[run_transaction_def] >>
  rename1 `run_create _ _ _ _ _ _ _ = SOME created` >>
  Cases_on `created`
  >- (rename1 `run_create _ _ _ _ _ _ _ = SOME (INL collision)` >>
      PairCases_on `collision` >> gvs[run_transaction_def] >>
      drule_all run_create_collision_contract >> metis_tac[]) >>
  rename1 `run_create _ _ _ _ _ _ _ = SOME (INR entry)` >>
  PairCases_on `entry` >>
  rename1 `run_create _ _ _ _ _ _ _ = SOME (INR (acc,s,p))` >>
  Cases_on `p`
  >- suspend "evm_frame" >>
  drule_all run_transaction_precompile_contract >> metis_tac[]
QED

Resume run_transaction_preserves_account[evm_frame]:
  fs[] >>
  drule run_create_entry_fields >> strip_tac >>
  drule_all run_create_contract_fields >> strip_tac >>
  drule_all run_create_wf_state >> strip_tac >>
  `LENGTH s.contexts = 1` by simp[] >>
  `P (lookup_account a acc, empty_transient_storage a)` by
    (qpat_assum `!account account' ts. P (account,ts) /\ _ ==> P (account',ts)`
       (qspecl_then [`lookup_account a accs`, `lookup_account a acc`,
                     `empty_transient_storage a`] mp_tac) >> simp[]) >>
  `?exc after. run_call s = SOME (INR exc, after) /\
     post_transaction_accounting blk tx exc acc after = (tr, accs')` by
    (qpat_x_assum `run_transaction _ _ _ _ _ _ _ = _` mp_tac >>
     `run s = run_call s` by metis_tac[run_call_eq_run_single_context] >>
     Cases_on `run_call s` >- simp[run_transaction_def] >>
     simp[run_transaction_def] >>
     rename1 `run_call s = SOME frame_result` >>
     PairCases_on `frame_result` >>
     rename1 `run_call s = SOME (outcome, final_state)` >>
     Cases_on `outcome` >> simp[]) >>
  Cases_on `exc`
  >- suspend "evm_success" >>
  drule post_transaction_accounting_lookup >>
  disch_then (qspec_then `a` strip_assume_tac) >> fs[] >>
  qpat_x_assum `!account account' ts. P (account,ts) /\ _ ==> P (account',ts)` irule >>
  qexists_tac `lookup_account a acc` >> simp[]
QED

Resume run_transaction_preserves_account[evm_success]:
  fs[] >>
  `~MEM a after.rollback.toDelete` by
    (strip_tac >> drule_all run_call_to_delete >>
     fs[NULL_EQ]) >>
  `P (lookup_account a s.rollback.accounts, empty_transient_storage a)` by
    (qpat_assum `!account account' ts. P (account,ts) /\ _ ==> P (account',ts)`
       (qspecl_then [`lookup_account a accs`, `lookup_account a s.rollback.accounts`,
                     `empty_transient_storage a`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`s` |-> `s`, `s'` |-> `after`, `blk` |-> `blk`,
    `tx` |-> `tx`, `a` |-> `a`, `acc` |-> `acc`, `tr` |-> `tr`,
    `accs'` |-> `accs'`, `P` |-> `P`] run_transaction_success_preserves_account) >>
  simp[] >>
  metis_tac[]
QED

Finalise run_transaction_preserves_account

Triviality run_create_excludes_installed_code_destination:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code ==>
  (FST (HD s.contexts)).msgParams.outputTo <> Code a
Proof
  strip_tac >>
  drule_all run_create_contract_fields >> strip_tac >>
  drule run_create_entry_fields >> strip_tac >>
  Cases_on `tx.to` >>
  gvs[empty_return_destination_def, account_already_created_def, NULL_EQ] >>
  strip_tac >> gvs[]
QED

Triviality run_transaction_frame_code:
  wf_accounts accs /\ (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code /\
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,NONE)) /\
  run_call s = SOME (INR exc,after) /\
  post_transaction_accounting blk tx exc acc after = (r,accs') ==>
  (lookup_account a accs').code = (lookup_account a accs).code
Proof
  strip_tac >>
  drule_all run_create_excludes_installed_code_destination >> strip_tac >>
  drule_all run_create_contract_fields >> strip_tac >>
  drule_all run_create_wf_state >> strip_tac >>
  drule run_create_entry_fields >> strip_tac >>
  `LENGTH s.contexts = 1` by simp[] >>
  `~MEM a after.rollback.toDelete` by
    (strip_tac >> drule_all run_call_to_delete >> fs[NULL_EQ]) >>
  `(lookup_account a s.rollback.accounts).code <> []` by fs[] >>
  drule_all run_call_preserves_installed_code >> strip_tac >>
  drule post_transaction_accounting_lookup >>
  disch_then (qspec_then `a` strip_assume_tac) >>
  Cases_on `exc` >> fs[]
QED

Theorem run_transaction_preserves_installed_code:
  wf_accounts accs /\ (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code /\
  run_transaction dom static chainId ph blk accs tx = SOME (r,accs') ==>
  (lookup_account a accs').code = (lookup_account a accs).code
Proof
  strip_tac >>
  Cases_on `run_create dom static chainId ph blk accs tx`
  >- fs[run_transaction_def] >>
  rename1 `run_create _ _ _ _ _ _ _ = SOME created` >>
  Cases_on `created`
  >- (rename1 `run_create _ _ _ _ _ _ _ = SOME (INL collision)` >>
      PairCases_on `collision` >> gvs[run_transaction_def] >>
      drule_all run_create_collision_contract >> simp[]) >>
  rename1 `run_create _ _ _ _ _ _ _ = SOME (INR entry)` >>
  PairCases_on `entry` >>
  rename1 `run_create _ _ _ _ _ _ _ = SOME (INR (acc,s,p))` >>
  Cases_on `p`
  >- (drule run_create_gas_budget >> strip_tac >>
      `run s = run_call s` by simp[run_call_eq_run_single_context] >>
      gvs[run_transaction_def, AllCaseEqs()] >>
      drule_all run_transaction_frame_code >> simp[]) >>
  drule_all run_transaction_precompile_contract >> simp[]
QED

Theorem call_forwarding_contracts:
  call_gas value requested available memory other = (charged,supplied) ∧
  memory + charged ≤ available ∧
  warm_access_cost + (if value = 0 then 0 else call_value_cost) ≤ other ⇒
  64 * supplied ≤ 63 * available
Proof
  strip_tac >>
  qpat_x_assum `call_gas _ _ _ _ _ = _` mp_tac >>
  rw[call_gas_def, LET_THM] >>
  `memory + other ≤ available` by decide_tac >>
  qabbrev_tac `left = available - memory - other` >>
  `left + memory + other = available` by (fs[Abbr `left`] >> decide_tac) >>
  fs[warm_access_cost_def, call_value_cost_def, call_stipend_def, MIN_DEF] >>
  Cases_on `(value:num) = 0` >> gvs[] >>
  IF_CASES_TAC >> gvs[] >>
  assume_tac (Q.SPEC `left` (MATCH_MP (Q.SPEC `64` DIVISION) (DECIDE “0 < 64n”))) >>
  decide_tac
QED

Theorem create_forwarding_contracts:
  remaining + create_cost ≤ available ∧ supplied = remaining - remaining DIV 64 ⇒
  64 * supplied ≤ 63 * available
Proof
  strip_tac >>
  fs[create_cost_def] >>
  assume_tac (Q.SPEC `remaining` (MATCH_MP (Q.SPEC `64` DIVISION) (DECIDE “0 < 64n”))) >>
  decide_tac
QED

Theorem depth_guard_below_warm_call_cost:
  64 ** 1024 * gas ≤ 63 ** 1024 * 2 ** 24 ⇒ gas < warm_access_cost
Proof
  strip_tac >> CCONTR_TAC >>
  `100 ≤ gas` by
    (qpat_x_assum `¬(gas < warm_access_cost)` mp_tac >>
     pure_rewrite_tac[warm_access_cost_def, NOT_LESS] >> disch_then ACCEPT_TAC) >>
  `64 ** 1024 * 100 ≤ 64 ** 1024 * gas` by
    (pure_rewrite_tac[LE_MULT_LCANCEL] >> disj2_tac >> first_assum ACCEPT_TAC) >>
  `63n ** 1024 * 2 ** 24 < 64 ** 1024 * 100` by CONV_TAC cv_eval >>
  metis_tac[LESS_LESS_EQ_TRANS, LESS_EQ_LESS_TRANS, prim_recTheory.LESS_REFL]
QED

Theorem consume_gas_fits[local]:
  s.contexts ≠ [] ∧ consume_gas charge s = (INL (),t) ⇒
  charge ≤ (FST (HD s.contexts)).msgParams.gasLimit -
           (FST (HD s.contexts)).gasUsed
Proof
  rw[consume_gas_def, bind_def, ignore_bind_def, get_current_context_def,
     return_def, fail_def, assert_def, set_current_context_def, AllCaseEqs()] >>
  decide_tac
QED

Theorem gas_left_value[local]:
  get_gas_left s = (INL gas,t) ⇒
  t = s ∧ gas = (FST (HD s.contexts)).msgParams.gasLimit -
                 (FST (HD s.contexts)).gasUsed
Proof
  rw[get_gas_left_def, bind_def, get_current_context_def, return_def,
     fail_def, AllCaseEqs()]
QED

Theorem proceed_call_gas_limit[local]:
  s.contexts ≠ [] ∧ proceed_call op sender a v off len code gas dst s = (INL (),t) ⇒
  (FST (HD t.contexts)).msgParams.gasLimit = gas
Proof
  strip_tac >> drule_all proceed_call_inl_nonprecompile >> strip_tac >>
  Cases_on `op ≠ CallCode ∧ 0 < v` >>
  gvs[proceed_call_def, bind_def, ignore_bind_def, get_rollback_def,
      read_memory_def, get_current_context_def, get_caller_def, get_value_def,
      get_static_def, push_context_def, update_accounts_def, return_def, fail_def,
      initial_context_def, initial_msg_params_def, AllCaseEqs()]
QED

Theorem proceed_create_gas_limit[local]:
  s.contexts ≠ [] ∧ proceed_create sender a v code gas s = (INL (),t) ⇒
  (FST (HD t.contexts)).msgParams.gasLimit = gas
Proof
  rw[proceed_create_def, bind_def, ignore_bind_def, get_rollback_def,
     get_original_def, set_original_def, update_accounts_def, push_context_def,
     return_def, fail_def, initial_context_def, initial_msg_params_def, AllCaseEqs()] >>
  gvs[]
QED

Theorem growing_bind_gas_prefix[local]:
  preserves_same_frame f ∧ preserves_head_gas_mono f ∧
  bind f k s = (r,t) ∧ s.contexts ≠ [] ∧ LENGTH s.contexts < LENGTH t.contexts ⇒
  ∃x m. f s = (INL x,m) ∧ k x m = (r,t) ∧ m.contexts ≠ [] ∧
    LENGTH m.contexts = LENGTH s.contexts ∧
    (FST (HD m.contexts)).msgParams.gasLimit =
      (FST (HD s.contexts)).msgParams.gasLimit ∧
    (FST (HD s.contexts)).gasUsed ≤ (FST (HD m.contexts)).gasUsed
Proof
  strip_tac >>
  drule_all (REWRITE_RULE[GREATER_DEF] bind_psf_phgm_grows_extract) >>
  strip_tac >> rename1 `f s = (INL result,mid)` >>
  qexistsl_tac [`result`, `mid`] >>
  fs[same_frame_rel_def] >>
  Cases_on `mid.contexts` >> gvs[]
QED

Theorem forwarding_delegate_code[local,simp]:
  preserves_same_frame
    (case get_delegate code of
     | NONE => return (code,0)
     | SOME delegate => do cost <- access_address delegate;
         return ((lookup_account delegate accounts).code,cost) od) ∧
  preserves_head_gas_mono
    (case get_delegate code of
     | NONE => return (code,0)
     | SOME delegate => do cost <- access_address delegate;
         return ((lookup_account delegate accounts).code,cost) od)
Proof
  Cases_on `get_delegate code` >> simp[] >>
  irule preserves_head_gas_mono_bind >> simp[]
QED

val peel_gas_prefix =
  drule_at (Pat `bind _ _ _ = _`) growing_bind_gas_prefix >>
  simp[] >>
  qpat_x_assum `bind _ _ _ = _` kall_tac >>
  strip_tac >> gvs[];

Theorem step_call_forwarding_bound[local]:
  s.contexts ≠ [] ∧ step_call op s = (INL (),t) ∧ LENGTH s.contexts < LENGTH t.contexts ⇒
  64 * (FST (HD t.contexts)).msgParams.gasLimit ≤
  63 * (FST (HD s.contexts)).msgParams.gasLimit
Proof
  simp[step_call_def] >> strip_tac >>
  peel_gas_prefix >> pairarg_tac >> gvs[] >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  peel_gas_prefix >> pairarg_tac >> gvs[] >>
  peel_gas_prefix >>
  drule gas_left_value >> strip_tac >> gvs[] >>
  pairarg_tac >> gvs[ignore_bind_def] >>
  peel_gas_prefix >>
  rename1 `consume_gas _ chargeState = (INL (),_)` >>
  drule_all consume_gas_fits >> strip_tac >>
  `64 * stipend ≤ 63 * (FST (HD chargeState.contexts)).msgParams.gasLimit` by
    (irule LESS_EQ_TRANS >>
     qexists_tac `63 * ((FST (HD chargeState.contexts)).msgParams.gasLimit -
                         (FST (HD chargeState.contexts)).gasUsed)` >>
     reverse conj_tac >- simp[] >>
     qpat_x_assum `call_gas _ _ _ _ _ = _` (mp_tac o MATCH_MP
       (REWRITE_RULE[GSYM AND_IMP_INTRO] call_forwarding_contracts)) >>
     simp[] >>
     drule access_address_min_cost >>
     qmatch_goalsub_abbrev_tac `if 0 < callValue then call_value_cost else 0` >>
     qmatch_goalsub_abbrev_tac `if newAccount then new_account_cost else 0` >>
     Cases_on `callValue = 0` >> Cases_on `newAccount` >> simp[] >> decide_tac) >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  gvs[COND_RATOR] >>
  qmatch_asmsub_abbrev_tac `(if insufficient then _ else _) = _` >>
  Cases_on `insufficient` >> gvs[]
  >- (`preserves_same_frame (abort_call_value stipend)` by simp[] >>
      drule_then drule psf_imp_length_contexts_preserved >> simp[]) >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  gvs[COND_RATOR] >>
  qmatch_asmsub_abbrev_tac `(if excessiveDepth then _ else _) = _` >>
  Cases_on `excessiveDepth` >> gvs[]
  >- (qpat_x_assum `abort_unuse _ _ = _` mp_tac >>
      simp[GSYM PULL_EXISTS, abort_unuse_def, ignore_bind_def] >>
      strip_tac >> imp_res_tac psf_imp_length_contexts_preserved >> gvs[]) >>
  drule_all proceed_call_gas_limit >> simp[]
QED

Theorem static_create_charge[local]:
  create_cost ≤ static_gas (if two then Create2 else Create)
Proof
  Cases_on `two` >> simp[static_gas_def, create_cost_def]
QED

Theorem step_create_forwarding_bound[local]:
  s.contexts ≠ [] ∧ step_create two s = (INL (),t) ∧ LENGTH s.contexts < LENGTH t.contexts ⇒
  64 * (FST (HD t.contexts)).msgParams.gasLimit ≤
  63 * (FST (HD s.contexts)).msgParams.gasLimit
Proof
  simp[step_create_def, ignore_bind_def] >> strip_tac >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  qmatch_asmsub_abbrev_tac `consume_gas charge _ = _` >>
  rename1 `consume_gas charge beforeCharge = (INL (),afterCharge)` >>
  `create_cost ≤ charge` by
    (fs[Abbr `charge`] >>
     assume_tac (Q.SPEC `two` (Q.GEN `two` static_create_charge)) >>
     decide_tac) >>
  `create_cost ≤ (FST (HD afterCharge.contexts)).gasUsed` by
    (drule_all consume_gas_head_gas_ge >> decide_tac) >>
  `create_cost ≤ (FST (HD s.contexts)).msgParams.gasLimit` by
    (drule_all consume_gas_fits >> decide_tac) >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  rename1 `get_gas_left beforeForward = (INL remaining,_)` >>
  `create_cost ≤ (FST (HD beforeForward.contexts)).gasUsed` by
    metis_tac[LESS_EQ_TRANS] >>
  drule gas_left_value >> strip_tac >> gvs[] >>
  `64 * ((FST (HD beforeForward.contexts)).msgParams.gasLimit -
          (FST (HD beforeForward.contexts)).gasUsed -
          ((FST (HD beforeForward.contexts)).msgParams.gasLimit -
           (FST (HD beforeForward.contexts)).gasUsed) DIV 64) ≤
     63 * (FST (HD s.contexts)).msgParams.gasLimit` by
    (irule create_forwarding_contracts >>
     qexists_tac `(FST (HD s.contexts)).msgParams.gasLimit -
                  (FST (HD beforeForward.contexts)).gasUsed` >>
     simp[] >> decide_tac) >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  gvs[COND_RATOR] >>
  qmatch_asmsub_abbrev_tac `(if rejected then _ else _) = _` >>
  Cases_on `rejected` >>
  qpat_x_assum `(if rejected then _ else _) = _` mp_tac >> simp[] >> strip_tac
  >- (qmatch_asmsub_abbrev_tac `abort_unuse cappedGas _ = _` >>
      `preserves_same_frame (abort_unuse cappedGas)` by simp[] >>
      drule_then drule psf_imp_length_contexts_preserved >> simp[]) >>
  peel_gas_prefix >>
  peel_gas_prefix >>
  gvs[COND_RATOR] >>
  qmatch_asmsub_abbrev_tac `(if collides then _ else _) = _` >>
  Cases_on `collides` >> gvs[]
  >- (drule_at (Pat `abort_create_exists _ _ = _`)
        (REWRITE_RULE[length_preserves_def] length_preserves_abort_create_exists) >> simp[]) >>
  drule_all proceed_create_gas_limit >> simp[]
QED

(* The active frame is first. A suspended frame keeps its original limit
   after settlement updates its gas used. *)
Definition frame_gas_chain_def:
  frame_gas_chain ([]:num list) = F ∧
  frame_gas_chain [gas] = (gas ≤ 2 ** 24) ∧
  frame_gas_chain (child::parent::tail) =
    (64 * child ≤ 63 * parent ∧ frame_gas_chain (parent::tail))
End

Definition frame_gas_limits_def:
  frame_gas_limits s =
    MAP (λ(c:context). c.msgParams.gasLimit) (MAP FST s.contexts)
End

Theorem step_preserves_frame_gas_chain[local]:
  wf_state s ∧ frame_gas_chain (frame_gas_limits s) ∧ step s = (r,t) ⇒
  frame_gas_chain (frame_gas_limits t)
Proof
  strip_tac >>
  `s.contexts ≠ [] ∧ outputTo_consistent_stack s ∧
    EVERY (wf_context o FST) s.contexts` by fs[wf_state_def] >>
  Cases_on `LENGTH s.contexts < LENGTH t.contexts`
  >- (
    `64 * (FST (HD t.contexts)).msgParams.gasLimit ≤
       63 * (FST (HD s.contexts)).msgParams.gasLimit` by
      (drule_all step_grow_dispatch >> strip_tac >>
       metis_tac[step_call_forwarding_bound, step_create_forwarding_bound]) >>
    drule_all (REWRITE_RULE[GREATER_DEF] step_push_structure) >>
    strip_tac >>
    Cases_on `s.contexts` >> Cases_on `t.contexts` >> gvs[] >>
    rename1 `t.contexts = child::saved` >>
    Cases_on `saved` >> gvs[GREATER_EQ, frame_gas_limits_def, frame_gas_chain_def]) >>
  Cases_on `LENGTH t.contexts < LENGTH s.contexts`
  >- (drule_all step_pop_structure >> strip_tac >>
      Cases_on `s.contexts` >>
      gvs[frame_gas_limits_def, frame_gas_chain_def]) >>
  `LENGTH t.contexts = LENGTH s.contexts` by decide_tac >>
  `outputTo_consistent s` by metis_tac[outputTo_consistent_stack_imp_consistent] >>
  drule_all step_same_frame >> strip_tac >>
  Cases_on `s.contexts` >> Cases_on `t.contexts` >>
  gvs[same_frame_rel_def, frame_gas_limits_def]
QED

Theorem frame_gas_weighted_push[local]:
  64 * (child:num) ≤ 63 * parent ∧
  64 ** depth * parent ≤ 63 ** depth * cap ⇒
  64 ** SUC depth * child ≤ 63 ** SUC depth * cap
Proof
  strip_tac >>
  `64 ** SUC depth * child = 64 ** depth * (64 * child) ∧
    63 ** SUC depth * cap = 63 * (63 ** depth * cap) ∧
    64 ** depth * (63 * parent) = 63 * (64 ** depth * parent)` by
    (ONCE_REWRITE_TAC [EXP] >> rpt conj_tac >>
     metis_tac[MULT_ASSOC, MULT_COMM]) >>
  ONCE_ASM_REWRITE_TAC [] >>
  irule LESS_EQ_TRANS >>
  qexists_tac `64 ** depth * (63 * parent)` >>
  conj_tac >- (PURE_REWRITE_TAC [LE_MULT_LCANCEL] >> simp[]) >>
  ONCE_ASM_REWRITE_TAC [] >>
  PURE_REWRITE_TAC [LE_MULT_LCANCEL] >> simp[]
QED

Theorem frame_gas_chain_weighted[local]:
  frame_gas_chain limits ⇒
  64 ** (LENGTH limits - 1) * HD limits ≤ 63 ** (LENGTH limits - 1) * 2 ** 24
Proof
  Induct_on `limits` >- simp[frame_gas_chain_def] >>
  Cases_on `limits` >- simp[frame_gas_chain_def] >>
  full_simp_tac bool_ss [frame_gas_chain_def, LENGTH, HD, SUC_SUB1] >>
  rpt strip_tac >>
  rename1 `64 * child ≤ 63 * parent` >>
  irule frame_gas_weighted_push >>
  qexists_tac `parent` >> simp[]
QED

Theorem transaction_reached_frame_gas_chain:
  wf_accounts accounts ∧
  run_create dom static chainId ph blk accounts tx = SOME (INR (acc,root,NONE)) ∧
  run_call_reaches root entry ⇒
  64 ** (LENGTH entry.contexts - 1) *
    (FST (HD entry.contexts)).msgParams.gasLimit ≤
  63 ** (LENGTH entry.contexts - 1) * 2 ** 24
Proof
  strip_tac >>
  drule_all run_create_wf_state >> strip_tac >>
  drule run_create_entry_fields >> strip_tac >>
  `frame_gas_chain (frame_gas_limits root)` by
    (gvs[frame_gas_limits_def, frame_gas_chain_def, unused_gas_def] >>
     decide_tac) >>
  `wf_state entry ∧ frame_gas_chain (frame_gas_limits entry)` by
    (irule (BETA_RULE (Q.INST
       [`Q` |-> `λs. wf_state s ∧ frame_gas_chain (frame_gas_limits s)`]
       run_call_reaches_inv)) >>
     qexists_tac `root` >>
     simp[] >>
     rpt strip_tac
     >- (drule step_preserves_wf_state >> simp[]) >>
     irule step_preserves_frame_gas_chain >>
     qexistsl_tac [`INL u`, `s`] >> simp[frame_gas_limits_def]) >>
  drule frame_gas_chain_weighted >>
  Cases_on `entry.contexts` >> gvs[wf_state_def, frame_gas_limits_def]
QED

(* A frame above the allowed depth has less gas than the cheapest CALL
   charge and hence less than the CREATE charge as well. *)
Theorem transaction_reached_depth_guard:
  wf_accounts accounts ∧
  run_create dom static chainId ph blk accounts tx = SOME (INR (acc,root,NONE)) ∧
  run_call_reaches root entry ⇒
  LENGTH entry.contexts ≤ 1024 ∨
  (FST (HD entry.contexts)).msgParams.gasLimit < warm_access_cost
Proof
  strip_tac >>
  drule_all transaction_reached_frame_gas_chain >> strip_tac >>
  drule_all run_create_wf_state >> strip_tac >>
  drule_all run_call_reaches_wf_state >> strip_tac >>
  Cases_on `LENGTH entry.contexts ≤ 1024` >> simp[] >>
  `LENGTH entry.contexts = 1025` by gvs[wf_state_def, context_limit_def] >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th, DECIDE “1025 - 1 = 1024n”])) >>
  drule depth_guard_below_warm_call_cost >> simp[]
QED

Theorem wf_state_isolate_context[local]:
  wf_state s ⇒
  wf_state (s with contexts := [HD s.contexts])
Proof
  Cases_on `s.contexts` >>
  simp[wf_state_def, all_accounts_def, stack_room_ok_def, gas_stack_ok_def,
       outputTo_consistent_stack_def, FRONT_DEF]
QED

Theorem run_frame_transaction_erase_callers:
  wf_accounts accounts ∧
  run_create dom static chainId ph blk accounts tx = SOME (INR (acc,root,NONE)) ∧
  run_call_reaches root entry ∧
  isolated = entry with contexts := [HD entry.contexts] ∧
  run_frame isolated = SOME (INR err,short) ∧ ¬vfm_abort err ⇒
  run_frame entry =
    SOME (INR err,short with contexts := short.contexts ++ TL entry.contexts)
Proof
  strip_tac >>
  drule_all run_create_wf_state >> strip_tac >>
  drule_all run_call_reaches_wf_state >> strip_tac >>
  drule run_create_entry_fields >> strip_tac >>
  `wf_state isolated` by simp[wf_state_isolate_context] >>
  `entry = isolated with contexts := isolated.contexts ++ TL entry.contexts` by
    (Cases_on `entry.contexts` >> gvs[wf_state_def, execution_state_component_equality]) >>
  qpat_x_assum `isolated = _` kall_tac >>
  mp_tac (BETA_RULE (Q.INST
    [`P` |-> `run_call_reaches root`, `s` |-> `isolated`,
     `r` |-> `INR err`, `t` |-> `short`, `tail` |-> `TL entry.contexts`]
    run_frame_append_callers)) >>
  qpat_x_assum `entry = _` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  simp[] >>
  disch_then irule >>
  conj_tac
  >- (rpt strip_tac >>
      drule_all run_call_reaches_wf_state >> strip_tac >>
      irule run_call_reaches_step >> qexistsl_tac [`a`, `()`] >>
      Cases_on `a.contexts` >> fs[wf_state_def]) >>
  metis_tac[transaction_reached_depth_guard]
QED

Theorem handle_exception_normalize[local]:
  s.contexts = (c,rb)::rest ⇒
  handle_exception e s =
    if e = NONE ∨ e = SOME Reverted then handle_ex_helper e s
    else if c.gasUsed ≤ c.msgParams.gasLimit then
      handle_ex_helper e
        (s with contexts :=
          (c with <|gasUsed := c.msgParams.gasLimit; returnData := []|>,rb)::rest)
    else (INR (SOME OutOfGas),s)
Proof
  strip_tac >>
  `c.gasUsed + (c.msgParams.gasLimit - c.gasUsed) =
    MAX c.gasUsed c.msgParams.gasLimit` by (simp[MAX_DEF] >> decide_tac) >>
  Cases_on `e = NONE` >> Cases_on `e = SOME Reverted` >>
  Cases_on `c.gasUsed ≤ c.msgParams.gasLimit` >>
  gvs[handle_exception_decomp, LET_THM, get_gas_left_def, consume_gas_def,
      set_return_data_def, get_current_context_def, set_current_context_def,
      bind_def, ignore_bind_def, assert_def, return_def, fail_def,
      MAX_DEF, context_component_equality]
QED

Theorem handle_exception_normalize_extended[local]:
  handle_exception e (s with contexts := (c,rb)::rest) =
    if e = NONE ∨ e = SOME Reverted then
      handle_ex_helper e (s with contexts := (c,rb)::rest)
    else if c.gasUsed ≤ c.msgParams.gasLimit then
      handle_ex_helper e
        (s with contexts :=
          (c with <|gasUsed := c.msgParams.gasLimit; returnData := []|>,rb)::rest)
    else (INR (SOME OutOfGas),s with contexts := (c,rb)::rest)
Proof
  mp_tac (Q.INST [`s` |-> `s with contexts := (c,rb)::rest`]
    handle_exception_normalize) >> simp[]
QED

(* The normalized end state already contains the gas and return data that
   exception settlement would set. *)
Theorem handle_exception_attach_callers[local]:
  LENGTH s.contexts = 1 ∧ handle_exception e s = (INR err,t) ⇒
  handle_exception e (s with contexts := s.contexts ++ tail) =
  handle_exception err (t with contexts := t.contexts ++ tail)
Proof
  Cases_on `s.contexts` >> simp[] >>
  rename1 `s.contexts = head::rest` >> Cases_on `rest` >> simp[] >>
  PairCases_on `head` >>
  rename1 `s.contexts = [(ctxt,rb)]` >>
  drule (Q.SPEC `e` (Q.GEN `e` handle_exception_normalize)) >>
  disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[handle_ex_helper_def, bind_def, get_num_contexts_def, return_def, reraise_def] >>
  Cases_on `e = NONE` >> Cases_on `e = SOME Reverted` >>
  Cases_on `ctxt.gasUsed ≤ ctxt.msgParams.gasLimit` >>
  strip_tac >> gvs[] >>
  simp[handle_exception_normalize_extended, context_component_equality]
QED

(* A singleton SPEC that supplies a non-abort run feeds the same
   caller settlement, including when the frame entered in static mode. *)
Theorem run_call_transaction_from_single_context:
  wf_accounts accounts ∧
  run_create dom static chainId ph blk accounts tx = SOME (INR (acc,root,NONE)) ∧
  run_call_reaches root entry ∧
  isolated = entry with contexts := [HD entry.contexts] ∧
  run isolated = SOME (INR err,short) ∧ ¬vfm_abort err ⇒
  run_call entry =
    SOME (handle_exception err
      (short with contexts := short.contexts ++ TL entry.contexts))
Proof
  strip_tac >>
  drule_all run_create_wf_state >> strip_tac >>
  drule_all run_call_reaches_wf_state >> strip_tac >>
  `wf_state isolated ∧ LENGTH isolated.contexts = 1` by simp[wf_state_isolate_context] >>
  qspecl_then [`isolated`] strip_assume_tac (GEN_ALL run_frame_terminates) >>
  rename1 `run_frame isolated = SOME (INR exit,unsettled)` >>
  `¬vfm_abort exit` by
    (strip_tac >> drule_all run_frame_abort_run >> simp[] >> strip_tac >> gvs[]) >>
  `LENGTH unsettled.contexts = 1` by (drule_all run_frame_length >> simp[]) >>
  drule_all run_frame_call >>
  simp[run_call_eq_run_single_context] >> strip_tac >>
  drule_all run_frame_transaction_erase_callers >> strip_tac >>
  `run_call entry = SOME (handle_exception exit
      (unsettled with contexts := unsettled.contexts ++ TL entry.contexts))` by
    (irule run_frame_call >> simp[]) >>
  qpat_x_assum `(INR err,short) = _` (assume_tac o SYM) >>
  drule_all handle_exception_attach_callers >> simp[]
QED
