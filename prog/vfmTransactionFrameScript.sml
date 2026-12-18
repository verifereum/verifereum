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
  vfmAccountDeletion vfmCodeFrame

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
