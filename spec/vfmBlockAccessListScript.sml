Theory vfmBlockAccessList
Ancestors
  sptree cv_std vfmRoot

Datatype:
  block_access_step =
  <| touched : access_sets
   ; beforeAccounts : evm_accounts
   ; afterAccounts : evm_accounts
   |>
End

Datatype:
  block_account_changes =
  <| slots : (num # bytes32) list spt
   ; balances : (num # num) list
   ; nonces : (num # num) list
   ; codes : (num # byte list) list
   |>
End

Definition sorted_access_keys_def:
  sorted_access_keys (keys : num fset) =
    MAP FST (toSortedAList (list_to_num_set (fset_REP keys)))
End

Definition sorted_touched_addresses_def:
  sorted_touched_addresses (addresses : address fset) =
    sorted_access_keys (fIMAGE w2n addresses)
End

Definition sorted_touched_slots_def:
  sorted_touched_slots keys =
    sorted_access_keys
      (fIMAGE (λk. case k of SK a s => w2n (word_join s a)) keys)
End

Definition record_account_changes_def:
  record_account_changes i step changes key =
  let addr = (n2w key : address) in
  let pre = lookup_account addr step.beforeAccounts in
  let post = lookup_account addr step.afterAccounts in
  let entry = case lookup key changes of
      NONE => <| slots := LN; balances := []; nonces := []; codes := [] |>
    | SOME entry => entry in
  insert key (entry with <|
    balances := if pre.balance = post.balance then entry.balances
                else (i, post.balance) :: entry.balances;
    nonces := if pre.nonce = post.nonce then entry.nonces
              else (i, post.nonce) :: entry.nonces;
    codes := if pre.code = post.code then entry.codes
             else (i, post.code) :: entry.codes
  |>) changes
End

(* A stored slot with an empty change list is a read. An implicit storage
   reset on creation can also look like a write if an old slot is read. *)
Definition record_slot_changes_def:
  record_slot_changes i step changes key =
  let addr = (n2w key : address) in
  let slot = key DIV (2 ** 160) in
  let pre = lookup_storage (n2w slot)
              (lookup_account addr step.beforeAccounts).storage in
  let post = lookup_storage (n2w slot)
               (lookup_account addr step.afterAccounts).storage in
  let owner = w2n addr in
  case lookup owner changes of NONE => changes | SOME entry =>
    let values = case lookup slot entry.slots of NONE => [] | SOME vs => vs in
    let values = if pre = post then values else (i, post) :: values in
    insert owner (entry with slots := insert slot values entry.slots) changes
End

Definition collect_block_access_step_def:
  collect_block_access_step (i, changes) step =
  let addrs = sorted_touched_addresses step.touched.addresses in
  let slots = sorted_touched_slots step.touched.storageKeys in
  (SUC i, FOLDL (record_slot_changes i step)
    (FOLDL (record_account_changes i step) changes addrs) slots)
End

Definition build_block_access_list_def:
  build_block_access_list steps =
    toSortedAList (SND (FOLDL collect_block_access_step (0, LN) steps))
End

Definition rlp_bal_changes_def:
  rlp_bal_changes encode changes =
    RLPL (MAP (λ(i, v). RLPL [rlp_number i; encode v]) (REVERSE changes))
End

Definition rlp_block_account_changes_def:
  rlp_block_account_changes (addr, entry) =
  let slots = toSortedAList entry.slots in
  let writes = FILTER (λ(_, cs). ¬NULL cs) slots in
  let reads = FILTER (λ(_, cs). NULL cs) slots in
  RLPL [
    RLPB (word_to_bytes (n2w addr : address) T);
    RLPL (MAP (λ(slot, cs). RLPL [rlp_number slot;
                      rlp_bal_changes (rlp_number o w2n) cs]) writes);
    RLPL (MAP (rlp_number o FST) reads);
    rlp_bal_changes rlp_number entry.balances;
    rlp_bal_changes rlp_number entry.nonces;
    rlp_bal_changes RLPB entry.codes
  ]
End

Definition block_access_list_invalid_def:
  block_access_list_invalid steps b ⇔
  let entries = build_block_access_list steps in
  let items = SUM (MAP (λ(_, entry). SUC (sptree$size entry.slots)) entries) in
  items > b.gasLimit DIV 2000 ∨
  word_of_bytes T (0w : bytes32)
    (Keccak_256_w64 (rlp_encode (RLPL (MAP rlp_block_account_changes entries)))) ≠
    b.blockAccessListHash
End
