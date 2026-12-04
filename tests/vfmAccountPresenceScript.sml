Theory vfmAccountPresence
Ancestors byte vfmAuthorizationTransaction vfmRoot vfmState
Libs cv_transLib wordsLib vfmTestDefLib

(* Main results: fixture loading and trie roots distinguish absence from an
   explicitly listed all-default account; account RLP ignores the marker;
   actual signed transaction execution agrees with the complete loaded poststate.
   Authorization refunds deliberately retain the account_empty predicate here. *)
val () = cv_auto_trans account_exists_def;

val presence_header : vfmTestDefLib.block_header = {
  parentHash = "0", uncleHash = "0", coinbase = "0", stateRoot = "0",
  transactionsTrie = "0", receiptTrie = "0", bloom = "0", difficulty = "0",
  number = "0", gasLimit = "0x100000", gasUsed = "0", timestamp = "0",
  extraData = "", mixHash = "0", nonce = "0", hash = "0", baseFeePerGas = "0",
  withdrawalsRoot = "0", blobGasUsed = "0", excessBlobGas = "0",
  parentBeaconBlockRoot = "0", requestsHash = "0"
};
val presence_default : vfmTestDefLib.account = {
  balance = "0", nonce = "0", code = "", storage = []
};
fun presence_fixture n pre post = vfmTestDefLib.define_test "presence" n {
  name = "account presence", pre = pre, post = post, genesisRLP = "",
  genesisBlockHeader = presence_header, blocks = [], lastblockhash = "0",
  config = {network = "Osaka", blobSchedule = NONE}
};
val _ = presence_fixture 0 [] [];
val _ = presence_fixture 1 [("0x200", presence_default)] [];
val _ = presence_fixture 2 [("0x200", {
  balance = "0x11", nonce = "0", code = "", storage = []})] [];
val _ = presence_fixture 3 [("0x200", {
  balance = "0", nonce = "0", code = "", storage = [{key = "0", value = "1"}]})] [];
val _ = presence_fixture 4
  [("0x7e5f4552091a69125d5dfcb7b8c2659029395bdf", {
    balance = "0xf4240", nonce = "0", code = "", storage = []})]
  [("0x7e5f4552091a69125d5dfcb7b8c2659029395bdf", {
    balance = "0xddae0", nonce = "1", code = "", storage = []}),
   ("0x2b5ad5c4795c026514f8317c7a215e218dccd6cf", {
    balance = "0", nonce = "1",
    code = "0xef0100" ^ String.implode (List.tabulate (36, fn _ => #"0")) ^ "0200",
    storage = []}),
   ("0x300", {balance = "0xb3b0", nonce = "0", code = "", storage = []})];

Theorem presence_fixture_loader:
  lookup_account 0x200w test_presence_0_pre_state = empty_account_state ∧
  lookup_account 0x200w test_presence_1_pre_state =
    (empty_account_state with present := T) ∧
  lookup_account 0x200w test_presence_2_pre_state =
    (empty_account_state with <| balance := 17; present := T |>) ∧
  lookup_account 0x200w test_presence_3_pre_state =
    (empty_account_state with <|
      storage := update_storage 0w 1w empty_storage; present := T |>)
Proof
  CONV_TAC cv_eval
QED

Theorem presence_and_account_empty_are_distinct:
  ¬account_exists empty_account_state ∧
  account_exists (empty_account_state with present := T) ∧
  account_empty (empty_account_state with present := T) ∧
  account_exists (empty_account_state with balance := 17) ∧
  account_exists (empty_account_state with nonce := 1) ∧
  account_exists (empty_account_state with code := [0w]) ∧
  account_exists (empty_account_state with storage := update_storage 0w 1w empty_storage)
Proof
  CONV_TAC cv_eval
QED

Theorem presence_fixture_roots:
  state_root test_presence_0_pre_state ≠ state_root test_presence_1_pre_state ∧
  state_root test_presence_0_pre_state ≠ state_root test_presence_2_pre_state ∧
  state_root test_presence_0_pre_state ≠ state_root test_presence_3_pre_state ∧
  state_root test_presence_2_pre_state =
    state_root (update_account 0x200w
      (empty_account_state with balance := 17) empty_accounts) ∧
  state_root test_presence_3_pre_state =
    state_root (update_account 0x200w
      (empty_account_state with storage := update_storage 0w 1w empty_storage)
      empty_accounts)
Proof
  CONV_TAC cv_eval
QED

Theorem presence_fixture_encoding:
  encode_account (lookup_account 0x200w test_presence_1_pre_state) =
    encode_account empty_account_state
Proof
  simp[presence_fixture_loader]
QED

Theorem presence_transfer_materializes:
  lookup_account 0x200w
    (transfer_value 0x100w 0x200w 1
      (update_account 0x100w (empty_account_state with balance := 1) empty_accounts)) =
    (empty_account_state with <| balance := 1; present := T |>) ∧
  lookup_account 0x100w
    (transfer_value 0x100w 0x200w 1
      (update_account 0x100w (empty_account_state with balance := 1) empty_accounts)) =
    (empty_account_state with present := T) ∧
  transfer_value 0x100w 0x200w 0 empty_accounts = empty_accounts ∧
  lookup_account 0x200w (increment_nonce 0x200w empty_accounts) =
    (empty_account_state with <| nonce := 1; present := T |>)
Proof
  CONV_TAC cv_eval
QED

Definition presence_signed_rlp_def:
  presence_signed_rlp =
    RLPL (MAP rlp_number [1; 0; 1; 3; 50000] ++
      [RLPB (word_to_bytes (0x200w:address) T); rlp_number 0;
       RLPB []; RLPL []; RLPL [auth_tx_valid_authorization]] ++
      MAP rlp_number [0;
        0x996fffe2d9e7b2f4dc7c88ffbfdac2b4b1a26314f7d35b97fca0c07d4985d034n;
        0x5c2a41740de106c443ae834c0958ae01bdb6c8d78ec6d12734bb1ddf6fec7a7cn])
End
val () = cv_auto_trans $ REWRITE_RULE [GSYM word_to_bytes_be_def]
  presence_signed_rlp_def;

Definition presence_complete_state_run_def:
  presence_complete_state_run =
    case transaction_from_rlp 1 1
      (RLPB (4w :: rlp_encode presence_signed_rlp)) of NONE => NONE | SOME tx =>
    OPTION_MAP (λ(tr, final). (tr.result, tr.gasUsed, final))
      (run_transaction (Collect empty_domain) F 1 []
        (settlement_block 0x300w) test_presence_4_pre_state tx)
End
val () = cv_auto_trans presence_complete_state_run_def;

Theorem presence_complete_final_state:
  presence_complete_state_run = SOME (NONE, 46000, test_presence_4_post_state)
Proof
  CONV_TAC cv_eval
QED

Definition presence_credit_observation_def:
  presence_credit_observation price coinbase =
    case initial_state (Collect empty_domain) F 1 []
      (settlement_block coinbase) (settlement_accounts 1000000)
      (settlement_tx with <| gasLimit := 50000; gasPrice := price |>) of
      NONE => NONE
    | SOME s => let (tr, final) = post_transaction_accounting
        (settlement_block coinbase)
        (settlement_tx with <| gasLimit := 50000; gasPrice := price |>)
        (SOME Reverted) empty_accounts s in
      SOME ((lookup_account 0x100w final).present,
            (lookup_account coinbase final).present,
            (lookup_account 0x100w final).balance,
            (lookup_account coinbase final).balance)
End
val () = cv_auto_trans presence_credit_observation_def;

Theorem presence_positive_credits_only:
  presence_credit_observation 2 0x300w = SOME (T, T, 58000, 21000) ∧
  presence_credit_observation 0 0x300w = SOME (F, F, 0, 0) ∧
  presence_credit_observation 2 0x100w = SOME (T, T, 79000, 79000)
Proof
  CONV_TAC cv_eval
QED

Theorem presence_withdrawal_materializes:
  process_withdrawal
    <| withdrawalIndex := 0; validatorIndex := 0;
       withdrawalAddress := 0x200w; withdrawalAmount := 1 |>
    (empty_accounts, Collect empty_domain) =
  SOME (update_account 0x200w
          (empty_account_state with <| balance := 10 ** 9; present := T |>)
          empty_accounts,
        Collect (empty_domain with addresses := fINSERT 0x200w empty_domain.addresses))
Proof
  CONV_TAC cv_eval
QED
