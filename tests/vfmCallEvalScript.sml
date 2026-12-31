Theory vfmCallEval
Ancestors
  vfmExecution vfmContext vfmState vfmSettlement
Libs
  wordsLib

Theorem precompile_membership_eval:
  fIN (1w:address) precompile_addresses ∧
  ¬fIN (0x123w:address) precompile_addresses ∧
  fIN (0x100w:address) precompile_addresses
Proof
  EVAL_TAC
QED

(* The caller CALLs 0x300, which emits an empty event. *)
Definition nested_call_state_def:
  nested_call_state =
    let code = [0x5fw; 0x5fw; 0x5fw; 0x5fw; 0x5fw; 0x61w; 3w; 0w;
                0x61w; 0x80w; 0w; 0xf1w; 0w] in
    let accounts =
      update_account 0x300w (empty_account_state with code :=
        [0x5fw; 0x5fw; 0xa0w; 0w]) $
      update_account 0x200w (empty_account_state with code := code) $
      settlement_accounts 1000000 in
    let tx = settlement_tx with gasLimit := 100000 in
    let ctx = initial_context 0x200w code F empty_return_destination F 0 tx in
    let rb = initial_rollback accounts
      <| addresses := fUNION (fset_ABS [0x100w; 0x200w; 0x500w])
                                  precompile_addresses;
         storageKeys := fEMPTY |> in
    <| contexts := [(ctx,rb)]; rollback := rb;
       originalAccounts := accounts;
       txParams := <| origin := 0x100w; gasPrice := 0; baseFeePerGas := 0;
          baseFeePerBlobGas := 0; blockNumber := 1; blockTimeStamp := 1;
          blockCoinBase := 0x500w; blockGasLimit := 1000000;
          prevRandao := 0w; prevHashes := []; blobHashes := [];
          chainId := 1; authRefund := 0 |>;
       msdomain := Collect empty_domain |>
End

Theorem nested_call_eval:
  (case run_call nested_call_state of
     SOME (INR NONE, final) =>
       SOME ((FST (HD final.contexts)).stack,
             (FST (HD final.contexts)).logs)
   | _ => NONE) = SOME ([1w], [<|logger := 0x300w; topics := []; data := []|>])
Proof
  EVAL_TAC
QED
