(* Concrete precompile threshold, wire and caller-visible regressions.
   ecadd_insufficient_threshold and ecmul_insufficient_threshold leave gas
   unused below 150/6000; ecadd_exact_threshold and ecmul_exact_threshold
   accept empty input as padded infinity and return 64 zero bytes.
   ecadd_noncanonical_wire rejects a modulus-valued coordinate, and
   ecadd_rejection_after_charge exposes its paid OutOfGas result.
   crypto_call_success_refunds checks truncated memory copying, complete
   returndata and unused-gas refund; crypto_call_outofgas_rolls_back and
   crypto_call_kzg_error_rolls_back check handled exceptions, value rollback,
   unchanged output memory and full forwarded-gas burn in real transactions. *)

Theory cryptoPrecompileBoundary
Ancestors
  vfmCryptoGas vfmExecution vfmContext vfmBuffer cryptoBoundary
  cryptoBytes vfmTypes vfmSettlement list rich_list
Libs
  wordsLib cv_transLib

(* Unobserved frame/state fields are arbitrary, not additional preconditions.
   The observation includes the termination constructor, exact charge and
   bytes, so insufficient gas cannot be confused with post-charge rejection. *)
Definition crypto_precompile_observe_def:
  crypto_precompile_observe
      (f : execution_state -> unit execution_result) limit input =
    let c = (ARB:context) with <|
      gasUsed := 0;
      returnData := [];
      msgParams := (ARB:message_parameters) with <|
        gasLimit := limit; data := buffer_of_list input |> |> in
    let s = (ARB:execution_state) with contexts := [(c,ARB)] in
    let (result,t) = f s in
    (result, (FST (HD t.contexts)).gasUsed,
             (FST (HD t.contexts)).returnData)
End

Theorem ecadd_insufficient_threshold:
  crypto_precompile_observe precompile_ecadd 149 [] =
    (INR (SOME OutOfGas),0,[])
Proof
  rw[crypto_precompile_observe_def,
     precompile_ecadd_insufficient_gas]
QED

Theorem ecmul_insufficient_threshold:
  crypto_precompile_observe precompile_ecmul 5999 [] =
    (INR (SOME OutOfGas),0,[])
Proof
  rw[crypto_precompile_observe_def,
     precompile_ecmul_insufficient_gas]
QED

Theorem ecadd_zero_wire:
  ecadd (0,0) (0,0) = SOME (0,0)
Proof
  rw[ecadd_def] >> CONV_TAC cv_eval
QED

Theorem ecmul_zero_wire:
  ecmul (0,0) 0 = SOME (0,0)
Proof
  rw[ecmul_def] >> CONV_TAC cv_eval
QED

Theorem ecadd_exact_threshold:
  crypto_precompile_observe precompile_ecadd 150 [] =
    (INR NONE,150,REPLICATE 64 0w)
Proof
  simp[crypto_precompile_observe_def, precompile_ecadd_def,
       get_call_data_def, consume_gas_def, bind_def, ignore_bind_def,
       get_current_context_def, return_def, assert_def, fail_def,
       set_current_context_def, set_return_data_def, finish_def,
       ecadd_zero_wire] >> EVAL_TAC
QED

Theorem ecmul_exact_threshold:
  crypto_precompile_observe precompile_ecmul 6000 [] =
    (INR NONE,6000,REPLICATE 64 0w)
Proof
  simp[crypto_precompile_observe_def, precompile_ecmul_def,
       get_call_data_def, consume_gas_def, bind_def, ignore_bind_def,
       get_current_context_def, return_def, assert_def, fail_def,
       set_current_context_def, set_return_data_def, finish_def,
       ecmul_zero_wire] >> EVAL_TAC
QED

Theorem ecadd_noncanonical_wire:
  ecadd (bn254$bn254p,0) (0,0) = NONE
Proof
  simp[ecadd_def, bn254Theory.validAffine_def]
QED

Theorem ecadd_rejection_after_charge:
  crypto_precompile_observe precompile_ecadd 150
    (PAD_LEFT 0w 32 (num_to_be_bytes bn254$bn254p)) =
    (INR (SOME OutOfGas),150,[])
Proof
  `bn254$bn254p < 256 ** 32` by
    (rw[bn254Theory.bn254p_def] >> EVAL_TAC) >>
  `LENGTH (PAD_LEFT 0w 32 (num_to_be_bytes bn254$bn254p)) = 32` by
    simp[padded_be_bytes_length] >>
  simp[crypto_precompile_observe_def, precompile_ecadd_def,
       get_call_data_def, consume_gas_def, bind_def, ignore_bind_def,
       get_current_context_def, return_def, assert_def, fail_def,
       set_current_context_def, take_pad_0_def, PAD_RIGHT,
       TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG,
       num_of_be_bytes_replicate_zero, ecadd_noncanonical_wire] >>
  simp[num_of_be_bytes_def, numposrepTheory.l2n_def,
       ecadd_noncanonical_wire, fail_def]
QED

(* A contract seeds bytes 0/31 of memory with AA/BB, CALLs with value one and
   a one-byte output area, then stores the flag, full returndata length and
   first memory word in slots 0/1/2. Slot 0 starts nonzero, so failure cannot
   pass by leaving storage untouched. The outer transaction must continue. *)
Definition crypto_call_code_def:
  crypto_call_code (target:word8) gas =
    [0x60w; 0xaaw; 0x5fw; 0x53w;
     0x60w; 0xbbw; 0x60w; 0x1fw; 0x53w;
     0x60w; 1w; 0x5fw; 0x5fw; 0x5fw;
     0x60w; 1w; 0x60w; target; 0x61w; n2w (gas DIV 256); n2w gas;
     0xf1w; 0x5fw; 0x55w;
     0x3dw; 0x60w; 1w; 0x55w;
     0x5fw; 0x51w; 0x60w; 2w; 0x55w; 0w]
End
val () = cv_auto_trans crypto_call_code_def;

Definition crypto_call_observe_def:
  crypto_call_observe target gas =
    let accounts = update_account 0x200w
      (empty_account_state with <|
        nonce := 1; balance := 10;
        storage := update_storage 0w 1w empty_storage;
        code := crypto_call_code target gas |>)
      (settlement_accounts 1000000) in
    OPTION_MAP (λ(tr, acc).
      (tr.gasUsed,
       (tr.result,
        lookup_storage 0w (lookup_account 0x200w acc).storage,
        lookup_storage 1w (lookup_account 0x200w acc).storage,
        lookup_storage 2w (lookup_account 0x200w acc).storage,
        (lookup_account 0x200w acc).balance,
        (lookup_account (w2w target) acc).balance)))
      (run_transaction (Collect empty_domain) F 1 []
        (settlement_block 0x300w) accounts
        (settlement_tx with gasLimit := 200000))
End
val () = cv_auto_trans crypto_call_observe_def;

Definition crypto_call_outcome_def:
  crypto_call_outcome target gas = OPTION_MAP SND (crypto_call_observe target gas)
End
val () = cv_auto_trans crypto_call_outcome_def;

Definition crypto_call_gas_def:
  crypto_call_gas target gas = OPTION_MAP FST (crypto_call_observe target gas)
End
val () = cv_auto_trans crypto_call_gas_def;

(* The value stipend suffices for ECADD's 150 gas. Only the first return byte
   overwrites memory; RETURNDATASIZE still reports all 64 bytes. Increasing
   requested gas costs nothing extra because the unused gas is refunded. *)
Theorem crypto_call_success_refunds:
  crypto_call_outcome 6w 0 = SOME (NONE,1w,64w,0xbbw,9,1) /\
  crypto_call_gas 6w 100 = crypto_call_gas 6w 0
Proof
  CONV_TAC cv_eval
QED

(* Both requested budgets plus the value stipend are below ECMUL's 6000.
   The gas difference is exact, without pinning unrelated transaction costs. *)
Theorem crypto_call_outofgas_rolls_back:
  crypto_call_outcome 7w 0 =
    SOME (NONE,0w,0w,
      0xaa000000000000000000000000000000000000000000000000000000000000bbw,
      10,0) /\
  crypto_call_gas 7w 100 =
    OPTION_MAP (λn. n + 100) (crypto_call_gas 7w 0)
Proof
  rewrite_tac
    [cv_eval ``crypto_call_outcome 7w 0``,
     cv_eval ``crypto_call_gas 7w 0``,
     cv_eval ``crypto_call_gas 7w 100``] >>
  EVAL_TAC
QED

(* Point evaluation rejects the empty input with KZGProofError before its
   charge, but CALL settlement still burns the entire forwarded budget. *)
Theorem crypto_call_kzg_error_rolls_back:
  crypto_call_outcome 10w 0 =
    SOME (NONE,0w,0w,
      0xaa000000000000000000000000000000000000000000000000000000000000bbw,
      10,0) /\
  crypto_call_gas 10w 100 =
    OPTION_MAP (λn. n + 100) (crypto_call_gas 10w 0)
Proof
  rewrite_tac
    [cv_eval ``crypto_call_outcome 10w 0``,
     cv_eval ``crypto_call_gas 10w 0``,
     cv_eval ``crypto_call_gas 10w 100``] >>
  EVAL_TAC
QED
