(* Concrete BN254 ECADD/ECMUL EVM threshold and wire regressions.
   ecadd_insufficient_threshold and ecmul_insufficient_threshold leave gas
   unused below 150/6000; ecadd_exact_threshold and ecmul_exact_threshold
   accept empty input as padded infinity and return 64 zero bytes.
   ecadd_noncanonical_wire rejects a modulus-valued coordinate, and
   ecadd_rejection_after_charge exposes its paid OutOfGas result.
   These observations use fresh contexts and fixed boundary fixtures. *)

Theory cryptoPrecompileBoundary
Ancestors
  vfmCryptoGas vfmExecution vfmContext vfmBuffer cryptoBoundary
  cryptoBytes vfmTypes list rich_list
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
