(* EIP-2537 pairing wrapper: floor-count gas, paid malformed-input rejection,
   and normal encoded Boolean output, including false.
   precompile_bls_pairing_operational_contract gives exact current-context
   effects; bls_pairing_crypto_contract packages the concrete math spec.
   precompile_bls_pairing_contract_from_miller_refinement transports the
   wrapper to another math_pair only under its Miller-refinement hypothesis. *)

Theory vfmBlsPairingCorrectness
Ancestors
  bls12381PairingApiCorrectness vfmExecution vfmContext
  vfmCryptoContract
  list rich_list sum words
Libs
  wordsLib

(* EIP-2537: charge by floor input-pair count, before rejecting malformed
   input. Empty input is invalid, unlike EIP-197's empty product. *)
Definition eip2537_pairing_gas_def:
  eip2537_pairing_gas input = 32600 * (LENGTH input DIV 384) + 37700
End

Theorem precompile_bls_pairing_operational_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input ==>
  precompile_bls_pairing st =
    if ctxt.gasUsed + eip2537_pairing_gas input <= ctxt.msgParams.gasLimit then
      case bls12381$bls_pairing input of
        NONE =>
          (INR (SOME OutOfGas), st with contexts :=
            ((ctxt with gasUsed := ctxt.gasUsed + eip2537_pairing_gas input),rb)::rest)
      | SOME output =>
          (INR NONE, st with contexts :=
            ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_pairing_gas input;
                           returnData := output |>),rb)::rest)
    else (INR (SOME OutOfGas),st)
Proof
  strip_tac >>
  Cases_on `ctxt.gasUsed + eip2537_pairing_gas input <= ctxt.msgParams.gasLimit` >>
  Cases_on `bls12381$bls_pairing input` >> fs[eip2537_pairing_gas_def] >>
  rw[precompile_bls_pairing_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def] >>
  fs[execution_state_component_equality, context_component_equality]
QED

Theorem precompile_bls_pairing_insufficient_gas:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.msgParams.gasLimit < ctxt.gasUsed + eip2537_pairing_gas input ==>
  precompile_bls_pairing st = (INR (SOME OutOfGas),st)
Proof
  rw[precompile_bls_pairing_def, eip2537_pairing_gas_def,
     get_call_data_def, consume_gas_def, bind_def, ignore_bind_def,
     get_current_context_def, return_def, assert_def, fail_def,
     set_current_context_def]
QED

Theorem precompile_bls_pairing_rejected_input:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_pairing_gas input <= ctxt.msgParams.gasLimit /\
  bls12381_pairing_inputs_spec input = NONE ==>
  precompile_bls_pairing st =
    (INR (SOME OutOfGas), st with contexts :=
      ((ctxt with gasUsed := ctxt.gasUsed + eip2537_pairing_gas input),rb)::rest)
Proof
  strip_tac >>
  `bls12381$bls_pairing input = NONE` by
    metis_tac[bls12381_pairing_reject_iff] >>
  drule_all precompile_bls_pairing_operational_contract >> simp[]
QED

Theorem precompile_bls_pairing_success_operational:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_pairing_gas input <= ctxt.msgParams.gasLimit /\
  bls12381$bls_pairing input = SOME output ==>
  precompile_bls_pairing st =
    (INR NONE, st with contexts :=
      ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_pairing_gas input;
                     returnData := output |>),rb)::rest)
Proof
  strip_tac >>
  drule_all precompile_bls_pairing_operational_contract >> simp[]
QED

Theorem precompile_bls_pairing_empty_contexts:
  st.contexts = [] ==>
  precompile_bls_pairing st = (INR (SOME Impossible),st)
Proof
  rw[precompile_bls_pairing_def, get_call_data_def, bind_def,
     get_current_context_def, fail_def]
QED

Theorem dispatch_bls_pairing:
  dispatch_precompiles 0xfw st = precompile_bls_pairing st
Proof
  simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
    [dispatch_precompiles_def, wordsTheory.dimword_def]
QED

(* Mathematical transport is deliberately conditional on the concrete
   per-pair Miller refinement, not on executable validation or decoding. *)
Theorem precompile_bls_pairing_contract_from_miller_refinement:
  bls12381_pairing_miller_refinement math_pair ==>
  !st ctxt rb rest input.
    st.contexts = (ctxt,rb)::rest /\
    buffer_to_list ctxt.msgParams.data = input ==>
    precompile_bls_pairing st =
      if ctxt.gasUsed + eip2537_pairing_gas input <= ctxt.msgParams.gasLimit then
        case bls12381_pairing_bytes_spec math_pair input of
          NONE =>
            (INR (SOME OutOfGas), st with contexts :=
              ((ctxt with gasUsed :=
                ctxt.gasUsed + eip2537_pairing_gas input),rb)::rest)
        | SOME output =>
            (INR NONE, st with contexts :=
              ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_pairing_gas input;
                             returnData := output |>),rb)::rest)
      else (INR (SOME OutOfGas),st)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `bls12381$bls_pairing input =
    bls12381_pairing_bytes_spec math_pair input` by
    metis_tac[bls12381_pairing_correct_from_miller_refinement] >>
  drule_all precompile_bls_pairing_operational_contract >>
  simp[]
QED

Theorem bls_pairing_crypto_contract_from_miller_refinement:
  bls12381_pairing_miller_refinement math_pair ==>
  crypto_precompile_contract eip2537_pairing_gas
    (crypto_checked_result I (bls12381_pairing_bytes_spec math_pair))
    precompile_bls_pairing
Proof
  strip_tac >>
  `!input. bls12381$bls_pairing input =
    bls12381_pairing_bytes_spec math_pair input` by
    metis_tac[bls12381_pairing_correct_from_miller_refinement] >>
  rw[crypto_precompile_contract_def] >>
  mp_tac (Q.INST [`input` |-> `buffer_to_list ctxt.msgParams.data`]
    precompile_bls_pairing_operational_contract) >>
  simp[crypto_precompile_effect_def, crypto_checked_result_def] >>
  rpt CASE_TAC >> fs[execution_state_component_equality,
                    context_component_equality]
QED

val precompile_bls_pairing_math_contract =
  save_thm ("precompile_bls_pairing_math_contract",
    REWRITE_RULE [GSYM bls12381_pairing_spec_def]
      (MATCH_MP precompile_bls_pairing_contract_from_miller_refinement
        bls12381_pairing_miller_refinement_correct));

Theorem bls_pairing_crypto_contract:
  crypto_precompile_contract eip2537_pairing_gas
    (crypto_checked_result I bls12381_pairing_spec)
    precompile_bls_pairing
Proof
  `bls12381_pairing_bytes_spec bls12381_math_pair =
    bls12381_pairing_spec` by
    simp[FUN_EQ_THM,bls12381_pairing_spec_def] >>
  metis_tac[bls_pairing_crypto_contract_from_miller_refinement,
            bls12381_pairing_miller_refinement_correct]
QED
