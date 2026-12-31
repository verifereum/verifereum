(* Connect EIP-2537 MAP_FP_TO_G1 to the independent field-to-curve spec,
   not a hash-to-curve operation. precompile_bls_map_fp_to_g1_general_contract
   gives exact gas and state effects for any current context/input.
   precompile_bls_map_fp_to_g1_success requires one canonical 64-byte field
   element; precompile_bls_map_fp_to_g1_rejected covers malformed inputs.
   Paid rejection preserves return data; gas failure preserves all state. *)

Theory vfmBlsMapG1Correctness
Ancestors
  vfmExecution vfmContext bls12381MapG1Refinement
  list words
Libs
  wordsLib

(* EIP-2537 MAP_FP_TO_G1: one canonical field element, not hash-to-curve.
   The independent RFC 9380 map and wire API are imported from the pure
   refinement theory.  The published fixed gas cost is 5500:
   https://eips.ethereum.org/EIPS/eip-2537#gas-schedule *)
Definition eip2537_map_fp_to_g1_gas_def:
  eip2537_map_fp_to_g1_gas = 5500n
End

(* The equalities preserve the rollback entry, stack tail, every other
   context field, and all other execution-state fields.  Rejection charges
   gas but preserves returnData; insufficient gas changes no state. *)
Theorem precompile_bls_map_fp_to_g1_insufficient_gas:
  st.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.gasLimit < ctxt.gasUsed + eip2537_map_fp_to_g1_gas ==>
  precompile_bls_map_fp_to_g1 st = (INR (SOME OutOfGas),st)
Proof
  rw[eip2537_map_fp_to_g1_gas_def, precompile_bls_map_fp_to_g1_def,
    get_call_data_def, consume_gas_def, bind_def, ignore_bind_def,
    get_current_context_def, return_def, assert_def, fail_def,
    set_current_context_def]
QED

Theorem precompile_bls_map_fp_to_g1_paid_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_map_fp_to_g1_gas <= ctxt.msgParams.gasLimit ==>
  precompile_bls_map_fp_to_g1 st =
    case bls12381_map_fp_to_g1_spec input of
    | NONE =>
        (INR (SOME OutOfGas),
         st with contexts :=
           ((ctxt with gasUsed :=
               ctxt.gasUsed + eip2537_map_fp_to_g1_gas),rb)::rest)
    | SOME output =>
        (INR NONE,
         st with contexts :=
           ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_map_fp_to_g1_gas;
                          returnData := output |>),rb)::rest)
Proof
  strip_tac >> Cases_on `bls12381_map_fp_to_g1_spec input` >>
  rw[eip2537_map_fp_to_g1_gas_def, precompile_bls_map_fp_to_g1_def,
    bls12381_map_fp_to_g1_correct, get_call_data_def, consume_gas_def,
    bind_def, ignore_bind_def, get_current_context_def, return_def,
    assert_def, fail_def, set_current_context_def, set_return_data_def,
    finish_def] >>
  simp[execution_state_component_equality, context_component_equality]
QED

Theorem precompile_bls_map_fp_to_g1_general_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input ==>
  precompile_bls_map_fp_to_g1 st =
    if ctxt.gasUsed + eip2537_map_fp_to_g1_gas <= ctxt.msgParams.gasLimit then
      case bls12381_map_fp_to_g1_spec input of
      | NONE =>
          (INR (SOME OutOfGas),
           st with contexts :=
             ((ctxt with gasUsed :=
                 ctxt.gasUsed + eip2537_map_fp_to_g1_gas),rb)::rest)
      | SOME output =>
          (INR NONE,
           st with contexts :=
             ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_map_fp_to_g1_gas;
                            returnData := output |>),rb)::rest)
    else (INR (SOME OutOfGas),st)
Proof
  strip_tac >>
  Cases_on `ctxt.gasUsed + eip2537_map_fp_to_g1_gas <= ctxt.msgParams.gasLimit`
  >- metis_tac[precompile_bls_map_fp_to_g1_paid_contract] >>
  `ctxt.msgParams.gasLimit < ctxt.gasUsed + eip2537_map_fp_to_g1_gas` by
    decide_tac >>
  simp[precompile_bls_map_fp_to_g1_insufficient_gas]
QED

Theorem precompile_bls_map_fp_to_g1_success:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_map_fp_to_g1_gas <= ctxt.msgParams.gasLimit /\
  LENGTH input = 64 /\
  num_of_be_bytes input IN bls12381_base_field.carrier ==>
  precompile_bls_map_fp_to_g1 st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_map_fp_to_g1_gas;
                      returnData := bls12381_g1_bytes
                        (bls12381_map_g1_point (num_of_be_bytes input)) |>),rb)::rest)
Proof
  strip_tac >> drule_all precompile_bls_map_fp_to_g1_paid_contract >>
  simp[bls12381_map_fp_to_g1_spec_def]
QED

Theorem precompile_bls_map_fp_to_g1_rejected:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_map_fp_to_g1_gas <= ctxt.msgParams.gasLimit /\
  (LENGTH input <> 64 \/
   ~(num_of_be_bytes input IN bls12381_base_field.carrier)) ==>
  precompile_bls_map_fp_to_g1 st =
    (INR (SOME OutOfGas),
     st with contexts :=
       ((ctxt with gasUsed :=
           ctxt.gasUsed + eip2537_map_fp_to_g1_gas),rb)::rest)
Proof
  strip_tac >>
  `bls12381_map_fp_to_g1_spec input = NONE` by
    metis_tac[bls12381_map_fp_to_g1_spec_rejection] >>
  drule_all precompile_bls_map_fp_to_g1_paid_contract >> simp[]
QED

Theorem precompile_bls_map_fp_to_g1_no_context:
  st.contexts = [] ==>
  precompile_bls_map_fp_to_g1 st = (INR (SOME Impossible),st)
Proof
  rw[precompile_bls_map_fp_to_g1_def, get_call_data_def, bind_def,
    get_current_context_def, fail_def]
QED

Theorem dispatch_bls_map_fp_to_g1:
  dispatch_precompiles (0x10w:address) = precompile_bls_map_fp_to_g1
Proof
  simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
    [dispatch_precompiles_def, wordsTheory.dimword_def]
QED
