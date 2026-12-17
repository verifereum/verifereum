(* EIP-2537 MAP_FP2_TO_G2 wrapper refinement, not hash-to-curve.
   precompile_bls_map_fp2_to_g2_general_contract gives exact gas/state
   branches for a current context. precompile_bls_map_fp2_to_g2_success
   requires 128 bytes encoding two canonical field elements.
   bls12381_map_fp2_to_g2_spec_output proves successful output is a
   256-byte encoding of a point in the named G2 subgroup. *)

Theory vfmBlsMapG2Correctness
Ancestors
  vfmExecution vfmContext bls12381MapG2Refinement
  bls12381G2ApiCorrectness bls12381G2Correctness
  bls12381FieldCorrectness cryptoQuadraticField
  list words
Libs
  wordsLib

(* EIP-2537 MAP_FP2_TO_G2: one canonical field pair, not hash-to-curve.
   The independent RFC 9380 map and wire API are imported from the pure
   refinement theory.  The published fixed gas cost is 23800:
   https://eips.ethereum.org/EIPS/eip-2537#gas-schedule *)
Definition eip2537_map_fp2_to_g2_gas_def:
  eip2537_map_fp2_to_g2_gas = 23800n
End

(* The equalities preserve the rollback entry, stack tail, every other
   context field, and all other execution-state fields.  Rejection charges
   gas but preserves returnData; insufficient gas changes no state. *)
Theorem precompile_bls_map_fp2_to_g2_insufficient_gas:
  st.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.gasLimit < ctxt.gasUsed + eip2537_map_fp2_to_g2_gas ==>
  precompile_bls_map_fp2_to_g2 st = (INR (SOME OutOfGas),st)
Proof
  rw[eip2537_map_fp2_to_g2_gas_def, precompile_bls_map_fp2_to_g2_def,
    get_call_data_def, consume_gas_def, bind_def, ignore_bind_def,
    get_current_context_def, return_def, assert_def, fail_def,
    set_current_context_def]
QED

Theorem precompile_bls_map_fp2_to_g2_paid_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_map_fp2_to_g2_gas <= ctxt.msgParams.gasLimit ==>
  precompile_bls_map_fp2_to_g2 st =
    case bls12381_map_fp2_to_g2_spec input of
    | NONE =>
        (INR (SOME OutOfGas),
         st with contexts :=
           ((ctxt with gasUsed :=
               ctxt.gasUsed + eip2537_map_fp2_to_g2_gas),rb)::rest)
    | SOME output =>
        (INR NONE,
         st with contexts :=
           ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_map_fp2_to_g2_gas;
                          returnData := output |>),rb)::rest)
Proof
  strip_tac >> Cases_on `bls12381_map_fp2_to_g2_spec input` >>
  rw[eip2537_map_fp2_to_g2_gas_def, precompile_bls_map_fp2_to_g2_def,
    bls12381_map_fp2_to_g2_correct, get_call_data_def, consume_gas_def,
    bind_def, ignore_bind_def, get_current_context_def, return_def,
    assert_def, fail_def, set_current_context_def, set_return_data_def,
    finish_def] >>
  simp[execution_state_component_equality, context_component_equality]
QED

Theorem precompile_bls_map_fp2_to_g2_general_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input ==>
  precompile_bls_map_fp2_to_g2 st =
    if ctxt.gasUsed + eip2537_map_fp2_to_g2_gas <= ctxt.msgParams.gasLimit then
      case bls12381_map_fp2_to_g2_spec input of
      | NONE =>
          (INR (SOME OutOfGas),
           st with contexts :=
             ((ctxt with gasUsed :=
                 ctxt.gasUsed + eip2537_map_fp2_to_g2_gas),rb)::rest)
      | SOME output =>
          (INR NONE,
           st with contexts :=
             ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_map_fp2_to_g2_gas;
                            returnData := output |>),rb)::rest)
    else (INR (SOME OutOfGas),st)
Proof
  strip_tac >>
  Cases_on `ctxt.gasUsed + eip2537_map_fp2_to_g2_gas <= ctxt.msgParams.gasLimit`
  >- metis_tac[precompile_bls_map_fp2_to_g2_paid_contract] >>
  `ctxt.msgParams.gasLimit < ctxt.gasUsed + eip2537_map_fp2_to_g2_gas` by
    decide_tac >>
  simp[precompile_bls_map_fp2_to_g2_insufficient_gas]
QED

Theorem precompile_bls_map_fp2_to_g2_success:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_map_fp2_to_g2_gas <= ctxt.msgParams.gasLimit /\
  LENGTH input = 128 /\
  num_of_be_bytes (TAKE 64 input) IN bls12381_base_field.carrier /\
  num_of_be_bytes (DROP 64 input) IN bls12381_base_field.carrier ==>
  precompile_bls_map_fp2_to_g2 st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_map_fp2_to_g2_gas;
                      returnData := bls12381_g2_bytes
                        (bls12381_map_g2 (fp2_of_pair bls12381_p
                          (num_of_be_bytes (TAKE 64 input),
                           num_of_be_bytes (DROP 64 input)))) |>),rb)::rest)
Proof
  strip_tac >> drule_all precompile_bls_map_fp2_to_g2_paid_contract >>
  simp[bls12381_map_fp2_to_g2_spec_def, LET_THM]
QED

Theorem precompile_bls_map_fp2_to_g2_rejected:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_map_fp2_to_g2_gas <= ctxt.msgParams.gasLimit /\
  (LENGTH input <> 128 \/
   ~(num_of_be_bytes (TAKE 64 input) IN bls12381_base_field.carrier) \/
   ~(num_of_be_bytes (DROP 64 input) IN bls12381_base_field.carrier)) ==>
  precompile_bls_map_fp2_to_g2 st =
    (INR (SOME OutOfGas),
     st with contexts :=
       ((ctxt with gasUsed :=
           ctxt.gasUsed + eip2537_map_fp2_to_g2_gas),rb)::rest)
Proof
  strip_tac >>
  `bls12381_map_fp2_to_g2_spec input = NONE` by
    metis_tac[bls12381_map_fp2_to_g2_spec_rejection] >>
  drule_all precompile_bls_map_fp2_to_g2_paid_contract >> simp[]
QED

Theorem precompile_bls_map_fp2_to_g2_no_context:
  st.contexts = [] ==>
  precompile_bls_map_fp2_to_g2 st = (INR (SOME Impossible),st)
Proof
  rw[precompile_bls_map_fp2_to_g2_def, get_call_data_def, bind_def,
    get_current_context_def, fail_def]
QED

Theorem dispatch_bls_map_fp2_to_g2:
  dispatch_precompiles (0x11w:address) = precompile_bls_map_fp2_to_g2
Proof
  simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
    [dispatch_precompiles_def, wordsTheory.dimword_def]
QED

(* Successful bytes are the canonical codec of a named subgroup point;
   the exact width and roundtrip do not rely on executable validation. *)
Theorem bls12381_map_fp2_to_g2_spec_output:
  bls12381_map_fp2_to_g2_spec input = SOME output ==>
  ?P. P IN bls12381_g2_subgroup.carrier /\
      P IN bls12381_g2_group.carrier /\
      output = bls12381_g2_bytes P /\
      LENGTH output = 256 /\ bls12381_g2_wire_spec output = SOME P
Proof
  rw[bls12381_map_fp2_to_g2_spec_def, LET_THM] >>
  qabbrev_tac `ab = (num_of_be_bytes (TAKE 64 input),
                    num_of_be_bytes (DROP 64 input))` >>
  `fp2_rep bls12381_p ab (fp2_of_pair bls12381_p ab)` by
    (simp[Abbr`ab`, fp2_rep_def] >>
     metis_tac[bls12381_base_carrier, bls12381_moduli]) >>
  `bls12381_map_g2 (fp2_of_pair bls12381_p ab)
     IN bls12381_g2_group.carrier /\
   bls12381_map_g2 (fp2_of_pair bls12381_p ab)
     IN bls12381_g2_subgroup.carrier` by
    metis_tac[bls12381_map_g2_refinement, bls12381_g2_rep_member] >>
  metis_tac[bls12381_g2_bytes_length, bls12381_g2_wire_bytes_roundtrip]
QED
