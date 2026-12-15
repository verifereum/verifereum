(* Common mathematical contract for charged cryptographic precompiles.
   crypto_contract_output, crypto_contract_finish_without_output and
   crypto_contract_rejected distinguish encoded output, unchanged return
   data and exceptional rejection after payment; crypto_contract_state_frame
   preserves state outside contexts. ecadd_crypto_contract,
   ecmul_crypto_contract, p256_crypto_contract, ecrecover_crypto_contract
   and the bls_g1add/g1msm/g2add/g2msm_crypto_contract theorems instantiate
   this schema. Contracts require a current context and model no new crypto. *)

Theory vfmCryptoContract
Ancestors
  vfmCryptoGas vfmP256Correctness vfmEcrecoverCorrectness
  vfmBlsG1Correctness vfmBlsG2Correctness
  vfmContext sum pair list

(* A mathematical decision distinguishes normal finish without a new buffer,
   normal encoded output (including encoded false), and exceptional rejection.
   No executable cryptographic operation occurs in this contract schema. *)
Definition crypto_precompile_effect_def:
  crypto_precompile_effect cost action st ctxt rb rest =
    if ctxt.gasUsed + cost <= ctxt.msgParams.gasLimit then
      case action of
        INL output =>
          (INR NONE,
           st with contexts :=
             ((ctxt with <| gasUsed := ctxt.gasUsed + cost;
                returnData := case output of NONE => ctxt.returnData
                            | SOME bytes => bytes |>),rb)::rest)
      | INR ex =>
          (INR (SOME ex),
           st with contexts :=
             ((ctxt with gasUsed := ctxt.gasUsed + cost),rb)::rest)
    else (INR (SOME OutOfGas),st)
End

Definition crypto_precompile_contract_def:
  crypto_precompile_contract charge decision implementation <=>
    !st ctxt rb rest.
      st.contexts = (ctxt,rb)::rest ==>
      implementation st = crypto_precompile_effect
        (charge (buffer_to_list ctxt.msgParams.data))
        (decision (buffer_to_list ctxt.msgParams.data)) st ctxt rb rest
End

Definition crypto_checked_result_def:
  crypto_checked_result encode operation input =
    case operation input of
      NONE => INR OutOfGas
    | SOME value => INL (SOME (encode value))
End

Definition crypto_normal_result_def:
  crypto_normal_result encode operation input =
    INL (OPTION_MAP encode (operation input))
End

Theorem crypto_contract_insufficient_gas:
  crypto_precompile_contract charge decision implementation /\
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.msgParams.gasLimit < ctxt.gasUsed + charge input ==>
  implementation st = (INR (SOME OutOfGas),st)
Proof
  rw[crypto_precompile_contract_def] >>
  qpat_x_assum `!st ctxt rb rest. _`
    (qspecl_then [`st`,`ctxt`,`rb`,`rest`] mp_tac) >>
  simp[crypto_precompile_effect_def]
QED

Theorem crypto_contract_output:
  crypto_precompile_contract charge decision implementation /\
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + charge input <= ctxt.msgParams.gasLimit /\
  decision input = INL (SOME output) ==>
  implementation st =
    (INR NONE, st with contexts :=
      ((ctxt with <| gasUsed := ctxt.gasUsed + charge input;
                     returnData := output |>),rb)::rest)
Proof
  rw[crypto_precompile_contract_def] >>
  qpat_x_assum `!st ctxt rb rest. _`
    (qspecl_then [`st`,`ctxt`,`rb`,`rest`] mp_tac) >>
  simp[crypto_precompile_effect_def]
QED

Theorem crypto_contract_finish_without_output:
  crypto_precompile_contract charge decision implementation /\
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + charge input <= ctxt.msgParams.gasLimit /\
  decision input = INL NONE ==>
  implementation st =
    (INR NONE, st with contexts :=
      ((ctxt with gasUsed := ctxt.gasUsed + charge input),rb)::rest)
Proof
  rw[crypto_precompile_contract_def] >>
  qpat_x_assum `!st ctxt rb rest. _`
    (qspecl_then [`st`,`ctxt`,`rb`,`rest`] mp_tac) >>
  simp[crypto_precompile_effect_def, execution_state_component_equality,
       context_component_equality]
QED

Theorem crypto_contract_rejected:
  crypto_precompile_contract charge decision implementation /\
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + charge input <= ctxt.msgParams.gasLimit /\
  decision input = INR ex ==>
  implementation st =
    (INR (SOME ex), st with contexts :=
      ((ctxt with gasUsed := ctxt.gasUsed + charge input),rb)::rest)
Proof
  rw[crypto_precompile_contract_def] >>
  qpat_x_assum `!st ctxt rb rest. _`
    (qspecl_then [`st`,`ctxt`,`rb`,`rest`] mp_tac) >>
  simp[crypto_precompile_effect_def]
QED

Theorem crypto_contract_state_frame:
  crypto_precompile_contract charge decision implementation /\
  st.contexts = (ctxt,rb)::rest ==>
  (SND (implementation st) with contexts := st.contexts) = st
Proof
  rw[crypto_precompile_contract_def] >>
  qpat_x_assum `!st ctxt rb rest. _`
    (qspecl_then [`st`,`ctxt`,`rb`,`rest`] mp_tac) >>
  simp[crypto_precompile_effect_def] >>
  rpt CASE_TAC >> simp[execution_state_component_equality]
QED

fun crypto_contract_tac replacements theorem =
  rw[crypto_precompile_contract_def] >>
  mp_tac (Q.INST replacements theorem) >>
  simp[crypto_precompile_effect_def, crypto_checked_result_def,
       crypto_normal_result_def] >>
  rpt CASE_TAC >> fs[execution_state_component_equality,
                       context_component_equality];

Theorem ecadd_crypto_contract:
  crypto_precompile_contract (K 150)
    (crypto_checked_result bn254_wire_bytes
      (\input. bn254_ecadd_spec
        (FST (bn254_ecadd_input input)) (SND (bn254_ecadd_input input))))
    precompile_ecadd
Proof
  crypto_contract_tac
    [`s` |-> `st`, `c` |-> `ctxt`,
     `input` |-> `buffer_to_list ctxt.msgParams.data`]
    precompile_ecadd_contract
QED

Theorem ecmul_crypto_contract:
  crypto_precompile_contract (K 6000)
    (crypto_checked_result bn254_wire_bytes
      (\input. bn254_ecmul_spec
        (FST (bn254_ecmul_input input)) (SND (bn254_ecmul_input input))))
    precompile_ecmul
Proof
  crypto_contract_tac
    [`s` |-> `st`, `c` |-> `ctxt`,
     `input` |-> `buffer_to_list ctxt.msgParams.data`]
    precompile_ecmul_contract
QED

Theorem p256_crypto_contract:
  crypto_precompile_contract (K 6900)
    (crypto_normal_result I
      (\input. if p256_wire_valid input then SOME (PAD_LEFT 0w 32 [1w:byte])
               else NONE)) precompile_p256verify
Proof
  crypto_contract_tac [`input` |-> `buffer_to_list ctxt.msgParams.data`]
    precompile_p256verify_general_contract
QED

Theorem ecrecover_crypto_contract:
  crypto_precompile_contract (K 3000)
    (crypto_normal_result (\addr. PAD_LEFT 0w 32 (word_to_bytes addr T))
      k1_ecrecover_wire) precompile_ecrecover
Proof
  crypto_contract_tac [`input` |-> `buffer_to_list ctxt.msgParams.data`]
    precompile_ecrecover_general_contract
QED

Theorem bls_g1add_crypto_contract:
  crypto_precompile_contract (K eip2537_g1add_gas)
    (crypto_checked_result I bls12381_g1add_spec) precompile_bls_g1add
Proof
  crypto_contract_tac [`input` |-> `buffer_to_list ctxt.msgParams.data`]
    precompile_bls_g1add_general_contract
QED

Theorem bls_g1msm_crypto_contract:
  crypto_precompile_contract eip2537_g1msm_gas
    (crypto_checked_result I bls12381_g1msm_spec) precompile_bls_g1msm
Proof
  crypto_contract_tac [`input` |-> `buffer_to_list ctxt.msgParams.data`]
    precompile_bls_g1msm_general_contract
QED

Theorem bls_g2add_crypto_contract:
  crypto_precompile_contract (K 600)
    (crypto_checked_result I bls12381_g2add_spec) precompile_bls_g2add
Proof
  crypto_contract_tac [`input` |-> `buffer_to_list ctxt.msgParams.data`]
    precompile_bls_g2add_general_contract
QED

Theorem bls_g2msm_crypto_contract:
  crypto_precompile_contract bls_g2_msm_gas
    (crypto_checked_result I bls12381_g2msm_spec) precompile_bls_g2msm
Proof
  crypto_contract_tac [`input` |-> `buffer_to_list ctxt.msgParams.data`]
    precompile_bls_g2msm_general_contract
QED
