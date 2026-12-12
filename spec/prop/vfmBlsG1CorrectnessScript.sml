(* EIP-2537 G1 addition/MSM wrapper correctness and published gas discounts.
   g1_msm_discount_correct identifies the table, zero and saturated cases.
   precompile_bls_g1add_general_contract and
   precompile_bls_g1msm_general_contract give all gas/API-result branches
   for a current context: insufficient gas leaves state unchanged; paid
   rejection charges gas only, and success installs the specified bytes. *)

Theory vfmBlsG1Correctness
Ancestors
  vfmExecution vfmContext bls12381G1ApiCorrectness
  list rich_list

(* EIP-2537, Gas schedule / G1 discounts:
   https://eips.ethereum.org/EIPS/eip-2537#gas-schedule
   Entry k-1 is the published discount for k pairs, independently of the
   executable conditional table.  Zero is the implementation's extension;
   empty or malformed inputs still reach the API only after paying gas. *)
Definition eip2537_g1_discount_table_def:
  eip2537_g1_discount_table =
    [1000; 949; 848; 797; 764; 750; 738; 728;
     719; 712; 705; 698; 692; 687; 682; 677;
     673; 669; 665; 661; 658; 654; 651; 648;
     645; 642; 640; 637; 635; 632; 630; 627;
     625; 623; 621; 619; 617; 615; 613; 611;
     609; 608; 606; 604; 603; 601; 599; 598;
     596; 595; 593; 592; 591; 589; 588; 586;
     585; 584; 582; 581; 580; 579; 577; 576;
     575; 574; 573; 572; 570; 569; 568; 567;
     566; 565; 564; 563; 562; 561; 560; 559;
     558; 557; 556; 555; 554; 553; 552; 551;
     550; 549; 548; 547; 547; 546; 545; 544;
     543; 542; 541; 540; 540; 539; 538; 537;
     536; 536; 535; 534; 533; 532; 532; 531;
     530; 529; 528; 528; 527; 526; 525; 525;
     524; 523; 522; 522; 521; 520; 520; 519] : num list
End

Definition eip2537_g1_discount_def:
  eip2537_g1_discount k =
    if k = 0 then 0
    else if k <= 128 then EL (k - 1) eip2537_g1_discount_table
    else 519
End

Definition eip2537_g1add_gas_def:
  eip2537_g1add_gas = 375n
End

Definition eip2537_g1msm_gas_def:
  eip2537_g1msm_gas (input:word8 list) =
    let k = LENGTH input DIV 160 in
      k * 12000 * eip2537_g1_discount k DIV 1000
End

Theorem eip2537_g1_discount_table_length:
  LENGTH eip2537_g1_discount_table = 128
Proof
  EVAL_TAC
QED

Theorem g1_msm_discount_table_entries:
  !k. k < 129 ==>
    bls12381$g1_msm_discount k = eip2537_g1_discount k
Proof
  CONV_TAC (DEPTH_CONV (numLib.BOUNDED_FORALL_CONV EVAL)) >> simp[]
QED

Theorem g1_msm_discount_correct:
  bls12381$g1_msm_discount k = eip2537_g1_discount k
Proof
  Cases_on `k < 129`
  >- metis_tac[g1_msm_discount_table_entries] >>
  `~(k <= 128) /\ (!j. j <= 128 ==> ~(k = j))` by decide_tac >>
  simp[bls12381Theory.g1_msm_discount_def, eip2537_g1_discount_def]
QED

Theorem eip2537_g1_discount_zero:
  eip2537_g1_discount 0 = 0
Proof
  EVAL_TAC
QED

Theorem eip2537_g1_discount_saturation:
  128 <= k ==> eip2537_g1_discount k = 519
Proof
  Cases_on `k = 128` >- (simp[] >> EVAL_TAC) >>
  strip_tac >> `~(k = 0) /\ ~(k <= 128)` by decide_tac >>
  simp[eip2537_g1_discount_def]
QED

Theorem g1_msm_discount_published_entry:
  0 < k /\ k <= 128 ==>
  bls12381$g1_msm_discount k = EL (k - 1) eip2537_g1_discount_table
Proof
  rw[g1_msm_discount_correct, eip2537_g1_discount_def]
QED

Theorem g1_msm_discount_saturated:
  128 <= k ==> bls12381$g1_msm_discount k = 519
Proof
  simp[g1_msm_discount_correct, eip2537_g1_discount_saturation]
QED

Theorem g1_msm_discount_zero:
  bls12381$g1_msm_discount 0 = 0
Proof
  EVAL_TAC
QED

(* No well-formedness premise: the actual charge uses floor(length/160),
   including nonmultiples of 160 and the zero-pair case. *)
Theorem precompile_bls_g1msm_gas_correct:
  let k = LENGTH (input:word8 list) DIV 160 in
    k * 12000 * bls12381$g1_msm_discount k DIV 1000 =
    eip2537_g1msm_gas input
Proof
  simp[eip2537_g1msm_gas_def, g1_msm_discount_correct]
QED

(* Full record equalities below preserve all non-target state, the rollback
   snapshot, the remaining frames, and all context fields other than gasUsed
   and (on success only) returnData.  API rejection occurs after charging;
   insufficient gas leaves the entire state unchanged.  The imported API
   specifications impose no subgroup guard on addition and no scalar<r rule. *)
Theorem precompile_bls_g1add_insufficient_gas:
  st.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.gasLimit < ctxt.gasUsed + eip2537_g1add_gas ==>
  precompile_bls_g1add st = (INR (SOME OutOfGas),st)
Proof
  rw[eip2537_g1add_gas_def, precompile_bls_g1add_def,
     get_call_data_def, consume_gas_def, bind_def, ignore_bind_def,
     get_current_context_def, return_def, assert_def, fail_def,
     set_current_context_def]
QED

Theorem precompile_bls_g1msm_insufficient_gas:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.msgParams.gasLimit < ctxt.gasUsed + eip2537_g1msm_gas input ==>
  precompile_bls_g1msm st = (INR (SOME OutOfGas),st)
Proof
  rw[eip2537_g1msm_gas_def, g1_msm_discount_correct,
     precompile_bls_g1msm_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def]
QED

Theorem precompile_bls_g1add_paid_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_g1add_gas <= ctxt.msgParams.gasLimit ==>
  precompile_bls_g1add st =
    case bls12381_g1add_spec input of
    | NONE =>
        (INR (SOME OutOfGas),
         st with contexts :=
           ((ctxt with gasUsed :=
               ctxt.gasUsed + eip2537_g1add_gas),rb)::rest)
    | SOME output =>
        (INR NONE,
         st with contexts :=
           ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_g1add_gas;
                          returnData := output |>),rb)::rest)
Proof
  strip_tac >> Cases_on `bls12381_g1add_spec input` >>
  rw[eip2537_g1add_gas_def, precompile_bls_g1add_def,
     bls12381_g1add_correct, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def] >>
  simp[execution_state_component_equality, context_component_equality]
QED

Theorem precompile_bls_g1msm_paid_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_g1msm_gas input <= ctxt.msgParams.gasLimit ==>
  precompile_bls_g1msm st =
    case bls12381_g1msm_spec input of
    | NONE =>
        (INR (SOME OutOfGas),
         st with contexts :=
           ((ctxt with gasUsed :=
               ctxt.gasUsed + eip2537_g1msm_gas input),rb)::rest)
    | SOME output =>
        (INR NONE,
         st with contexts :=
           ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_g1msm_gas input;
                          returnData := output |>),rb)::rest)
Proof
  strip_tac >> Cases_on `bls12381_g1msm_spec input` >>
  fs[eip2537_g1msm_gas_def] >>
  rw[eip2537_g1msm_gas_def, g1_msm_discount_correct,
     precompile_bls_g1msm_def, bls12381_g1msm_correct,
     get_call_data_def, consume_gas_def, bind_def, ignore_bind_def,
     get_current_context_def, return_def, assert_def, fail_def,
     set_current_context_def, set_return_data_def, finish_def] >>
  fs[execution_state_component_equality, context_component_equality]
QED

Theorem precompile_bls_g1add_general_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input ==>
  precompile_bls_g1add st =
    if ctxt.gasUsed + eip2537_g1add_gas <= ctxt.msgParams.gasLimit then
      case bls12381_g1add_spec input of
      | NONE =>
          (INR (SOME OutOfGas),
           st with contexts :=
             ((ctxt with gasUsed :=
                 ctxt.gasUsed + eip2537_g1add_gas),rb)::rest)
      | SOME output =>
          (INR NONE,
           st with contexts :=
             ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_g1add_gas;
                            returnData := output |>),rb)::rest)
    else (INR (SOME OutOfGas),st)
Proof
  strip_tac >>
  Cases_on `ctxt.gasUsed + eip2537_g1add_gas <= ctxt.msgParams.gasLimit`
  >- metis_tac[precompile_bls_g1add_paid_contract] >>
  `ctxt.msgParams.gasLimit < ctxt.gasUsed + eip2537_g1add_gas` by
    decide_tac >>
  simp[precompile_bls_g1add_insufficient_gas]
QED

Theorem precompile_bls_g1msm_general_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input ==>
  precompile_bls_g1msm st =
    if ctxt.gasUsed + eip2537_g1msm_gas input <= ctxt.msgParams.gasLimit then
      case bls12381_g1msm_spec input of
      | NONE =>
          (INR (SOME OutOfGas),
           st with contexts :=
             ((ctxt with gasUsed :=
                 ctxt.gasUsed + eip2537_g1msm_gas input),rb)::rest)
      | SOME output =>
          (INR NONE,
           st with contexts :=
             ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_g1msm_gas input;
                            returnData := output |>),rb)::rest)
    else (INR (SOME OutOfGas),st)
Proof
  strip_tac >>
  Cases_on `ctxt.gasUsed + eip2537_g1msm_gas input <= ctxt.msgParams.gasLimit`
  >- metis_tac[precompile_bls_g1msm_paid_contract] >>
  `ctxt.msgParams.gasLimit < ctxt.gasUsed + eip2537_g1msm_gas input` by
    decide_tac >>
  simp[precompile_bls_g1msm_insufficient_gas]
QED

Theorem precompile_bls_g1add_success:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_g1add_gas <= ctxt.msgParams.gasLimit /\
  bls12381_g1add_spec input = SOME output ==>
  precompile_bls_g1add st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_g1add_gas;
                      returnData := output |>),rb)::rest)
Proof
  strip_tac >> drule_all precompile_bls_g1add_paid_contract >> simp[]
QED

Theorem precompile_bls_g1msm_success:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_g1msm_gas input <= ctxt.msgParams.gasLimit /\
  bls12381_g1msm_spec input = SOME output ==>
  precompile_bls_g1msm st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := ctxt.gasUsed + eip2537_g1msm_gas input;
                      returnData := output |>),rb)::rest)
Proof
  strip_tac >> drule_all precompile_bls_g1msm_paid_contract >> simp[]
QED

Theorem precompile_bls_g1add_rejected:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_g1add_gas <= ctxt.msgParams.gasLimit /\
  bls12381_g1add_spec input = NONE ==>
  precompile_bls_g1add st =
    (INR (SOME OutOfGas),
     st with contexts :=
       ((ctxt with gasUsed := ctxt.gasUsed + eip2537_g1add_gas),rb)::rest)
Proof
  strip_tac >> drule_all precompile_bls_g1add_paid_contract >> simp[]
QED

Theorem precompile_bls_g1msm_rejected:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + eip2537_g1msm_gas input <= ctxt.msgParams.gasLimit /\
  bls12381_g1msm_spec input = NONE ==>
  precompile_bls_g1msm st =
    (INR (SOME OutOfGas),
     st with contexts :=
       ((ctxt with gasUsed := ctxt.gasUsed + eip2537_g1msm_gas input),rb)::rest)
Proof
  strip_tac >> drule_all precompile_bls_g1msm_paid_contract >> simp[]
QED

(* Together with the general contracts, these cover all execution states,
   including the model-invariant failure when there is no current context. *)
Theorem precompile_bls_g1add_no_context:
  st.contexts = [] ==>
  precompile_bls_g1add st = (INR (SOME Impossible),st)
Proof
  rw[precompile_bls_g1add_def, get_call_data_def, bind_def,
     get_current_context_def, fail_def]
QED

Theorem precompile_bls_g1msm_no_context:
  st.contexts = [] ==>
  precompile_bls_g1msm st = (INR (SOME Impossible),st)
Proof
  rw[precompile_bls_g1msm_def, get_call_data_def, bind_def,
     get_current_context_def, fail_def]
QED
