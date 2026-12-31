(* EIP-2537 G2 gas arithmetic and mathematical addition/MSM contracts.
   bls_g2_msm_discount_correct identifies the discount specification;
   bls_g2_msm_gas_floor and bls_g2_msm_gas_saturated prove integer rounding
   and the large-batch charge. precompile_bls_g2add_general_contract and
   precompile_bls_g2msm_general_contract give exact gas failure, rejection
   and output effects against the independent byte-level specifications.
   Operational lemmas supply the wrapper proof; fresh dispatch forms follow. *)

Theory vfmBlsG2Correctness
Ancestors
  vfmExecution vfmContext bls12381
  arithmetic list
  bls12381G2ApiCorrectness
Libs
  wordsLib

(* Independent EIP-2537 G2 discount table, indexed by the pair count.
   Entry zero is the zero-pair charge; counts at least 128 saturate. *)
Definition bls_g2_msm_discount_table_def:
  bls_g2_msm_discount_table : num list =
  [
    0; 1000; 1000; 923; 884; 855; 832; 812; 796; 782; 770; 759;
    749; 740; 732; 724; 717; 711; 704; 699; 693; 688; 683; 679;
    674; 670; 666; 663; 659; 655; 652; 649; 646; 643; 640; 637;
    634; 632; 629; 627; 624; 622; 620; 618; 615; 613; 611; 609;
    607; 606; 604; 602; 600; 598; 597; 595; 593; 592; 590; 589;
    587; 586; 584; 583; 582; 580; 579; 578; 576; 575; 574; 573;
    571; 570; 569; 568; 567; 566; 565; 563; 562; 561; 560; 559;
    558; 557; 556; 555; 554; 553; 552; 552; 551; 550; 549; 548;
    547; 546; 545; 545; 544; 543; 542; 541; 541; 540; 539; 538;
    537; 537; 536; 535; 535; 534; 533; 532; 532; 531; 530; 530;
    529; 528; 528; 527; 526; 526; 525; 524
  ]
End

Definition bls_g2_msm_discount_spec_def:
  bls_g2_msm_discount_spec k =
    if k < 128 then EL k bls_g2_msm_discount_table else 524
End

Theorem bls_g2_msm_discount_table_length:
  LENGTH bls_g2_msm_discount_table = 128
Proof
  EVAL_TAC
QED

Theorem bls_g2_msm_discount_finite[local]:
  !k. k < 128 ==> g2_msm_discount k = bls_g2_msm_discount_spec k
Proof
  CONV_TAC (DEPTH_CONV (numLib.BOUNDED_FORALL_CONV EVAL)) >> simp[]
QED

Theorem bls_g2_msm_discount_saturated:
  128 <= k ==> g2_msm_discount k = 524
Proof
  rw[g2_msm_discount_def] >> decide_tac
QED

Theorem bls_g2_msm_discount_correct:
  g2_msm_discount k = bls_g2_msm_discount_spec k
Proof
  Cases_on `k < 128`
  >- simp[bls_g2_msm_discount_finite] >>
  `128 <= k` by decide_tac >>
  simp[bls_g2_msm_discount_spec_def, bls_g2_msm_discount_saturated]
QED

Theorem bls_g2_msm_discount_zero:
  bls_g2_msm_discount_spec 0 = 0
Proof
  EVAL_TAC
QED

Theorem bls_g2_msm_discount_spec_saturated:
  128 <= k ==> bls_g2_msm_discount_spec k = 524
Proof
  rw[bls_g2_msm_discount_spec_def] >> decide_tac
QED

Theorem discount_finite_bounds[local]:
  !k. k < 128 ==>
    bls_g2_msm_discount_spec k <= 1000 /\
    (k <> 0 ==> 524 <= bls_g2_msm_discount_spec k)
Proof
  CONV_TAC (DEPTH_CONV (numLib.BOUNDED_FORALL_CONV EVAL)) >> simp[]
QED

Theorem bls_g2_msm_discount_bounds:
  bls_g2_msm_discount_spec k <= 1000 /\
  (k <> 0 ==> 524 <= bls_g2_msm_discount_spec k)
Proof
  Cases_on `k < 128`
  >- simp[discount_finite_bounds] >>
  simp[bls_g2_msm_discount_spec_def]
QED

Theorem g2_msm_discount_bounds:
  g2_msm_discount k <= 1000 /\
  (k <> 0 ==> 524 <= g2_msm_discount k)
Proof
  simp[bls_g2_msm_discount_correct, bls_g2_msm_discount_bounds]
QED

(* Keep the product inside DIV: moving division into either factor can
   change the charge. Three pairs exercise a genuine half-unit truncation. *)
Definition bls_g2_msm_gas_def:
  bls_g2_msm_gas (input:byte list) =
    let k = LENGTH input DIV 288 in
      k * 22500 * bls_g2_msm_discount_spec k DIV 1000
End

Theorem bls_g2_msm_gas_exact:
  bls_g2_msm_gas input =
    (LENGTH input DIV 288) * 22500 *
      g2_msm_discount (LENGTH input DIV 288) DIV 1000
Proof
  simp[bls_g2_msm_gas_def, bls_g2_msm_discount_correct]
QED

Theorem div1000_floor[local]:
  n DIV 1000 * 1000 <= n /\ n < (n DIV 1000 + 1) * 1000
Proof
  mp_tac (Q.SPEC `n:num`
    (MATCH_MP (Q.SPEC `1000` DIVISION) (DECIDE ``(0:num) < 1000``))) >>
  strip_tac >> decide_tac
QED

Theorem bls_g2_msm_gas_floor:
  k = LENGTH input DIV 288 ==>
  bls_g2_msm_gas input * 1000 <=
    k * 22500 * bls_g2_msm_discount_spec k /\
  k * 22500 * bls_g2_msm_discount_spec k <
    (bls_g2_msm_gas input + 1) * 1000
Proof
  strip_tac >> qpat_x_assum `k = _` SUBST_ALL_TAC >>
  simp_tac std_ss[bls_g2_msm_gas_def, LET_THM] >>
  MATCH_ACCEPT_TAC div1000_floor
QED

Theorem bls_g2_msm_gas_zero:
  LENGTH input < 288 ==> bls_g2_msm_gas input = 0
Proof
  strip_tac >> `LENGTH input DIV 288 = 0` by simp[DIV_EQ_0] >>
  simp[bls_g2_msm_gas_def]
QED

Theorem bls_g2_msm_gas_three:
  LENGTH input = 864 ==> bls_g2_msm_gas input = 62302
Proof
  rw[bls_g2_msm_gas_def] >> EVAL_TAC
QED

Theorem bls_g2_msm_gas_upper:
  bls_g2_msm_gas input <= (LENGTH input DIV 288) * 22500
Proof
  simp_tac std_ss[bls_g2_msm_gas_def, LET_THM] >>
  irule LESS_EQ_TRANS >>
  qexists_tac `((LENGTH input DIV 288) * 22500 * 1000) DIV 1000` >>
  conj_tac
  >- (irule DIV_LE_MONOTONE >>
      simp[LE_MULT_LCANCEL, bls_g2_msm_discount_bounds]) >>
  simp[MULT_DIV]
QED

Theorem saturated_charge[local]:
  k * 22500 * 524 DIV 1000 = k * 11790
Proof
  `k * 22500 * 524 = (k * 11790) * 1000` by simp[] >>
  asm_rewrite_tac[] >> simp[MULT_DIV]
QED

Theorem bls_g2_msm_gas_saturated:
  128 <= LENGTH input DIV 288 ==>
  bls_g2_msm_gas input = (LENGTH input DIV 288) * 11790
Proof
  strip_tac >>
  asm_simp_tac std_ss[bls_g2_msm_gas_def, LET_THM,
    bls_g2_msm_discount_spec_saturated, saturated_charge]
QED

Theorem bls_g2_msm_gas_lower:
  (LENGTH input DIV 288) * 11790 <= bls_g2_msm_gas input
Proof
  Cases_on `LENGTH input DIV 288 = 0` >- simp[] >>
  simp_tac std_ss[bls_g2_msm_gas_def, LET_THM] >>
  once_rewrite_tac[GSYM saturated_charge] >>
  irule DIV_LE_MONOTONE >>
  simp[LE_MULT_LCANCEL, bls_g2_msm_discount_bounds]
QED

(* Raw operational rules deliberately separate the executable byte API
   from the mathematical refinement used by the public contracts below.
   Complete state equality preserves rollback snapshots and every other
   frame and field. Invalid paid inputs preserve the old return buffer. *)
Theorem precompile_bls_g2add_operational_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input ==>
  precompile_bls_g2add st =
    if ctxt.gasUsed + 600 <= ctxt.msgParams.gasLimit then
      case bls_g2add input of
        NONE =>
          (INR (SOME OutOfGas),
           st with contexts :=
             ((ctxt with gasUsed := ctxt.gasUsed + 600),rb)::rest)
      | SOME result =>
          (INR NONE,
           st with contexts :=
             ((ctxt with <| gasUsed := ctxt.gasUsed + 600;
                            returnData := result |>),rb)::rest)
    else (INR (SOME OutOfGas),st)
Proof
  strip_tac >>
  Cases_on `ctxt.gasUsed + 600 <= ctxt.msgParams.gasLimit` >>
  Cases_on `bls_g2add input` >>
  rw[precompile_bls_g2add_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def] >>
  simp[execution_state_component_equality, context_component_equality]
QED

Theorem precompile_bls_g2msm_operational_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input ==>
  precompile_bls_g2msm st =
    if ctxt.gasUsed + bls_g2_msm_gas input <= ctxt.msgParams.gasLimit then
      case bls_g2msm input of
        NONE =>
          (INR (SOME OutOfGas),
           st with contexts :=
             ((ctxt with gasUsed :=
                 ctxt.gasUsed + bls_g2_msm_gas input),rb)::rest)
      | SOME result =>
          (INR NONE,
           st with contexts :=
             ((ctxt with <| gasUsed := ctxt.gasUsed + bls_g2_msm_gas input;
                            returnData := result |>),rb)::rest)
    else (INR (SOME OutOfGas),st)
Proof
  strip_tac >>
  Cases_on `ctxt.gasUsed + bls_g2_msm_gas input <= ctxt.msgParams.gasLimit` >>
  Cases_on `bls_g2msm input` >> fs[bls_g2_msm_gas_def] >>
  rw[precompile_bls_g2msm_def, bls_g2_msm_discount_correct,
     get_call_data_def, consume_gas_def, bind_def, ignore_bind_def,
     get_current_context_def, return_def, assert_def, fail_def,
     set_current_context_def, set_return_data_def, finish_def] >>
  fs[execution_state_component_equality, context_component_equality]
QED

Theorem precompile_bls_g2add_insufficient_gas:
  st.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.gasLimit < ctxt.gasUsed + 600 ==>
  precompile_bls_g2add st = (INR (SOME OutOfGas),st)
Proof
  rw[precompile_bls_g2add_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def]
QED

Theorem precompile_bls_g2msm_insufficient_gas:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.msgParams.gasLimit < ctxt.gasUsed + bls_g2_msm_gas input ==>
  precompile_bls_g2msm st = (INR (SOME OutOfGas),st)
Proof
  strip_tac >>
  drule_all precompile_bls_g2msm_operational_contract >> simp[]
QED

Theorem precompile_bls_g2add_rejected_operational:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + 600 <= ctxt.msgParams.gasLimit /\
  bls_g2add input = NONE ==>
  precompile_bls_g2add st =
    (INR (SOME OutOfGas),
     st with contexts :=
       ((ctxt with gasUsed := ctxt.gasUsed + 600),rb)::rest)
Proof
  strip_tac >>
  drule_all precompile_bls_g2add_operational_contract >> simp[]
QED

Theorem precompile_bls_g2add_success_operational:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + 600 <= ctxt.msgParams.gasLimit /\
  bls_g2add input = SOME result ==>
  precompile_bls_g2add st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := ctxt.gasUsed + 600;
                      returnData := result |>),rb)::rest)
Proof
  strip_tac >>
  drule_all precompile_bls_g2add_operational_contract >> simp[]
QED

Theorem precompile_bls_g2msm_rejected_operational:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + bls_g2_msm_gas input <= ctxt.msgParams.gasLimit /\
  bls_g2msm input = NONE ==>
  precompile_bls_g2msm st =
    (INR (SOME OutOfGas),
     st with contexts :=
       ((ctxt with gasUsed :=
           ctxt.gasUsed + bls_g2_msm_gas input),rb)::rest)
Proof
  strip_tac >>
  drule_all precompile_bls_g2msm_operational_contract >> simp[]
QED

Theorem precompile_bls_g2msm_success_operational:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + bls_g2_msm_gas input <= ctxt.msgParams.gasLimit /\
  bls_g2msm input = SOME result ==>
  precompile_bls_g2msm st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := ctxt.gasUsed + bls_g2_msm_gas input;
                      returnData := result |>),rb)::rest)
Proof
  strip_tac >>
  drule_all precompile_bls_g2msm_operational_contract >> simp[]
QED

(* Fresh-call versions retain the insufficient-gas branch, so dispatch
   composition does not need an external gas sufficiency premise. *)
Theorem precompile_bls_g2add_fresh_operational_contract:
  st.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.data = buffer_of_list input /\
  ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
  precompile_bls_g2add st =
    if 600 <= ctxt.msgParams.gasLimit then
      case bls_g2add input of
        NONE =>
          (INR (SOME OutOfGas),
           st with contexts := ((ctxt with gasUsed := 600),rb)::rest)
      | SOME result =>
          (INR NONE,
           st with contexts :=
             ((ctxt with <| gasUsed := 600;
                            returnData := result |>),rb)::rest)
    else (INR (SOME OutOfGas),st)
Proof
  strip_tac >>
  `buffer_to_list ctxt.msgParams.data = input` by simp[] >>
  drule_all precompile_bls_g2add_operational_contract >> simp[]
QED

Theorem precompile_bls_g2msm_fresh_operational_contract:
  st.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.data = buffer_of_list input /\
  ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
  precompile_bls_g2msm st =
    if bls_g2_msm_gas input <= ctxt.msgParams.gasLimit then
      case bls_g2msm input of
        NONE =>
          (INR (SOME OutOfGas),
           st with contexts :=
             ((ctxt with gasUsed := bls_g2_msm_gas input),rb)::rest)
      | SOME result =>
          (INR NONE,
           st with contexts :=
             ((ctxt with <| gasUsed := bls_g2_msm_gas input;
                            returnData := result |>),rb)::rest)
    else (INR (SOME OutOfGas),st)
Proof
  strip_tac >>
  `buffer_to_list ctxt.msgParams.data = input` by simp[] >>
  drule_all precompile_bls_g2msm_operational_contract >> simp[]
QED

Theorem dispatch_bls_g2add_fresh_operational_contract:
  st.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.data = buffer_of_list input /\
  ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
  dispatch_precompiles 0xdw st =
    if 600 <= ctxt.msgParams.gasLimit then
      case bls_g2add input of
        NONE =>
          (INR (SOME OutOfGas),
           st with contexts := ((ctxt with gasUsed := 600),rb)::rest)
      | SOME result =>
          (INR NONE,
           st with contexts :=
             ((ctxt with <| gasUsed := 600;
                            returnData := result |>),rb)::rest)
    else (INR (SOME OutOfGas),st)
Proof
  strip_tac >>
  drule_all precompile_bls_g2add_fresh_operational_contract >>
  simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
    [dispatch_precompiles_def, wordsTheory.dimword_def]
QED

Theorem dispatch_bls_g2msm_fresh_operational_contract:
  st.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.data = buffer_of_list input /\
  ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
  dispatch_precompiles 0xew st =
    if bls_g2_msm_gas input <= ctxt.msgParams.gasLimit then
      case bls_g2msm input of
        NONE =>
          (INR (SOME OutOfGas),
           st with contexts :=
             ((ctxt with gasUsed := bls_g2_msm_gas input),rb)::rest)
      | SOME result =>
          (INR NONE,
           st with contexts :=
             ((ctxt with <| gasUsed := bls_g2_msm_gas input;
                            returnData := result |>),rb)::rest)
    else (INR (SOME OutOfGas),st)
Proof
  strip_tac >>
  drule_all precompile_bls_g2msm_fresh_operational_contract >>
  simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
    [dispatch_precompiles_def, wordsTheory.dimword_def]
QED

(* Transport the complete operational equalities through the independent
   byte-level mathematical refinements. These exported contracts mention
   bls12381_g2add_spec and bls12381_g2msm_spec, never executable validation
   or curve arithmetic. No new gas, fork, or scalar-range premise is added. *)
val precompile_bls_g2add_general_contract = save_thm
  ("precompile_bls_g2add_general_contract",
   REWRITE_RULE [bls_g2add_correct]
     precompile_bls_g2add_operational_contract);


val precompile_bls_g2add_rejected_input = save_thm
  ("precompile_bls_g2add_rejected_input",
   REWRITE_RULE [bls_g2add_correct]
     precompile_bls_g2add_rejected_operational);


val precompile_bls_g2add_success = save_thm
  ("precompile_bls_g2add_success",
   REWRITE_RULE [bls_g2add_correct]
     precompile_bls_g2add_success_operational);


val precompile_bls_g2add_contract = save_thm
  ("precompile_bls_g2add_contract",
   REWRITE_RULE [bls_g2add_correct]
     precompile_bls_g2add_fresh_operational_contract);


val dispatch_bls_g2add_contract = save_thm
  ("dispatch_bls_g2add_contract",
   REWRITE_RULE [bls_g2add_correct]
     dispatch_bls_g2add_fresh_operational_contract);

val precompile_bls_g2msm_general_contract = save_thm
  ("precompile_bls_g2msm_general_contract",
   REWRITE_RULE [bls_g2msm_correct]
     precompile_bls_g2msm_operational_contract);

val precompile_bls_g2msm_rejected_input = save_thm
  ("precompile_bls_g2msm_rejected_input",
   REWRITE_RULE [bls_g2msm_correct]
     precompile_bls_g2msm_rejected_operational);

val precompile_bls_g2msm_success = save_thm
  ("precompile_bls_g2msm_success",
   REWRITE_RULE [bls_g2msm_correct]
     precompile_bls_g2msm_success_operational);

val precompile_bls_g2msm_contract = save_thm
  ("precompile_bls_g2msm_contract",
   REWRITE_RULE [bls_g2msm_correct]
     precompile_bls_g2msm_fresh_operational_contract);

val dispatch_bls_g2msm_contract = save_thm
  ("dispatch_bls_g2msm_contract",
   REWRITE_RULE [bls_g2msm_correct]
     dispatch_bls_g2msm_fresh_operational_contract);
