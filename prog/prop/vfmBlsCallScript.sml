(* CALL clients for EIP-2537 G1/G2 addition and multiscalar multiplication.
   step_bls_g1add_points_exact and step_bls_g2add_points_exact return encoded
   group sums; step_bls_g1msm_points_exact and step_bls_g2msm_points_exact
   return encoded MSM sums, with corresponding SPEC_Call rules. Exact wire
   lengths, decoded-point conditions, MSM subgroup membership and sufficient
   forwarded gas remain premises. Failure rules cover invalid input and
   insufficient gas with exceptional settlement and rollback. *)

Theory vfmBlsCall
Ancestors
  vfmProg vfmCryptoCall vfmCryptoDispatch vfmBlsG1Correctness
  vfmBlsG2Correctness bls12381G1ApiCorrectness bls12381G2ApiCorrectness
  vfmContext list
Libs
  vfmCryptoCallLib

(* These are mathematical API contracts: full-group addition and subgroup
   MSM for G1/G2. Both MSM charges use independent EIP-2537 discount tables,
   including malformed lengths, zero pairs, integer flooring and saturation,
   not executable discount code. *)
Theorem witness_precompile_bls_g1add:
  bls12381_g1add_spec data = SOME output /\
  eip2537_g1add_gas <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 11w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_g1add_gas;
                     returnData := output|>,crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_bls_g1add_general_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  simp[crypto_precompile_dispatch]
QED

Theorem witness_precompile_bls_g1msm:
  bls12381_g1msm_spec data = SOME output /\
  eip2537_g1msm_gas data <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 12w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_g1msm_gas data;
                     returnData := output|>,crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_bls_g1msm_general_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  simp[crypto_precompile_dispatch]
QED

Theorem witness_precompile_bls_g2add:
  bls12381_g2add_spec data = SOME output /\ 600 <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 13w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := 600; returnData := output|>,crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_bls_g2add_general_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  simp[crypto_precompile_dispatch]
QED

(* Either a rejected mathematical input or an insufficient forwarded budget
   causes an exceptional callee exit. The primitive itself charges zero when
   the budget is insufficient; CALL settlement then consumes the entire
   forwarded budget in both cases and restores the saved rollback state. *)
Theorem witness_precompile_bls_g1add_failure:
  (bls12381_g1add_spec data = NONE \/ stipend < eip2537_g1add_gas) ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 11w st : unit execution_result) =
      (INR (SOME OutOfGas), st with contexts :=
        (ctxt with gasUsed :=
          (if eip2537_g1add_gas <= stipend then eip2537_g1add_gas else 0),crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_bls_g1add_general_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  Cases_on `eip2537_g1add_gas <= stipend` >>
  gvs[crypto_precompile_dispatch, execution_state_component_equality,
      context_component_equality]
QED

Theorem witness_precompile_bls_g1msm_failure:
  (bls12381_g1msm_spec data = NONE \/ stipend < eip2537_g1msm_gas data) ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 12w st : unit execution_result) =
      (INR (SOME OutOfGas), st with contexts :=
        (ctxt with gasUsed :=
          (if eip2537_g1msm_gas data <= stipend
           then eip2537_g1msm_gas data else 0),crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_bls_g1msm_general_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  Cases_on `eip2537_g1msm_gas data <= stipend` >>
  gvs[crypto_precompile_dispatch, execution_state_component_equality,
      context_component_equality]
QED

Theorem witness_precompile_bls_g2add_failure:
  (bls12381_g2add_spec data = NONE \/ stipend < 600) ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 13w st : unit execution_result) =
      (INR (SOME OutOfGas), st with contexts :=
        (ctxt with gasUsed := (if 600 <= stipend then 600 else 0),crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_bls_g2add_general_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  Cases_on `600 <= stipend` >>
  gvs[crypto_precompile_dispatch, execution_state_component_equality,
      context_component_equality]
QED

(* Wire/point-facing success witnesses expose canonical mathematical output.
   Addition has no subgroup premise. MSM retains its actual subgroup guard,
   nonempty fixed-width grammar, and unrestricted decoded 256-bit scalars. *)
Theorem witness_precompile_bls_g1add_points:
  LENGTH data = 256 /\
  bls12381_g1_wire_spec (TAKE 128 data) = SOME P /\
  bls12381_g1_wire_spec (DROP 128 data) = SOME Q /\
  eip2537_g1add_gas <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 11w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_g1add_gas;
          returnData := bls12381_g1_bytes (bls12381_g1_group.op P Q)|>,crb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST [`output` |->
    `bls12381_g1_bytes (bls12381_g1_group.op P Q)`]
    witness_precompile_bls_g1add) >>
  simp[bls12381_g1add_spec_def]
QED

Theorem witness_precompile_bls_g1msm_points:
  data <> [] /\ LENGTH data MOD 160 = 0 /\
  bls12381_g1_scalars_spec data = SOME ps /\
  EVERY (\(P,k). P IN bls12381_g1_subgroup.carrier) ps /\
  eip2537_g1msm_gas data <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 12w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_g1msm_gas data;
          returnData := bls12381_g1_bytes (bls12381_g1_msm_sum ps)|>,crb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST [`output` |->
    `bls12381_g1_bytes (bls12381_g1_msm_sum ps)`]
    witness_precompile_bls_g1msm) >>
  simp[bls12381_g1msm_spec_def]
QED

Theorem witness_precompile_bls_g2add_points:
  LENGTH data = 512 /\
  bls12381_g2_wire_spec (TAKE 256 data) = SOME P /\
  bls12381_g2_wire_spec (DROP 256 data) = SOME Q /\ 600 <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 13w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := 600;
          returnData := bls12381_g2_bytes (bls12381_g2_group.op P Q)|>,crb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST [`output` |->
    `bls12381_g2_bytes (bls12381_g2_group.op P Q)`]
    witness_precompile_bls_g2add) >>
  simp[bls12381_g2add_spec_def]
QED

(* The existing execution and separation-logic rules retain all call-entry,
   frame, access/delegation, balance/depth, memory-expansion and charging
   conditions. Only their entire primitive premise is discharged here.
   Success refunds unused forwarded gas and commits ordinary CALL value
   transfer; failure burns that budget and rolls the transfer back. *)
val bls_call_rule = vfmCryptoCallLib.call_rule
  [crypto_precompile_available, precompile_failure_charge_bound];

Theorem step_bls_g1add_success_exact =
  bls_call_rule witness_precompile_bls_g1add
    [`addr` |-> `11w:address`, `pg` |-> `eip2537_g1add_gas`, `out` |-> `output`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_g1add =
  bls_call_rule witness_precompile_bls_g1add
    [`addr` |-> `11w:address`, `pg` |-> `eip2537_g1add_gas`, `out` |-> `output`]
    SPEC_Call_precompile;

Theorem step_bls_g1msm_success_exact =
  bls_call_rule witness_precompile_bls_g1msm
    [`addr` |-> `12w:address`, `pg` |-> `eip2537_g1msm_gas data`, `out` |-> `output`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_g1msm =
  bls_call_rule witness_precompile_bls_g1msm
    [`addr` |-> `12w:address`, `pg` |-> `eip2537_g1msm_gas data`, `out` |-> `output`]
    SPEC_Call_precompile;

Theorem step_bls_g2add_success_exact =
  bls_call_rule witness_precompile_bls_g2add
    [`addr` |-> `13w:address`, `pg` |-> `600`, `out` |-> `output`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_g2add =
  bls_call_rule witness_precompile_bls_g2add
    [`addr` |-> `13w:address`, `pg` |-> `600`, `out` |-> `output`]
    SPEC_Call_precompile;

Theorem step_bls_g1add_points_exact =
  bls_call_rule witness_precompile_bls_g1add_points
    [`addr` |-> `11w:address`, `pg` |-> `eip2537_g1add_gas`,
     `out` |-> `bls12381_g1_bytes (bls12381_g1_group.op P Q)`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_g1add_points =
  bls_call_rule witness_precompile_bls_g1add_points
    [`addr` |-> `11w:address`, `pg` |-> `eip2537_g1add_gas`,
     `out` |-> `bls12381_g1_bytes (bls12381_g1_group.op P Q)`]
    SPEC_Call_precompile;

Theorem step_bls_g1msm_points_exact =
  bls_call_rule witness_precompile_bls_g1msm_points
    [`addr` |-> `12w:address`, `pg` |-> `eip2537_g1msm_gas data`,
     `out` |-> `bls12381_g1_bytes (bls12381_g1_msm_sum ps)`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_g1msm_points =
  bls_call_rule witness_precompile_bls_g1msm_points
    [`addr` |-> `12w:address`, `pg` |-> `eip2537_g1msm_gas data`,
     `out` |-> `bls12381_g1_bytes (bls12381_g1_msm_sum ps)`]
    SPEC_Call_precompile;

Theorem step_bls_g2add_points_exact =
  bls_call_rule witness_precompile_bls_g2add_points
    [`addr` |-> `13w:address`, `pg` |-> `600`,
     `out` |-> `bls12381_g2_bytes (bls12381_g2_group.op P Q)`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_g2add_points =
  bls_call_rule witness_precompile_bls_g2add_points
    [`addr` |-> `13w:address`, `pg` |-> `600`,
     `out` |-> `bls12381_g2_bytes (bls12381_g2_group.op P Q)`]
    SPEC_Call_precompile;

Theorem step_bls_g1add_failure_exact =
  bls_call_rule witness_precompile_bls_g1add_failure
    [`addr` |-> `11w:address`, `pg` |->
      `if eip2537_g1add_gas <= stipend then eip2537_g1add_gas else 0`]
    step_precompile_outofgas_exact;

Theorem SPEC_Call_bls_g1add_failure =
  bls_call_rule witness_precompile_bls_g1add_failure
    [`addr` |-> `11w:address`, `pg` |->
      `if eip2537_g1add_gas <= stipend then eip2537_g1add_gas else 0`]
    SPEC_Call_precompile_outofgas;

Theorem step_bls_g1msm_failure_exact =
  bls_call_rule witness_precompile_bls_g1msm_failure
    [`addr` |-> `12w:address`, `pg` |->
      `if eip2537_g1msm_gas data <= stipend then eip2537_g1msm_gas data else 0`]
    step_precompile_outofgas_exact;

Theorem SPEC_Call_bls_g1msm_failure =
  bls_call_rule witness_precompile_bls_g1msm_failure
    [`addr` |-> `12w:address`, `pg` |->
      `if eip2537_g1msm_gas data <= stipend then eip2537_g1msm_gas data else 0`]
    SPEC_Call_precompile_outofgas;

Theorem step_bls_g2add_failure_exact =
  bls_call_rule witness_precompile_bls_g2add_failure
    [`addr` |-> `13w:address`, `pg` |-> `if 600 <= stipend then 600 else 0`]
    step_precompile_outofgas_exact;

Theorem SPEC_Call_bls_g2add_failure =
  bls_call_rule witness_precompile_bls_g2add_failure
    [`addr` |-> `13w:address`, `pg` |-> `if 600 <= stipend then 600 else 0`]
    SPEC_Call_precompile_outofgas;

(* G2 MSM uses the final mathematical API refinement, not the earlier
   operational wrapper. Its field/curve validity and subgroup requirements
   are retained by the independent wire grammar and subgroup predicate. *)
Theorem witness_precompile_bls_g2msm:
  bls12381_g2msm_spec data = SOME output /\
  bls_g2_msm_gas data <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 14w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := bls_g2_msm_gas data;
                     returnData := output|>,crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_bls_g2msm_general_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  simp[crypto_precompile_dispatch]
QED

Theorem witness_precompile_bls_g2msm_failure:
  (bls12381_g2msm_spec data = NONE \/ stipend < bls_g2_msm_gas data) ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 14w st : unit execution_result) =
      (INR (SOME OutOfGas), st with contexts :=
        (ctxt with gasUsed :=
          (if bls_g2_msm_gas data <= stipend
           then bls_g2_msm_gas data else 0),crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_bls_g2msm_general_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  Cases_on `bls_g2_msm_gas data <= stipend` >>
  gvs[crypto_precompile_dispatch, execution_state_component_equality,
      context_component_equality]
QED

(* Scalars are decoded unsigned 256-bit naturals, without a scalar<r
   condition. Only the mathematical points have the protocol subgroup guard.
   The sequential 288-byte wire grammar retains list order and field bounds. *)
Theorem witness_precompile_bls_g2msm_points:
  data <> [] /\ LENGTH data MOD 288 = 0 /\
  bls12381_g2_scalars_spec data = SOME ps /\
  EVERY (\(P,k). P IN bls12381_g2_subgroup.carrier) ps /\
  bls_g2_msm_gas data <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 14w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := bls_g2_msm_gas data;
          returnData := bls12381_g2_bytes (bls12381_g2_msm_sum ps)|>,crb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST [`output` |->
    `bls12381_g2_bytes (bls12381_g2_msm_sum ps)`]
    witness_precompile_bls_g2msm) >>
  simp[bls12381_g2msm_spec_def]
QED

Theorem step_bls_g2msm_success_exact =
  bls_call_rule witness_precompile_bls_g2msm
    [`addr` |-> `14w:address`, `pg` |-> `bls_g2_msm_gas data`, `out` |-> `output`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_g2msm =
  bls_call_rule witness_precompile_bls_g2msm
    [`addr` |-> `14w:address`, `pg` |-> `bls_g2_msm_gas data`, `out` |-> `output`]
    SPEC_Call_precompile;

Theorem step_bls_g2msm_points_exact =
  bls_call_rule witness_precompile_bls_g2msm_points
    [`addr` |-> `14w:address`, `pg` |-> `bls_g2_msm_gas data`,
     `out` |-> `bls12381_g2_bytes (bls12381_g2_msm_sum ps)`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_g2msm_points =
  bls_call_rule witness_precompile_bls_g2msm_points
    [`addr` |-> `14w:address`, `pg` |-> `bls_g2_msm_gas data`,
     `out` |-> `bls12381_g2_bytes (bls12381_g2_msm_sum ps)`]
    SPEC_Call_precompile;

Theorem step_bls_g2msm_failure_exact =
  bls_call_rule witness_precompile_bls_g2msm_failure
    [`addr` |-> `14w:address`, `pg` |->
      `if bls_g2_msm_gas data <= stipend then bls_g2_msm_gas data else 0`]
    step_precompile_outofgas_exact;

Theorem SPEC_Call_bls_g2msm_failure =
  bls_call_rule witness_precompile_bls_g2msm_failure
    [`addr` |-> `14w:address`, `pg` |->
      `if bls_g2_msm_gas data <= stipend then bls_g2_msm_gas data else 0`]
    SPEC_Call_precompile_outofgas;
