(* CALL clients for EIP-2537 field-to-curve maps, not hash-to-curve.
   step_bls_map_fp_to_g1_field_exact and step_bls_map_fp2_to_g2_field_exact
   (and matching SPEC_Call rules) return encodings of the independent
   mathematical maps for canonical 64-byte Fp or 128-byte c0 || c1 Fp2 input
   and sufficient gas. Point-facing rules identify the same outputs;
   invalid-wire and failure rules settle flag zero, full forwarded-gas burn
   and rollback under the shared caller-state premises. *)

Theory vfmBlsMapCall
Ancestors
  vfmProg vfmCryptoCall vfmCryptoDispatch vfmBlsMapG1Correctness
  bls12381MapG1Refinement bls12381FieldCorrectness
  vfmBlsMapG2Correctness bls12381MapG2Refinement
  vfmContext list
Libs
  vfmCryptoCallLib

(* MAP_FP_TO_G1 consumes one canonical 64-byte field element. It is not a
   byte-message hash-to-curve API. Its independent mathematical map includes
   the specified rational map and cofactor operation; no executable SSWU,
   isogeny, or point-arithmetic behavior is assumed by these client rules. *)
Theorem witness_precompile_bls_map_fp_to_g1:
  bls12381_map_fp_to_g1_spec data = SOME output /\
  eip2537_map_fp_to_g1_gas <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 16w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_map_fp_to_g1_gas;
                     returnData := output|>,crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_bls_map_fp_to_g1_general_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  simp[crypto_precompile_dispatch]
QED

Theorem witness_precompile_bls_map_fp_to_g1_failure:
  (bls12381_map_fp_to_g1_spec data = NONE \/
   stipend < eip2537_map_fp_to_g1_gas) ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 16w st : unit execution_result) =
      (INR (SOME OutOfGas), st with contexts :=
        (ctxt with gasUsed :=
          (if eip2537_map_fp_to_g1_gas <= stipend
           then eip2537_map_fp_to_g1_gas else 0),crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_bls_map_fp_to_g1_general_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  Cases_on `eip2537_map_fp_to_g1_gas <= stipend` >>
  gvs[crypto_precompile_dispatch, execution_state_component_equality,
      context_component_equality]
QED

(* Canonical field/function-facing form. The output is the independent G1
   wire encoding of the mathematical map, not an implementation triple. *)
Theorem witness_precompile_bls_map_fp_to_g1_field:
  LENGTH data = 64 /\ num_of_be_bytes data = u /\
  u IN bls12381_base_field.carrier /\
  eip2537_map_fp_to_g1_gas <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 16w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_map_fp_to_g1_gas;
          returnData := bls12381_g1_bytes (bls12381_map_g1_point u)|>,crb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST [`output` |->
    `bls12381_g1_bytes (bls12381_map_g1_point u)`]
    witness_precompile_bls_map_fp_to_g1) >>
  simp[bls12381_map_fp_to_g1_spec_def]
QED

(* Relational point-facing form. Canonical field membership discharges the
   uniqueness theorem's domain; it is not left as an unproved premise. *)
Theorem witness_precompile_bls_map_fp_to_g1_point:
  LENGTH data = 64 /\ num_of_be_bytes data = u /\
  u IN bls12381_base_field.carrier /\ bls12381_map_g1_spec u P /\
  eip2537_map_fp_to_g1_gas <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 16w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_map_fp_to_g1_gas;
                     returnData := bls12381_g1_bytes P|>,crb)::rest)
Proof
  strip_tac >>
  `P = bls12381_map_g1_point u` by
    metis_tac[bls12381_map_g1_point_unique, bls12381_base_carrier] >>
  mp_tac witness_precompile_bls_map_fp_to_g1_field >> simp[]
QED

(* Reuse the actual CALL execution and separation-logic framework. Every
   inherited entry/frame, access/delegation, balance/depth, memory-expansion
   and charging invariant remains explicit. The mathematical witnesses
   discharge the entire primitive premise, including supported-fork dispatch. *)
val bls_map_call_rule = vfmCryptoCallLib.call_rule
  [crypto_precompile_available, precompile_failure_charge_bound];

(* Success pushes one, copies up to retSize canonical result bytes to caller
   memory, refunds unused forwarded gas, and commits ordinary CALL value. *)
Theorem step_bls_map_fp_to_g1_success_exact =
  bls_map_call_rule witness_precompile_bls_map_fp_to_g1
    [`addr` |-> `16w:address`, `pg` |-> `eip2537_map_fp_to_g1_gas`,
     `out` |-> `output`] step_precompile_success_exact;

Theorem SPEC_Call_bls_map_fp_to_g1 =
  bls_map_call_rule witness_precompile_bls_map_fp_to_g1
    [`addr` |-> `16w:address`, `pg` |-> `eip2537_map_fp_to_g1_gas`,
     `out` |-> `output`] SPEC_Call_precompile;

Theorem step_bls_map_fp_to_g1_field_exact =
  bls_map_call_rule witness_precompile_bls_map_fp_to_g1_field
    [`addr` |-> `16w:address`, `pg` |-> `eip2537_map_fp_to_g1_gas`,
     `out` |-> `bls12381_g1_bytes (bls12381_map_g1_point u)`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_map_fp_to_g1_field =
  bls_map_call_rule witness_precompile_bls_map_fp_to_g1_field
    [`addr` |-> `16w:address`, `pg` |-> `eip2537_map_fp_to_g1_gas`,
     `out` |-> `bls12381_g1_bytes (bls12381_map_g1_point u)`]
    SPEC_Call_precompile;

Theorem step_bls_map_fp_to_g1_point_exact =
  bls_map_call_rule witness_precompile_bls_map_fp_to_g1_point
    [`addr` |-> `16w:address`, `pg` |-> `eip2537_map_fp_to_g1_gas`,
     `out` |-> `bls12381_g1_bytes P`] step_precompile_success_exact;

Theorem SPEC_Call_bls_map_fp_to_g1_point =
  bls_map_call_rule witness_precompile_bls_map_fp_to_g1_point
    [`addr` |-> `16w:address`, `pg` |-> `eip2537_map_fp_to_g1_gas`,
     `out` |-> `bls12381_g1_bytes P`] SPEC_Call_precompile;

(* Invalid mathematical input or insufficient forwarded gas pushes zero,
   returns no bytes, consumes the forwarded budget and rolls back value.
   The caller's access/delegation preparation and untouched fields remain. *)
Theorem step_bls_map_fp_to_g1_failure_exact =
  bls_map_call_rule witness_precompile_bls_map_fp_to_g1_failure
    [`addr` |-> `16w:address`, `pg` |->
      `if eip2537_map_fp_to_g1_gas <= stipend
       then eip2537_map_fp_to_g1_gas else 0`] step_precompile_outofgas_exact;

Theorem SPEC_Call_bls_map_fp_to_g1_failure =
  bls_map_call_rule witness_precompile_bls_map_fp_to_g1_failure
    [`addr` |-> `16w:address`, `pg` |->
      `if eip2537_map_fp_to_g1_gas <= stipend
       then eip2537_map_fp_to_g1_gas else 0`] SPEC_Call_precompile_outofgas;

Theorem step_bls_map_fp_to_g1_invalid_wire_exact =
  REWRITE_RULE [bls12381_map_fp_to_g1_spec_rejection]
    step_bls_map_fp_to_g1_failure_exact;

Theorem SPEC_Call_bls_map_fp_to_g1_invalid_wire =
  REWRITE_RULE [bls12381_map_fp_to_g1_spec_rejection]
    SPEC_Call_bls_map_fp_to_g1_failure;

(* EIP-2537 MAP_FP2_TO_G2: canonical c0 || c1, not hash-to-curve. *)
Theorem witness_precompile_bls_map_fp2_to_g2:
  bls12381_map_fp2_to_g2_spec data = SOME output /\
  eip2537_map_fp2_to_g2_gas <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 17w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_map_fp2_to_g2_gas;
                     returnData := output|>,crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_bls_map_fp2_to_g2_general_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  simp[crypto_precompile_dispatch]
QED

Theorem witness_precompile_bls_map_fp2_to_g2_failure:
  (bls12381_map_fp2_to_g2_spec data = NONE \/
   stipend < eip2537_map_fp2_to_g2_gas) ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 17w st : unit execution_result) =
      (INR (SOME OutOfGas), st with contexts :=
        (ctxt with gasUsed :=
          (if eip2537_map_fp2_to_g2_gas <= stipend
           then eip2537_map_fp2_to_g2_gas else 0),crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_bls_map_fp2_to_g2_general_contract) >>
  disch_then (qspec_then `data` mp_tac) >>
  Cases_on `eip2537_map_fp2_to_g2_gas <= stipend` >>
  gvs[crypto_precompile_dispatch, execution_state_component_equality,
      context_component_equality]
QED

(* Canonical field/function-facing form. The output is the independent G2
   wire encoding of the mathematical map, not an implementation triple. *)
Theorem witness_precompile_bls_map_fp2_to_g2_field:
  LENGTH data = 128 /\
  num_of_be_bytes (TAKE 64 data) = a /\
  num_of_be_bytes (DROP 64 data) = b /\
  a IN bls12381_base_field.carrier /\ b IN bls12381_base_field.carrier /\
  eip2537_map_fp2_to_g2_gas <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 17w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_map_fp2_to_g2_gas;
          returnData := bls12381_g2_bytes (bls12381_map_g2 (fp2_of_pair bls12381_p (a,b)))|>,crb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST [`output` |->
    `bls12381_g2_bytes (bls12381_map_g2 (fp2_of_pair bls12381_p (a,b)))`]
    witness_precompile_bls_map_fp2_to_g2) >>
  simp[bls12381_map_fp2_to_g2_spec_def, LET_THM]
QED

(* Point-facing form of the independent mathematical map. *)
Theorem witness_precompile_bls_map_fp2_to_g2_point:
  LENGTH data = 128 /\
  num_of_be_bytes (TAKE 64 data) = a /\
  num_of_be_bytes (DROP 64 data) = b /\
  a IN bls12381_base_field.carrier /\ b IN bls12381_base_field.carrier /\ P = bls12381_map_g2 (fp2_of_pair bls12381_p (a,b)) /\
  eip2537_map_fp2_to_g2_gas <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 17w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_map_fp2_to_g2_gas;
                     returnData := bls12381_g2_bytes P|>,crb)::rest)
Proof
  strip_tac >>
  mp_tac witness_precompile_bls_map_fp2_to_g2_field >> simp[]
QED

(* Success pushes one, copies up to retSize canonical result bytes to caller
   memory, refunds unused forwarded gas, and commits ordinary CALL value. *)
Theorem step_bls_map_fp2_to_g2_success_exact =
  bls_map_call_rule witness_precompile_bls_map_fp2_to_g2
    [`addr` |-> `17w:address`, `pg` |-> `eip2537_map_fp2_to_g2_gas`,
     `out` |-> `output`] step_precompile_success_exact;

Theorem SPEC_Call_bls_map_fp2_to_g2 =
  bls_map_call_rule witness_precompile_bls_map_fp2_to_g2
    [`addr` |-> `17w:address`, `pg` |-> `eip2537_map_fp2_to_g2_gas`,
     `out` |-> `output`] SPEC_Call_precompile;

Theorem step_bls_map_fp2_to_g2_field_exact =
  bls_map_call_rule witness_precompile_bls_map_fp2_to_g2_field
    [`addr` |-> `17w:address`, `pg` |-> `eip2537_map_fp2_to_g2_gas`,
     `out` |-> `bls12381_g2_bytes (bls12381_map_g2 (fp2_of_pair bls12381_p (a,b)))`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_map_fp2_to_g2_field =
  bls_map_call_rule witness_precompile_bls_map_fp2_to_g2_field
    [`addr` |-> `17w:address`, `pg` |-> `eip2537_map_fp2_to_g2_gas`,
     `out` |-> `bls12381_g2_bytes (bls12381_map_g2 (fp2_of_pair bls12381_p (a,b)))`]
    SPEC_Call_precompile;

Theorem step_bls_map_fp2_to_g2_point_exact =
  bls_map_call_rule witness_precompile_bls_map_fp2_to_g2_point
    [`addr` |-> `17w:address`, `pg` |-> `eip2537_map_fp2_to_g2_gas`,
     `out` |-> `bls12381_g2_bytes P`] step_precompile_success_exact;

Theorem SPEC_Call_bls_map_fp2_to_g2_point =
  bls_map_call_rule witness_precompile_bls_map_fp2_to_g2_point
    [`addr` |-> `17w:address`, `pg` |-> `eip2537_map_fp2_to_g2_gas`,
     `out` |-> `bls12381_g2_bytes P`] SPEC_Call_precompile;

(* Invalid mathematical input or insufficient forwarded gas pushes zero,
   returns no bytes, consumes the forwarded budget and rolls back value.
   The caller's access/delegation preparation and untouched fields remain. *)
Theorem step_bls_map_fp2_to_g2_failure_exact =
  bls_map_call_rule witness_precompile_bls_map_fp2_to_g2_failure
    [`addr` |-> `17w:address`, `pg` |->
      `if eip2537_map_fp2_to_g2_gas <= stipend
       then eip2537_map_fp2_to_g2_gas else 0`] step_precompile_outofgas_exact;

Theorem SPEC_Call_bls_map_fp2_to_g2_failure =
  bls_map_call_rule witness_precompile_bls_map_fp2_to_g2_failure
    [`addr` |-> `17w:address`, `pg` |->
      `if eip2537_map_fp2_to_g2_gas <= stipend
       then eip2537_map_fp2_to_g2_gas else 0`] SPEC_Call_precompile_outofgas;

Theorem step_bls_map_fp2_to_g2_invalid_wire_exact =
  REWRITE_RULE [bls12381_map_fp2_to_g2_spec_rejection]
    step_bls_map_fp2_to_g2_failure_exact;

Theorem SPEC_Call_bls_map_fp2_to_g2_invalid_wire =
  REWRITE_RULE [bls12381_map_fp2_to_g2_spec_rejection]
    SPEC_Call_bls_map_fp2_to_g2_failure;
