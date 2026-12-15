(* Exact BN254 and BLS12-381 pairing-product CALL clients.
   step_bn254_pairing_points_exact and step_bls_pairing_points_exact, with
   SPEC_Call counterparts, return the 32-byte Boolean for the independent
   mathematical pairing product being one, given admissible decoding and
   sufficient gas. Closed clients discharge accumulator/Miller refinements;
   generic conditional forms remain available. BN254 accepts an empty true
   product, whereas BLS rejects empty input and requires subgroup checks.
   Failure rules describe exceptional gas/rollback settlement. *)

Theory vfmPairingCall
Ancestors
  vfmProg vfmCryptoCall vfmCryptoDispatch vfmBn254PairingCorrectness
  vfmBlsPairingCorrectness bls12381PairingApiCorrectness
  bn254PairingCorrectness
  vfmContext
  arithmetic list rich_list pair
Libs
  vfmCryptoCallLib

(* These rules use the existing CALL semantics, including access/delegation,
   balance/depth, static-call, memory-expansion and forwarded-gas conditions.
   The destination selects the precompile even when its account delegates.
   The independent mathematical product, not an executable pairing result,
   is the successful-operation premise.

   Generic refinement helpers retain their exact mathematical premises.
   Both selected mathematical models discharge those premises below using
   the closed native Miller theorems, on the full admitted input domains. *)

Theorem pairing_call_boolean_encodings:
  bn254_pairing_boolean_bytes b =
    REPLICATE 31 (0w:word8) ++ [if b then 1w else 0w] /\
  LENGTH (bls12381_pairing_bool_bytes b) = 32
Proof
  Cases_on `b` >> EVAL_TAC
QED

Theorem witness_precompile_bn254_pairing_from_accumulator_refinement:
  acc_rel bn254$poly12_one model_one /\
  (!res a p q. acc_rel res a /\ bn254_pairing_admissible p q ==>
    acc_rel (bn254_pairing_acc_step res p q)
      (model_mul a (model_pair
        (bn254_wire_point p,bn254_g2_wire_point q)))) /\
  (!res a. acc_rel res a ==>
    (bn254$final_exponentiation res = bn254$poly12_one <=>
     a = model_one)) /\
  bn254_pairing_bytes_spec model_mul model_one model_pair data = SOME output /\
  34000 * (LENGTH data DIV 192) + 45000 <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 8w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := 34000 * (LENGTH data DIV 192) + 45000;
                     returnData := output|>,crb)::rest)
Proof
  rpt strip_tac >>
  (fn (asl,w) =>
    let
      val vars = free_varsl (w::asl)
      fun model n =
        valOf (List.find (fn v => fst (dest_var v) = n) vars)
      val contract = ISPECL
        (map model ["acc_rel","model_mul","model_one","model_pair"])
        bn254_pairing_precompile_refinement
      val h = Q.SPECL [`st`,`ctxt`,`crb`,`rest`,`data`] (UNDISCH contract)
      val subst = match_type (type_of (lhs (rand (concl h))))
        (type_of (lhs w))
    in
      (mp_tac (DISCH_ALL (INST_TYPE subst h)) >>
       simp[crypto_precompile_dispatch]) (asl,w)
    end)
QED

Theorem witness_precompile_bn254_pairing_points_from_accumulator_refinement:
  acc_rel bn254$poly12_one model_one /\
  (!res a p q. acc_rel res a /\ bn254_pairing_admissible p q ==>
    acc_rel (bn254_pairing_acc_step res p q)
      (model_mul a (model_pair
        (bn254_wire_point p,bn254_g2_wire_point q)))) /\
  (!res a. acc_rel res a ==>
    (bn254$final_exponentiation res = bn254$poly12_one <=>
     a = model_one)) /\
  bn254_pairing_decode data = SOME ps /\
  (FOLDL (\acc pq. model_mul acc (model_pair pq)) model_one ps =
     model_one <=> b) /\
  34000 * (LENGTH data DIV 192) + 45000 <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 8w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := 34000 * (LENGTH data DIV 192) + 45000;
          returnData := bn254_pairing_boolean_bytes b|>,crb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST [`output` |-> `bn254_pairing_boolean_bytes b`]
    witness_precompile_bn254_pairing_from_accumulator_refinement) >>
  simp[bn254_pairing_bytes_spec_def, bn254_pairing_product_def]
QED

Theorem witness_precompile_bls_pairing_from_miller_refinement:
  bls12381_pairing_miller_refinement math_pair /\
  bls12381_pairing_bytes_spec math_pair data = SOME output /\
  eip2537_pairing_gas data <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 15w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_pairing_gas data;
                     returnData := output|>,crb)::rest)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    precompile_bls_pairing_contract_from_miller_refinement) >>
  disch_then (qspecl_then [`st`,`ctxt`,`crb`,`rest`,`data`] mp_tac) >>
  simp[crypto_precompile_dispatch]
QED

Theorem witness_precompile_bls_pairing_points_from_miller_refinement:
  bls12381_pairing_miller_refinement math_pair /\
  bls12381_pairing_inputs_spec data = SOME ps /\
  (bls12381_pairing_product math_pair ps = bls12381_fp12.prod.id <=> b) /\
  eip2537_pairing_gas data <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 15w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_pairing_gas data;
          returnData := bls12381_pairing_bool_bytes b|>,crb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST [`output` |-> `bls12381_pairing_bool_bytes b`]
    witness_precompile_bls_pairing_from_miller_refinement) >>
  simp[bls12381_pairing_bytes_spec_def]
QED

(* Rejection and gas failure require no Miller theorem. Charging happens
   before a malformed encoding or a subgroup failure is reported. When the
   budget cannot cover the charge, consume_gas leaves primitive gasUsed at
   zero. In either case the ordinary CALL exception settlement burns all
   forwarded gas, clears returndata and rolls back the value transfer. *)
Theorem witness_precompile_bn254_pairing_failure:
  (bn254_pairing_decode data = NONE \/
   stipend < 34000 * (LENGTH data DIV 192) + 45000) ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 8w st : unit execution_result) =
      (INR (SOME OutOfGas), st with contexts :=
        (ctxt with gasUsed :=
          (if 34000 * (LENGTH data DIV 192) + 45000 <= stipend
           then 34000 * (LENGTH data DIV 192) + 45000 else 0),crb)::rest)
Proof
  rpt strip_tac >>
  Cases_on `34000 * (LENGTH data DIV 192) + 45000 <= stipend`
  >- (mp_tac (Q.SPECL [`st`,`ctxt`,`crb`,`rest`,`data`]
        (INST_TYPE [alpha |-> ``:unit``]
          bn254_pairing_precompile_rejection)) >>
      simp[crypto_precompile_dispatch] >> metis_tac[NOT_LESS_EQUAL]) >>
  mp_tac (Q.SPECL [`st`,`ctxt`,`crb`,`rest`,`data`]
    (INST_TYPE [alpha |-> ``:unit``]
      bn254_pairing_precompile_insufficient_gas)) >>
  gvs[crypto_precompile_dispatch, execution_state_component_equality,
      context_component_equality, NOT_LESS_EQUAL]
QED

Theorem witness_precompile_bls_pairing_failure:
  (bls12381_pairing_inputs_spec data = NONE \/
   stipend < eip2537_pairing_gas data) ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 15w st : unit execution_result) =
      (INR (SOME OutOfGas), st with contexts :=
        (ctxt with gasUsed :=
          (if eip2537_pairing_gas data <= stipend
           then eip2537_pairing_gas data else 0),crb)::rest)
Proof
  rpt strip_tac >>
  Cases_on `eip2537_pairing_gas data <= stipend`
  >- (mp_tac (INST_TYPE [alpha |-> ``:unit``]
        (Q.INST [`input` |-> `data`,`rb` |-> `crb`]
          precompile_bls_pairing_rejected_input)) >>
      simp[crypto_precompile_dispatch] >> metis_tac[NOT_LESS_EQUAL]) >>
  mp_tac (INST_TYPE [alpha |-> ``:unit``]
    (Q.INST [`input` |-> `data`,`rb` |-> `crb`]
      precompile_bls_pairing_insufficient_gas)) >>
  gvs[crypto_precompile_dispatch, execution_state_component_equality,
      context_component_equality, NOT_LESS_EQUAL]
QED

(* EIP-197's empty product is accepted, returns canonical true and costs
   45000. Its proof needs only the identity case of final exponentiation. *)
Theorem witness_precompile_bn254_pairing_empty:
  data = [] /\ 45000 <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 8w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := 45000;
          returnData := bn254_pairing_boolean_bytes T|>,crb)::rest)
Proof
  rpt strip_tac >>
  `bn254$final_exponentiation bn254$poly12_one = bn254$poly12_one` by
    (mp_tac (CONJUNCT1 (Q.INST [`p` |-> `(0,0)`]
      bn254_pairing_infinity)) >>
     simp[bn254Theory.pairing_def, bn254_pairing_miller_infinity]) >>
  mp_tac (Q.SPECL [`st`,`ctxt`,`crb`,`rest`,`data`,`bn254$poly12_one`]
    (INST_TYPE [alpha |-> ``:unit``] bn254_pairing_precompile_success)) >>
  simp[crypto_precompile_dispatch, bn254_pairing_ecpairing_empty]
QED

(* EIP-2537 instead rejects the empty input, after the base charge if that
   charge fits the forwarded budget. *)
Theorem witness_precompile_bls_pairing_empty:
  data = [] ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 15w st : unit execution_result) =
      (INR (SOME OutOfGas), st with contexts :=
        (ctxt with gasUsed :=
          (if 37700 <= stipend then 37700 else 0),crb)::rest)
Proof
  strip_tac >>
  mp_tac witness_precompile_bls_pairing_failure >>
  simp[bls12381_pairing_inputs_spec_def, eip2537_pairing_gas_def]
QED

(* Discharge the entire primitive premise of the existing step/SPEC rules.
   Any mathematical refinement is discharged into the exported implication,
   never retained as a hidden HOL hypothesis. For both Boolean values, the
   success rule pushes caller flag 1, retains all 32 returndata bytes, copies
   TAKE retSize output to memory and refunds stipend minus the exact charge.
   In particular encoded false is not an exceptional CALL. *)
val pairing_call_rule = vfmCryptoCallLib.call_rule
  [crypto_precompile_available, precompile_failure_charge_bound];

Theorem step_bn254_pairing_success_from_accumulator_refinement =
  pairing_call_rule
    witness_precompile_bn254_pairing_from_accumulator_refinement
    [`addr` |-> `8w:address`,
     `pg` |-> `34000 * (LENGTH data DIV 192) + 45000`,
     `out` |-> `output`]
    step_precompile_success_exact;

Theorem SPEC_Call_bn254_pairing_from_accumulator_refinement =
  pairing_call_rule
    witness_precompile_bn254_pairing_from_accumulator_refinement
    [`addr` |-> `8w:address`,
     `pg` |-> `34000 * (LENGTH data DIV 192) + 45000`,
     `out` |-> `output`]
    SPEC_Call_precompile;

Theorem step_bn254_pairing_points_from_accumulator_refinement =
  pairing_call_rule
    witness_precompile_bn254_pairing_points_from_accumulator_refinement
    [`addr` |-> `8w:address`,
     `pg` |-> `34000 * (LENGTH data DIV 192) + 45000`,
     `out` |-> `bn254_pairing_boolean_bytes b`]
    step_precompile_success_exact;

Theorem SPEC_Call_bn254_pairing_points_from_accumulator_refinement =
  pairing_call_rule
    witness_precompile_bn254_pairing_points_from_accumulator_refinement
    [`addr` |-> `8w:address`,
     `pg` |-> `34000 * (LENGTH data DIV 192) + 45000`,
     `out` |-> `bn254_pairing_boolean_bytes b`]
    SPEC_Call_precompile;

Theorem step_bls_pairing_success_from_miller_refinement =
  pairing_call_rule witness_precompile_bls_pairing_from_miller_refinement
    [`addr` |-> `15w:address`, `pg` |-> `eip2537_pairing_gas data`,
     `out` |-> `output`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_pairing_from_miller_refinement =
  pairing_call_rule witness_precompile_bls_pairing_from_miller_refinement
    [`addr` |-> `15w:address`, `pg` |-> `eip2537_pairing_gas data`,
     `out` |-> `output`]
    SPEC_Call_precompile;

Theorem step_bls_pairing_points_from_miller_refinement =
  pairing_call_rule witness_precompile_bls_pairing_points_from_miller_refinement
    [`addr` |-> `15w:address`, `pg` |-> `eip2537_pairing_gas data`,
     `out` |-> `bls12381_pairing_bool_bytes b`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_pairing_points_from_miller_refinement =
  pairing_call_rule witness_precompile_bls_pairing_points_from_miller_refinement
    [`addr` |-> `15w:address`, `pg` |-> `eip2537_pairing_gas data`,
     `out` |-> `bls12381_pairing_bool_bytes b`]
    SPEC_Call_precompile;

Theorem step_bn254_pairing_failure_exact =
  pairing_call_rule witness_precompile_bn254_pairing_failure
    [`addr` |-> `8w:address`, `pg` |->
      `if 34000 * (LENGTH data DIV 192) + 45000 <= stipend
       then 34000 * (LENGTH data DIV 192) + 45000 else 0`]
    step_precompile_outofgas_exact;

Theorem SPEC_Call_bn254_pairing_failure =
  pairing_call_rule witness_precompile_bn254_pairing_failure
    [`addr` |-> `8w:address`, `pg` |->
      `if 34000 * (LENGTH data DIV 192) + 45000 <= stipend
       then 34000 * (LENGTH data DIV 192) + 45000 else 0`]
    SPEC_Call_precompile_outofgas;

Theorem step_bls_pairing_failure_exact =
  pairing_call_rule witness_precompile_bls_pairing_failure
    [`addr` |-> `15w:address`, `pg` |->
      `if eip2537_pairing_gas data <= stipend
       then eip2537_pairing_gas data else 0`]
    step_precompile_outofgas_exact;

Theorem SPEC_Call_bls_pairing_failure =
  pairing_call_rule witness_precompile_bls_pairing_failure
    [`addr` |-> `15w:address`, `pg` |->
      `if eip2537_pairing_gas data <= stipend
       then eip2537_pairing_gas data else 0`]
    SPEC_Call_precompile_outofgas;

Theorem step_bn254_pairing_empty_exact =
  pairing_call_rule witness_precompile_bn254_pairing_empty
    [`addr` |-> `8w:address`, `pg` |-> `45000`,
     `out` |-> `bn254_pairing_boolean_bytes T`]
    step_precompile_success_exact;

Theorem SPEC_Call_bn254_pairing_empty =
  pairing_call_rule witness_precompile_bn254_pairing_empty
    [`addr` |-> `8w:address`, `pg` |-> `45000`,
     `out` |-> `bn254_pairing_boolean_bytes T`]
    SPEC_Call_precompile;

Theorem step_bls_pairing_empty_exact =
  pairing_call_rule witness_precompile_bls_pairing_empty
    [`addr` |-> `15w:address`, `pg` |->
      `if 37700 <= stipend then 37700 else 0`]
    step_precompile_outofgas_exact;

Theorem SPEC_Call_bls_pairing_empty =
  pairing_call_rule witness_precompile_bls_pairing_empty
    [`addr` |-> `15w:address`, `pg` |->
      `if 37700 <= stipend then 37700 else 0`]
    SPEC_Call_precompile_outofgas;

(* Closed EIP-197 clients. The callback is the independently defined
   geometric optimal-Ate fraction on the original named G2/G1 groups.
   The actual raw-Miller proof, including infinity and all admissible
   inputs, discharges every accumulator-refinement premise here. *)
Theorem bn254_pairing_call_product_bytes:
  bn254_pairing_decode data = SOME ps ==>
  bn254_pairing_spec data =
    SOME (bn254_pairing_boolean_bytes
      (FOLDL (\acc pq. bn254_fp12.prod.op acc
        (bn254_math_pair (SND pq) (FST pq)))
        bn254_fp12.prod.id ps = bn254_fp12.prod.id))
Proof
  simp[bn254_pairing_spec_def, bn254_pairing_bytes_spec_def,
       bn254_pairing_product_def]
QED

Theorem witness_precompile_bn254_pairing:
  bn254_pairing_spec data = SOME output /\
  34000 * (LENGTH data DIV 192) + 45000 <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 8w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := 34000 * (LENGTH data DIV 192) + 45000;
                     returnData := output|>,crb)::rest)
Proof
  strip_tac >>
  match_mp_tac (SIMP_RULE std_ss [pairTheory.UNCURRY_DEF]
    (Q.ISPECL [`bn254_pairing_final_rep`,`bn254_fp12.prod.op`,
      `bn254_fp12.prod.id`,`\pq. bn254_math_pair (SND pq) (FST pq)`]
      (Q.GENL [`acc_rel`,`model_mul`,`model_one`,`model_pair`]
        witness_precompile_bn254_pairing_from_accumulator_refinement))) >>
  simp[GSYM bn254_pairing_spec_def, bn254_pairing_final_rep_initial,
       bn254_pairing_callback, bn254_pairing_final_rep_is_one]
QED

Theorem witness_precompile_bn254_pairing_points:
  bn254_pairing_decode data = SOME ps /\
  (FOLDL (\acc pq. bn254_fp12.prod.op acc
     (bn254_math_pair (SND pq) (FST pq)))
     bn254_fp12.prod.id ps = bn254_fp12.prod.id <=> b) /\
  34000 * (LENGTH data DIV 192) + 45000 <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 8w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := 34000 * (LENGTH data DIV 192) + 45000;
          returnData := bn254_pairing_boolean_bytes b|>,crb)::rest)
Proof
  strip_tac >>
  match_mp_tac (SIMP_RULE std_ss [pairTheory.UNCURRY_DEF]
    (Q.ISPECL [`bn254_pairing_final_rep`,`bn254_fp12.prod.op`,
      `bn254_fp12.prod.id`,`\pq. bn254_math_pair (SND pq) (FST pq)`]
      (Q.GENL [`acc_rel`,`model_mul`,`model_one`,`model_pair`]
        witness_precompile_bn254_pairing_points_from_accumulator_refinement))) >>
  simp[bn254_pairing_final_rep_initial, bn254_pairing_callback,
       bn254_pairing_final_rep_is_one]
QED

Theorem step_bn254_pairing_success_exact =
  pairing_call_rule witness_precompile_bn254_pairing
    [`addr` |-> `8w:address`,
     `pg` |-> `34000 * (LENGTH data DIV 192) + 45000`,
     `out` |-> `output`]
    step_precompile_success_exact;

Theorem SPEC_Call_bn254_pairing =
  pairing_call_rule witness_precompile_bn254_pairing
    [`addr` |-> `8w:address`,
     `pg` |-> `34000 * (LENGTH data DIV 192) + 45000`,
     `out` |-> `output`]
    SPEC_Call_precompile;

Theorem step_bn254_pairing_points_exact =
  pairing_call_rule witness_precompile_bn254_pairing_points
    [`addr` |-> `8w:address`,
     `pg` |-> `34000 * (LENGTH data DIV 192) + 45000`,
     `out` |-> `bn254_pairing_boolean_bytes b`]
    step_precompile_success_exact;

Theorem SPEC_Call_bn254_pairing_points =
  pairing_call_rule witness_precompile_bn254_pairing_points
    [`addr` |-> `8w:address`,
     `pg` |-> `34000 * (LENGTH data DIV 192) + 45000`,
     `out` |-> `bn254_pairing_boolean_bytes b`]
    SPEC_Call_precompile;

(* Closed EIP-2537 clients use the independent field-valued geometric
   callback on the original named G2/G1 subgroups. The canonical per-pair
   raw-Miller theorem discharges the generic refinement once and for all;
   no executable pairing-result or refinement premise remains in these clients.
   The admitted-input spec retains nonempty input and both subgroup checks. *)
Theorem bls_pairing_call_product_bytes:
  bls12381_pairing_inputs_spec data = SOME ps ==>
  bls12381_pairing_spec data =
    SOME (bls12381_pairing_bool_bytes
      (bls12381_pairing_product bls12381_math_pair ps =
       bls12381_fp12.prod.id))
Proof
  simp[bls12381_pairing_spec_def, bls12381_pairing_bytes_spec_def]
QED

Theorem witness_precompile_bls_pairing:
  bls12381_pairing_spec data = SOME output /\
  eip2537_pairing_gas data <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 15w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_pairing_gas data;
                     returnData := output|>,crb)::rest)
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`math_pair` |-> `bls12381_math_pair`]
    witness_precompile_bls_pairing_from_miller_refinement) >>
  simp[GSYM bls12381_pairing_spec_def,
       bls12381_pairing_miller_refinement_correct]
QED

Theorem witness_precompile_bls_pairing_points:
  bls12381_pairing_inputs_spec data = SOME ps /\
  (bls12381_pairing_product bls12381_math_pair ps =
     bls12381_fp12.prod.id <=> b) /\
  eip2537_pairing_gas data <= stipend ==>
  !st ctxt crb rest.
    st.contexts = (ctxt,crb)::rest /\
    ctxt.msgParams.data = buffer_of_list data /\
    ctxt.msgParams.gasLimit = stipend /\
    ctxt.gasUsed = 0 /\ ctxt.returnData = [] ==>
    (dispatch_precompiles 15w st : unit execution_result) =
      (INR NONE, st with contexts :=
        (ctxt with <|gasUsed := eip2537_pairing_gas data;
          returnData := bls12381_pairing_bool_bytes b|>,crb)::rest)
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`math_pair` |-> `bls12381_math_pair`]
    witness_precompile_bls_pairing_points_from_miller_refinement) >>
  simp[bls12381_pairing_miller_refinement_correct]
QED

Theorem step_bls_pairing_success_exact =
  pairing_call_rule witness_precompile_bls_pairing
    [`addr` |-> `15w:address`, `pg` |-> `eip2537_pairing_gas data`,
     `out` |-> `output`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_pairing =
  pairing_call_rule witness_precompile_bls_pairing
    [`addr` |-> `15w:address`, `pg` |-> `eip2537_pairing_gas data`,
     `out` |-> `output`]
    SPEC_Call_precompile;

Theorem step_bls_pairing_points_exact =
  pairing_call_rule witness_precompile_bls_pairing_points
    [`addr` |-> `15w:address`, `pg` |-> `eip2537_pairing_gas data`,
     `out` |-> `bls12381_pairing_bool_bytes b`]
    step_precompile_success_exact;

Theorem SPEC_Call_bls_pairing_points =
  pairing_call_rule witness_precompile_bls_pairing_points
    [`addr` |-> `15w:address`, `pg` |-> `eip2537_pairing_gas data`,
     `out` |-> `bls12381_pairing_bool_bytes b`]
    SPEC_Call_precompile;
