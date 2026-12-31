(* EIP-197 decoding, optimal-Ate pairing refinement and EVM effects.
   bn254_pairing_chunk_rejection_exact characterizes length, canonical
   coordinates and subgroup failures; bn254_pairing_decode_members proves
   accepted pairs inhabit G1 and the G2 subgroup (empty input is accepted).
   bn254_pairing_precompile_refinement transports accumulator semantics
   under initialization, step and final-identity hypotheses.
   bn254_pairing_raw_miller_refinement and bn254_pairing_callback connect
   the concrete loop to the geometric pairing; gas branches preserve the
   surrounding execution state outside the specified current-context edits. *)

Theory vfmBn254PairingCorrectness
Ancestors
  vfmBn254Correctness bn254G2GroupCorrectness vfmCryptoGas cryptoBytes
  bn254PairingCorrectness cryptoFinalExponentiation cryptoPairingModel
  bn254PairingFunctions
  cryptoPairingGroups cryptoDegree12Field pairingDegree12Fields field ring
  arithmetic list rich_list pair option vfmExecution bn254G2Correctness
  bn254FieldCorrectness pairingTwistInstances bn254 vfmContext vfmTypes

(* Total EIP-197 decoding and mathematical contracts for the independently
   specified optimal-Ate pairing, including all rejection and gas branches. *)
(* EIP-197 wire semantics: six unreduced, fixed-width integers.
   Fp2 is imaginary-first on the wire and real-first mathematically. *)
Definition bn254_pairing_word_def:
  bn254_pairing_word (data:word8 list) k = num_of_be_bytes (TAKE 32 (DROP (32*k) data))
End

Definition bn254_pairing_wire_def:
  bn254_pairing_wire data =
    ((bn254_pairing_word data 0, bn254_pairing_word data 1),
     ((bn254_pairing_word data 3, bn254_pairing_word data 2),
      (bn254_pairing_word data 5, bn254_pairing_word data 4)))
End

Definition bn254_pairing_admissible_def:
  bn254_pairing_admissible p q <=>
    bn254_wire_point p IN bn254_g1_group.carrier /\
    bn254_g2_canonical (FST q) /\ bn254_g2_canonical (SND q) /\
    bn254_g2_wire_point q IN bn254_g2_subgroup.carrier
End

Definition bn254_pairing_chunk_def:
  bn254_pairing_chunk data =
    let (p,q) = bn254_pairing_wire data in
    if LENGTH data = 192 /\ bn254_pairing_admissible p q then
      SOME (bn254_wire_point p, bn254_g2_wire_point q)
    else NONE
End

Definition bn254_pairing_decode_def:
  bn254_pairing_decode data =
    if NULL data then SOME [] else
    if LENGTH data < 192 then NONE else
    case bn254_pairing_chunk (TAKE 192 data) of
      NONE => NONE
    | SOME pq => OPTION_MAP (CONS pq) (bn254_pairing_decode (DROP 192 data))
Termination
  WF_REL_TAC `measure LENGTH` >> rw[]
End

Theorem bn254_pairing_g1_order_check:
  bn254$validAffine p ==> bn254$mulAffine p bn254n = (0,0)
Proof
  strip_tac >>
  mp_tac (Q.INST [`a` |-> `p`] ecmul_boundary_scalars) >>
  simp[ecmul_def]
QED

Theorem bn254_pairing_admissible_checks:
  bn254_pairing_admissible p q <=>
    bn254$validAffine p /\ bn254$validAffineF2 q /\
    bn254$mulAffine p bn254n = (0,0) /\
    bn254$mulAffineF2 q bn254n = (bn254$f2zero,bn254$f2zero)
Proof
  Cases_on `q` >>
  simp[bn254_pairing_admissible_def, GSYM bn254_valid_affine_member] >>
  `!P. P IN bn254_g2_subgroup.carrier ==> P IN bn254_g2_group.carrier` by
    metis_tac[pairingTwistInstancesTheory.bn254_g2_subgroup_is_subgroup,
              groupTheory.subgroup_carrier_subset, pred_setTheory.SUBSET_DEF] >>
  metis_tac[bn254_g2_valid_affine, bn254_g2_subgroup_check,
            bn254_pairing_g1_order_check]
QED

Theorem bn254_pairing_chunk_rejection:
  bn254_pairing_chunk data = NONE <=>
    LENGTH data <> 192 \/
    ~bn254_pairing_admissible (FST (bn254_pairing_wire data))
                              (SND (bn254_pairing_wire data))
Proof
  Cases_on `bn254_pairing_wire data` >> simp[bn254_pairing_chunk_def]
QED

Theorem bn254_pairing_chunk_success:
  bn254_pairing_chunk data = SOME (P,Q) ==>
    LENGTH data = 192 /\ P IN bn254_g1_group.carrier /\
    Q IN bn254_g2_subgroup.carrier
Proof
  Cases_on `bn254_pairing_wire data` >>
  rw[bn254_pairing_chunk_def, bn254_pairing_admissible_def] >> fs[]
QED

Theorem bn254_pairing_decode_empty:
  bn254_pairing_decode [] = SOME []
Proof
  simp[Once bn254_pairing_decode_def]
QED

Theorem bn254_pairing_decode_truncated:
  0 < LENGTH data /\ LENGTH data < 192 ==>
  bn254_pairing_decode data = NONE
Proof
  Cases_on `data` >> simp[Once bn254_pairing_decode_def]
QED

Theorem bn254_pairing_decode_step:
  192 <= LENGTH data ==>
  bn254_pairing_decode data =
    case bn254_pairing_chunk (TAKE 192 data) of
      NONE => NONE
    | SOME pq => OPTION_MAP (CONS pq) (bn254_pairing_decode (DROP 192 data))
Proof
  Cases_on `data` >> simp[Once bn254_pairing_decode_def]
QED

Theorem bn254_pairing_decode_length:
  !data pairs. bn254_pairing_decode data = SOME pairs ==>
    LENGTH data = 192 * LENGTH pairs
Proof
  ho_match_mp_tac bn254_pairing_decode_ind >> gen_tac >> strip_tac >>
  Cases_on `NULL data`
  >- (gvs[NULL_EQ] >> simp[bn254_pairing_decode_empty]) >>
  Cases_on `LENGTH data < 192`
  >- simp[Once bn254_pairing_decode_def] >>
  simp[Once bn254_pairing_decode_def] >>
  Cases_on `bn254_pairing_chunk (TAKE 192 data)` >> simp[] >>
  Cases_on `bn254_pairing_decode (DROP 192 data)` >> simp[] >>
  rpt strip_tac >> gvs[] >>
  res_tac >> fs[LENGTH_DROP] >> decide_tac
QED

Theorem bn254_pairing_decode_nonmultiple:
  LENGTH data MOD 192 <> 0 ==> bn254_pairing_decode data = NONE
Proof
  Cases_on `bn254_pairing_decode data` >> simp[] >>
  imp_res_tac bn254_pairing_decode_length >> fs[]
QED


Definition bn254_pairing_acc_step_def:
  bn254_pairing_acc_step res p q =
    if p <> (0,0) /\ q <> (bn254$f2zero,bn254$f2zero) then
      bn254$poly12_mul res (bn254$miller_loop (FST q) (SND q) p)
    else res
End

Theorem bn254_pairing_wire_prefix:
  bn254_pairing_wire (TAKE 192 data) = bn254_pairing_wire data
Proof
  simp[bn254_pairing_wire_def, bn254_pairing_word_def,
       DROP_TAKE, TAKE_TAKE_MIN]
QED

Theorem bn254_pairing_ecpairing_step:
  p = FST (bn254_pairing_wire data) /\
  q = SND (bn254_pairing_wire data) ==>
  ecpairing data res =
      if LENGTH data < 192 then
        if NULL data then SOME res else NONE
      else
  if bn254_pairing_admissible p q then
          ecpairing (DROP 192 data) (bn254_pairing_acc_step res p q)
        else NONE
Proof
  strip_tac >>
  qpat_x_assum `q = SND (bn254_pairing_wire _)` SUBST_ALL_TAC >>
  qpat_x_assum `p = FST (bn254_pairing_wire _)` SUBST_ALL_TAC >>
  simp[Once ecpairing_def, bn254_pairing_wire_def,
       bn254_pairing_word_def, bn254_pairing_admissible_checks,
       bn254_pairing_acc_step_def, DROP_DROP, LET_THM] >>
  rpt IF_CASES_TAC >> fs[] >> metis_tac[]
QED

val bn254_ecpairing_wire_step =
  CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV)
    (Q.GENL [`p`, `q`] bn254_pairing_ecpairing_step);

Theorem bn254_pairing_ecpairing_rejection:
  !data res. (ecpairing data res = NONE <=> bn254_pairing_decode data = NONE)
Proof
  ho_match_mp_tac bn254_pairing_decode_ind >> gen_tac >> strip_tac >>
  gen_tac >> Cases_on `NULL data`
  >- (gvs[NULL_EQ] >>
      simp[Once bn254_ecpairing_wire_step, bn254_pairing_decode_empty]) >>
  Cases_on `LENGTH data < 192`
  >- simp[Once bn254_ecpairing_wire_step, Once bn254_pairing_decode_def] >>
  Cases_on `bn254_pairing_wire data` >>
  rename1 `bn254_pairing_wire data = (pwire,qwire)` >>
  Cases_on `bn254_pairing_admissible pwire qwire` >>
  PURE_ONCE_REWRITE_TAC
    [bn254_ecpairing_wire_step, bn254_pairing_decode_def] >>
  simp[bn254_pairing_chunk_def, bn254_pairing_wire_prefix, LENGTH_TAKE_EQ] >>
  fs[bn254_pairing_chunk_def, bn254_pairing_wire_prefix, LENGTH_TAKE_EQ]
QED

(* This is a local composition theorem, not an unconditional pairing claim.
   R may relate a canonical arbitrary raw accumulator to its final-exponent
   image. The premise is exactly the per-pair multiplication/independent
   pairing bridge, including the infinity branch; callers must discharge it. *)
Theorem bn254_pairing_ecpairing_accumulator:
  !R mul pair.
  (!res a p q. R res a /\ bn254_pairing_admissible p q ==>
     R (bn254_pairing_acc_step res p q)
       (mul a (pair (bn254_wire_point p,bn254_g2_wire_point q)))) ==>
  !data pairs res a.
    bn254_pairing_decode data = SOME pairs /\ R res a ==>
    ?out. ecpairing data res = SOME out /\
      R out (FOLDL (\acc pq. mul acc (pair pq)) a pairs)
Proof
  rpt gen_tac >> strip_tac >> ho_match_mp_tac bn254_pairing_decode_ind >>
  gen_tac >> strip_tac >>
  Cases_on `NULL data`
  >- (gvs[NULL_EQ] >>
      simp[bn254_pairing_decode_empty, Once bn254_ecpairing_wire_step]) >>
  Cases_on `LENGTH data < 192`
  >- simp[Once bn254_pairing_decode_def] >>
  Cases_on `bn254_pairing_wire data` >>
  rename1 `bn254_pairing_wire data = (pwire,qwire)` >>
  Cases_on `bn254_pairing_admissible pwire qwire` >>
  simp[Once bn254_pairing_decode_def, bn254_pairing_chunk_def,
       bn254_pairing_wire_prefix, LENGTH_TAKE_EQ] >>
  Cases_on `bn254_pairing_decode (DROP 192 data)` >> simp[] >>
  rpt strip_tac >> gvs[] >>
  simp[Once bn254_ecpairing_wire_step] >>
  fs[bn254_pairing_chunk_def, bn254_pairing_wire_prefix, LENGTH_TAKE_EQ] >>
  metis_tac[]
QED


Definition bn254_pairing_boolean_bytes_def:
  bn254_pairing_boolean_bytes b : word8 list =
    PAD_LEFT 0w 32 [if b then 1w else 0w]
End

Theorem bn254_pairing_boolean_bytes_length:
  LENGTH (bn254_pairing_boolean_bytes b) = 32
Proof
  simp[bn254_pairing_boolean_bytes_def, PAD_LEFT]
QED

Theorem bn254_pairing_precompile_insufficient_gas:
  !st ctxt rb rest input.
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.msgParams.gasLimit < ctxt.gasUsed + (34000 * (LENGTH input DIV 192) + 45000) ==>
  precompile_ecpairing st = (INR (SOME OutOfGas),st)
Proof
  rw[precompile_ecpairing_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def]
QED

Theorem bn254_pairing_precompile_success:
  !st ctxt rb rest input out.
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + (34000 * (LENGTH input DIV 192) + 45000) <= ctxt.msgParams.gasLimit /\
  LENGTH input MOD 192 = 0 /\
  ecpairing input bn254$poly12_one = SOME out ==>
  precompile_ecpairing st =
    (INR NONE, st with contexts :=
      ((ctxt with <| gasUsed := ctxt.gasUsed + (34000 * (LENGTH input DIV 192) + 45000);
                   returnData := bn254_pairing_boolean_bytes
                     (bn254$final_exponentiation out = bn254$poly12_one) |>),rb)::rest)
Proof
  rw[precompile_ecpairing_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def, bn254_pairing_boolean_bytes_def] >>
  simp[execution_state_component_equality, context_component_equality]
QED

Theorem bn254_pairing_precompile_rejection:
  !st ctxt rb rest input.
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + (34000 * (LENGTH input DIV 192) + 45000) <= ctxt.msgParams.gasLimit /\
  bn254_pairing_decode input = NONE ==>
  precompile_ecpairing st =
    (INR (SOME OutOfGas), st with contexts :=
      ((ctxt with gasUsed := ctxt.gasUsed + (34000 * (LENGTH input DIV 192) + 45000)),rb)::rest)
Proof
  rpt strip_tac >>
  `ecpairing input bn254$poly12_one = NONE` by
    metis_tac[bn254_pairing_ecpairing_rejection] >>
  rw[precompile_ecpairing_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def] >>
  fs[execution_state_component_equality, context_component_equality]
QED


Theorem bn254_pairing_chunk_rejection_exact:
  bn254_pairing_chunk data = NONE <=>
    LENGTH data <> 192 \/
    bn254_wire_point (FST (bn254_pairing_wire data)) NOTIN bn254_g1_group.carrier \/
    ~bn254_g2_canonical (FST (SND (bn254_pairing_wire data))) \/
    ~bn254_g2_canonical (SND (SND (bn254_pairing_wire data))) \/
    bn254_g2_wire_point (SND (bn254_pairing_wire data)) NOTIN bn254_g2_subgroup.carrier
Proof
  simp[bn254_pairing_chunk_rejection, bn254_pairing_admissible_def] >>
  metis_tac[]
QED

Theorem bn254_pairing_decode_members:
  !data pairs. bn254_pairing_decode data = SOME pairs ==>
    EVERY (\(P,Q). P IN bn254_g1_group.carrier /\
                    Q IN bn254_g2_subgroup.carrier) pairs
Proof
  ho_match_mp_tac bn254_pairing_decode_ind >> gen_tac >> strip_tac >>
  Cases_on `NULL data`
  >- (gvs[NULL_EQ] >> simp[bn254_pairing_decode_empty]) >>
  Cases_on `LENGTH data < 192`
  >- simp[Once bn254_pairing_decode_def] >>
  simp[Once bn254_pairing_decode_def] >>
  Cases_on `bn254_pairing_chunk (TAKE 192 data)` >> simp[] >>
  rename1 `bn254_pairing_chunk (TAKE 192 data) = SOME pq` >>
  Cases_on `bn254_pairing_decode (DROP 192 data)` >> simp[] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `pq` >> fs[] >>
  imp_res_tac bn254_pairing_chunk_success >> fs[]
QED

Theorem bn254_pairing_bad_chunk_rejects:
  !i data.
    192 * SUC i <= LENGTH data /\
    bn254_pairing_chunk (TAKE 192 (DROP (192*i) data)) = NONE ==>
    bn254_pairing_decode data = NONE
Proof
  Induct >> rpt strip_tac
  >- (gvs[] >>
      PURE_ONCE_REWRITE_TAC[bn254_pairing_decode_def] >>
      simp[] >> Cases_on `NULL data` >> fs[NULL_EQ]) >>
  `192 <= LENGTH data` by decide_tac >>
  `192 * SUC i <= LENGTH (DROP 192 data)` by
    (simp[LENGTH_DROP] >> decide_tac) >>
  `bn254_pairing_chunk (TAKE 192 (DROP (192*i) (DROP 192 data))) = NONE` by
    (`192*i+192 = 192*SUC i` by decide_tac >>
     asm_rewrite_tac[DROP_DROP_T]) >>
  `bn254_pairing_decode (DROP 192 data) = NONE` by metis_tac[] >>
  PURE_ONCE_REWRITE_TAC[bn254_pairing_decode_def] >>
  simp[] >> Cases_on `NULL data` >> fs[NULL_EQ] >>
  Cases_on `bn254_pairing_chunk (TAKE 192 data)` >> simp[]
QED


(* The specification multiplies independently supplied mathematical pairing
   values; neither miller_loop nor final_exponentiation occurs here. *)
val bn254_pairing_product_def = new_definition
  ("bn254_pairing_product_def", ``!mul one pair data.
  bn254_pairing_product mul one pair data =
    OPTION_MAP (FOLDL (\acc pq. mul acc (pair pq)) one)
      (bn254_pairing_decode data)``);

Theorem bn254_pairing_ecpairing_refinement:
  !R mul pair.
  (!res a p q. R res a /\ bn254_pairing_admissible p q ==>
     R (bn254_pairing_acc_step res p q)
       (mul a (pair (bn254_wire_point p,bn254_g2_wire_point q)))) ==>
  !data res a. R res a ==>
    OPTREL R (ecpairing data res) (bn254_pairing_product mul a pair data)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `bn254_pairing_decode data` >>
  simp[bn254_pairing_product_def, OPTREL_SOME,
       bn254_pairing_ecpairing_rejection] >>
  irule bn254_pairing_ecpairing_accumulator >> simp[]
QED

val bn254_pairing_bytes_spec_def = new_definition
  ("bn254_pairing_bytes_spec_def", ``!mul one pair data.
  bn254_pairing_bytes_spec mul one pair data =
    OPTION_MAP (\value. bn254_pairing_boolean_bytes (value = one))
      (bn254_pairing_product mul one pair data)``);

Theorem bn254_pairing_boolean_refinement:
  !acc_rel model_mul model_one model_pair.
  acc_rel bn254$poly12_one model_one /\
  (!res a p q. acc_rel res a /\ bn254_pairing_admissible p q ==>
     acc_rel (bn254_pairing_acc_step res p q)
       (model_mul a (model_pair (bn254_wire_point p,bn254_g2_wire_point q)))) /\
  (!res a. acc_rel res a ==>
     (bn254$final_exponentiation res = bn254$poly12_one <=> a = model_one)) ==>
  !data.
    OPTION_MAP (\res. bn254_pairing_boolean_bytes
      (bn254$final_exponentiation res = bn254$poly12_one))
      (ecpairing data bn254$poly12_one) =
    bn254_pairing_bytes_spec model_mul model_one model_pair data
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  `OPTREL acc_rel (ecpairing data bn254$poly12_one)
    (bn254_pairing_product model_mul model_one model_pair data)` by
    metis_tac[bn254_pairing_ecpairing_refinement] >>
  qpat_x_assum `!res a p q. _` kall_tac >>
  Cases_on `ecpairing data bn254$poly12_one` >>
  Cases_on `bn254_pairing_product model_mul model_one model_pair data` >>
  fs[OPTREL_def, bn254_pairing_bytes_spec_def] >>
  qmatch_goalsub_rename_tac
    `bn254_pairing_boolean_bytes (bn254$final_exponentiation raw_acc = bn254$poly12_one) =
     bn254_pairing_boolean_bytes (model_acc = model_one)` >>
  qpat_x_assum `!res a. _`
    (qspecl_then [`raw_acc`,`model_acc`] mp_tac) >> simp[]
QED


(* Generic callback composition. The native mathematical specialization below
   discharges every callback, identity and final-test premise. *)
Theorem bn254_pairing_precompile_refinement:
  !acc_rel model_mul model_one model_pair.
  acc_rel bn254$poly12_one model_one /\
  (!res a p q. acc_rel res a /\ bn254_pairing_admissible p q ==>
     acc_rel (bn254_pairing_acc_step res p q)
       (model_mul a (model_pair (bn254_wire_point p,bn254_g2_wire_point q)))) /\
  (!res a. acc_rel res a ==>
     (bn254$final_exponentiation res = bn254$poly12_one <=> a = model_one)) ==>
  !st ctxt rb rest input.
    st.contexts = (ctxt,rb)::rest /\
    buffer_to_list ctxt.msgParams.data = input ==>
    precompile_ecpairing st =
      if ctxt.gasUsed + (34000 * (LENGTH input DIV 192) + 45000) <= ctxt.msgParams.gasLimit then
        case bn254_pairing_bytes_spec model_mul model_one model_pair input of
          NONE =>
            (INR (SOME OutOfGas), st with contexts :=
              ((ctxt with gasUsed := ctxt.gasUsed +
                (34000 * (LENGTH input DIV 192) + 45000)),rb)::rest)
        | SOME output =>
            (INR NONE, st with contexts :=
              ((ctxt with <| gasUsed := ctxt.gasUsed +
                (34000 * (LENGTH input DIV 192) + 45000);
                returnData := output |>),rb)::rest)
      else (INR (SOME OutOfGas),st)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `ctxt.gasUsed + (34000 * (LENGTH input DIV 192) + 45000) <= ctxt.msgParams.gasLimit` >>
  simp[]
  >- (`OPTION_MAP (\res. bn254_pairing_boolean_bytes
          (bn254$final_exponentiation res = bn254$poly12_one))
          (ecpairing input bn254$poly12_one) =
        bn254_pairing_bytes_spec model_mul model_one model_pair input` by
        metis_tac[bn254_pairing_boolean_refinement] >>
      qpat_x_assum `!res a p q. _` kall_tac >>
      qpat_x_assum `!res a. _` kall_tac >>
      Cases_on `ecpairing input bn254$poly12_one` >> fs[]
      >- (irule bn254_pairing_precompile_rejection >> simp[] >>
          mp_tac (Q.SPECL [`input`,`bn254$poly12_one`]
            bn254_pairing_ecpairing_rejection) >> simp[]) >>
      qpat_x_assum `SOME _ = bn254_pairing_bytes_spec _ _ _ _`
        (assume_tac o SYM) >> simp[] >>
      `bn254_pairing_decode input <> NONE` by
        (mp_tac (Q.SPECL [`input`,`bn254$poly12_one`]
          bn254_pairing_ecpairing_rejection) >> simp[]) >>
      `LENGTH input MOD 192 = 0` by
        metis_tac[bn254_pairing_decode_nonmultiple] >>
      qmatch_asmsub_rename_tac
        `ecpairing input bn254$poly12_one = SOME raw_output` >>
      (fn g =>
        let
          val h = Q.SPECL [`st`,`ctxt`,`rb`,`rest`,`input`,`raw_output`]
            bn254_pairing_precompile_success
          val subst = match_type (type_of (lhs (rand (concl h))))
            (type_of (lhs (snd g)))
        in (mp_tac (INST_TYPE subst h) >> simp[]) g end)) >>
  `ctxt.msgParams.gasLimit < ctxt.gasUsed +
    (34000 * (LENGTH input DIV 192) + 45000)` by decide_tac >>
  irule bn254_pairing_precompile_insufficient_gas >>
  gvs[]
QED


Theorem bn254_pairing_acc_step_infinity:
  bn254_pairing_acc_step res (0,0) q = res /\
  bn254_pairing_acc_step res p (bn254$f2zero,bn254$f2zero) = res
Proof
  simp[bn254_pairing_acc_step_def]
QED

Theorem bn254_pairing_ecpairing_empty:
  ecpairing [] res = SOME res
Proof
  simp[Once ecpairing_def]
QED

Theorem bn254_pairing_product_empty:
  !mul one pair.
    bn254_pairing_product mul one pair [] = SOME one /\
    bn254_pairing_bytes_spec mul one pair [] =
      SOME (bn254_pairing_boolean_bytes T)
Proof
  simp[bn254_pairing_product_def, bn254_pairing_bytes_spec_def,
       bn254_pairing_decode_empty]
QED

Theorem bn254_pairing_chunk_infinity:
  bn254_pairing_chunk (REPLICATE 192 (0w:word8)) =
    SOME (ECInfinity,ECInfinity)
Proof
  `bn254_pairing_wire (REPLICATE 192 (0w:word8)) =
    ((0,0),((0,0),(0,0)))` by
    (simp_tac arith_ss[bn254_pairing_wire_def, bn254_pairing_word_def,
       DROP_REPLICATE, REPLICATE_GENLIST, TAKE_GENLIST] >>
     REWRITE_TAC[GSYM REPLICATE_GENLIST,
       cryptoBytesTheory.num_of_be_bytes_replicate_zero]) >>
  `bn254_g2_group.id = ECInfinity` by
    simp[bn254_g2_group_def, shortWeierstrassGroupTheory.sw_group_id] >>
  `ECInfinity IN bn254_g2_subgroup.carrier` by
    metis_tac[bn254_g2_subgroup_is_subgroup, groupTheory.subgroup_groups,
              groupTheory.subgroup_id, groupTheory.group_id_element] >>
  `bn254_wire_point (0,0) IN bn254_g1_group.carrier` by
    simp[GSYM bn254_valid_affine_member, bn254Theory.validAffine_def,
         bn254FieldCorrectnessTheory.bn254_moduli_positive] >>
  simp[bn254_pairing_chunk_def, bn254_pairing_admissible_def,
       bn254_g2_wire_point_def, bn254_g2_canonical_def,
       bn254CorrectnessTheory.bn254_wire_point_def,
       bn254Theory.f2zero_def, namedPrimesTheory.bn254_p_def]
QED

Theorem bn254_pairing_final_rep_finalize:
  bn254_pairing_final_rep res a ==>
  fp12_rep bn254_p (bn254$final_exponentiation res) a
Proof
  metis_tac[bn254_pairing_final_rep_def,
    bn254_final_exponentiation_correct]
QED

Theorem bn254_pairing_final_rep_carrier:
  bn254_pairing_final_rep res a ==> a IN bn254_fp12.carrier
Proof
  metis_tac[bn254_pairing_final_rep_finalize,fp12_rep_bn254_iff]
QED

(* Equality here uses both directions of the full twelve-coefficient
   representation bijection, not a component test or numerical fallback. *)
Theorem bn254_pairing_final_rep_is_one:
  bn254_pairing_final_rep res a ==>
  (bn254$final_exponentiation res=bn254$poly12_one <=>
   a=bn254_fp12.prod.id)
Proof
  metis_tac[bn254_pairing_final_rep_finalize,fp12_bn254_identities,
    fp12_rep_unique,fp12_rep_tuple_unique]
QED

(* Zero is represented by final_rep too; target membership therefore
   correctly requires a nonzero raw accumulator. *)
Theorem bn254_pairing_final_rep_target:
  bn254_pairing_final_rep res a /\ res<>bn254$poly12_zero ==>
  a IN bn254_pairing_target.carrier
Proof
  rw[bn254_pairing_final_rep_def] >>
  `x<>bn254_fp12.sum.id` by
    metis_tac[fp12_rep_tuple_unique,fp12_bn254_identities] >>
  metis_tac[bn254_pairing_final_target,fp12_rep_bn254_iff]
QED

(* The native field-valued callback is the same independent geometric
   fraction, and its denominator is nonzero on every admissible wire pair. *)
Theorem bn254_pairing_math_pair_defined:
  bn254_pairing_admissible p q ==>
  bn254_geometric_optimal_ate
    (bn254_twist_embedding (bn254_g2_wire_point q))
    (bn254_pairing_base_embedding (bn254_wire_point p)) =
    SOME (bn254_math_pair (bn254_g2_wire_point q) (bn254_wire_point p))
Proof
  rw[bn254_pairing_admissible_def] >>
  metis_tac[bn254_math_pair_geometric]
QED

Theorem bn254_pairing_raw_miller_refinement:
  !p q. bn254_pairing_admissible p q ==>
    ?a. bn254_pairing_final_rep
          (bn254$miller_loop (FST q) (SND q) p) a /\
        bn254_geometric_optimal_ate
          (bn254_twist_embedding (bn254_g2_wire_point q))
          (bn254_pairing_base_embedding (bn254_wire_point p))=SOME a
Proof
  rpt gen_tac >> strip_tac >>
  `bn254$validAffine p /\ bn254$validAffineF2 q` by
    metis_tac[bn254_pairing_admissible_checks] >>
  `bn254_g2_wire_point q IN bn254_g2_subgroup.carrier` by
    fs[bn254_pairing_admissible_def] >>
  Cases_on `p` >> Cases_on `q` >> fs[] >>
  metis_tac[bn254_pairing_miller_loop_refines]
QED

Theorem bn254_pairing_callback:
  !res a p q.
    bn254_pairing_final_rep res a /\ bn254_pairing_admissible p q ==>
    bn254_pairing_final_rep (bn254_pairing_acc_step res p q)
      (bn254_fp12.prod.op a
        (bn254_math_pair (bn254_g2_wire_point q) (bn254_wire_point p)))
Proof
  rpt strip_tac >>
  `?b. bn254_pairing_final_rep
          (bn254$miller_loop (FST q) (SND q) p) b /\
        bn254_geometric_optimal_ate
          (bn254_twist_embedding (bn254_g2_wire_point q))
          (bn254_pairing_base_embedding (bn254_wire_point p))=SOME b` by
    metis_tac[bn254_pairing_raw_miller_refinement] >>
  `bn254_math_pair (bn254_g2_wire_point q) (bn254_wire_point p) = b` by
    metis_tac[bn254_pairing_math_pair_defined,optionTheory.SOME_11] >>
  Cases_on `p<>(0,0) /\ q<>(bn254$f2zero,bn254$f2zero)`
  >- (asm_simp_tac std_ss[bn254_pairing_acc_step_def] >>
      metis_tac[bn254_pairing_final_rep_mul]) >>
  `bn254_math_pair (bn254_g2_wire_point q) (bn254_wire_point p) =
    bn254_fp12.prod.id` by
    (Cases_on `p` >> Cases_on `q` >>
     fs[bn254CorrectnessTheory.bn254_wire_point_def,
        bn254G2CorrectnessTheory.bn254_g2_wire_point_def,
        bn254_math_pair_infinity]) >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field,finite_field_is_field] >>
  `a IN bn254_fp12.carrier` by
    metis_tac[bn254_pairing_final_rep_carrier] >>
  asm_simp_tac std_ss[bn254_pairing_acc_step_def,field_mult_rone]
QED

Definition bn254_pairing_spec_def:
  bn254_pairing_spec data =
    bn254_pairing_bytes_spec bn254_fp12.prod.op bn254_fp12.prod.id
      (\pq. bn254_math_pair (SND pq) (FST pq)) data
End

val bn254_pairing_accumulator_correct =
  save_thm ("bn254_pairing_accumulator_correct",
    MATCH_MP
      (SIMP_RULE std_ss [pairTheory.UNCURRY_DEF]
        (Q.ISPECL [`bn254_pairing_final_rep`,`bn254_fp12.prod.op`,
          `\pq. bn254_math_pair (SND pq) (FST pq)`] bn254_pairing_ecpairing_accumulator))
      bn254_pairing_callback);

val bn254_pairing_correct =
  save_thm ("bn254_pairing_correct",
    REWRITE_RULE [GSYM bn254_pairing_spec_def]
      (MATCH_MP
        (SIMP_RULE std_ss [pairTheory.UNCURRY_DEF]
          (Q.ISPECL [`bn254_pairing_final_rep`,`bn254_fp12.prod.op`,
            `bn254_fp12.prod.id`,`\pq. bn254_math_pair (SND pq) (FST pq)`]
            bn254_pairing_boolean_refinement))
        (CONJ bn254_pairing_final_rep_initial
          (CONJ bn254_pairing_callback
            (Q.GENL [`res`,`a`] bn254_pairing_final_rep_is_one)))));

val precompile_ecpairing_math_contract =
  save_thm ("precompile_ecpairing_math_contract",
    REWRITE_RULE [GSYM bn254_pairing_spec_def]
      (MATCH_MP
        (SIMP_RULE std_ss [pairTheory.UNCURRY_DEF]
          (Q.ISPECL [`bn254_pairing_final_rep`,`bn254_fp12.prod.op`,
            `bn254_fp12.prod.id`,`\pq. bn254_math_pair (SND pq) (FST pq)`]
            bn254_pairing_precompile_refinement))
        (CONJ bn254_pairing_final_rep_initial
          (CONJ bn254_pairing_callback
            (Q.GENL [`res`,`a`] bn254_pairing_final_rep_is_one)))));

Theorem bn254_pairing_spec_reject_iff:
  bn254_pairing_spec data = NONE <=> bn254_pairing_decode data = NONE
Proof
  Cases_on `bn254_pairing_decode data` >>
  simp[bn254_pairing_spec_def,bn254_pairing_bytes_spec_def,
       bn254_pairing_product_def]
QED
