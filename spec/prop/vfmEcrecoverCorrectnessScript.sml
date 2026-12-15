(* Lift mathematical secp256k1 recovery to Ethereum's padded wire API.
   k1_ecrecover_wire_some characterizes successful address recovery;
   k1_ecrecover_normalize and k1_ecrecover_ignored_suffix show right-zero
   padding/truncation to 128 bytes. precompile_ecrecover_general_contract
   gives exact current-context effects at the 3000 gas threshold.
   Recovery rejection finishes normally and preserves existing return data;
   precompile_ecrecover_reject_fresh specializes that to an empty buffer. *)

Theory vfmEcrecoverCorrectness
Ancestors
  vfmExecution vfmContext vfmTypes secp256k1RecoveryCorrectness
  cryptoBytes cryptoHashInterface shortWeierstrass
  list rich_list arithmetic words bitstring
Libs
  wordsLib

val _ = Parse.hide "r";
val _ = Parse.hide "s";

(* This option is selected from the independent recovery/address relation,
   not from the executable recovery algorithm. *)
Definition k1_ecrecover_option_def:
  k1_ecrecover_option hash v rr ss =
    if ?addr. k1_ecrecover_spec hash v rr ss addr then
      SOME (@addr. k1_ecrecover_spec hash v rr ss addr)
    else NONE
End

Theorem k1_ecrecover_spec_unique:
  k1_ecrecover_spec hash v rr ss a /\
  k1_ecrecover_spec hash v rr ss b ==> a = b
Proof
  rw[k1_ecrecover_spec_def] >>
  metis_tac[k1_recovery_key_def, k1_recovery_value_unique, sw_point_11]
QED

Theorem k1_ecrecover_option_some:
  k1_ecrecover_option hash v rr ss = SOME addr <=>
  k1_ecrecover_spec hash v rr ss addr
Proof
  Cases_on `?a. k1_ecrecover_spec hash v rr ss a`
  >- (`k1_ecrecover_spec hash v rr ss
        (@a. k1_ecrecover_spec hash v rr ss a)` by metis_tac[SELECT_AX] >>
      simp[k1_ecrecover_option_def] >>
      metis_tac[k1_ecrecover_spec_unique]) >>
  simp[k1_ecrecover_option_def] >> metis_tac[]
QED

Theorem k1_ecrecover_option_none:
  k1_ecrecover_option hash v rr ss = NONE <=>
  ~(?addr. k1_ecrecover_spec hash v rr ss addr)
Proof
  Cases_on `k1_ecrecover_option hash v rr ss` >>
  simp[GSYM k1_ecrecover_option_some]
QED

Theorem k1_ecrecover_option_correct:
  ecrecover hash v rr ss = k1_ecrecover_option hash v rr ss
Proof
  Cases_on `ecrecover hash v rr ss` >>
  Cases_on `k1_ecrecover_option hash v rr ss` >>
  metis_tac[k1_ecrecover_success, k1_ecrecover_failure,
            k1_ecrecover_option_some, optionTheory.NOT_SOME_NONE,
            optionTheory.SOME_11]
QED

Definition k1_input_hash_def:
  k1_input_hash input : bytes32 = word_of_bytes T 0w (take_pad_0 32 input)
End

Definition k1_input_word_def:
  k1_input_word offset input =
    num_of_be_bytes (take_pad_0 32 (DROP offset input))
End

Definition k1_ecrecover_wire_def:
  k1_ecrecover_wire input =
    k1_ecrecover_option (k1_input_hash input)
      (k1_input_word 32 input) (k1_input_word 64 input)
      (k1_input_word 96 input)
End

Theorem k1_ecrecover_wire_some:
  k1_ecrecover_wire input = SOME addr <=>
  k1_ecrecover_spec (k1_input_hash input) (k1_input_word 32 input)
    (k1_input_word 64 input) (k1_input_word 96 input) addr
Proof
  simp[k1_ecrecover_wire_def, k1_ecrecover_option_some]
QED

Theorem k1_input_hash_numeric:
  w2n (k1_input_hash input) = num_of_be_bytes (take_pad_0 32 input)
Proof
  `num_of_be_bytes (take_pad_0 32 input) < 256 ** 32`
    by metis_tac[num_of_be_bytes_take_pad_lt] >>
  simp[k1_input_hash_def, word256_exact_bytes, w2n_n2w,
       dimword_def, LESS_MOD] >> fs[]
QED

Theorem k1_input_word_suffix:
  offset + 32 <= LENGTH prefix ==>
  k1_input_word offset (prefix ++ suffix) = k1_input_word offset prefix
Proof
  strip_tac >>
  `offset <= LENGTH prefix /\ 32 <= LENGTH prefix - offset` by decide_tac >>
  simp[k1_input_word_def, DROP_APPEND1, take_pad_0_append_suffix]
QED

Theorem k1_input_hash_suffix:
  32 <= LENGTH prefix ==>
  k1_input_hash (prefix ++ suffix) = k1_input_hash prefix
Proof
  simp[k1_input_hash_def, take_pad_0_append_suffix]
QED

Theorem k1_ecrecover_ignored_suffix:
  128 <= LENGTH prefix ==>
  k1_ecrecover_wire (prefix ++ suffix) = k1_ecrecover_wire prefix
Proof
  strip_tac >>
  `32 <= LENGTH prefix /\ 32 + 32 <= LENGTH prefix /\
   64 + 32 <= LENGTH prefix /\ 96 + 32 <= LENGTH prefix` by decide_tac >>
  simp[k1_ecrecover_wire_def, k1_input_word_suffix, k1_input_hash_suffix]
QED

Theorem k1_input_hash_normalize:
  k1_input_hash (take_pad_0 128 input) = k1_input_hash input
Proof
  simp[k1_input_hash_def,
    SIMP_RULE (srw_ss()) []
      (Q.INST [`offset` |-> `0`, `m` |-> `32`, `k` |-> `128`]
        take_pad_0_slice)]
QED

Theorem k1_input_word_normalize:
  offset + 32 <= 128 ==>
  k1_input_word offset (take_pad_0 128 input) = k1_input_word offset input
Proof
  simp[k1_input_word_def, take_pad_0_slice]
QED

(* Exactly the first 128 bytes matter, with missing bytes supplied on the
   right.  This includes partial words and the empty byte list. *)
Theorem k1_ecrecover_normalize:
  k1_ecrecover_wire (take_pad_0 128 input) = k1_ecrecover_wire input
Proof
  simp[k1_ecrecover_wire_def, k1_input_hash_normalize,
       k1_input_word_normalize]
QED

Theorem k1_ecrecover_truncate:
  128 <= LENGTH input ==>
  k1_ecrecover_wire (TAKE 128 input) = k1_ecrecover_wire input
Proof
  strip_tac >>
  `take_pad_0 128 input = TAKE 128 input` by
    simp[take_pad_0_def, PAD_RIGHT, LENGTH_TAKE_EQ] >>
  metis_tac[k1_ecrecover_normalize]
QED

Theorem k1_ecrecover_wire_refinement[local]:
  k1_ecrecover_wire input =
  ecrecover (word_of_bytes T (0w:bytes32) (take_pad_0 32 input))
    (num_of_be_bytes (take_pad_0 32 (DROP 32 input)))
    (num_of_be_bytes (take_pad_0 32 (DROP 64 input)))
    (num_of_be_bytes (take_pad_0 32 (DROP 96 input)))
Proof
  simp[k1_ecrecover_wire_def, k1_input_hash_def, k1_input_word_def,
       k1_ecrecover_option_correct]
QED

Theorem precompile_ecrecover_insufficient_gas:
  st.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.gasLimit < ctxt.gasUsed + 3000 ==>
  precompile_ecrecover st = (INR (SOME OutOfGas),st)
Proof
  rw[precompile_ecrecover_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def]
QED

(* Recovery failure finishes normally and preserves existing returnData.
   Only a fresh-call specialization may call that output empty. *)
Theorem precompile_ecrecover_paid_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + 3000 <= ctxt.msgParams.gasLimit ==>
  precompile_ecrecover st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := ctxt.gasUsed + 3000;
          returnData := case k1_ecrecover_wire input of
            NONE => ctxt.returnData
          | SOME addr => PAD_LEFT 0w 32 (word_to_bytes addr T) |>),rb)::rest)
Proof
  strip_tac >> Cases_on `k1_ecrecover_wire input` >>
  fs[k1_ecrecover_wire_refinement] >>
  rw[precompile_ecrecover_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def] >>
  simp[execution_state_component_equality, context_component_equality]
QED

Theorem precompile_ecrecover_general_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input ==>
  precompile_ecrecover st =
    if ctxt.gasUsed + 3000 <= ctxt.msgParams.gasLimit then
      (INR NONE,
       st with contexts :=
         ((ctxt with <| gasUsed := ctxt.gasUsed + 3000;
            returnData := case k1_ecrecover_wire input of
              NONE => ctxt.returnData
            | SOME addr => PAD_LEFT 0w 32 (word_to_bytes addr T) |>),rb)::rest)
    else (INR (SOME OutOfGas),st)
Proof
  strip_tac >> Cases_on `ctxt.gasUsed + 3000 <= ctxt.msgParams.gasLimit`
  >- metis_tac[precompile_ecrecover_paid_contract] >>
  `ctxt.msgParams.gasLimit < ctxt.gasUsed + 3000` by decide_tac >>
  simp[precompile_ecrecover_insufficient_gas]
QED

Theorem precompile_ecrecover_contract:
  st.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.data = buffer_of_list input /\
  ctxt.gasUsed = 0 /\ ctxt.returnData = [] /\
  3000 <= ctxt.msgParams.gasLimit ==>
  precompile_ecrecover st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := 3000;
          returnData := case k1_ecrecover_wire input of
            NONE => []
          | SOME addr => PAD_LEFT 0w 32 (word_to_bytes addr T) |>),rb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST [`st` |-> `st`, `ctxt` |-> `ctxt`, `rb` |-> `rb`,
    `rest` |-> `rest`, `input` |-> `input`]
      precompile_ecrecover_paid_contract) >> simp[]
QED

Theorem precompile_ecrecover_success:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + 3000 <= ctxt.msgParams.gasLimit /\
  k1_ecrecover_wire input = SOME addr ==>
  precompile_ecrecover st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := ctxt.gasUsed + 3000;
          returnData := PAD_LEFT 0w 32 (word_to_bytes addr T) |>),rb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST [`st` |-> `st`, `ctxt` |-> `ctxt`, `rb` |-> `rb`,
    `rest` |-> `rest`, `input` |-> `input`]
      precompile_ecrecover_paid_contract) >> simp[]
QED

Theorem precompile_ecrecover_reject_fresh:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\ ctxt.returnData = [] /\
  ctxt.gasUsed + 3000 <= ctxt.msgParams.gasLimit /\
  k1_ecrecover_wire input = NONE ==>
  precompile_ecrecover st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := ctxt.gasUsed + 3000;
          returnData := [] |>),rb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST [`st` |-> `st`, `ctxt` |-> `ctxt`, `rb` |-> `rb`,
    `rest` |-> `rest`, `input` |-> `input`]
      precompile_ecrecover_paid_contract) >> simp[]
QED

Theorem k1_ecrecover_return_encoding:
  LENGTH (PAD_LEFT 0w 32 (word_to_bytes (addr:address) T)) = 32 /\
  PAD_LEFT 0w 32 (word_to_bytes (addr:address) T) =
    REPLICATE 12 0w ++ word_to_bytes addr T
Proof
  `LENGTH (word_to_bytes (addr:address) T) = 20` by
    (simp[byteTheory.LENGTH_word_to_bytes] >>
     CONV_TAC (DEPTH_CONV wordsLib.SIZES_CONV) >> simp[]) >>
  simp[length_pad_left, PAD_LEFT, REPLICATE_GENLIST]
QED

Theorem precompile_ecrecover_reject_preserves_return_data:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + 3000 <= ctxt.msgParams.gasLimit /\
  k1_ecrecover_wire input = NONE ==>
  precompile_ecrecover st =
    (INR NONE,
     st with contexts :=
       ((ctxt with gasUsed := ctxt.gasUsed + 3000),rb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST [`st` |-> `st`, `ctxt` |-> `ctxt`, `rb` |-> `rb`,
    `rest` |-> `rest`, `input` |-> `input`]
      precompile_ecrecover_paid_contract) >>
  simp[execution_state_component_equality, context_component_equality]
QED
