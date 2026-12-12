(* P256 precompile correctness against independent ECDSA wire mathematics.
   p256_wire_valid_numeric identifies the five big-endian words in exactly
   160 bytes. precompile_p256verify_success gives a 32-byte encoded one
   under validity and sufficient gas; precompile_p256verify_reject_fresh
   gives normal empty output for invalid fresh calls. The
   precompile_p256verify_insufficient_gas theorem preserves all state below
   the 6900 charge, before width/signature validation. *)

Theory vfmP256Correctness
Ancestors
  vfmExecution vfmContext vfmTypes
  secp256r1GroupCorrectness cryptoBytes
  list rich_list words bitstring
Libs
  wordsLib


(* P256 differs from the padded BN APIs: exactly 160 input bytes are
   required.  The five reads are fixed 32-byte big-endian slices. *)

Definition p256_input_word_def:
  p256_input_word offset input = num_of_be_bytes (TAKE 32 (DROP offset input))
End

Definition p256_input_hash_def:
  p256_input_hash input : bytes32 = word_of_bytes T 0w (TAKE 32 input)
End

(* Independent wire-level mathematics: no executable verifier, inverse,
   addition or multiplication is used in this predicate. *)

Definition p256_wire_valid_def:
  p256_wire_valid input <=>
    LENGTH input = 160 /\
    p256_ecdsa_verify (w2n (p256_input_hash input))
      (p256_input_word 32 input) (p256_input_word 64 input)
      (ECAffine (p256_input_word 96 input) (p256_input_word 128 input))
End

Theorem p256_wire_valid_refinement[local]:
  p256_wire_valid input <=>
    LENGTH input = 160 /\
    secp256r1$p256verify (p256_input_hash input)
      (p256_input_word 32 input) (p256_input_word 64 input)
      (p256_input_word 96 input) (p256_input_word 128 input)
Proof
  simp[p256_wire_valid_def, p256verify_correct]
QED

Theorem precompile_p256verify_insufficient_gas:
  st.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.gasLimit < ctxt.gasUsed + 6900 ==>
  precompile_p256verify st = (INR (SOME OutOfGas),st)
Proof
  rw[precompile_p256verify_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def]
QED

(* The complete state equality preserves every untouched field, rollback
   snapshot and remaining frame.  A finish-only branch preserves existing
   returnData; it is empty only when the caller supplied a fresh buffer. *)

Theorem precompile_p256verify_paid_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + 6900 <= ctxt.msgParams.gasLimit ==>
  precompile_p256verify st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := ctxt.gasUsed + 6900;
                   returnData := if p256_wire_valid input
                     then PAD_LEFT 0w 32 [1w:byte] else ctxt.returnData |>),rb)::rest)
Proof
  strip_tac >> Cases_on `LENGTH input = 160` >>
  Cases_on `p256_wire_valid input` >>
  fs[p256_wire_valid_refinement, p256_input_hash_def, p256_input_word_def] >>
  rw[precompile_p256verify_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def] >>
  simp[execution_state_component_equality, context_component_equality]
QED

(* Gas is checked before length or signature validity.  The failure branch
   returns exactly INR (SOME OutOfGas) and the original state unchanged. *)

Theorem precompile_p256verify_general_contract:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input ==>
  precompile_p256verify st =
    if ctxt.gasUsed + 6900 <= ctxt.msgParams.gasLimit then
      (INR NONE,
       st with contexts :=
         ((ctxt with <| gasUsed := ctxt.gasUsed + 6900;
                       returnData := if p256_wire_valid input
                         then PAD_LEFT 0w 32 [1w:byte] else ctxt.returnData |>),rb)::rest)
    else (INR (SOME OutOfGas),st)
Proof
  strip_tac >> Cases_on `ctxt.gasUsed + 6900 <= ctxt.msgParams.gasLimit`
  >- metis_tac[precompile_p256verify_paid_contract] >>
  `ctxt.msgParams.gasLimit < ctxt.gasUsed + 6900` by decide_tac >>
  simp[precompile_p256verify_insufficient_gas]
QED

(* Fresh-call specialization used by the CALL/dispatch composition rules. *)

Theorem precompile_p256verify_contract:
  st.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.data = buffer_of_list input /\
  ctxt.gasUsed = 0 /\ ctxt.returnData = [] /\
  6900 <= ctxt.msgParams.gasLimit ==>
  precompile_p256verify st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := 6900;
                     returnData := if p256_wire_valid input
                       then PAD_LEFT 0w 32 [1w:byte] else [] |>),rb)::rest)
Proof
  strip_tac >>
  mp_tac (Q.INST [`st` |-> `st`, `ctxt` |-> `ctxt`,
    `rb` |-> `rb`, `rest` |-> `rest`, `input` |-> `input`]
    precompile_p256verify_paid_contract) >> simp[]
QED

(* Wrong widths still pay 6900, and do not clear a preexisting return buffer. *)

Theorem precompile_p256verify_wrong_length:
  st.contexts = (ctxt,rb)::rest /\
  LENGTH (buffer_to_list ctxt.msgParams.data) <> 160 /\
  ctxt.gasUsed + 6900 <= ctxt.msgParams.gasLimit ==>
  precompile_p256verify st =
    (INR NONE,
     st with contexts := ((ctxt with gasUsed := ctxt.gasUsed + 6900),rb)::rest)
Proof
  rw[precompile_p256verify_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, finish_def]
QED

Theorem p256_true_wire_encoding:
  LENGTH (PAD_LEFT 0w 32 [1w:byte]) = 32 /\
  num_of_be_bytes (PAD_LEFT 0w 32 [1w:byte]) = 1
Proof
  simp[length_pad_left, num_of_be_bytes_def, numposrepTheory.l2n_def]
QED

(* Under the exact-width guard, the word decoder is precisely the natural
   big-endian hash value; no hash bits are lost to word truncation. *)

Theorem p256_input_hash_numeric:
  LENGTH (input:byte list) = 160 ==>
  w2n (p256_input_hash input) = p256_input_word 0 input
Proof
  strip_tac >>
  `LENGTH (TAKE 32 input) = 32` by simp[] >>
  `num_of_be_bytes (TAKE 32 input) < 256 ** 32` by
    metis_tac[num_of_be_bytes_lt] >>
  simp[p256_input_hash_def, p256_input_word_def, word256_of_be_bytes,
       take_pad_0_def, PAD_RIGHT, TAKE_LENGTH_TOO_LONG,
       w2n_n2w, dimword_def] >> fs[]
QED

Theorem p256_wire_valid_numeric:
  p256_wire_valid input <=>
    LENGTH input = 160 /\
    p256_ecdsa_verify (p256_input_word 0 input)
      (p256_input_word 32 input) (p256_input_word 64 input)
      (ECAffine (p256_input_word 96 input) (p256_input_word 128 input))
Proof
  Cases_on `LENGTH input = 160` >>
  simp[p256_wire_valid_def, p256_input_hash_numeric]
QED

Theorem p256_input_slice_lengths:
  LENGTH (input:byte list) = 160 ==>
  LENGTH (TAKE 32 input) = 32 /\
  LENGTH (TAKE 32 (DROP 32 input)) = 32 /\
  LENGTH (TAKE 32 (DROP 64 input)) = 32 /\
  LENGTH (TAKE 32 (DROP 96 input)) = 32 /\
  LENGTH (TAKE 32 (DROP 128 input)) = 32
Proof
  simp[]
QED

Theorem precompile_p256verify_success:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\
  ctxt.gasUsed + 6900 <= ctxt.msgParams.gasLimit /\
  p256_wire_valid input ==>
  precompile_p256verify st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := ctxt.gasUsed + 6900;
                     returnData := PAD_LEFT 0w 32 [1w:byte] |>),rb)::rest)
Proof
  metis_tac[precompile_p256verify_paid_contract]
QED

Theorem precompile_p256verify_reject_fresh:
  st.contexts = (ctxt,rb)::rest /\
  buffer_to_list ctxt.msgParams.data = input /\ ctxt.returnData = [] /\
  ctxt.gasUsed + 6900 <= ctxt.msgParams.gasLimit /\
  ~p256_wire_valid input ==>
  precompile_p256verify st =
    (INR NONE,
     st with contexts :=
       ((ctxt with <| gasUsed := ctxt.gasUsed + 6900;
                     returnData := [] |>),rb)::rest)
Proof
  metis_tac[precompile_p256verify_paid_contract]
QED
