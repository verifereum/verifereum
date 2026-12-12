(* BN254 ECADD/ECMUL wire decoding and exact EVM gas/state contracts.
   precompile_ecadd_contract and precompile_ecmul_contract combine the
   mathematical point specs with charges 150 and 6000 for any current
   context. The insufficient_gas theorems preserve the entire state;
   paid rejection charges gas without replacing return data, while success
   installs 64-byte point output. bn254_ecadd_ignored_suffix and
   bn254_ecmul_ignored_suffix formalize the fixed-width padded input scope. *)

Theory vfmCryptoGas
Ancestors
  vfmExecution vfmContext list
  vfmBn254Correctness cryptoBytes rich_list
  vfmTypes

(* Failure to pay the fixed charge leaves the execution state untouched.
   In particular no point validation or arithmetic runs before this failure. *)
Theorem precompile_ecadd_insufficient_gas:
  s.contexts = (c,rb)::rest /\
  c.msgParams.gasLimit < c.gasUsed + 150 ==>
  precompile_ecadd s = (INR (SOME OutOfGas),s)
Proof
  rw[precompile_ecadd_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def]
QED

Theorem precompile_ecmul_insufficient_gas:
  s.contexts = (c,rb)::rest /\
  c.msgParams.gasLimit < c.gasUsed + 6000 ==>
  precompile_ecmul s = (INR (SOME OutOfGas),s)
Proof
  rw[precompile_ecmul_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def]
QED

(* With enough gas, the charge is exact even when the point input is
   subsequently rejected. Only the head's gasUsed and returnData can change;
   the rollback snapshot, every other frame, and the rest of the state stay
   identical. The equality threshold belongs to this branch. *)
Theorem precompile_ecadd_exact_charge:
  s.contexts = (c,rb)::rest /\
  c.gasUsed + 150 <= c.msgParams.gasLimit ==>
  ?out. SND (precompile_ecadd s) =
    s with contexts :=
      ((c with <| gasUsed := c.gasUsed + 150; returnData := out |>),rb)::rest
Proof
  rw[precompile_ecadd_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def] >>
  rpt CASE_TAC >>
  rw[fail_def, bind_def, ignore_bind_def, get_current_context_def,
     return_def, set_current_context_def, finish_def] >>
  simp[execution_state_component_equality, context_component_equality]
QED

Theorem precompile_ecmul_exact_charge:
  s.contexts = (c,rb)::rest /\
  c.gasUsed + 6000 <= c.msgParams.gasLimit ==>
  ?out. SND (precompile_ecmul s) =
    s with contexts :=
      ((c with <| gasUsed := c.gasUsed + 6000; returnData := out |>),rb)::rest
Proof
  rw[precompile_ecmul_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def] >>
  rpt CASE_TAC >>
  rw[fail_def, bind_def, ignore_bind_def, get_current_context_def,
     return_def, set_current_context_def, finish_def] >>
  simp[execution_state_component_equality, context_component_equality]
QED

(* Operational composition rules. Their pure API premise requires a separate
   mathematical refinement; these rules fix all wrapper state,
   output and termination effects rather than only a gas inequality. *)
Theorem precompile_ecadd_success:
  s.contexts = (c,rb)::rest /\
  buffer_to_list c.msgParams.data = input /\
  c.gasUsed + 150 <= c.msgParams.gasLimit /\
  ecadd
    (num_of_be_bytes (take_pad_0 32 input),
     num_of_be_bytes (take_pad_0 32 (DROP 32 input)))
    (num_of_be_bytes (take_pad_0 32 (DROP 64 input)),
     num_of_be_bytes (take_pad_0 32 (DROP 96 input))) = SOME (x,y) ==>
  precompile_ecadd s =
    (INR NONE,
     s with contexts :=
       ((c with <| gasUsed := c.gasUsed + 150;
                   returnData :=
                     PAD_LEFT 0w 32 (num_to_be_bytes x) ++
                     PAD_LEFT 0w 32 (num_to_be_bytes y) |>),rb)::rest)
Proof
  rw[precompile_ecadd_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def] >>
  simp[execution_state_component_equality, context_component_equality]
QED

Theorem precompile_ecmul_success:
  s.contexts = (c,rb)::rest /\
  buffer_to_list c.msgParams.data = input /\
  c.gasUsed + 6000 <= c.msgParams.gasLimit /\
  ecmul
    (num_of_be_bytes (take_pad_0 32 input),
     num_of_be_bytes (take_pad_0 32 (DROP 32 input)))
    (num_of_be_bytes (take_pad_0 32 (DROP 64 input))) = SOME (x,y) ==>
  precompile_ecmul s =
    (INR NONE,
     s with contexts :=
       ((c with <| gasUsed := c.gasUsed + 6000;
                   returnData :=
                     PAD_LEFT 0w 32 (num_to_be_bytes x) ++
                     PAD_LEFT 0w 32 (num_to_be_bytes y) |>),rb)::rest)
Proof
  rw[precompile_ecmul_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def] >>
  simp[execution_state_component_equality, context_component_equality]
QED

Theorem precompile_ecadd_rejected_input:
  s.contexts = (c,rb)::rest /\
  buffer_to_list c.msgParams.data = input /\
  c.gasUsed + 150 <= c.msgParams.gasLimit /\
  ecadd
    (num_of_be_bytes (take_pad_0 32 input),
     num_of_be_bytes (take_pad_0 32 (DROP 32 input)))
    (num_of_be_bytes (take_pad_0 32 (DROP 64 input)),
     num_of_be_bytes (take_pad_0 32 (DROP 96 input))) = NONE ==>
  precompile_ecadd s =
    (INR (SOME OutOfGas),
     s with contexts := ((c with gasUsed := c.gasUsed + 150),rb)::rest)
Proof
  rw[precompile_ecadd_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def]
QED

Theorem precompile_ecmul_rejected_input:
  s.contexts = (c,rb)::rest /\
  buffer_to_list c.msgParams.data = input /\
  c.gasUsed + 6000 <= c.msgParams.gasLimit /\
  ecmul
    (num_of_be_bytes (take_pad_0 32 input),
     num_of_be_bytes (take_pad_0 32 (DROP 32 input)))
    (num_of_be_bytes (take_pad_0 32 (DROP 64 input))) = NONE ==>
  precompile_ecmul s =
    (INR (SOME OutOfGas),
     s with contexts := ((c with gasUsed := c.gasUsed + 6000),rb)::rest)
Proof
  rw[precompile_ecmul_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def]
QED

(* Protocol parsing is separate from the independent curve operation.
   Reads are big-endian, right-zero-padded and restricted to a 32-byte
   slice. In particular ECMUL accepts every 256-bit scalar, not just
   canonical scalar-field elements. *)
Definition bn254_input_word_def:
  bn254_input_word offset input =
    num_of_be_bytes (take_pad_0 32 (DROP offset input))
End

Definition bn254_ecadd_input_def:
  bn254_ecadd_input input =
    ((bn254_input_word 0 input, bn254_input_word 32 input),
     (bn254_input_word 64 input, bn254_input_word 96 input))
End

Definition bn254_ecmul_input_def:
  bn254_ecmul_input input =
    ((bn254_input_word 0 input, bn254_input_word 32 input),
     bn254_input_word 64 input)
End

Definition bn254_wire_bytes_def:
  bn254_wire_bytes (x,y) =
    PAD_LEFT 0w 32 (num_to_be_bytes x) ++
    PAD_LEFT 0w 32 (num_to_be_bytes y)
End

Theorem bn254_input_word_bound:
  bn254_input_word offset input < 256 ** 32
Proof
  rewrite_tac[bn254_input_word_def] >>
  irule num_of_be_bytes_take_pad_lt
QED

Theorem bn254_input_word_suffix:
  offset + 32 <= LENGTH prefix ==>
  bn254_input_word offset (prefix ++ suffix) =
    bn254_input_word offset prefix
Proof
  strip_tac >>
  `offset <= LENGTH prefix /\ 32 <= LENGTH prefix - offset` by
    decide_tac >>
  simp[bn254_input_word_def, DROP_APPEND1, take_pad_0_append_suffix]
QED

Theorem bn254_ecadd_ignored_suffix:
  128 <= LENGTH prefix ==>
  bn254_ecadd_input (prefix ++ suffix) = bn254_ecadd_input prefix
Proof
  strip_tac >>
  `32 <= LENGTH prefix /\ 64 <= LENGTH prefix /\ 96 <= LENGTH prefix` by
    decide_tac >>
  simp[bn254_ecadd_input_def, bn254_input_word_suffix]
QED

Theorem bn254_ecmul_ignored_suffix:
  96 <= LENGTH prefix ==>
  bn254_ecmul_input (prefix ++ suffix) = bn254_ecmul_input prefix
Proof
  strip_tac >>
  `32 <= LENGTH prefix /\ 64 <= LENGTH prefix` by decide_tac >>
  simp[bn254_ecmul_input_def, bn254_input_word_suffix]
QED

Theorem bn254_input_word_padded:
  offset + 32 <= k ==>
  bn254_input_word offset (take_pad_0 k input) =
    bn254_input_word offset input
Proof
  simp[bn254_input_word_def, take_pad_0_slice]
QED

Theorem bn254_ecadd_input_padded:
  bn254_ecadd_input (take_pad_0 128 input) = bn254_ecadd_input input
Proof
  simp[bn254_ecadd_input_def, bn254_input_word_padded]
QED

Theorem bn254_ecmul_input_padded:
  bn254_ecmul_input (take_pad_0 96 input) = bn254_ecmul_input input
Proof
  simp[bn254_ecmul_input_def, bn254_input_word_padded]
QED

Theorem bn254_wire_bytes_infinity:
  bn254_wire_bytes (0,0) = REPLICATE 64 0w
Proof
  simp[bn254_wire_bytes_def, num_to_be_bytes_def, PAD_LEFT,
       GSYM REPLICATE_GENLIST, REPLICATE_APPEND]
QED

Theorem bn254_wire_bytes_length:
  bn254$validAffine (x,y) ==> LENGTH (bn254_wire_bytes (x,y)) = 64
Proof
  strip_tac >>
  `x < bn254p /\ y < bn254p` by fs[bn254Theory.validAffine_def] >>
  `bn254p < 256 ** 32` by EVAL_TAC >>
  `x < 256 ** 32 /\ y < 256 ** 32` by decide_tac >>
  simp[bn254_wire_bytes_def, padded_be_bytes_length]
QED

(* Total mathematical contracts: no premise mentions executable point
   arithmetic. Failure to pay gas is unchanged-state; invalid points fail
   only after the fixed charge. Successful output is the canonical wire
   encoding of the independently specified group operation. *)
Theorem precompile_ecadd_contract:
  s.contexts = (c,rb)::rest /\
  buffer_to_list c.msgParams.data = input ==>
  precompile_ecadd s =
    if c.gasUsed + 150 <= c.msgParams.gasLimit then
      case bn254_ecadd_spec
        (FST (bn254_ecadd_input input)) (SND (bn254_ecadd_input input)) of
        NONE =>
          (INR (SOME OutOfGas),
           s with contexts :=
             ((c with gasUsed := c.gasUsed + 150),rb)::rest)
      | SOME point =>
          (INR NONE,
           s with contexts :=
             ((c with <| gasUsed := c.gasUsed + 150;
                         returnData := bn254_wire_bytes point |>),rb)::rest)
    else (INR (SOME OutOfGas),s)
Proof
  rw[precompile_ecadd_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def, ecadd_correct, bn254_ecadd_input_def,
     bn254_input_word_def, bn254_wire_bytes_def] >>
  rpt CASE_TAC >>
  rw[fail_def, bind_def, ignore_bind_def, get_current_context_def,
     return_def, set_current_context_def, set_return_data_def, finish_def] >>
  simp[bn254_wire_bytes_def, execution_state_component_equality,
       context_component_equality]
QED

Theorem precompile_ecmul_contract:
  s.contexts = (c,rb)::rest /\
  buffer_to_list c.msgParams.data = input ==>
  precompile_ecmul s =
    if c.gasUsed + 6000 <= c.msgParams.gasLimit then
      case bn254_ecmul_spec
        (FST (bn254_ecmul_input input)) (SND (bn254_ecmul_input input)) of
        NONE =>
          (INR (SOME OutOfGas),
           s with contexts :=
             ((c with gasUsed := c.gasUsed + 6000),rb)::rest)
      | SOME point =>
          (INR NONE,
           s with contexts :=
             ((c with <| gasUsed := c.gasUsed + 6000;
                         returnData := bn254_wire_bytes point |>),rb)::rest)
    else (INR (SOME OutOfGas),s)
Proof
  rw[precompile_ecmul_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def, ecmul_correct, bn254_ecmul_input_def,
     bn254_input_word_def, bn254_wire_bytes_def] >>
  rpt CASE_TAC >>
  rw[fail_def, bind_def, ignore_bind_def, get_current_context_def,
     return_def, set_current_context_def, set_return_data_def, finish_def] >>
  simp[bn254_wire_bytes_def, execution_state_component_equality,
       context_component_equality]
QED
