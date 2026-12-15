(* Concrete P256 verification and precompile boundary regressions.
   p256verify_nonce_one and p256verify_nonce_one_high_s accept both
   signatures; invalid scalars, off-curve keys and a false signature reject.
   p256_precompile_charged describes arbitrary input at 6900 gas;
   p256_precompile_wrong_widths checks 159/161-byte rejection and
   p256_precompile_gas_before_width checks payment precedes width validation.
   Valid/high-s vectors return encoded one; invalid fresh calls finish
   normally with empty data. These are vectors and wrapper observations. *)

Theory cryptoP256Boundary
Ancestors
  vfmExecution vfmContext vfmBuffer cryptoBytes secp256r1 vfmTypes
  list rich_list
Libs
  wordsLib cv_transLib

(* As in crypto_precompile_observe, fields outside the observation are
   arbitrary; in particular each invocation starts with fresh returnData.
   Keeping this observation local avoids unrelated cryptoBoundary ancestors. *)
Definition p256_precompile_observe_def:
  p256_precompile_observe limit input =
    let c = (ARB:context) with <|
      gasUsed := 0;
      returnData := [];
      msgParams := (ARB:message_parameters) with <|
        gasLimit := limit; data := buffer_of_list input |> |> in
    let st = (ARB:execution_state) with contexts := [(c,ARB)] in
    let (result,t) =
      (precompile_p256verify : execution_state -> unit execution_result) st in
    (result, (FST (HD t.contexts)).gasUsed,
             (FST (HD t.contexts)).returnData)
End

(* Nonce = secret = 1, Q = G and hash = 0 give r = Gx mod N, s = r.
   The second valid vector replaces s by N - s, without a low-s filter. *)
Definition p256_boundary_r_def:
  p256_boundary_r = secp256r1Gx MOD secp256r1N
End

Definition p256_boundary_input_def:
  p256_boundary_input r s qx qy =
    PAD_LEFT 0w 32 (num_to_be_bytes 0) ++
    PAD_LEFT 0w 32 (num_to_be_bytes r) ++
    PAD_LEFT 0w 32 (num_to_be_bytes s) ++
    PAD_LEFT 0w 32 (num_to_be_bytes qx) ++
    PAD_LEFT 0w 32 (num_to_be_bytes qy)
End

Definition p256_valid_input_def:
  p256_valid_input =
    p256_boundary_input p256_boundary_r p256_boundary_r
      secp256r1Gx secp256r1Gy
End

Definition p256_high_s_input_def:
  p256_high_s_input =
    p256_boundary_input p256_boundary_r (secp256r1N - p256_boundary_r)
      secp256r1Gx secp256r1Gy
End

Definition p256_zero_r_input_def:
  p256_zero_r_input =
    p256_boundary_input 0 p256_boundary_r secp256r1Gx secp256r1Gy
End

Definition p256_zero_s_input_def:
  p256_zero_s_input =
    p256_boundary_input p256_boundary_r 0 secp256r1Gx secp256r1Gy
End

Definition p256_order_r_input_def:
  p256_order_r_input =
    p256_boundary_input secp256r1N p256_boundary_r
      secp256r1Gx secp256r1Gy
End

Definition p256_order_s_input_def:
  p256_order_s_input =
    p256_boundary_input p256_boundary_r secp256r1N
      secp256r1Gx secp256r1Gy
End

Definition p256_offcurve_input_def:
  p256_offcurve_input =
    p256_boundary_input p256_boundary_r p256_boundary_r 0 0
End

Definition p256_false_input_def:
  p256_false_input =
    p256_boundary_input p256_boundary_r (p256_boundary_r + 1)
      secp256r1Gx secp256r1Gy
End

Definition p256_short_input_def:
  p256_short_input = TAKE 159 p256_valid_input
End

Definition p256_long_input_def:
  p256_long_input = p256_valid_input ++ [0w:byte]
End

(* Only the word-to-natural boundary is simplified before cv_eval executes
   the actual field, inverse, point-addition and scalar-multiplication code. *)
Theorem p256verify_nonce_one:
  p256verify 0w p256_boundary_r p256_boundary_r secp256r1Gx secp256r1Gy
Proof
  simp[p256verify_def,p256_boundary_r_def] >> CONV_TAC cv_eval
QED

Theorem p256verify_nonce_one_high_s:
  p256verify 0w p256_boundary_r (secp256r1N - p256_boundary_r)
    secp256r1Gx secp256r1Gy
Proof
  simp[p256verify_def,p256_boundary_r_def] >> CONV_TAC cv_eval
QED

Theorem p256verify_invalid_scalars:
  ~p256verify 0w 0 p256_boundary_r secp256r1Gx secp256r1Gy /\
  ~p256verify 0w p256_boundary_r 0 secp256r1Gx secp256r1Gy /\
  ~p256verify 0w secp256r1N p256_boundary_r secp256r1Gx secp256r1Gy /\
  ~p256verify 0w p256_boundary_r secp256r1N secp256r1Gx secp256r1Gy
Proof
  simp[p256verify_def,p256_boundary_r_def] >> CONV_TAC cv_eval
QED

Theorem p256verify_offcurve:
  ~p256verify 0w p256_boundary_r p256_boundary_r 0 0
Proof
  simp[p256verify_def,p256_boundary_r_def] >> CONV_TAC cv_eval
QED

Theorem p256verify_false_signature:
  ~p256verify 0w p256_boundary_r (p256_boundary_r + 1)
    secp256r1Gx secp256r1Gy
Proof
  simp[p256verify_def,p256_boundary_r_def] >> CONV_TAC cv_eval
QED

Theorem p256_boundary_ranges:
  p256_boundary_r < 256 ** 32 /\
  secp256r1N < 256 ** 32 /\
  secp256r1Gx < 256 ** 32 /\
  secp256r1Gy < 256 ** 32 /\
  secp256r1N - p256_boundary_r < 256 ** 32 /\
  p256_boundary_r + 1 < 256 ** 32
Proof
  rw[p256_boundary_r_def,secp256r1N_def,secp256r1Gx_def,
     secp256r1Gy_def] >> EVAL_TAC
QED

Theorem p256_boundary_high_s:
  0 < p256_boundary_r /\ p256_boundary_r < secp256r1N /\
  secp256r1N DIV 2 < secp256r1N - p256_boundary_r /\
  secp256r1N - p256_boundary_r < secp256r1N
Proof
  rw[p256_boundary_r_def,secp256r1N_def,secp256r1Gx_def] >> EVAL_TAC
QED

Theorem p256_precompile_insufficient_gas:
  p256_precompile_observe 6899 input = (INR (SOME OutOfGas),0,[])
Proof
  simp[p256_precompile_observe_def,precompile_p256verify_def,
       get_call_data_def,consume_gas_def,bind_def,ignore_bind_def,
       get_current_context_def,return_def,assert_def,fail_def,
       set_current_context_def]
QED

(* This derives both branches directly from the precompile implementation:
   width rejection finishes normally after charging; false signatures do too. *)
Theorem p256_precompile_charged:
  p256_precompile_observe 6900 input =
    (INR NONE,6900,
     if LENGTH input = 160 /\
        p256verify (word_of_bytes T (0w:bytes32) (TAKE 32 input))
          (num_of_be_bytes (TAKE 32 (DROP 32 input)))
          (num_of_be_bytes (TAKE 32 (DROP 64 input)))
          (num_of_be_bytes (TAKE 32 (DROP 96 input)))
          (num_of_be_bytes (TAKE 32 (DROP 128 input)))
     then PAD_LEFT 0w 32 [1w:byte] else [])
Proof
  rw[p256_precompile_observe_def,precompile_p256verify_def,
     get_call_data_def,consume_gas_def,bind_def,ignore_bind_def,
     get_current_context_def,return_def,assert_def,fail_def,
     set_current_context_def,set_return_data_def,finish_def] >>
  gvs[]
QED

Theorem p256_precompile_input:
  !r s qx qy:num.
    r < 256 ** 32 /\ s < 256 ** 32 /\
    qx < 256 ** 32 /\ qy < 256 ** 32 ==>
    p256_precompile_observe 6900 (p256_boundary_input r s qx qy) =
      (INR NONE,6900,
       if p256verify 0w r s qx qy then PAD_LEFT 0w 32 [1w:byte] else [])
Proof
  rpt strip_tac >>
  simp[p256_precompile_charged,p256_boundary_input_def,
       padded_be_bytes_length,TAKE_APPEND,DROP_APPEND,
       word256_of_padded_be_bytes] >>
  simp[TAKE_LENGTH_TOO_LONG,DROP_LENGTH_TOO_LONG,
       padded_be_bytes_length,word256_of_padded_be_bytes]
QED

Theorem p256_precompile_valid:
  p256_precompile_observe 6900 p256_valid_input =
    (INR NONE,6900,PAD_LEFT 0w 32 [1w:byte])
Proof
  simp[p256_valid_input_def,p256_precompile_input,p256_boundary_ranges,
       p256verify_nonce_one]
QED

Theorem p256_precompile_high_s:
  p256_precompile_observe 6900 p256_high_s_input =
    (INR NONE,6900,PAD_LEFT 0w 32 [1w:byte])
Proof
  simp[p256_high_s_input_def,p256_precompile_input,p256_boundary_ranges,
       p256verify_nonce_one_high_s]
QED

Theorem p256_precompile_invalid_scalars:
  p256_precompile_observe 6900 p256_zero_r_input = (INR NONE,6900,[]) /\
  p256_precompile_observe 6900 p256_zero_s_input = (INR NONE,6900,[]) /\
  p256_precompile_observe 6900 p256_order_r_input = (INR NONE,6900,[]) /\
  p256_precompile_observe 6900 p256_order_s_input = (INR NONE,6900,[])
Proof
  simp[p256_zero_r_input_def,p256_zero_s_input_def,
       p256_order_r_input_def,p256_order_s_input_def,
       p256_precompile_input,p256_boundary_ranges,p256verify_invalid_scalars]
QED

Theorem p256_precompile_offcurve:
  p256_precompile_observe 6900 p256_offcurve_input = (INR NONE,6900,[])
Proof
  simp[p256_offcurve_input_def,p256_precompile_input,p256_boundary_ranges,
       p256verify_offcurve]
QED

Theorem p256_precompile_false_signature:
  p256_precompile_observe 6900 p256_false_input = (INR NONE,6900,[])
Proof
  simp[p256_false_input_def,p256_precompile_input,p256_boundary_ranges,
       p256verify_false_signature]
QED

Theorem p256_boundary_input_widths:
  LENGTH p256_valid_input = 160 /\ LENGTH p256_high_s_input = 160 /\
  LENGTH p256_zero_r_input = 160 /\ LENGTH p256_zero_s_input = 160 /\
  LENGTH p256_order_r_input = 160 /\ LENGTH p256_order_s_input = 160 /\
  LENGTH p256_offcurve_input = 160 /\ LENGTH p256_false_input = 160 /\
  LENGTH p256_short_input = 159 /\ LENGTH p256_long_input = 161
Proof
  simp[p256_valid_input_def,p256_high_s_input_def,
       p256_zero_r_input_def,p256_zero_s_input_def,
       p256_order_r_input_def,p256_order_s_input_def,
       p256_offcurve_input_def,p256_false_input_def,
       p256_short_input_def,p256_long_input_def,p256_boundary_input_def,
       padded_be_bytes_length,p256_boundary_ranges,LENGTH_TAKE_EQ]
QED

Theorem p256_precompile_wrong_widths:
  p256_precompile_observe 6900 p256_short_input = (INR NONE,6900,[]) /\
  p256_precompile_observe 6900 p256_long_input = (INR NONE,6900,[])
Proof
  simp[p256_precompile_charged,p256_boundary_input_widths]
QED

Theorem p256_precompile_gas_before_width:
  p256_precompile_observe 6899 p256_short_input =
    (INR (SOME OutOfGas),0,[]) /\
  p256_precompile_observe 6899 p256_long_input =
    (INR (SOME OutOfGas),0,[]) /\
  p256_precompile_observe 6899 p256_valid_input =
    (INR (SOME OutOfGas),0,[])
Proof
  simp[p256_precompile_insufficient_gas]
QED
