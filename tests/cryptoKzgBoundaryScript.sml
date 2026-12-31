(* Concrete EIP-4844 evaluation and compressed-point boundary regressions.
   kzg_boundary_infinity_verifies and kzg_boundary_false_opening distinguish
   true/false infinity openings; kzg_boundary_exact_threshold and
   kzg_boundary_insufficient_threshold check 50000 gas.
   kzg_boundary_short_before_gas and kzg_boundary_long_before_gas check
   length-first rejection. Scalar, hash, flag and torsion fixtures reject
   after payment; kzg_boundary_paid_failure_preserves_return_data retains
   an arbitrary old buffer. No binding/knowledge property is claimed. *)

Theory cryptoKzgBoundary
Ancestors
  cryptoPrecompileBoundary cryptoHashInterface bls12381 vfmKzgCorrectness
  vfmExecution vfmContext vfmBuffer vfmTypes vfmConstants cryptoBytes
  list rich_list
Libs
  wordsLib cv_transLib

(* Wire fixtures are constructed independently of the precompile output and
   parser. The hash specification is over the original commitment bytes. *)
Definition kzg_boundary_infinity_def:
  kzg_boundary_infinity = 0xc0w :: REPLICATE 47 0w
End

Definition kzg_boundary_scalar_def:
  kzg_boundary_scalar n = PAD_LEFT 0w 32 (num_to_be_bytes n)
End

Definition kzg_boundary_input_def:
  kzg_boundary_input z y commitment proof =
    kzg_versioned_hash_spec commitment ++
    kzg_boundary_scalar z ++ kzg_boundary_scalar y ++ commitment ++ proof
End

Definition kzg_boundary_output_def:
  kzg_boundary_output =
    REPLICATE 30 0w ++ [0x10w; 0w] ++
    [0x73w; 0xedw; 0xa7w; 0x53w; 0x29w; 0x9dw; 0x7dw; 0x48w;
     0x33w; 0x39w; 0xd8w; 0x08w; 0x09w; 0xa1w; 0xd8w; 0x05w;
     0x53w; 0xbdw; 0xa4w; 0x02w; 0xffw; 0xfew; 0x5bw; 0xfew;
     0xffw; 0xffw; 0xffw; 0xffw; 0x00w; 0x00w; 0x00w; 0x01w]
End


(* Evaluate the actual cryptographic path separately from symbolic state
   bookkeeping. These are finite executable regressions, not pairing laws. *)
Theorem kzg_boundary_infinity_verifies:
  g1_decompress kzg_boundary_infinity = SOME g1_zero /\
  verify_kzg_proof g1_zero 0 0 g1_zero
Proof
  simp[kzg_boundary_infinity_def] >> CONV_TAC cv_eval
QED

Theorem kzg_boundary_false_opening:
  ~verify_kzg_proof g1_zero 0 1 g1_zero
Proof
  CONV_TAC cv_eval
QED

Theorem kzg_boundary_bad_flags:
  g1_decompress (0x40w :: REPLICATE 47 0w) = NONE
Proof
  CONV_TAC cv_eval
QED

(* Compressed x=0 with sign bit clear decodes to (0,2), of order three,
   and must fail the unreduced prime-subgroup check. *)
Theorem kzg_boundary_torsion:
  g1_decompress (0x80w :: REPLICATE 47 0w) = NONE
Proof
  CONV_TAC cv_eval
QED

val kzg_boundary_simps =
  [crypto_precompile_observe_def, precompile_point_eval_def,
   get_call_data_def, consume_gas_def, bind_def, ignore_bind_def,
   get_current_context_def, return_def, assert_def, fail_def,
   set_current_context_def, set_return_data_def, finish_def,
   kzg_boundary_input_def, kzg_boundary_scalar_def,
   kzg_boundary_infinity_def, kzg_boundary_output_def,
   point_eval_output_def, versioned_hash_version_kzg_def,
   GSYM kzg_versioned_hash_interface,
   REWRITE_RULE [kzg_boundary_infinity_def]
     kzg_boundary_infinity_verifies,
   kzg_boundary_false_opening, kzg_boundary_bad_flags,
   kzg_boundary_torsion];

(* Closed byte arithmetic is evaluated once. State proofs keep the SHA term
   symbolic and use the imported original-byte hash interface, so they do not
   repeatedly evaluate a digest or attempt CV translation of arbitrary state. *)
val kzg_boundary_scalar_values = map cv_eval
  [``PAD_LEFT (0w:word8) 32 (num_to_be_bytes 0)``,
   ``PAD_LEFT (0w:word8) 32 (num_to_be_bytes 1)``,
   ``PAD_LEFT (0w:word8) 32 (num_to_be_bytes
       52435875175126190479447740508185965837690552500527637822603658699938581184513)``];

val kzg_boundary_scalar_decodes =
  map (fn th => cv_eval
    (mk_comb (``num_of_be_bytes:word8 list -> num``, rhs (concl th))))
    kzg_boundary_scalar_values;

val kzg_boundary_all_simps =
  kzg_boundary_simps @ kzg_boundary_scalar_values @
  kzg_boundary_scalar_decodes @
  [cv_eval ``PAD_LEFT (0w:word8) 32 (num_to_be_bytes 4096)``,
   TAKE_APPEND1, DROP_APPEND2, bls12381n_def,
   DROP_APPEND, TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG];

Theorem kzg_boundary_exact_threshold:
  crypto_precompile_observe precompile_point_eval 50000
    (kzg_boundary_input 0 0 kzg_boundary_infinity
       kzg_boundary_infinity) =
    (INR NONE,50000,kzg_boundary_output)
Proof
  rpt (CHANGED_TAC (simp kzg_boundary_all_simps)) >> EVAL_TAC
QED

Theorem kzg_boundary_insufficient_threshold:
  crypto_precompile_observe precompile_point_eval 49999
    (kzg_boundary_input 0 0 kzg_boundary_infinity
       kzg_boundary_infinity) =
    (INR (SOME OutOfGas),0,[])
Proof
  rpt (CHANGED_TAC (simp kzg_boundary_all_simps)) >> EVAL_TAC
QED

Theorem kzg_boundary_short_before_gas:
  crypto_precompile_observe precompile_point_eval 0 (REPLICATE 191 0w) =
    (INR (SOME KZGProofError),0,[])
Proof
  rpt (CHANGED_TAC (simp kzg_boundary_all_simps)) >> EVAL_TAC
QED

Theorem kzg_boundary_long_before_gas:
  crypto_precompile_observe precompile_point_eval 49999
    (REPLICATE 193 0w) = (INR (SOME KZGProofError),0,[])
Proof
  rpt (CHANGED_TAC (simp kzg_boundary_all_simps)) >> EVAL_TAC
QED

(* A zero first version byte differs from the prescribed 0x01 regardless
   of the SHA digest. *)
Theorem kzg_boundary_hash_rejection:
  crypto_precompile_observe precompile_point_eval 50000
    (REPLICATE 96 0w ++ kzg_boundary_infinity ++
       kzg_boundary_infinity) =
    (INR (SOME KZGProofError),50000,[])
Proof
  rpt (CHANGED_TAC (simp kzg_boundary_all_simps)) >>
  SIMP_TAC bool_ss [cv_eval ``TAKE 32 (REPLICATE 96 (0w:word8))``,
                   CONS_11, cv_eval ``(0w:word8) = 1w``, sumTheory.sum_case_def] >>
  EVAL_TAC
QED

Theorem kzg_boundary_z_order_rejection:
  crypto_precompile_observe precompile_point_eval 50000
    (kzg_boundary_input
       52435875175126190479447740508185965837690552500527637822603658699938581184513
       0 kzg_boundary_infinity kzg_boundary_infinity) =
    (INR (SOME KZGProofError),50000,[])
Proof
  rpt (CHANGED_TAC (simp kzg_boundary_all_simps)) >> EVAL_TAC
QED

Theorem kzg_boundary_y_order_rejection:
  crypto_precompile_observe precompile_point_eval 50000
    (kzg_boundary_input 0
       52435875175126190479447740508185965837690552500527637822603658699938581184513
       kzg_boundary_infinity kzg_boundary_infinity) =
    (INR (SOME KZGProofError),50000,[])
Proof
  rpt (CHANGED_TAC (simp kzg_boundary_all_simps)) >> EVAL_TAC
QED

Theorem kzg_boundary_flags_paid_rejection:
  crypto_precompile_observe precompile_point_eval 50000
    (kzg_boundary_input 0 0 (0x40w :: REPLICATE 47 0w)
       kzg_boundary_infinity) =
    (INR (SOME KZGProofError),50000,[])
Proof
  rpt (CHANGED_TAC (simp kzg_boundary_all_simps)) >> EVAL_TAC
QED

Theorem kzg_boundary_torsion_paid_rejection:
  crypto_precompile_observe precompile_point_eval 50000
    (kzg_boundary_input 0 0 (0x80w :: REPLICATE 47 0w)
       kzg_boundary_infinity) =
    (INR (SOME KZGProofError),50000,[])
Proof
  rpt (CHANGED_TAC (simp kzg_boundary_all_simps)) >> EVAL_TAC
QED

Theorem kzg_boundary_false_opening_paid_rejection:
  crypto_precompile_observe precompile_point_eval 50000
    (kzg_boundary_input 0 1 kzg_boundary_infinity
       kzg_boundary_infinity) =
    (INR (SOME KZGProofError),50000,[])
Proof
  rpt (CHANGED_TAC (simp kzg_boundary_all_simps)) >> EVAL_TAC
QED

(* The shared observer starts with empty returnData. This explicit-state
   regression additionally checks that a paid failure preserves old bytes. *)
Theorem kzg_boundary_paid_failure_preserves_return_data:
  c = (ARB:context) with <|
      gasUsed := 0;
      returnData := old;
      msgParams := (ARB:message_parameters) with <|
        gasLimit := 50000;
        data := buffer_of_list
          (kzg_boundary_input 0 0 (0x40w :: REPLICATE 47 0w)
            kzg_boundary_infinity) |> |> /\
  input_state = (ARB:execution_state) with contexts := [(c,ARB)] /\
  outcome = precompile_point_eval input_state ==>
  (FST outcome, (FST (HD (SND outcome).contexts)).gasUsed,
               (FST (HD (SND outcome).contexts)).returnData) =
      (INR (SOME KZGProofError),50000,old)
Proof
  qabbrev_tac `wire = kzg_boundary_input 0 0
    (0x40w :: REPLICATE 47 0w) kzg_boundary_infinity` >>
  strip_tac >>
  `LENGTH wire = 192` by
    simp[Abbr `wire`, kzg_boundary_input_def, kzg_boundary_scalar_def,
         kzg_versioned_hash_width, kzg_boundary_infinity_def,
         hd kzg_boundary_scalar_values] >>
  qabbrev_tac `prefix = kzg_versioned_hash_spec (0x40w :: REPLICATE 47 0w) ++
    kzg_boundary_scalar 0 ++ kzg_boundary_scalar 0` >>
  `wire = prefix ++ ((0x40w :: REPLICATE 47 0w) ++ kzg_boundary_infinity)` by
    SIMP_TAC bool_ss [Abbr `wire`, Abbr `prefix`, kzg_boundary_input_def, APPEND_ASSOC] >>
  `LENGTH prefix = 96` by
    simp[Abbr `prefix`, kzg_boundary_scalar_def, kzg_versioned_hash_width,
         hd kzg_boundary_scalar_values] >>
  `DROP 96 wire = (0x40w :: REPLICATE 47 0w) ++ kzg_boundary_infinity` by
    (qpat_x_assum `wire = prefix ++ _` SUBST1_TAC >>
     qpat_x_assum `LENGTH prefix = 96` (SUBST1_TAC o SYM) >>
     REWRITE_TAC[DROP_LENGTH_APPEND]) >>
  `g1_decompress (TAKE 48 (DROP 96 wire)) = NONE` by
    (qpat_x_assum `DROP 96 wire = _` SUBST1_TAC >>
     simp[TAKE_APPEND1, TAKE_LENGTH_ID_rwt, kzg_boundary_bad_flags]) >>
  mp_tac (Q.INST [`st` |-> `input_state`, `ctxt` |-> `c`,
                  `input` |-> `wire`, `rb` |-> `ARB`, `rest` |-> `[]`]
            precompile_point_eval_operational_paid_invalid_cases) >>
  simp[]
QED
