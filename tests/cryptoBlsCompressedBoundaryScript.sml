(* Executable compressed BLS G1 decoder regression vectors.
   bls_compressed_boundary_generator_accepts and
   bls_compressed_boundary_opposite_accepts check both ordinate signs;
   bls_compressed_boundary_infinity_accepts checks canonical infinity.
   bls_compressed_boundary_invalid_flags_reject and
   bls_compressed_boundary_noncanonical_x_reject cover encoding failures.
   bls_compressed_boundary_small_torsion_decode_reject rejects the on-curve
   order-three fixture: curve membership alone does not permit decoding. *)

Theory cryptoBlsCompressedBoundary
Ancestors
  bls12381CompressedCorrectness bls12381 bls12381G1Instance
  bls12381FieldCorrectness vfmTypes cryptoBytes
  shortWeierstrass words byte list rich_list arithmetic
Libs
  wordsLib cv_transLib

(* These run the actual compressed decoder, including its unreduced scalar
   loop. They are separate from the generic mathematical refinement proof. *)
Definition bls_compressed_boundary_bytes_def:
  bls_compressed_boundary_bytes sign x =
    PAD_LEFT 0w 48 (num_to_be_bytes
      (2 ** 383 + (if sign then 2 ** 381 else 0) + x))
End

Definition bls_compressed_boundary_generator_def:
  bls_compressed_boundary_generator =
    bls_compressed_boundary_bytes F (FST g1_gen)
End

Definition bls_compressed_boundary_opposite_def:
  bls_compressed_boundary_opposite =
    bls_compressed_boundary_bytes T (FST g1_gen)
End

Theorem bls_compressed_boundary_generator_flags:
  LENGTH bls_compressed_boundary_generator = 48 /\
  HD bls_compressed_boundary_generator = 0x97w /\
  LENGTH bls_compressed_boundary_opposite = 48 /\
  HD bls_compressed_boundary_opposite = 0xb7w
Proof
  simp[bls_compressed_boundary_generator_def,
       bls_compressed_boundary_opposite_def,
       bls_compressed_boundary_bytes_def, g1_gen_def] >>
  EVAL_TAC
QED

Theorem bls_compressed_boundary_generator_accepts:
  g1_decompress bls_compressed_boundary_generator = SOME g1_gen
Proof
  simp[bls_compressed_boundary_generator_def,
       bls_compressed_boundary_bytes_def, g1_gen_def] >>
  CONV_TAC cv_eval
QED

Theorem bls_compressed_boundary_opposite_accepts:
  g1_decompress bls_compressed_boundary_opposite =
    SOME (FST g1_gen, bls12381p - FST (SND g1_gen), 1)
Proof
  simp[bls_compressed_boundary_opposite_def,
       bls_compressed_boundary_bytes_def, g1_gen_def] >>
  CONV_TAC cv_eval
QED

Theorem bls_compressed_boundary_infinity_accepts:
  g1_decompress (0xc0w :: REPLICATE 47 0w) = SOME g1_zero
Proof
  CONV_TAC cv_eval
QED

Theorem bls_compressed_boundary_invalid_flags_reject:
  g1_decompress (0x40w :: REPLICATE 47 0w) = NONE /\
  g1_decompress (0xe0w :: REPLICATE 47 0w) = NONE /\
  g1_decompress (0x00w :: REPLICATE 47 0w) = NONE /\
  g1_decompress (0xc0w :: (REPLICATE 46 0w ++ [1w])) = NONE
Proof
  CONV_TAC cv_eval
QED

Theorem bls_compressed_boundary_wrong_lengths_reject:
  g1_decompress (TAKE 47 bls_compressed_boundary_generator) = NONE /\
  g1_decompress (bls_compressed_boundary_generator ++ [0w]) = NONE
Proof
  simp[bls_compressed_boundary_generator_def,
       bls_compressed_boundary_bytes_def, g1_gen_def] >>
  CONV_TAC cv_eval
QED

Theorem bls_compressed_boundary_noncanonical_x_reject:
  g1_decompress (bls_compressed_boundary_bytes F bls12381p) = NONE
Proof
  simp[bls_compressed_boundary_bytes_def] >> CONV_TAC cv_eval
QED

(* (0,2) is on y^2=x^3+4, but has order three, not the prime subgroup
   order. This specifically guards against replacing the unreduced loop by
   g1_mul, which would reduce the subgroup order to zero. *)
Theorem bls_compressed_boundary_small_torsion_on_curve:
  sw_on_curve bls12381_base_field bls12381_g1_a bls12381_g1_b
    (ECAffine 0 2)
Proof
  simp[bls_affine_curve, bls12381Theory.fmul_def,
       bls12381Theory.fadd_def, bls12381b_def, bls12381p_def]
QED

Theorem bls_compressed_boundary_small_torsion_order_three:
  g1_is_inf (g1_mul_loop g1_zero (0,2,1) 3)
Proof
  CONV_TAC cv_eval
QED

Theorem bls_compressed_boundary_small_torsion_subgroup_reject:
  ~g1_in_subgroup (0,2,1)
Proof
  CONV_TAC cv_eval
QED

Theorem bls_compressed_boundary_small_torsion_decode_reject:
  g1_decompress (bls_compressed_boundary_bytes F 0) = NONE
Proof
  simp[bls_compressed_boundary_bytes_def] >> CONV_TAC cv_eval
QED
