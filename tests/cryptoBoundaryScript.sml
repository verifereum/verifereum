(* Concrete public-wire and arithmetic edge regressions.
   big_endian_padding_boundaries checks zero-padding/truncation;
   bls_fq_wire_boundaries checks canonical field bounds and exact widths;
   bls_fq2_coefficient_order fixes extension-field wire order.
   bn254_affine_boundaries covers invalid points, infinity, cancellation
   and order-boundary scalars; quadratic_additive_boundaries checks modular
   component arithmetic. These examples do not assert raw projective equality. *)

Theory cryptoBoundary
Ancestors
  cryptoBytes bls12381EncodingCorrectness bn254 bls12381
  cryptoQuadraticCorrectness
Libs
  cv_transLib wordsLib

(* These examples exercise public wire semantics, not raw equality between
   different projective representatives. Universal proofs live in util/. *)
Theorem big_endian_padding_boundaries:
  num_of_be_bytes (take_pad_0 3 [1w:word8;2w]) = 66048 /\
  num_of_be_bytes (take_pad_0 3 [1w:word8;2w;3w;4w]) = 66051 /\
  PAD_LEFT 0w 3 (num_to_be_bytes 258) = [0w;1w;2w]
Proof
  EVAL_TAC
QED

Theorem bls_fq_wire_boundaries:
  decode_fq (REPLICATE 64 (0w:word8)) = SOME 0 /\
  decode_fq (encode_fq (bls12381p - 1)) = SOME (bls12381p - 1) /\
  decode_fq (encode_fq bls12381p) = NONE /\
  decode_fq (REPLICATE 63 (0w:word8)) = NONE /\
  decode_fq (REPLICATE 65 (0w:word8)) = NONE
Proof
  CONV_TAC cv_eval
QED

Theorem bls_fq2_coefficient_order:
  decode_fq2 (encode_fq 1 ++ encode_fq 2) = SOME (1,2) /\
  decode_fq2 (encode_fq 2 ++ encode_fq 1) = SOME (2,1) /\
  decode_fq2 (encode_fq 1 ++ encode_fq bls12381p) = NONE
Proof
  CONV_TAC cv_eval
QED

Theorem bn254_affine_boundaries:
  bn254$validAffine (0,0) /\
  bn254$validAffine (1,2) /\
  ~bn254$validAffine (bn254p,2) /\
  ~bn254$validAffine (1,3) /\
  bn254$addAffine (1,2) (0,0) = (1,2) /\
  bn254$addAffine (1,2) (1,bn254p-2) = (0,0) /\
  bn254$mulAffine (1,2) 0 = (0,0) /\
  bn254$mulAffine (1,2) 1 = (1,2) /\
  bn254$mulAffine (0,0) (bn254n+1) = (0,0) /\
  bn254$mulAffine (1,2) bn254n = (0,0) /\
  bn254$mulAffine (1,2) (bn254n+1) = (1,2)
Proof
  CONV_TAC cv_eval
QED

Theorem quadratic_additive_boundaries:
  bn254$f2add (bn254p-1,1) (1,bn254p-1) = (0,0) /\
  bn254$f2sub (0,0) (1,2) = (bn254p-1,bn254p-2) /\
  bls12381$f2neg (0,1) = (0,bls12381p-1)
Proof
  CONV_TAC cv_eval
QED
