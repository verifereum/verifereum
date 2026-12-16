(* Canonical BLS12-381 field encodings: decode_fq_canonical characterizes
   successful 64-byte decoding by field membership and exact re-encoding.
   decode_fq2_canonical extends this to two 64-byte ascending coefficients;
   decode_fq2_field_canonical identifies the resulting quadratic-field element
   by its two polynomial coefficients. Out-of-range coordinates are rejected. *)

Theory bls12381EncodingCorrectness
Ancestors
  cryptoBytes bls12381 curvePointBound namedPrimeFields namedPrimes
  fieldInstances arithmetic list rich_list bls12381FieldCorrectness
  cryptoQuadraticField pairingQuadraticFields polynomial

Theorem bls12381_all_zeros_replicate:
  !bs. all_zeros bs <=> bs = REPLICATE (LENGTH bs) 0w
Proof
  Induct >> simp[all_zeros_def, REPLICATE]
QED

Theorem bls12381_all_zeros_every[local]:
  !bs. all_zeros bs <=> EVERY (\b. b = 0w) bs
Proof
  Induct >> simp[all_zeros_def]
QED

Theorem bls12381_all_zeros_number:
  all_zeros bs <=> num_of_be_bytes bs = 0
Proof
  simp[bls12381_all_zeros_every, num_of_be_bytes_eq_zero]
QED

Theorem bls12381_all_zeros_append:
  !xs ys. all_zeros (xs ++ ys) <=> all_zeros xs /\ all_zeros ys
Proof
  simp[bls12381_all_zeros_every, EVERY_APPEND]
QED

Theorem bls12381_encode_fq_number:
  num_of_be_bytes (encode_fq n) = n
Proof
  simp[encode_fq_def]
QED

Theorem decode_fq_success:
  decode_fq bs = SOME n <=>
  LENGTH bs = 64 /\ n = num_of_be_bytes bs /\
  n IN bls12381_base_field.carrier
Proof
  rw[decode_fq_def, bls12381_base_field_def, GF_eval,
     GSYM bls12381_moduli] >> metis_tac[]
QED

Theorem decode_fq_rejection:
  decode_fq bs = NONE <=>
  LENGTH bs <> 64 \/ ~(num_of_be_bytes bs IN
                       bls12381_base_field.carrier)
Proof
  rw[decode_fq_def, bls12381_base_field_def, GF_eval,
     GSYM bls12381_moduli]
QED

Theorem decode_encode_fq:
  n IN bls12381_base_field.carrier ==>
  decode_fq (encode_fq n) = SOME n
Proof
  simp[bls12381_base_field_def, GF_eval,
       GSYM bls12381_moduli] >> strip_tac >>
  simp[decode_fq_def, LENGTH_encode_fq, encode_fq_def]
QED

Theorem encode_decode_fq:
  decode_fq bs = SOME n ==> encode_fq n = bs
Proof
  simp[decode_fq_success] >> strip_tac >>
  simp[encode_fq_def, padded_be_bytes_decode_encode]
QED

Theorem decode_fq_canonical:
  decode_fq bs = SOME n <=>
  n IN bls12381_base_field.carrier /\ bs = encode_fq n
Proof
  metis_tac[decode_fq_success, decode_encode_fq, encode_decode_fq]
QED

(* Coefficient order is c0 followed by c1, never the imaginary-first
   convention of the BN254 pairing wire format. *)
Theorem decode_encode_fq2:
  c0 IN bls12381_base_field.carrier /\
  c1 IN bls12381_base_field.carrier ==>
  decode_fq2 (encode_fq2 (c0,c1)) = SOME (c0,c1)
Proof
  strip_tac >>
  `c0 < bls12381p /\ c1 < bls12381p` by
    fs[bls12381_base_field_def, GF_eval,
       GSYM bls12381_moduli] >>
  simp[decode_fq2_def, encode_fq2_def, LENGTH_encode_fq,
       TAKE_APPEND, DROP_APPEND, TAKE_LENGTH_TOO_LONG,
       DROP_LENGTH_TOO_LONG, decode_encode_fq]
QED

Theorem decode_fq2_success:
  decode_fq2 bs = SOME (c0,c1) <=>
  LENGTH bs = 128 /\
  c0 IN bls12381_base_field.carrier /\
  c1 IN bls12381_base_field.carrier /\
  c0 = num_of_be_bytes (TAKE 64 bs) /\
  c1 = num_of_be_bytes (DROP 64 bs)
Proof
  rw[decode_fq2_def, AllCaseEqs(), decode_fq_success,
     LENGTH_TAKE_EQ] >> eq_tac >> rw[] >> fs[]
QED

Theorem encode_decode_fq2:
  decode_fq2 bs = SOME (c0,c1) ==> encode_fq2 (c0,c1) = bs
Proof
  rw[decode_fq2_def, AllCaseEqs()] >>
  imp_res_tac encode_decode_fq >>
  simp[encode_fq2_def]
QED

Theorem decode_fq2_canonical:
  decode_fq2 bs = SOME (c0,c1) <=>
  c0 IN bls12381_base_field.carrier /\
  c1 IN bls12381_base_field.carrier /\ bs = encode_fq2 (c0,c1)
Proof
  metis_tac[decode_fq2_success, decode_encode_fq2, encode_decode_fq2]
QED

Theorem decode_fq2_field_success:
  decode_fq2 bs = SOME (a,b) ==>
  fp2_rep bls12381_p (a,b) (fp2_of_pair bls12381_p (a,b))
Proof
  simp[decode_fq2_success, fp2_rep_def, bls12381_base_field_def,
       GF_eval] >> metis_tac[]
QED

Theorem decode_fq2_field_canonical:
  (decode_fq2 bs = SOME (a,b) /\ fp2_rep bls12381_p (a,b) q) <=>
  q IN bls12381_fp2.carrier /\
  poly_coeff (GF bls12381_p) q 0 = a /\
  poly_coeff (GF bls12381_p) q 1 = b /\
  bs = encode_fq2 (a,b)
Proof
  eq_tac
  >- metis_tac[decode_fq2_canonical, fp2_rep_bls12381_iff] >>
  strip_tac >>
  `fp2_rep bls12381_p (a,b) q` by
    metis_tac[fp2_rep_bls12381_iff] >>
  `a IN bls12381_base_field.carrier /\
   b IN bls12381_base_field.carrier` by
    fs[fp2_rep_def, bls12381_base_field_def, GF_eval] >>
  metis_tac[decode_encode_fq2]
QED
