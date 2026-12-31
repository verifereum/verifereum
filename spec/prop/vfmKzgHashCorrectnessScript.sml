(* Isolate EIP-4844 versioned-hash slicing from decoding and pairing.
   precompile_kzg_versioned_hash_check equates the implementation's SHA-256
   comparison to kzg_versioned_hash_spec for 192-byte inputs.
   precompile_kzg_input_hash_widths proves component/hash lengths, and
   precompile_kzg_original_commitment identifies the original 48 commitment
   bytes in a correctly sized concatenation, without decoding/re-encoding. *)

Theory vfmKzgHashCorrectness
Ancestors
  cryptoHashInterface vfmConstants list rich_list
Libs
  wordsLib

(* KZG-VERSIONED-HASH: the pure equality checked by precompile_point_eval.
   These are interface lemmas, separate from scalar/point decoding, pairing
   correctness, gas, and the stateful precompile contract. In particular no
   honestly committed polynomial or cryptographic binding claim is made.
   The nested drops below are exactly the wrapper's three 32-byte reads;
   SHA receives the original 48-byte commitment slice, not its decoded point. *)

Theorem precompile_kzg_versioned_hash_check:
  LENGTH (input:word8 list) = 192 ==>
  ((TAKE 32 input =
      versioned_hash_version_kzg :: DROP 1
        (word_to_bytes
          (SHA_256_bytes $ TAKE 48 $ DROP 32 $ DROP 32 $ DROP 32 input) T))
   <=>
   TAKE 32 input = kzg_versioned_hash_spec (TAKE 48 (DROP 96 input)))
Proof
  simp[DROP_DROP, versioned_hash_version_kzg_def,
       kzg_versioned_hash_interface]
QED

Theorem precompile_kzg_input_hash_widths:
  LENGTH (input:word8 list) = 192 ==>
  LENGTH (TAKE 32 input) = 32 /\
  LENGTH (TAKE 48 (DROP 96 input)) = 48 /\
  LENGTH (TAKE 48 (DROP 144 input)) = 48 /\
  LENGTH (kzg_versioned_hash_spec (TAKE 48 (DROP 96 input))) = 32
Proof
  simp[LENGTH_TAKE_EQ, kzg_versioned_hash_width]
QED

Theorem precompile_kzg_original_commitment:
  LENGTH (versioned:word8 list) = 32 /\
  LENGTH z = 32 /\ LENGTH y = 32 /\
  LENGTH commitment = 48 /\ LENGTH proof = 48 ==>
  TAKE 48 (DROP 96 (versioned ++ z ++ y ++ commitment ++ proof)) =
    commitment /\
  LENGTH (versioned ++ z ++ y ++ commitment ++ proof) = 192
Proof
  strip_tac >>
  simp[DROP_APPEND, TAKE_APPEND, TAKE_LENGTH_TOO_LONG,
       DROP_LENGTH_TOO_LONG]
QED

Theorem precompile_kzg_original_commitment_check:
  LENGTH (versioned:word8 list) = 32 /\
  LENGTH z = 32 /\ LENGTH y = 32 /\
  LENGTH commitment = 48 /\ LENGTH proof = 48 ==>
  ((TAKE 32 (versioned ++ z ++ y ++ commitment ++ proof) =
      versioned_hash_version_kzg :: DROP 1
        (word_to_bytes
          (SHA_256_bytes $
            TAKE 48 $ DROP 96 (versioned ++ z ++ y ++ commitment ++ proof))
          T))
   <=> versioned = kzg_versioned_hash_spec commitment)
Proof
  strip_tac >>
  simp[DROP_APPEND, TAKE_APPEND, TAKE_LENGTH_TOO_LONG,
       DROP_LENGTH_TOO_LONG, versioned_hash_version_kzg_def,
       kzg_versioned_hash_interface]
QED
