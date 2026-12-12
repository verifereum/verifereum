(* Byte/word interface results for the existing Keccak and SHA-256 functions,
   not cryptographic security claims. hash_keccak_interface and
   hash_sha256_interface relate bit, byte and 256-bit-word results.
   keccak_xy_address_interface identifies the low-160-bit address from two
   coordinates below 2 ** 256. kzg_versioned_hash_check_components characterizes
   a 32-byte versioned hash by version byte 1 and the SHA-256 tail. *)

Theory cryptoHashInterface
Ancestors
  vfmTypes cryptoBytes keccak sha2 byte cv_std numposrep list rich_list
  arithmetic words bitstring
Libs
  dep_rewrite wordsLib

(* HASH-KECCAK depends on keccak$Keccak_256_bytes and its bit-level
   specification keccak$Keccak_256: capacity 512, pad10s1, 256 output bits.
   In particular this is NOT SHA3_256, which appends the domain bits [F;T].
   The imported Keccak_256_w64_thm proves the executable word64 refinement.
   HASH-SHA256 depends on sha2$SHA_256, not on a new algorithm proof here.
   Both interfaces preserve the input byte list, including leading zeroes.
   Keccak presents each byte least-significant bit first; SHA_256_bytes
   reverses each padded eight-bit digit list, most-significant bit first. *)

Theorem hash_input_bit_width:
  !bs:word8 list.
    LENGTH (bytes_to_bools bs) = 8 * LENGTH bs /\
    LENGTH (FLAT
      (MAP (REVERSE o PAD_RIGHT 0 8 o word_to_bin_list) bs)) =
      8 * LENGTH bs
Proof
  Induct >> fs[bytes_to_bools_def, ADD1]
QED

Theorem state_bools_w64_width[local]:
  state_bools_w64 bs ws ==> LENGTH ws = 25
Proof
  rw[state_bools_w64_def] >>
  `bs <> []` by (Cases_on `bs` >> fs[]) >>
  DEP_REWRITE_TAC[LENGTH_chunks] >>
  simp[NULL_EQ, dividesTheory.divides_def, bool_to_bit_def]
QED

Theorem keccak_state_width[local]:
  LENGTH (absorb_w64 (pad10s1_136_w64 eight_zeros_w64 bs [])) = 25
Proof
  `eight_zeros_w64 = REPLICATE 8 0w` by
    simp[eight_zeros_w64_def, REPLICATE_GENLIST] >>
  pop_assum SUBST1_TAC >>
  mp_tac (Q.INST [`bytes` |-> `bs`] pad10s1_136_w64_sponge_init) >>
  simp[] >> disch_then (mp_tac o MATCH_MP absorb_w64_thm) >>
  metis_tac[state_bools_w64_width]
QED

Theorem flat_w64_width[local]:
  !ws:word64 list.
    LENGTH (FLAT (MAP (flip word_to_bytes F) ws)) = 8 * LENGTH ws
Proof
  Induct >> fs[combinTheory.C_DEF, ADD1]
QED

Theorem keccak256_length:
  LENGTH (Keccak_256_w64 bs) = 32
Proof
  simp[Keccak_256_w64_def, flat_w64_width, LENGTH_TAKE_EQ,
       keccak_state_width]
QED

Theorem num_of_be_bytes_append:
  num_of_be_bytes ((xs:word8 list) ++ ys) =
    num_of_be_bytes ys + 256 ** LENGTH ys * num_of_be_bytes xs
Proof
  simp[num_of_be_bytes_def, REVERSE_APPEND, MAP_APPEND, l2n_APPEND]
QED

Theorem num_of_be_bytes_drop:
  k <= LENGTH (bs:word8 list) ==>
  num_of_be_bytes (DROP k bs) =
    num_of_be_bytes bs MOD 256 ** (LENGTH bs - k)
Proof
  strip_tac >>
  `num_of_be_bytes (DROP k bs) < 256 ** (LENGTH bs - k)` by
    (mp_tac (Q.ISPEC `DROP k (bs:word8 list)`
       (GEN_ALL num_of_be_bytes_lt)) >> simp[]) >>
  `num_of_be_bytes bs = num_of_be_bytes (DROP k bs) +
     256 ** (LENGTH bs - k) * num_of_be_bytes (TAKE k bs)` by
    metis_tac[num_of_be_bytes_append, TAKE_DROP, LENGTH_DROP] >>
  pop_assum SUBST1_TAC >> simp[MOD_TIMES, LESS_MOD]
QED

Theorem num_of_word256_bytes:
  num_of_be_bytes (word_to_bytes (w:256 word) T) = w2n w
Proof
  `num_of_be_bytes (word_to_bytes w T) < dimword(:256)` by
    (mp_tac (Q.ISPEC `word_to_bytes (w:256 word) T`
       (GEN_ALL num_of_be_bytes_lt)) >> simp[dimword_def]) >>
  `w = n2w (num_of_be_bytes (word_to_bytes w T))` by
    (mp_tac (Q.INST [`bs` |-> `word_to_bytes (w:256 word) T`]
       word256_of_be_bytes) >>
     simp[take_pad_0_def, PAD_RIGHT, TAKE_LENGTH_TOO_LONG]) >>
  pop_assum (mp_tac o AP_TERM ``w2n:256 word -> num``) >>
  asm_simp_tac std_ss [w2n_n2w, LESS_MOD]
QED

Theorem word256_exact_bytes:
  LENGTH (bs:word8 list) = 32 ==>
  (word_of_bytes T 0w bs:256 word) = n2w (num_of_be_bytes bs)
Proof
  strip_tac >>
  simp[word256_of_be_bytes, take_pad_0_def, PAD_RIGHT,
       TAKE_LENGTH_TOO_LONG]
QED

Theorem word256_bytes_roundtrip:
  LENGTH (bs:word8 list) = 32 ==>
  word_to_bytes (word_of_bytes T (0w:256 word) bs) T = bs
Proof
  strip_tac >> irule num_of_be_bytes_injective >>
  `num_of_be_bytes bs < dimword(:256)` by
    (mp_tac (Q.ISPEC `bs:word8 list` (GEN_ALL num_of_be_bytes_lt)) >>
     simp[dimword_def]) >>
  simp[num_of_word256_bytes, word256_exact_bytes, LESS_MOD]
QED

Theorem word256_byte_projection:
  LENGTH (bs:word8 list) = 32 /\ i < 32 ==>
  EL i bs = get_byte (n2w i:256 word) (word_of_bytes T 0w bs) T
Proof
  strip_tac >> irule EQ_SYM >> irule EQ_TRANS >>
  qexists_tac `EL i (word_to_bytes (word_of_bytes T (0w:256 word) bs) T)` >>
  conj_tac >- simp[word_to_bytes_def, EL_word_to_bytes_aux] >>
  metis_tac[word256_bytes_roundtrip]
QED

Theorem hash_keccak_interface:
  Keccak_256_w64 bs =
    MAP bools_to_word (chunks 8 (Keccak_256 (bytes_to_bools bs))) /\
  LENGTH (Keccak_256_w64 bs) = 32 /\
  word_to_bytes
    (word_of_bytes T (0w:256 word) (Keccak_256_w64 bs)) T =
    Keccak_256_bytes bs
Proof
  conj_tac
  >- simp[Keccak_256_w64_thm, Keccak_256_bytes_def, bytes_to_bools_def] >>
  conj_tac >- simp[keccak256_length] >>
  metis_tac[keccak256_length, Keccak_256_w64_thm, word256_bytes_roundtrip]
QED

Theorem hash_keccak_byte_projection:
  i < 32 ==>
  EL i (Keccak_256_w64 bs) =
    get_byte (n2w i:256 word)
      (word_of_bytes T 0w (Keccak_256_bytes bs)) T
Proof
  strip_tac >>
  mp_tac (Q.INST [`bs` |-> `Keccak_256_w64 bs`, `i` |-> `i`]
    word256_byte_projection) >>
  simp[keccak256_length, GSYM Keccak_256_w64_thm]
QED

Theorem hash_sha256_interface:
  word_to_bytes (SHA_256_bytes bs) T =
    word_to_bytes
      (SHA_256 (FLAT
        (MAP (REVERSE o PAD_RIGHT 0 8 o word_to_bin_list) bs))) T /\
  LENGTH (word_to_bytes (SHA_256_bytes bs) T) = 32 /\
  word_of_bytes T (0w:256 word) (word_to_bytes (SHA_256_bytes bs) T) =
    SHA_256_bytes bs /\
  num_of_be_bytes (word_to_bytes (SHA_256_bytes bs) T) =
    w2n (SHA_256_bytes bs)
Proof
  simp[SHA_256_bytes_def, num_of_word256_bytes]
QED

Theorem hash_sha256_byte_projection:
  i < 32 ==>
  EL i (word_to_bytes (SHA_256_bytes bs) T) =
    get_byte (n2w i:256 word)
      (SHA_256 (FLAT
        (MAP (REVERSE o PAD_RIGHT 0 8 o word_to_bin_list) bs))) T
Proof
  simp[SHA_256_bytes_def, word_to_bytes_def, EL_word_to_bytes_aux]
QED

Theorem word160_exact_bytes:
  LENGTH (bs:word8 list) = 20 ==>
  (word_of_bytes T 0w bs:160 word) = n2w (num_of_be_bytes bs)
Proof
  strip_tac >> rewrite_tac[GSYM word_of_bytes_be_def] >>
  simp[cv_stdTheory.word_of_bytes_be_eq_num_of_bytes,
       dividesTheory.compute_divides, be_bytes_thm, num_of_bytes_l2n,
       num_of_be_bytes_def, TAKE_APPEND, TAKE_LENGTH_TOO_LONG]
QED

Theorem low160_bytes:
  LENGTH (bs:word8 list) = 32 ==>
  (word_of_bytes T 0w (DROP 12 bs):160 word) =
    n2w (num_of_be_bytes bs MOD 2 ** 160)
Proof
  strip_tac >> simp[word160_exact_bytes, num_of_be_bytes_drop]
QED

Theorem low160_word_projection:
  LENGTH (bs:word8 list) = 32 ==>
  (word_of_bytes T 0w (DROP 12 bs):160 word) =
    w2w (word_of_bytes T (0w:256 word) bs)
Proof
  strip_tac >>
  `num_of_be_bytes bs < dimword(:256)` by
    (mp_tac (Q.ISPEC `bs:word8 list` (GEN_ALL num_of_be_bytes_lt)) >>
     simp[dimword_def]) >>
  simp[low160_bytes, word256_exact_bytes, w2w_def, LESS_MOD,
       n2w_mod, dimword_def]
QED

(* The affine public-key wire format has exactly x then y, 32 bytes each,
   with no SEC1 prefix. Field/group normalization is a separate refinement. *)
Definition crypto_xy_bytes_def:
  crypto_xy_bytes x y =
    PAD_LEFT 0w 32 (num_to_be_bytes x) ++
    PAD_LEFT 0w 32 (num_to_be_bytes y)
End

Theorem crypto_xy_bytes_interface:
  x < 2 ** 256 /\ y < 2 ** 256 ==>
  LENGTH (crypto_xy_bytes x y) = 64 /\
  TAKE 32 (crypto_xy_bytes x y) = PAD_LEFT 0w 32 (num_to_be_bytes x) /\
  DROP 32 (crypto_xy_bytes x y) = PAD_LEFT 0w 32 (num_to_be_bytes y) /\
  num_of_be_bytes (TAKE 32 (crypto_xy_bytes x y)) = x /\
  num_of_be_bytes (DROP 32 (crypto_xy_bytes x y)) = y
Proof
  strip_tac >>
  `LENGTH (PAD_LEFT 0w 32 (num_to_be_bytes x)) = 32 /\
   LENGTH (PAD_LEFT 0w 32 (num_to_be_bytes y)) = 32` by
    (conj_tac >> irule padded_be_bytes_length >> fs[]) >>
  simp[crypto_xy_bytes_def, TAKE_APPEND, DROP_APPEND,
       TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG]
QED

Definition keccak_xy_address_spec_def:
  keccak_xy_address_spec x y :160 word =
    n2w (num_of_be_bytes (Keccak_256_bytes (crypto_xy_bytes x y))
         MOD 2 ** 160)
End

Theorem keccak_xy_address_interface:
  x < 2 ** 256 /\ y < 2 ** 256 ==>
  LENGTH (crypto_xy_bytes x y) = 64 /\
  LENGTH (DROP 12 (Keccak_256_w64 (crypto_xy_bytes x y))) = 20 /\
  (word_of_bytes T 0w
     (DROP 12 (Keccak_256_w64 (crypto_xy_bytes x y))):160 word) =
    keccak_xy_address_spec x y
Proof
  strip_tac >>
  `LENGTH (crypto_xy_bytes x y) = 64` by
    metis_tac[crypto_xy_bytes_interface] >>
  simp[keccak256_length, low160_bytes, keccak_xy_address_spec_def,
       Keccak_256_w64_thm]
QED

(* Independent numerical specification: the high byte is one, the low
   248 bits are those of the imported SHA_256 on the ORIGINAL bytes.
   No decompression/recompression or point equivalence occurs here. *)
Definition kzg_versioned_hash_spec_def:
  kzg_versioned_hash_spec (commitment:word8 list) =
    PAD_LEFT 0w 32 (num_to_be_bytes
      (2 ** 248 +
       w2n (SHA_256 (FLAT
         (MAP (REVERSE o PAD_RIGHT 0 8 o word_to_bin_list) commitment)))
       MOD 2 ** 248))
End

Theorem kzg_versioned_hash_numeric:
  num_of_be_bytes
    (1w :: DROP 1 (word_to_bytes (SHA_256_bytes commitment) T)) =
    2 ** 248 + w2n (SHA_256_bytes commitment) MOD 2 ** 248
Proof
  mp_tac (Q.INST
    [`xs` |-> `[1w:word8]`,
     `ys` |-> `DROP 1 (word_to_bytes (SHA_256_bytes commitment) T)`]
    num_of_be_bytes_append) >>
  simp[num_of_be_bytes_drop, num_of_word256_bytes] >>
  simp[num_of_be_bytes_def, l2n_def]
QED

Theorem kzg_versioned_hash_interface:
  1w :: DROP 1 (word_to_bytes (SHA_256_bytes commitment) T) =
    kzg_versioned_hash_spec commitment
Proof
  rewrite_tac[kzg_versioned_hash_spec_def, GSYM SHA_256_bytes_def,
              GSYM kzg_versioned_hash_numeric] >>
  irule EQ_SYM >> irule padded_be_bytes_decode_encode >> simp[]
QED

Theorem kzg_versioned_hash_width:
  LENGTH (kzg_versioned_hash_spec commitment) = 32
Proof
  rewrite_tac[GSYM kzg_versioned_hash_interface] >> simp[]
QED

Theorem kzg_versioned_hash_projection:
  EL 0 (kzg_versioned_hash_spec commitment) = 1w /\
  (!i. i < 31 ==>
    EL (SUC i) (kzg_versioned_hash_spec commitment) =
    EL (SUC i) (word_to_bytes (SHA_256_bytes commitment) T))
Proof
  rewrite_tac[GSYM kzg_versioned_hash_interface] >> simp[EL_DROP, ADD1]
QED

Theorem kzg_versioned_hash_word:
  word_of_bytes T (0w:256 word) (kzg_versioned_hash_spec commitment) =
    n2w (2 ** 248 + w2n (SHA_256_bytes commitment) MOD 2 ** 248)
Proof
  simp[word256_exact_bytes, kzg_versioned_hash_width] >>
  rewrite_tac[GSYM kzg_versioned_hash_interface,
              kzg_versioned_hash_numeric] >> simp[]
QED

Theorem kzg_versioned_hash_check_components:
  LENGTH (versioned:word8 list) = 32 ==>
  ((versioned = kzg_versioned_hash_spec commitment) <=>
   EL 0 versioned = 1w /\
   DROP 1 versioned = DROP 1 (word_to_bytes (SHA_256_bytes commitment) T))
Proof
  Cases_on `versioned` >> simp[GSYM kzg_versioned_hash_interface]
QED
