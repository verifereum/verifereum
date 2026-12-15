(* Big-endian integer/byte bridges for crypto wire formats.
   num_of_be_bytes_lt bounds decoding; num_of_be_bytes_pad_left shows that
   zero-padding preserves value. padded_be_bytes_length requires the integer
   to fit the requested width, since padding does not truncate.
   word256_of_be_bytes characterizes 32-byte zero-padded/truncated word loading;
   word256_of_padded_be_bytes specializes it to integers below 256 ** 32. *)

Theory cryptoBytes
Ancestors
  vfmTypes curvePointBound byte cv_std numposrep list rich_list
  arithmetic words bitstring
Libs
  wordsLib

(* Wire integers are big-endian; left zero-padding preserves their value.
   PAD_LEFT itself does not truncate, so a separate range hypothesis is
   required when claiming a fixed output width. *)
Theorem num_of_be_bytes_lt:
  num_of_be_bytes bs < 256 ** LENGTH bs
Proof
  qspecl_then [`MAP w2n (REVERSE bs)`, `256`] mp_tac l2n_lt >>
  simp[num_of_be_bytes_def]
QED

Theorem num_of_be_bytes_replicate_zero[simp]:
  num_of_be_bytes (REPLICATE k 0w) = 0
Proof
  simp[num_of_be_bytes_def, l2n_eq_0, EVERY_REPLICATE]
QED

Theorem num_of_be_bytes_eq_zero:
  num_of_be_bytes (bs:word8 list) = 0 <=> EVERY (\b. b = 0w) bs
Proof
  simp[num_of_be_bytes_def, l2n_eq_0, EVERY_MAP, EVERY_REVERSE, w2n_eq_0,
       SIMP_RULE std_ss [dimword_8]
         (INST_TYPE [alpha |-> ``:8``] w2n_lt)]
QED

Theorem num_of_be_bytes_pad_left[simp]:
  num_of_be_bytes (PAD_LEFT 0w k bs) = num_of_be_bytes bs
Proof
  simp[PAD_LEFT, num_of_be_bytes_def, MAP_REVERSE, l2n_APPEND,
       REVERSE_APPEND, MAP_GENLIST, REVERSE_GENLIST,
       l2n_eq_0, EVERY_GENLIST]
QED

Theorem num_of_be_bytes_padded_roundtrip[simp]:
  num_of_be_bytes (PAD_LEFT 0w k (num_to_be_bytes n)) = n
Proof
  simp[]
QED

Theorem padded_be_bytes_length:
  n < 256 ** k ==>
  LENGTH (PAD_LEFT 0w k (num_to_be_bytes n)) = k
Proof
  strip_tac >> drule LENGTH_num_to_be_bytes_le >>
  simp[length_pad_left]
QED

Theorem padded_be_bytes_injective:
  (PAD_LEFT 0w k (num_to_be_bytes m) =
   PAD_LEFT 0w k (num_to_be_bytes n)) <=> m = n
Proof
  metis_tac[num_of_be_bytes_padded_roundtrip]
QED

(* Prefix reads use right padding, unlike coordinate serialization. *)
Theorem take_pad_0_append_suffix:
  k <= LENGTH prefix ==>
  take_pad_0 k (prefix ++ suffix) = take_pad_0 k prefix
Proof
  strip_tac >>
  `k - LENGTH prefix = 0` by decide_tac >>
  simp[take_pad_0_def, TAKE_APPEND]
QED

Theorem take_pad_0_as_prefix:
  take_pad_0 k bs = TAKE k (bs ++ REPLICATE k 0w)
Proof
  Cases_on `k <= LENGTH bs`
  >- (`k - LENGTH bs = 0` by decide_tac >>
      simp[take_pad_0_def, PAD_RIGHT, TAKE_APPEND,
           LENGTH_TAKE_EQ]) >>
  `LENGTH bs <= k` by decide_tac >>
  `MIN (k - LENGTH bs) k = k - LENGTH bs` by
    (rw[MIN_DEF] >> decide_tac) >>
  simp[take_pad_0_def, PAD_RIGHT, TAKE_APPEND, REPLICATE_GENLIST,
       TAKE_GENLIST, LENGTH_TAKE_EQ, TAKE_LENGTH_TOO_LONG]
QED

Theorem EL_take_pad_0:
  i < k ==>
  EL i (take_pad_0 k bs) = if i < LENGTH bs then EL i bs else 0w
Proof
  rw[take_pad_0_as_prefix, EL_TAKE, EL_APPEND_EQN] >>
  `i - LENGTH bs < k` by decide_tac >>
  simp[EL_REPLICATE]
QED

Theorem take_pad_0_slice:
  offset + m <= k ==>
  take_pad_0 m (DROP offset (take_pad_0 k bs)) =
    take_pad_0 m (DROP offset bs)
Proof
  rw[LIST_EQ_REWRITE] >> rename1 `i < m` >>
  `i + offset < k /\ i < k - offset` by decide_tac >>
  Cases_on `i + offset < LENGTH bs`
  >- (`i < LENGTH bs - offset` by decide_tac >>
      simp[EL_take_pad_0, EL_DROP]) >>
  `~(i < LENGTH bs - offset)` by decide_tac >>
  simp[EL_take_pad_0, EL_DROP]
QED

Theorem num_of_be_bytes_take_pad_lt:
  num_of_be_bytes (take_pad_0 k bs) < 256 ** k
Proof
  mp_tac (Q.INST [`bs` |-> `take_pad_0 k bs`] num_of_be_bytes_lt) >>
  simp[]
QED

Theorem num_of_bytes_l2n:
  !bs. num_of_bytes bs = l2n 256 (MAP w2n bs)
Proof
  Induct >>
  simp[num_of_bytes_def, l2n_def,
       SIMP_RULE std_ss [dimword_8]
         (INST_TYPE [alpha |-> ``:8``] w2n_lt)]
QED


Theorem num_of_bytes_injective:
  LENGTH xs = LENGTH ys /\ num_of_bytes xs = num_of_bytes ys ==>
  xs = ys
Proof
  rw[LIST_EQ_REWRITE] >>
  qspecl_then [`xs`, `x`] mp_tac num_of_bytes_DIV_EXP_MOD >>
  qspecl_then [`ys`, `x`] mp_tac num_of_bytes_DIV_EXP_MOD >>
  simp[] >> metis_tac[w2n_11]
QED

Theorem num_of_be_bytes_injective:
  LENGTH (xs:word8 list) = LENGTH ys /\
  num_of_be_bytes xs = num_of_be_bytes ys ==>
  xs = ys
Proof
  rw[num_of_be_bytes_def, GSYM num_of_bytes_l2n] >>
  `REVERSE xs = REVERSE ys` by
    (irule num_of_bytes_injective >> simp[]) >>
  metis_tac[REVERSE_REVERSE]
QED

Theorem padded_be_bytes_decode_encode:
  LENGTH bs = k ==>
  PAD_LEFT 0w k (num_to_be_bytes (num_of_be_bytes bs)) = bs
Proof
  strip_tac >>
  `num_of_be_bytes bs < 256 ** k` by metis_tac[num_of_be_bytes_lt] >>
  irule num_of_be_bytes_injective >>
  simp[padded_be_bytes_length]
QED
Theorem word256_of_be_bytes:
  (word_of_bytes T 0w bs : bytes32) =
  n2w (num_of_be_bytes (take_pad_0 32 bs))
Proof
  rewrite_tac[GSYM word_of_bytes_be_def] >>
  simp[word_of_bytes_be_eq_num_of_bytes, dividesTheory.compute_divides,
       be_bytes_thm, num_of_bytes_l2n, num_of_be_bytes_def,
       take_pad_0_as_prefix]
QED

Theorem word256_of_padded_be_bytes:
  n < 256 ** 32 ==>
  (word_of_bytes T 0w (PAD_LEFT 0w 32 (num_to_be_bytes n)) : bytes32) =
  n2w n
Proof
  strip_tac >> simp[word256_of_be_bytes, take_pad_0_def,
    TAKE_LENGTH_TOO_LONG, padded_be_bytes_length,
    PAD_RIGHT, padded_be_bytes_length]
QED
