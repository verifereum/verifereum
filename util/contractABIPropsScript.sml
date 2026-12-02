Theory contractABIProps
Ancestors
  contractABI vfmTypes arithmetic byte integer_word list rich_list words
Libs
  intLib wordsLib

val () = numLib.prefer_num();

(* Rounding and alignment *)

Theorem ceil32_mono:
  m <= n ==> ceil32 m <= ceil32 n
Proof
  rw[contractABITheory.ceil32_def] >>
  `m + 31 <= n + 31` by simp[] >>
  irule DIV_LE_MONOTONE >> simp[]
QED

Theorem ceil32_aligned:
  ceil32 n MOD 32 = 0
Proof
  simp[ceil32_def, MOD_TIMES2]
QED

Theorem abi_encoder_ceil32_bounds:
  cnt <= contractABI$ceil32 cnt /\ contractABI$ceil32 cnt < cnt+32
Proof
  simp_tac bool_ss [le_ceil32] >>
  mp_tac (Q.SPEC `cnt+31` (MATCH_MP DIVISION (DECIDE ``0 < 32:num``))) >>
  simp[ceil32_def] >> decide_tac
QED

Theorem ceil32_lt_dimword:
  n <= dimword (:256) - 32 ==> ceil32 n < dimword (:256)
Proof
  strip_tac >>
  `ceil32 n < n + 32` by simp[abi_encoder_ceil32_bounds] >>
  `32 <= dimword (:256)` by simp[dimword_def] >>
  decide_tac
QED

Theorem abi_encoder_round_mask[local]:
  (0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE0w:bytes32) && w =
    (w >>> 5) << 5
Proof
  `(0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE0w:bytes32) =
   (~0w:bytes32) << 5` by EVAL_TAC >>
  asm_rewrite_tac[] >>
  rw_tac (srw_ss() ++ fcpLib.FCP_ss)
    [fcpTheory.CART_EQ, word_and_def, word_lsl_def, word_lsr_def,
     word_1comp_def, word_0] >>
  rename1 `bit < 256` >> Cases_on `5 <= bit` >> gvs[] >>
  `bit - 5 < 256` by decide_tac >>
  `bit - 5 < dimindex (:256)` by simp[] >>
  `(-1w:bytes32) ' (bit - 5)` by
    (irule WORD_NEG_1_T >> asm_rewrite_tac[]) >>
  `bit - 5 + 5 = bit` by decide_tac >>
  asm_simp_tac bool_ss [fcpTheory.FCP_BETA]
QED

Theorem abi_encoder_round_mask_n2w[local]:
  n < dimword (:256) ==>
  (0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE0w:bytes32) && n2w n =
    n2w (32 * (n DIV 32))
Proof
  strip_tac >>
  `(n2w n:bytes32) >>> 5 = n2w (n DIV 32)` by
    (mp_tac (PURE_REWRITE_RULE [w2n_lsr]
       (Q.ISPEC `(n2w n:bytes32) >>> 5` n2w_w2n)) >>
     asm_simp_tac (srw_ss()) [w2n_lsr, w2n_n2w, EQ_SYM_EQ]) >>
  asm_simp_tac (srw_ss()) [abi_encoder_round_mask, WORD_MUL_LSL, word_mul_n2w]
QED

Theorem abi_encoder_round_ceil32:
  cnt + 31 < dimword (:256) ==>
  (0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE0w:bytes32) &&
    (31w + n2w cnt) = n2w (contractABI$ceil32 cnt)
Proof
  strip_tac >>
  `31w + (n2w cnt:bytes32) = n2w (cnt+31)` by simp[word_add_n2w, ADD_COMM] >>
  asm_simp_tac (srw_ss()) [abi_encoder_round_mask_n2w, ceil32_def]
QED

Theorem abi_encoder_static_length_alignment_mutual[local]:
  (!at. static_length at MOD 32 = 0) /\
  (!ats. SUM (MAP static_length ats) MOD 32 = 0)
Proof
  ho_match_mp_tac
    (legacyInduction.mutual_ind_from_ops
       (TypeBase.set_induction_of ``:abi_type``)) >>
  simp[static_length_def, static_length_Tuple_SUM, arithmeticTheory.MOD_PLUS,
    arithmeticTheory.MOD_TIMES2] >> rpt strip_tac
  >- (rename1 `static_length (Array bound at)` >> Cases_on `bound` >>
      simp[static_length_def] >>
      once_rewrite_tac[GSYM arithmeticTheory.MOD_TIMES2] >> simp[]) >>
  once_rewrite_tac[GSYM arithmeticTheory.MOD_PLUS] >> simp[]
QED

Theorem abi_encoder_static_length_alignment:
  !at. static_length at MOD 32 = 0
Proof
  simp[abi_encoder_static_length_alignment_mutual]
QED

(* Typing and exact aggregate sizes *)

(* Well-formed ABI types, independently of any particular value. *)
Definition abi_type_format_def:
  abi_type_format (Uint n) = valid_int_bound n /\
  abi_type_format (Int n) = valid_int_bound n /\
  abi_type_format Address = T /\
  abi_type_format Bool = T /\
  abi_type_format (Fixed n m) = valid_fixed_bounds n m /\
  abi_type_format (Ufixed n m) = valid_fixed_bounds n m /\
  abi_type_format (Bytes b) = valid_bytes_bound b /\
  abi_type_format String = T /\
  abi_type_format (Array b t) =
    (abi_type_format t /\ case b of NONE => T | SOME n => n < dimword(:256)) /\
  abi_type_format (Tuple ts) =
    (LENGTH ts < dimword(:256) /\ EVERY abi_type_format ts)
End

Theorem source_abi_have_type_every:
  !ty avs. have_type ty avs <=> EVERY (has_type ty) avs
Proof
  gen_tac >> Induct >> simp[has_type_def]
QED

Theorem has_types_length:
  !ts vs. has_types ts vs ==> LENGTH ts = LENGTH vs
Proof
  Induct >> Cases_on `vs` >> simp[has_type_def]
QED

Theorem has_types_append:
  !ts vs us ws.
    LENGTH ts = LENGTH vs ==>
    (has_types (ts ++ us) (vs ++ ws) <=>
     has_types ts vs /\ has_types us ws)
Proof
  simp[has_types_LIST_REL, LIST_REL_APPEND_EQ]
QED

(* A dynamic member contributes an offset to the head and its encoding to the tail. *)
Definition abi_member_head_size_def:
  abi_member_head_size t = if is_dynamic t then 32 else static_length t
End

Definition abi_member_tail_size_def:
  abi_member_tail_size t v = if is_dynamic t then LENGTH (enc t v) else 0
End

Theorem head_lengths_acc:
  !ts a. head_lengths ts a = a + SUM (MAP abi_member_head_size ts)
Proof
  Induct >> simp[head_lengths_def, abi_member_head_size_def] >>
  rpt gen_tac >> Cases_on `is_dynamic h` >> simp[]
QED

Theorem enc_tuple_length_exact:
  !ts vs hl tl hds tls.
    has_types ts vs ==>
    LENGTH (enc_tuple hl tl ts vs hds tls) =
      SUM (MAP LENGTH hds) + SUM (MAP LENGTH tls) +
      SUM (MAP abi_member_head_size ts) +
      SUM (MAP2 abi_member_tail_size ts vs)
Proof
  Induct_on `ts` >> Cases_on `vs` >>
  simp[has_type_def, Once enc_def, LENGTH_FLAT, REV_REVERSE_LEM,
       MAP_REVERSE, SUM_REVERSE, SUM_APPEND] >>
  rpt strip_tac >>
  rename1 `has_type ty v` >>
  Cases_on `is_dynamic ty`
  >- simp[abi_member_head_size_def, abi_member_tail_size_def,
          LENGTH_word_to_bytes] >>
  `LENGTH (enc ty v) = static_length ty` by
    (irule (cj 1 enc_has_static_length) >> simp[]) >>
  simp[abi_member_head_size_def, abi_member_tail_size_def]
QED

Theorem canonical_tuple_length:
  has_types ts vs ==>
  LENGTH (enc (Tuple ts) (ListV vs)) =
    SUM (MAP abi_member_head_size ts) +
    SUM (MAP2 abi_member_tail_size ts vs)
Proof
  simp[has_type_def, Once enc_def] >> strip_tac >>
  drule enc_tuple_length_exact >> simp[]
QED

Theorem canonical_member_ranges:
  has_types (pre ++ ty::post) (pvs ++ v::rest) /\
  LENGTH pre = LENGTH pvs ==>
    SUM (MAP abi_member_head_size pre) + abi_member_head_size ty <=
      LENGTH (enc (Tuple (pre ++ ty::post)) (ListV (pvs ++ v::rest))) /\
    (is_dynamic ty ==>
      (SUM (MAP abi_member_head_size (pre ++ ty::post)) +
       SUM (MAP2 abi_member_tail_size pre pvs)) + LENGTH (enc ty v) <=
      LENGTH (enc (Tuple (pre ++ ty::post)) (ListV (pvs ++ v::rest)))) /\
    (~is_dynamic ty ==>
      SUM (MAP abi_member_head_size pre) + LENGTH (enc ty v) <=
      LENGTH (enc (Tuple (pre ++ ty::post)) (ListV (pvs ++ v::rest))))
Proof
  strip_tac >>
  drule canonical_tuple_length >>
  gvs[has_type_def, has_types_append, MAP_APPEND, SUM_APPEND, MAP2_APPEND] >>
  strip_tac >>
  Cases_on `is_dynamic ty`
  >- simp[abi_member_head_size_def, abi_member_tail_size_def] >>
  `LENGTH (enc ty v) = static_length ty` by
    (irule (cj 1 enc_has_static_length) >> simp[]) >>
  simp[abi_member_head_size_def, abi_member_tail_size_def]
QED

Theorem uniform_member_sizes:
  !vs. SUM (MAP abi_member_head_size (REPLICATE (LENGTH vs) ty)) =
         LENGTH vs * abi_member_head_size ty /\
       MAP2 abi_member_tail_size (REPLICATE (LENGTH vs) ty) vs =
         MAP (abi_member_tail_size ty) vs
Proof
  Induct >> simp[REPLICATE, MULT_CLAUSES]
QED

Theorem canonical_array_length:
  has_type (Array bound ty) (ListV vs) ==>
  LENGTH (enc (Array bound ty) (ListV vs)) =
    (if bound = NONE then 32 else 0) +
    LENGTH vs * abi_member_head_size ty +
    SUM (MAP (abi_member_tail_size ty) vs)
Proof
  strip_tac >>
  `has_types (REPLICATE (LENGTH vs) ty) vs` by
    (gvs[has_type_def]) >>
  Cases_on `bound` >>
  simp[Once enc_def] >>
  drule enc_tuple_length_exact >>
  simp[enc_number_def, LENGTH_word_to_bytes, uniform_member_sizes] >>
  metis_tac[]
QED

Theorem canonical_array_member_ranges:
  has_type (Array bound ty) (ListV (pre ++ v::post)) ==>
    (if bound = NONE then 32 else 0) +
      LENGTH pre * abi_member_head_size ty + abi_member_head_size ty <=
      LENGTH (enc (Array bound ty) (ListV (pre ++ v::post))) /\
    (is_dynamic ty ==>
      (if bound = NONE then 32 else 0) +
      (LENGTH (pre ++ v::post) * abi_member_head_size ty +
       SUM (MAP (abi_member_tail_size ty) pre)) + LENGTH (enc ty v) <=
      LENGTH (enc (Array bound ty) (ListV (pre ++ v::post)))) /\
    (~is_dynamic ty ==>
      (if bound = NONE then 32 else 0) +
      LENGTH pre * abi_member_head_size ty + LENGTH (enc ty v) <=
      LENGTH (enc (Array bound ty) (ListV (pre ++ v::post))))
Proof
  strip_tac >>
  drule canonical_array_length >> strip_tac >>
  `has_type ty v` by gvs[has_type_def, source_abi_have_type_every, EVERY_APPEND] >>
  Cases_on `bound` >> Cases_on `is_dynamic ty` >>
  gvs[MAP_APPEND, SUM_APPEND, LEFT_ADD_DISTRIB, MULT_CLAUSES,
      abi_member_head_size_def, abi_member_tail_size_def,
      cj 1 enc_has_static_length] >>
  decide_tac
QED

Theorem canonical_dynamic_head_sum[local]:
  !ts. any_dynamic ts ==> 32 <= SUM (MAP abi_member_head_size ts)
Proof
  Induct >> simp[is_dynamic_def] >> qx_gen_tac `head` >>
  Cases_on `is_dynamic head` >> simp[abi_member_head_size_def] >>
  strip_tac >> first_x_assum drule >> decide_tac
QED

Theorem canonical_dynamic_tuple_head_min:
  has_type (Tuple ts) av /\ any_dynamic ts ==>
  32 <= LENGTH (enc (Tuple ts) av)
Proof
  Cases_on `av` >> simp_tac bool_ss [has_type_def] >> strip_tac >>
  drule canonical_tuple_length >> strip_tac >>
  drule canonical_dynamic_head_sum >> strip_tac >> decide_tac
QED

Theorem canonical_dynamic_array_list_head_min[local]:
  has_type (Array bound ty) (ListV vs) /\
  is_dynamic (Array bound ty) /\ bound <> SOME 0 ==>
  32 <= LENGTH (enc (Array bound ty) (ListV vs))
Proof
  strip_tac >> drule canonical_array_length >> strip_tac >>
  Cases_on `bound` >>
  gvs[is_dynamic_def, abi_member_head_size_def, Excl "enc_def"] >>
  `0 < LENGTH vs` by (Cases_on `vs` >> gvs[]) >> decide_tac
QED

Theorem canonical_dynamic_array_head_min[local]:
  has_type (Array bound ty) av /\
  is_dynamic (Array bound ty) /\ bound <> SOME 0 ==>
  32 <= LENGTH (enc (Array bound ty) av)
Proof
  Cases_on `av` >> simp_tac bool_ss [has_type_def] >> rpt strip_tac >>
  irule canonical_dynamic_array_list_head_min >> simp[has_type_def]
QED

Theorem canonical_dynamic_encoding_head_min:
  has_type aty av /\ is_dynamic aty /\
  (!elem. aty <> Array (SOME 0) elem) ==>
  32 <= LENGTH (enc aty av)
Proof
  Cases_on `aty` >> simp_tac bool_ss [is_dynamic_def] >|
  [rename1 `has_type (Bytes bound) av` >>
   Cases_on `bound` >> Cases_on `av` >>
   simp[has_type_def, is_dynamic_def, enc_def, enc_number_def, LENGTH_word_to_bytes],
   Cases_on `av` >>
   simp[has_type_def, enc_def, enc_number_def, LENGTH_word_to_bytes],
   rename1 `has_type (Array bound elem) av` >> rpt strip_tac >>
   `bound <> SOME 0` by
     (strip_tac >> qpat_x_assum `!child. _` (qspec_then `elem` mp_tac) >> simp[]) >>
   irule canonical_dynamic_array_head_min >> asm_simp_tac bool_ss [is_dynamic_def],
   rpt strip_tac >> irule canonical_dynamic_tuple_head_min >> asm_simp_tac bool_ss []]
QED

(* Encoding *)

Theorem enc_tuple_static_acc:
  !ts vs hl tl hds tls.
    ~any_dynamic ts ==>
    enc_tuple hl tl ts vs hds tls =
      FLAT (REVERSE hds) ++ FLAT (MAP2 enc ts vs) ++ FLAT (REVERSE tls)
Proof
  Induct_on `ts` >> Cases_on `vs` >>
  simp[Once enc_def, is_dynamic_def, REV_REVERSE_LEM, FLAT_APPEND, APPEND_ASSOC]
QED

Theorem enc_static_tuple:
  LENGTH ts = LENGTH vs /\ ~any_dynamic ts ==>
  enc (Tuple ts) (ListV vs) = FLAT (MAP2 enc ts vs)
Proof
  simp[Once enc_def, enc_tuple_static_acc]
QED

Theorem MAP2_enc_replicate[local]:
  !vs. MAP2 enc (REPLICATE (LENGTH vs) t) vs = MAP (enc t) vs
Proof
  Induct >> simp[]
QED

Theorem enc_static_array:
  ~is_dynamic t ==>
  enc (Array (SOME n) t) (ListV vs) = FLAT (MAP (enc t) vs)
Proof
  simp[Once enc_def, enc_tuple_static_acc, any_dynamic_EXISTS, MAP2_enc_replicate]
QED

Theorem static_dynarray_encoding:
  ~is_dynamic ty ==>
  enc (Array NONE ty) (ListV avs) =
    word_to_bytes (n2w (LENGTH avs) : bytes32) T ++ FLAT (MAP (enc ty) avs)
Proof
  simp[Once enc_def, enc_tuple_static_acc, any_dynamic_EXISTS, MAP2_enc_replicate]
QED

Theorem canonical_dynamic_singleton_encoding:
  is_dynamic aty ==>
  enc (Tuple [aty]) (ListV [av]) =
    word_to_bytes (32w:bytes32) T ++ enc aty av
Proof
  simp[enc_def, head_lengths_def, enc_number_def, REV_REVERSE_LEM]
QED

Theorem abi_encoder_bytes_padded_length[local]:
  cnt+32+(contractABI$ceil32 cnt-cnt) = 32+contractABI$ceil32 cnt
Proof
  mp_tac abi_encoder_ceil32_bounds >> strip_tac >> decide_tac
QED

Theorem abi_encoder_bytes_encoding:
  at = Bytes NONE \/ at = String ==>
  enc at (BytesV bs) = word_to_bytes (n2w (LENGTH bs):bytes32) T ++
    bs ++ REPLICATE (contractABI$ceil32 (LENGTH bs)-LENGTH bs) 0w /\
  LENGTH (enc at (BytesV bs)) = 32+contractABI$ceil32 (LENGTH bs)
Proof
  strip_tac >> gvs[Once enc_def, enc_number_def, LET_THM, abi_encoder_bytes_padded_length]
QED

Theorem abi_encoder_enc_tuple_cong:
  !ats cts avs rvs hl tl hds tls.
    LENGTH ats = LENGTH cts /\ LENGTH ats = LENGTH avs /\ LENGTH avs = LENGTH rvs /\
    (!i. i < LENGTH ats ==>
      is_dynamic (EL i ats) = is_dynamic (EL i cts) /\
      enc (EL i ats) (EL i avs) = enc (EL i cts) (EL i rvs)) ==>
    enc_tuple hl tl ats avs hds tls = enc_tuple hl tl cts rvs hds tls
Proof
  Induct >> Cases_on `cts` >> Cases_on `avs` >> Cases_on `rvs` >>
  simp[Once enc_def] >> rpt strip_tac >>
  qpat_assum `!i. i < SUC _ ==> _` (qspec_then `0` mp_tac) >>
  simp_tac (srw_ss()) [] >> strip_tac >> gvs[] >> first_x_assum irule >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `!i. i < SUC _ ==> _` (qspec_then `SUC i` mp_tac) >> simp[]
QED

(* Each tail is the encoded dynamic member, or an empty list for a static member. *)
Definition abi_tuple_tails_def:
  abi_tuple_tails (ty::tys) (v::vs) =
    (if is_dynamic ty then enc ty v else []) :: abi_tuple_tails tys vs /\
  abi_tuple_tails _ _ = []
End

Theorem abi_tuple_tails_length:
  !tys vs. LENGTH tys = LENGTH vs ==>
  LENGTH (FLAT (abi_tuple_tails tys vs)) =
    SUM (MAP2 abi_member_tail_size tys vs)
Proof
  Induct >> Cases_on `vs` >> simp[abi_tuple_tails_def] >>
  rpt gen_tac >> rename1 `is_dynamic ty` >>
  Cases_on `is_dynamic ty` >> simp[abi_member_tail_size_def]
QED

Theorem abi_tuple_tails_append:
  !pre pvs tys vs. LENGTH pre = LENGTH pvs ==>
  abi_tuple_tails (pre ++ tys) (pvs ++ vs) =
    abi_tuple_tails pre pvs ++ abi_tuple_tails tys vs
Proof
  Induct >> Cases_on `pvs` >> simp[abi_tuple_tails_def]
QED

Theorem SUM_MAP2_static_premise_bound[local]:
  !ts vs.
    (!t v. MEM (t,v) (ZIP (ts,vs)) /\ ~is_dynamic t ==>
           LENGTH (enc t v) <= static_length t) ==>
    SUM (MAP2 (\t v. if is_dynamic t then 32 + LENGTH (enc t v)
                         else LENGTH (enc t v)) ts vs) <=
    SUM (MAP2 (\t v. if is_dynamic t then 32 + LENGTH (enc t v)
                         else static_length t) ts vs)
Proof
  Induct_on `ts` >> Cases_on `vs` >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `!vs. _` (qspec_then `t` mp_tac) >>
  impl_tac >- (rw[] >> first_x_assum irule >> simp[]) >>
  strip_tac >>
  Cases_on `is_dynamic h'` >> gvs[] >>
  qpat_x_assum `!t' v. _` (qspecl_then [`h'`, `h`] mp_tac) >>
  simp[] >> decide_tac
QED

Theorem enc_tuple_acc_length_bound_actual[local]:
  !ts vs hl tl hds tls.
    LENGTH (enc_tuple hl tl ts vs hds tls) <=
      SUM (MAP LENGTH hds) + SUM (MAP LENGTH tls) +
      SUM (MAP2 (\t v. if is_dynamic t then 32 + LENGTH (enc t v)
                         else LENGTH (enc t v)) ts vs)
Proof
  Induct_on `ts` >> Cases_on `vs` >>
  rw[Once contractABITheory.enc_def, LENGTH_FLAT, REV_REVERSE_LEM,
     MAP_REVERSE, SUM_REVERSE, SUM_APPEND] >>
  Cases_on `is_dynamic h'` >> gvs[]
  >- (qpat_x_assum `!vs hl tl hds tls. _` (qspecl_then
        [`t`, `hl`, `tl + LENGTH (enc h' h)`,
         `word_to_bytes (n2w (hl + tl) : bytes32) T::hds`,
         `enc h' h::tls`] mp_tac) >>
      simp[byteTheory.LENGTH_word_to_bytes] >> decide_tac) >>
  qpat_x_assum `!vs hl tl hds tls. _`
    (qspecl_then [`t`, `hl`, `tl`, `enc h' h::hds`, `[]::tls`] mp_tac) >>
  simp[] >> decide_tac
QED

Theorem enc_tuple_acc_length_bound_static_premise[local]:
  !ts vs hl tl hds tls.
    (!t v. MEM (t,v) (ZIP (ts,vs)) /\ ~is_dynamic t ==>
           LENGTH (enc t v) <= static_length t) ==>
    LENGTH (enc_tuple hl tl ts vs hds tls) <=
      SUM (MAP LENGTH hds) + SUM (MAP LENGTH tls) +
      SUM (MAP2 (\t v. if is_dynamic t then 32 + LENGTH (enc t v)
                         else static_length t) ts vs)
Proof
  rpt strip_tac >>
  qspecl_then [`ts`, `vs`] mp_tac SUM_MAP2_static_premise_bound >>
  impl_tac >- simp[] >> strip_tac >>
  qspecl_then [`ts`, `vs`, `hl`, `tl`, `hds`, `tls`] mp_tac
    enc_tuple_acc_length_bound_actual >>
  decide_tac
QED

Theorem enc_tuple_length_bound_static_premise:
  !ts vs.
    (!t v. MEM (t,v) (ZIP (ts,vs)) /\ ~is_dynamic t ==>
           LENGTH (enc t v) <= static_length t) ==>
    LENGTH (enc (Tuple ts) (ListV vs)) <=
      SUM (MAP2 (\t v. if is_dynamic t then 32 + LENGTH (enc t v)
                         else static_length t) ts vs)
Proof
  rw[Once contractABITheory.enc_def] >>
  qspecl_then [`ts`, `vs`, `head_lengths ts 0`, `0`, `[]`, `[]`] mp_tac
    enc_tuple_acc_length_bound_static_premise >>
  simp[] >> decide_tac
QED

Theorem abi_encoder_uniform_block_representative[local]:
  !n. ?at. ~is_dynamic at /\ static_length at = 32*n /\
    !bs. LENGTH bs = 32*n ==>
      ?av. has_type at av /\ enc at av = bs
Proof
  Induct
  >- (qexists_tac `Tuple []` >>
      simp[is_dynamic_def, static_length_def] >> rpt strip_tac >>
      gvs[] >> qexists_tac `ListV []` >>
      simp[has_type_def, valid_length_def, enc_def, REV_DEF]) >>
  pop_assum (qx_choose_then `at` strip_assume_tac) >>
  qexists_tac `Tuple [Bytes (SOME 32); at]` >>
  simp[is_dynamic_def, static_length_def, static_length_Tuple_SUM] >>
  rpt strip_tac >>
  `32 <= LENGTH bs /\ LENGTH (DROP 32 bs) = 32*n` by
    (simp[LENGTH_DROP] >> decide_tac) >>
  first_x_assum (qspec_then `DROP 32 bs` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `av` strip_assume_tac) >>
  `LENGTH (TAKE 32 bs) = 32` by simp[LENGTH_TAKE] >>
  qexists_tac `ListV [BytesV (TAKE 32 bs); av]` >>
  simp[has_type_def, valid_length_def, dimword_def, enc_static_tuple,
       Once enc_def, TAKE_LENGTH_TOO_LONG, TAKE_DROP]
QED

Theorem abi_encoder_uniform_aligned_representative:
  sz MOD 32 = 0 ==>
  ?at. ~is_dynamic at /\ static_length at = sz /\
    !bs. LENGTH bs = sz ==> ?av. has_type at av /\ enc at av = bs
Proof
  strip_tac >>
  `sz = 32 * (sz DIV 32)` by
    (qspec_then `32` mp_tac arithmeticTheory.DIVISION >> simp[] >>
     disch_then (qspec_then `sz` mp_tac) >> simp[] >> decide_tac) >>
  metis_tac[abi_encoder_uniform_block_representative]
QED

(* Decoding *)

Theorem abi_decode_array_members:
  !cnt at base hds acc.
  dec_array cnt (if is_dynamic at then NONE else SOME (static_length at)) at base hds acc =
    dec_tuple (REPLICATE cnt at) base hds acc
Proof
  Induct >- simp[Once dec_def] >> rpt gen_tac >> Cases_on `is_dynamic at` >>
  asm_simp_tac bool_ss [REPLICATE] >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [dec_def])) >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [dec_def])) >>
  first_x_assum (qspec_then `at` mp_tac) >> asm_simp_tac bool_ss [LET_THM] >>
  strip_tac >> asm_simp_tac bool_ss []
QED

Theorem abi_decode_word_dec:
  LENGTH (bs:byte list) = 32 ==>
  dec (Uint n) bs = NumV (w2n (word_of_bytes T (0w:bytes32) bs)) /\
  dec (Int n) bs = contractABI$IntV (w2i (word_of_bytes T (0w:bytes32) bs)) /\
  dec Address bs = NumV (w2n (word_of_bytes T (0w:bytes32) bs)) /\
  dec Bool bs = NumV (w2n (word_of_bytes T (0w:bytes32) bs)) /\
  dec (Bytes (SOME m)) bs = contractABI$BytesV (TAKE m bs)
Proof
  simp[dec_def, dec_number_def, TAKE_LENGTH_TOO_LONG]
QED

Theorem abi_decoder_integer_widths:
  valid_int_bound bits ==>
  MEM bits [8;16;24;32;40;48;56;64;72;80;88;96;104;112;120;128;
             136;144;152;160;168;176;184;192;200;208;216;224;232;240;248;256]
Proof
  pure_rewrite_tac [valid_int_bound_def] >> strip_tac >>
  `bits = 8 * (bits DIV 8)` by
    (mp_tac (Q.SPEC `bits` (SIMP_RULE arith_ss [] (Q.SPEC `8` DIVISION))) >>
     asm_simp_tac arith_ss [MULT_COMM]) >>
  `0 < bits DIV 8 /\ bits DIV 8 <= 32` by decide_tac >>
  pure_rewrite_tac [GSYM (EVAL ``MAP (\i. 8 * (i + 1)) (COUNT_LIST 32)``)] >>
  simp_tac bool_ss [MEM_MAP, MEM_COUNT_LIST] >>
  qexists_tac `bits DIV 8 - 1` >> decide_tac
QED

(* Valid encodings of static values and arrays of static values. *)

Overload abi_static_prefix[local] =
  “λat. ∀bs. valid_enc at bs ∧ static_length at ≤ LENGTH bs ⇒
       enc at (dec at bs) = TAKE (static_length at) bs”

Theorem word_bytes_roundtrip_256[local]:
  LENGTH bs = 32 ==>
  word_to_bytes (word_of_bytes T (0w : bytes32) bs) T = bs
Proof
  rw[LIST_EQ_REWRITE, LENGTH_word_to_bytes] >>
  simp[word_to_bytes_def, EL_word_to_bytes_aux, get_byte_word_of_bytes_be,
       first_byte_at_0w, dimword_def]
QED

Theorem abi_static_prefix_numbers[local]:
  (!n. abi_static_prefix (Uint n)) /\ (!n. abi_static_prefix (Int n)) /\
  abi_static_prefix Address /\ abi_static_prefix Bool /\
  (!n m. abi_static_prefix (Fixed n m)) /\ (!n m. abi_static_prefix (Ufixed n m))
Proof
  rpt conj_tac >> rpt gen_tac >>
  simp[BETA_THM] >> rpt strip_tac >>
  irule word_bytes_roundtrip_256 >> simp[LENGTH_TAKE_EQ]
QED

Theorem abi_zero_bytes_replicate[local]:
  !bs:word8 list. EVERY ((=) 0w) bs ==> bs = REPLICATE (LENGTH bs) 0w
Proof
  Induct >> simp[] >> rpt strip_tac >> gvs[]
QED

Theorem abi_valid_fixed_bytes_prefix[local]:
  valid_enc (Bytes (SOME n)) bs /\ 32 <= LENGTH bs ==>
  enc (Bytes (SOME n)) (dec (Bytes (SOME n)) bs) = TAKE 32 bs
Proof
  simp_tac bool_ss [valid_enc_def, valid_bytes_bound_def] >> strip_tac >>
  drule abi_zero_bytes_replicate >>
  simp[LENGTH_DROP, LENGTH_TAKE_EQ] >> strip_tac >>
  `TAKE n bs ++ DROP n (TAKE 32 bs) = TAKE 32 bs` by
    (qspecl_then [`n`, `TAKE 32 bs`] mp_tac TAKE_DROP >>
     asm_simp_tac bool_ss [TAKE_TAKE, MIN_DEF]) >>
  gvs[Once enc_def, Once dec_def, TAKE_TAKE_MIN, MIN_DEF]
QED

Theorem abi_static_prefix_fixed_bytes[local]:
  !n. abi_static_prefix (Bytes (SOME n))
Proof
  simp[abi_valid_fixed_bytes_prefix]
QED

Theorem abi_valid_static_members[local]:
  !ts. EVERY (\at. ~is_dynamic at /\ abi_static_prefix at) ts ==>
  !base hds acc. valid_enc_tuple ts base hds ==>
  ?vs. dec_tuple ts base hds acc = ListV (REVERSE acc ++ vs) /\
    LENGTH vs = LENGTH ts /\ has_types ts vs /\
    FLAT (MAP2 enc ts vs) = TAKE (static_length (Tuple ts)) hds /\
    static_length (Tuple ts) <= LENGTH hds
Proof
  Induct
  >- simp[dec_def, valid_enc_def] >>
  qx_gen_tac `at` >> simp_tac bool_ss [EVERY_DEF] >> strip_tac >>
  MAP_EVERY qx_gen_tac [`input`, `hds`, `acc`] >> strip_tac >>
  qpat_x_assum `valid_enc_tuple _ _ _` mp_tac >>
  asm_simp_tac bool_ss [Once valid_enc_def, LET_THM] >> strip_tac >>
  `has_type at (dec at (TAKE (static_length at) hds))` by
    (irule (cj 1 dec_has_type) >> first_assum ACCEPT_TAC) >>
  `enc at (dec at (TAKE (static_length at) hds)) = TAKE (static_length at) hds` by
    (qpat_x_assum `abi_static_prefix at` mp_tac >>
     simp_tac bool_ss [BETA_THM] >>
     disch_then (qspec_then `TAKE (static_length at) hds` mp_tac) >>
     asm_simp_tac (srw_ss()) [LENGTH_TAKE_EQ, TAKE_TAKE, MIN_DEF]) >>
  qpat_x_assum `EVERY _ ts ==> _` drule >>
  disch_then (qspecl_then [`input`, `DROP (static_length at) hds`,
    `dec at (TAKE (static_length at) hds)::acc`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qexists_tac `dec at (TAKE (static_length at) hds)::vs` >>
  asm_simp_tac (srw_ss()) [Once dec_def, has_type_def, TAKE_SUM, APPEND_ASSOC] >>
  fs[LENGTH_DROP] >> decide_tac
QED

Theorem abi_static_prefix_tuple[local]:
  EVERY (\at. ~is_dynamic at /\ abi_static_prefix at) ts ==>
  abi_static_prefix (Tuple ts)
Proof
  strip_tac >> simp_tac bool_ss [BETA_THM] >> rpt strip_tac >>
  `~any_dynamic ts` by
    (fs[EVERY_MEM, any_dynamic_EXISTS, EXISTS_MEM] >> metis_tac[]) >>
  `valid_enc_tuple ts bs bs` by fs[Once valid_enc_def] >>
  drule_all abi_valid_static_members >> disch_then (qspec_then `[]` strip_assume_tac) >>
  drule_all enc_tuple_static >> strip_tac >>
  `dec (Tuple ts) bs = ListV vs` by asm_simp_tac (srw_ss()) [Once dec_def] >>
  asm_simp_tac bool_ss []
QED

Theorem abi_static_prefix_array[local]:
  ~is_dynamic at /\ abi_static_prefix at ==>
  abi_static_prefix (Array (SOME n) at)
Proof
  strip_tac >> simp_tac bool_ss [BETA_THM] >> rpt strip_tac >>
  `EVERY (\ty. ~is_dynamic ty /\ abi_static_prefix ty) (REPLICATE n at)` by simp[] >>
  `valid_enc_tuple (REPLICATE n at) bs bs` by
    fs[valid_enc_tuple_REPLICATE, Once valid_enc_def] >>
  drule_all abi_valid_static_members >> disch_then (qspec_then `[]` strip_assume_tac) >>
  `~any_dynamic (REPLICATE n at)` by simp[any_dynamic_EXISTS] >>
  drule_all enc_tuple_static >> strip_tac >>
  `dec (Array (SOME n) at) bs = ListV vs` by
    (qspecl_then [`n`, `at`, `bs`, `bs`, `[]`] mp_tac abi_decode_array_members >>
     asm_simp_tac (srw_ss()) [Once dec_def, LET_THM]) >>
  `enc (Array (SOME n) at) (ListV vs) = enc (Tuple (REPLICATE n at)) (ListV vs)` by
    (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [enc_def])) >>
     CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [enc_def])) >>
     asm_simp_tac bool_ss [LET_THM, LENGTH_REPLICATE]) >>
  asm_simp_tac bool_ss [static_length_def, static_length_Tuple_SUM, map_replicate,
    SUM_REPLICATE]
QED

Theorem abi_static_prefix_bytes_bound[local]:
  !bound. ~is_dynamic (Bytes bound) ==> abi_static_prefix (Bytes bound)
Proof
  Cases >> simp[is_dynamic_def, abi_static_prefix_fixed_bytes]
QED

Theorem abi_static_prefix_array_bound[local]:
  !bound at. (~is_dynamic at ==> abi_static_prefix at) ==>
    ~is_dynamic (Array bound at) ==> abi_static_prefix (Array bound at)
Proof
  Cases >> simp[is_dynamic_def, abi_static_prefix_array]
QED

Theorem abi_static_prefix_tuple_members[local]:
  (!at. MEM at ts ==> ~is_dynamic at ==> abi_static_prefix at) ==>
  ~is_dynamic (Tuple ts) ==> abi_static_prefix (Tuple ts)
Proof
  rpt strip_tac >> irule abi_static_prefix_tuple >>
  fs[is_dynamic_def, any_dynamic_EXISTS, EVERY_MEM, EXISTS_MEM] >> metis_tac[]
QED

Theorem abi_static_prefix_static_mutual[local]:
  (!at. ~is_dynamic at ==> abi_static_prefix at) /\
  (!ts. EVERY (\at. ~is_dynamic at ==> abi_static_prefix at) ts)
Proof
  ho_match_mp_tac
    (legacyInduction.mutual_ind_from_ops
       (TypeBase.set_induction_of ``:abi_type``)) >>
  simp[is_dynamic_def, abi_static_prefix_numbers, abi_static_prefix_bytes_bound,
    abi_static_prefix_array_bound, abi_static_prefix_tuple_members, EVERY_MEM]
QED

val abi_static_prefix_static = CONJUNCT1 abi_static_prefix_static_mutual;

Theorem abi_valid_static_array_values:
  !at cnt (raw_bytes:word8 list).
  ~is_dynamic at /\ valid_enc_array cnt (SOME (static_length at)) at raw_bytes raw_bytes ==>
  ?vs. dec_array cnt (SOME (static_length at)) at raw_bytes raw_bytes [] = ListV vs /\
    LENGTH vs = cnt /\
    enc (Tuple (REPLICATE cnt at)) (ListV vs) = TAKE (cnt * static_length at) raw_bytes /\
    cnt * static_length at <= LENGTH raw_bytes
Proof
  rpt gen_tac >> strip_tac >> drule abi_static_prefix_static >> strip_tac >>
  `EVERY (\ty. ~is_dynamic ty /\ abi_static_prefix ty) (REPLICATE cnt at)` by simp[] >>
  `valid_enc_tuple (REPLICATE cnt at) raw_bytes raw_bytes` by fs[valid_enc_tuple_REPLICATE] >>
  drule_all abi_valid_static_members >> disch_then (qspec_then `[]` strip_assume_tac) >>
  `~any_dynamic (REPLICATE cnt at)` by simp[any_dynamic_EXISTS] >>
  drule_all enc_tuple_static >> strip_tac >>
  qexists_tac `vs` >>
  qspecl_then [`cnt`, `at`, `raw_bytes`, `raw_bytes`, `[]`]
    mp_tac abi_decode_array_members >>
  gvs[LENGTH_REPLICATE, static_length_Tuple_SUM,
    map_replicate, SUM_REPLICATE, Excl "enc_def", Excl "dec_def", Excl "valid_enc_def"]
QED

Overload abi_head_word[local] =
  “λbs:byte list. dest_NumV (dec_number (Uint 256) (TAKE 32 bs))”

Theorem abi_valid_array_count_bytes[local]:
  32 <= LENGTH bs ==>
  word_to_bytes (n2w (abi_head_word bs):bytes32) T = TAKE 32 bs
Proof
  strip_tac >> simp[dec_number_def] >>
  irule word_bytes_roundtrip_256 >> simp[LENGTH_TAKE_EQ]
QED

Theorem enc_static_dynarray_tuple[local]:
  ~is_dynamic at ==>
  enc (Array NONE at) (ListV vs) =
    word_to_bytes (n2w (LENGTH vs):bytes32) T ++
    enc (Tuple (REPLICATE (LENGTH vs) at)) (ListV vs)
Proof
  strip_tac >>
  asm_simp_tac bool_ss [static_dynarray_encoding, enc_static_tuple,
                    LENGTH_REPLICATE, any_dynamic_EXISTS, MAP2_enc_replicate,
                    EXISTS_MEM, MEM_REPLICATE]
QED

Theorem abi_valid_static_array_prefix:
  ~is_dynamic at /\ valid_enc (Array NONE at) bs ==>
  LENGTH (enc (Array NONE at) (dec (Array NONE at) bs)) <= LENGTH bs /\
  TAKE (LENGTH (enc (Array NONE at) (dec (Array NONE at) bs))) bs =
    enc (Array NONE at) (dec (Array NONE at) bs)
Proof
  strip_tac >>
  `32 <= LENGTH bs /\
   valid_enc_array (abi_head_word bs) (SOME (static_length at)) at (DROP 32 bs) (DROP 32 bs)` by
    (fs[Once valid_enc_def, LET_THM] >>
     gvs[Excl "enc_def", Excl "dec_def", Excl "valid_enc_def"]) >>
  drule_all abi_valid_static_array_values >> strip_tac >>
  drule abi_valid_array_count_bytes >> strip_tac >>
  `dec (Array NONE at) bs = ListV vs` by
    asm_simp_tac bool_ss [Once dec_def, LET_THM] >>
  `32 + abi_head_word bs * static_length at <= LENGTH bs` by (fs[LENGTH_DROP] >> decide_tac) >>
  `enc (Array NONE at) (dec (Array NONE at) bs) =
    TAKE (32 + abi_head_word bs * static_length at) bs` by
    asm_simp_tac bool_ss [enc_static_dynarray_tuple, TAKE_SUM] >>
  asm_simp_tac bool_ss [LENGTH_TAKE, TAKE_TAKE_T]
QED

Theorem abi_valid_prefix_types:
  (~is_dynamic at \/ ?elem. at = Array NONE elem /\ ~is_dynamic elem) /\
  valid_enc at bs /\ static_length at <= LENGTH bs ==>
  LENGTH (enc at (dec at bs)) <= LENGTH bs /\
  TAKE (LENGTH (enc at (dec at bs))) bs = enc at (dec at bs)
Proof
  strip_tac >> gvs[Excl "enc_def", Excl "dec_def", Excl "valid_enc_def"] >>
  FIRST
  [drule_all abi_valid_static_array_prefix >> simp[],
   drule abi_static_prefix_static >> simp_tac bool_ss [BETA_THM] >>
     disch_then (qspec_then `bs` mp_tac) >>
     impl_tac >- asm_simp_tac bool_ss [] >> strip_tac >>
     asm_simp_tac bool_ss [LENGTH_TAKE, TAKE_TAKE_T]]
QED
