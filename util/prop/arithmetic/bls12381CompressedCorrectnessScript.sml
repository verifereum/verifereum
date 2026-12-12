(* Correctness of 48-byte compressed BLS12-381 G1 decoding.
   bls_compressed_sqrt_correct characterizes square-root validation on canonical
   field elements. bls_g1_decompress_correct and bls_g1_decompress_reject_iff
   identify success and rejection exactly with the compressed subgroup relation;
   bls_compressed_relation_unique proves that the encoded point is unique.
   bls_compressed_infinity_exact fixes the sole infinity encoding. *)

Theory bls12381CompressedCorrectness
Ancestors
  bls12381 bls12381FieldCorrectness bls12381G1Correctness
  bls12381G1Instance cryptoField cryptoBytes vfmTypes
  shortWeierstrass shortWeierstrassGroup shortWeierstrassProjective
  namedPrimeFields fieldInstances field ring group monoid
  arithmetic words byte list rich_list numposrep
Libs
  wordsLib


(* The compressed format is EIP-4844/IETF BLS G1 serialization, not the
   EIP-2537 uncompressed format. Its sign is lexicographic (upper half of
   the canonical field representatives), NOT the parity sgn0 used by maps.
   The specification below is a packed big-endian integer and a point in
   the native generated subgroup; it never invokes fsqrt or the decoder. *)

Theorem bls_sqrt_exponents:
  bls12381p MOD 4 = 3 /\
  2 * ((bls12381p + 1) DIV 4) = (bls12381p - 1) DIV 2 + 1 /\
  2 * ((bls12381p - 1) DIV 2) = bls12381p - 1 /\
  0 < (bls12381p + 1) DIV 4
Proof
  EVAL_TAC
QED

Theorem bls_fsqrt_power:
  x < bls12381p ==>
  fsqrt x = x ** ((bls12381p + 1) DIV 4) MOD bls12381p /\
  fsqrt x < bls12381p
Proof
  simp[fsqrt_def, bls12381_fexp_correct, bls12381_base_exp_residue]
QED

Theorem bls_square_euler[local]:
  y < bls12381p /\ y <> 0 ==>
  ((y * y) MOD bls12381p) ** ((bls12381p - 1) DIV 2) MOD bls12381p = 1
Proof
  strip_tac >> `0 < y` by decide_tac >>
  `y ** (bls12381p - 1) MOD bls12381p = 1` by
    metis_tac[fermat_little, bls12381_moduli_prime] >>
  simp[MOD_EXP, GSYM EXP_2, GSYM EXP_EXP_MULT, bls_sqrt_exponents]
QED

Theorem bls_fsqrt_zero:
  fsqrt 0 = 0
Proof
  simp[bls_fsqrt_power, ZERO_EXP, bls12381p_def]
QED

Theorem bls_fsqrt_check_iff:
  x < bls12381p ==>
  (bls12381$fmul (fsqrt x) (fsqrt x) = x <=>
   ?y. y < bls12381p /\ bls12381$fmul y y = x)
Proof
  strip_tac >> eq_tac >- metis_tac[bls_fsqrt_power] >>
  strip_tac >> Cases_on `y = 0`
  >- (fs[bls12381Theory.fmul_def] >>
      simp[bls_fsqrt_zero, bls12381Theory.fmul_def]) >>
  `x ** ((bls12381p - 1) DIV 2) MOD bls12381p = 1` by
    metis_tac[bls_square_euler, bls12381Theory.fmul_def] >>
  simp[bls_fsqrt_power, bls12381Theory.fmul_def,
       crypto_mod_mul_lreduce, crypto_mod_mul_rreduce,
       GSYM EXP_2, GSYM EXP_EXP_MULT, bls_sqrt_exponents, EXP_ADD] >>
  ONCE_REWRITE_TAC [GSYM crypto_mod_mul_rreduce] >> simp[LESS_MOD]
QED

Theorem bls_compressed_sqrt_correct:
  x < bls12381p ==>
  fsqrt x = bls12381_base_field.prod.exp x ((bls12381p + 1) DIV 4) /\
  fsqrt x < bls12381p /\
  (bls12381$fmul (fsqrt x) (fsqrt x) = x <=>
   ?y. y IN bls12381_base_field.carrier /\
       bls12381_base_field.prod.op y y = x)
Proof
  strip_tac >> conj_tac
  >- simp[fsqrt_def, bls12381_fexp_correct] >>
  conj_tac >- metis_tac[bls_fsqrt_power] >>
  simp[bls12381_base_carrier, GSYM bls12381_fmul_field,
       bls_fsqrt_check_iff]
QED

Theorem bls_affine_curve:
  sw_on_curve bls12381_base_field bls12381_g1_a bls12381_g1_b
    (ECAffine x y) <=>
  x < bls12381p /\ y < bls12381p /\
  bls12381$fmul y y =
    bls12381$fadd (bls12381$fmul x (bls12381$fmul x x)) bls12381b
Proof
  simp[sw_on_curve_def, sw_curve_rhs_def, bls12381_base_carrier,
       bls12381_g1_a_def, bls12381_g1_b_def, bls12381b_def,
       bls12381_base_exp_residue, bls12381_fields, GF_eval,
       bls12381Theory.fmul_def, bls12381Theory.fadd_def,
       crypto_mod_mul_lreduce, crypto_mod_mul_rreduce]
QED

Theorem bls_roots_same_x[local]:
  x < bls12381p /\ y < bls12381p /\ z < bls12381p /\
  bls12381$fmul y y =
    bls12381$fadd (bls12381$fmul x (bls12381$fmul x x)) bls12381b /\
  bls12381$fmul z z =
    bls12381$fadd (bls12381$fmul x (bls12381$fmul x x)) bls12381b ==>
  z = y \/ z = bls12381$fsub 0 y
Proof
  strip_tac >>
  `sw_on_curve bls12381_base_field bls12381_g1_a bls12381_g1_b
     (ECAffine x y) /\
   sw_on_curve bls12381_base_field bls12381_g1_a bls12381_g1_b
     (ECAffine x z)` by simp[bls_affine_curve] >>
  `z = y \/ z = bls12381_base_field.sum.inv y` by
    metis_tac[sw_same_x_on_curve, bls12381_g1_curve] >>
  metis_tac[bls12381_fsub_field, field_add_lzero, bls12381_base_carrier,
            bls12381_base_field_field, field_neg_element,
            bls12381_moduli_positive, bls12381_fields, GF_eval]
QED

Theorem bls_loop_zero_base[local]:
  !n x y. g1_mul_loop (x,y,1) (1,1,0) n = (x,y,1)
Proof
  completeInduct_on `n` >> rpt gen_tac >> Cases_on `n = 0`
  >- simp[Once g1_mul_loop_def] >>
  ONCE_REWRITE_TAC[g1_mul_loop_def] >>
  simp[g1_add_def, g1_double_def] >>
  first_x_assum irule >> simp[DIV_LT_X]
QED

(* This uses the actual unreduced scalar loop. In particular no reduction
   of bls12381n to zero is smuggled into the subgroup test. It also excludes
   the zero-ordinate sign ambiguity from every successful finite decoding. *)
Theorem bls_subgroup_y_nonzero:
  ~g1_in_subgroup (x,0,1)
Proof
  rewrite_tac[g1_in_subgroup_def, Once g1_mul_loop_def] >>
  simp[bls12381n_def, g1_zero_def, g1_add_def, g1_double_def,
       bls_loop_zero_base, g1_is_inf_def]
QED

Theorem bls_neg_lex[local]:
  0 < y /\ y < bls12381p ==>
  0 < bls12381$fsub 0 y /\ bls12381$fsub 0 y < bls12381p /\
  bls12381$fsub 0 (bls12381$fsub 0 y) = y /\
  ((bls12381$fsub 0 y > (bls12381p - 1) DIV 2) <=>
   ~(y > (bls12381p - 1) DIV 2))
Proof
  strip_tac >>
  `bls12381p = 2 * ((bls12381p - 1) DIV 2) + 1` by EVAL_TAC >>
  rw[bls12381Theory.fsub_def] >> fs[] >> decide_tac
QED

Theorem bls_fsub_zero_neg[local]:
  y < bls12381p ==>
  bls12381$fsub 0 y = bls12381_base_field.sum.inv y
Proof
  strip_tac >> simp[bls12381_fsub_field, bls12381_moduli_positive] >>
  metis_tac[field_add_lzero, field_neg_element, bls12381_base_carrier,
            bls12381_base_field_field, bls12381_fields, GF_eval]
QED

Theorem bls_neg_square[local]:
  y < bls12381p ==>
  bls12381$fmul (bls12381$fsub 0 y) (bls12381$fsub 0 y) =
    bls12381$fmul y y
Proof
  strip_tac >> simp[bls12381_fmul_field, bls_fsub_zero_neg] >>
  metis_tac[field_mult_neg_neg, bls12381_base_field_field,
            bls12381_base_carrier]
QED

Theorem bls_root_select[local]:
  r < bls12381p /\ r <> 0 /\ (a:num) < 2 ==>
  let v = if (if r > (bls12381p - 1) DIV 2 then 1 else 0) = a
          then r else bls12381$fsub 0 r
  in v < bls12381p /\ v <> 0 /\
     (if v > (bls12381p - 1) DIV 2 then 1 else 0) = a /\
     bls12381$fmul v v = bls12381$fmul r r
Proof
  strip_tac >> `0 < r` by decide_tac >>
  mp_tac (Q.INST [`y` |-> `r`] bls_neg_lex) >> simp[] >> strip_tac >>
  `a = 0 \/ a = 1` by decide_tac >>
  Cases_on `r > (bls12381p - 1) DIV 2` >>
  fs[bls_neg_square] >> rw[] >> fs[] >> decide_tac
QED

Theorem bls_affine_rep[local]:
  sw_on_curve bls12381_base_field bls12381_g1_a bls12381_g1_b
    (ECAffine x y) ==>
  bls12381_g1_rep (x,y,1) (ECAffine x y)
Proof
  strip_tac >>
  `ECAffine x y IN bls12381_g1_group.carrier` by
    fs[bls12381_g1_group_def, sw_group_carrier, sw_points_member] >>
  mp_tac (Q.INST [`P` |-> `ECAffine x y`] bls12381_g1_encode_rep) >>
  simp[sw_point_to_projective_def, bls12381_fields, GF_eval]
QED

Theorem bls_subgroup_affine_facts:
  ECAffine x y IN bls12381_g1_subgroup.carrier ==>
  x < bls12381p /\ y < bls12381p /\ y <> 0 /\
  bls12381$fmul y y =
    bls12381$fadd (bls12381$fmul x (bls12381$fmul x x)) bls12381b /\
  g1_in_subgroup (x,y,1)
Proof
  strip_tac >>
  `ECAffine x y IN bls12381_g1_group.carrier` by
    metis_tac[subgroup_element, bls12381_g1_subgroup_is_subgroup] >>
  `sw_on_curve bls12381_base_field bls12381_g1_a bls12381_g1_b
     (ECAffine x y)` by
    fs[bls12381_g1_group_def, sw_group_carrier, sw_points_member] >>
  `bls12381_g1_rep (x,y,1) (ECAffine x y)` by metis_tac[bls_affine_rep] >>
  `g1_in_subgroup (x,y,1)` by
    metis_tac[bls12381_g1_in_subgroup_correct] >>
  metis_tac[bls_affine_curve, bls_subgroup_y_nonzero]
QED

Theorem bls_root_select_complete[local]:
  ECAffine x y IN bls12381_g1_subgroup.carrier ==>
  let t = bls12381$fadd (bls12381$fmul x (bls12381$fmul x x)) bls12381b;
      r = fsqrt t;
      a = if y > (bls12381p - 1) DIV 2 then 1n else 0n
  in bls12381$fmul r r = t /\
     (if (if r > (bls12381p - 1) DIV 2 then 1n else 0n) = a
      then r else bls12381$fsub 0 r) = y
Proof
  strip_tac >> imp_res_tac bls_subgroup_affine_facts >>
  simp_tac std_ss [LET_THM] >>
  qabbrev_tac `t = bls12381$fadd
    (bls12381$fmul x (bls12381$fmul x x)) bls12381b` >>
  qabbrev_tac `r = fsqrt t` >>
  `t < bls12381p` by simp[Abbr`t`, bls12381_fadd_closed] >>
  `r < bls12381p /\ bls12381$fmul r r = t` by
    metis_tac[bls_fsqrt_check_iff, bls_fsqrt_power] >>
  `r = y \/ r = bls12381$fsub 0 y` by metis_tac[bls_roots_same_x] >>
  `0 < y` by decide_tac >>
  mp_tac (Q.INST [`y` |-> `y`] bls_neg_lex) >> simp[] >> strip_tac >>
  Cases_on `y > (bls12381p - 1) DIV 2` >> fs[]
QED

Theorem bls_decoder_finite[local]:
  x < bls12381p /\ (a:num) < 2 ==>
  let t = bls12381$fadd (bls12381$fmul x (bls12381$fmul x x)) bls12381b;
      r = fsqrt t;
      v = if (if r > (bls12381p - 1) DIV 2 then 1n else 0n) = a
          then r else bls12381$fsub 0 r
  in ((bls12381$fmul r r = t /\ g1_in_subgroup (x,v,1)) <=>
      ?y. ECAffine x y IN bls12381_g1_subgroup.carrier /\
          a = (if y > (bls12381p - 1) DIV 2 then 1n else 0n) /\ v = y)
Proof
  strip_tac >> simp_tac std_ss [LET_THM] >>
  qabbrev_tac `t = bls12381$fadd
    (bls12381$fmul x (bls12381$fmul x x)) bls12381b` >>
  qabbrev_tac `r = fsqrt t` >>
  qabbrev_tac `v = if (if r > (bls12381p - 1) DIV 2 then 1n else 0n) = a
                   then r else bls12381$fsub 0 r` >>
  `t < bls12381p` by simp[Abbr`t`, bls12381_fadd_closed] >>
  `r < bls12381p` by metis_tac[bls_fsqrt_power] >> eq_tac
  >- (strip_tac >>
      `r <> 0` by
        (CCONTR_TAC >> `v = 0` by
           fs[Abbr`v`, bls12381Theory.fsub_def] >>
         metis_tac[bls_subgroup_y_nonzero]) >>
      `v < bls12381p /\
       (if v > (bls12381p - 1) DIV 2 then 1n else 0n) = a /\
       bls12381$fmul v v = t` by
        (mp_tac (Q.INST [`r` |-> `r`, `a` |-> `a`] bls_root_select) >>
         fs[Abbr`v`]) >>
      `sw_on_curve bls12381_base_field bls12381_g1_a bls12381_g1_b
         (ECAffine x v)` by fs[bls_affine_curve, Abbr`t`] >>
      `bls12381_g1_rep (x,v,1) (ECAffine x v)` by
        metis_tac[bls_affine_rep] >>
      metis_tac[bls12381_g1_in_subgroup_correct]) >>
  strip_tac >> imp_res_tac bls_root_select_complete >>
  fs[LET_THM, Abbr`t`, Abbr`r`, Abbr`v`] >>
  metis_tac[bls_subgroup_affine_facts]
QED

Theorem bls_selected_root_of_member[local]:
  ECAffine x y IN bls12381_g1_subgroup.carrier /\
  (a:num) = (if y > (bls12381p - 1) DIV 2 then 1n else 0n) /\
  t = bls12381$fadd (bls12381$fmul x (bls12381$fmul x x)) bls12381b /\
  r = fsqrt t /\
  v = (if (if r > (bls12381p - 1) DIV 2 then 1n else 0n) = a
       then r else bls12381$fsub 0 r) ==>
  v = y /\ bls12381$fmul r r = t
Proof
  rw[] >>
  mp_tac (Q.INST [`x` |-> `x`, `y` |-> `y`] bls_root_select_complete) >>
  simp[LET_THM]
QED

Theorem bls_finite_validation[local]:
  x < bls12381p /\ (a:num) < 2 /\
  t = bls12381$fadd (bls12381$fmul x (bls12381$fmul x x)) bls12381b /\
  r = fsqrt t /\
  v = (if (if r > (bls12381p - 1) DIV 2 then 1n else 0n) = a
       then r else bls12381$fsub 0 r) ==>
  ((bls12381$fmul r r = t /\ g1_in_subgroup (x,v,1)) <=>
   ECAffine x v IN bls12381_g1_subgroup.carrier /\
   a = (if v > (bls12381p - 1) DIV 2 then 1n else 0n))
Proof
  strip_tac >> qpat_x_assum `t = _` SUBST_ALL_TAC >>
  qpat_x_assum `r = _` SUBST_ALL_TAC >>
  qpat_x_assum `v = _` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`x` |-> `x`, `a` |-> `a`] bls_decoder_finite) >>
  simp[LET_THM]
QED

Theorem bls_subgroup_rep_unique[local]:
  ECAffine x y IN bls12381_g1_subgroup.carrier ==>
  (bls12381_g1_rep (x,y,1) P <=> P = ECAffine x y)
Proof
  strip_tac >>
  `sw_on_curve bls12381_base_field bls12381_g1_a bls12381_g1_b
     (ECAffine x y)` by
    metis_tac[bls_subgroup_affine_facts, bls_affine_curve] >>
  `bls12381_g1_rep (x,y,1) (ECAffine x y)` by metis_tac[bls_affine_rep] >>
  metis_tac[bls12381_g1_rep_unique]
QED

Theorem bls_finite_rep_contract[local]:
  x < bls12381p /\ (a:num) < 2 /\
  t = bls12381$fadd (bls12381$fmul x (bls12381$fmul x x)) bls12381b /\
  r = fsqrt t /\
  v = (if (if r > (bls12381p - 1) DIV 2 then 1n else 0n) = a
       then r else bls12381$fsub 0 r) ==>
  ((bls12381$fmul r r = t /\ g1_in_subgroup (x,v,1) /\
    bls12381_g1_rep (x,v,1) P) <=>
   ?y. P = ECAffine x y /\ ECAffine x y IN bls12381_g1_subgroup.carrier /\
       a = (if y > (bls12381p - 1) DIV 2 then 1n else 0n))
Proof
  strip_tac >>
  `((bls12381$fmul r r = t /\ g1_in_subgroup (x,v,1)) <=>
    ECAffine x v IN bls12381_g1_subgroup.carrier /\
    a = (if v > (bls12381p - 1) DIV 2 then 1n else 0n))` by
    (irule bls_finite_validation >> asm_rewrite_tac[]) >>
  `!y. ECAffine x y IN bls12381_g1_subgroup.carrier /\
       a = (if y > (bls12381p - 1) DIV 2 then 1n else 0n) ==> v = y` by
    (qx_gen_tac `y` >> strip_tac >>
     mp_tac (Q.INST [`x` |-> `x`, `y` |-> `y`, `a` |-> `a`,
       `t` |-> `t`, `r` |-> `r`, `v` |-> `v`]
       bls_selected_root_of_member) >> asm_rewrite_tac[] >> simp[]) >>
  qpat_x_assum `t = _` kall_tac >> qpat_x_assum `r = _` kall_tac >>
  qpat_x_assum `v = _` kall_tac >> metis_tac[bls_subgroup_rep_unique]
QED

(* C, I, S occupy bits 383, 382, 381 respectively. The remaining 381
   bits are x, with an additional strict x<p requirement for finite points.
   Infinity is the unique integer 2^383+2^382, not a decoded affine point. *)
Definition bls_g1_compressed_relation_def:
  bls_g1_compressed_relation (bs:word8 list) P <=>
  LENGTH bs = 48 /\
  case P of
    ECInfinity => num_of_be_bytes bs = 2 ** 383 + 2 ** 382
  | ECAffine x y =>
      x < bls12381p /\ y < bls12381p /\
      ECAffine x y IN bls12381_g1_subgroup.carrier /\
      num_of_be_bytes bs =
        2 ** 383 +
        2 ** 381 * (if y > (bls12381p - 1) DIV 2 then 1n else 0n) + x
End

Theorem bls_flag_decomposition[local]:
  !h:num. h < 256 ==>
  h = 128 * ((h DIV 128) MOD 2) + 64 * ((h DIV 64) MOD 2) +
      32 * ((h DIV 32) MOD 2) + h MOD 32 /\
  (h DIV 128) MOD 2 < 2 /\ (h DIV 64) MOD 2 < 2 /\
  (h DIV 32) MOD 2 < 2
Proof
  CONV_TAC (DEPTH_CONV (numLib.BOUNDED_FORALL_CONV EVAL)) >> simp[]
QED

Theorem bls_be_cons[local]:
  num_of_be_bytes ((b:word8)::bs) =
    w2n b * 256 ** LENGTH bs + num_of_be_bytes bs
Proof
  simp_tac std_ss [num_of_be_bytes_def, REVERSE_DEF, MAP_APPEND, MAP,
    LENGTH_MAP, LENGTH_REVERSE, l2n_APPEND, l2n_def] >>
  metis_tac[Q.ISPEC `b:word8` w2n_lt, dimword_8, LESS_MOD,
            MULT_COMM, ADD_COMM]
QED

Theorem bls_compressed_fields:
  LENGTH (bs:word8 list) = 48 ==>
  let h = w2n (HD bs);
      c = (h DIV 128) MOD 2;
      i = (h DIV 64) MOD 2;
      s = (h DIV 32) MOD 2;
      x = num_of_be_bytes ((n2w (h MOD 32):word8) :: TL bs)
  in c < 2 /\ i < 2 /\ s < 2 /\ x < 2 ** 381 /\
     num_of_be_bytes bs =
       2 ** 383 * c + 2 ** 382 * i + 2 ** 381 * s + x
Proof
  Cases_on `bs` >- simp[] >>
  rename1 `LENGTH ((head:word8)::tail) = 48` >> simp[] >> strip_tac >>
  `LENGTH tail = 47` by decide_tac >>
  `w2n head < 256` by metis_tac[w2n_lt, dimword_8] >>
  mp_tac (Q.SPEC `w2n (head:word8)` bls_flag_decomposition) >>
  simp[] >> strip_tac >>
  `num_of_be_bytes tail < 256 ** 47` by
    (mp_tac (Q.ISPEC `tail:word8 list` (GEN_ALL num_of_be_bytes_lt)) >>
     fs[]) >>
  `w2n head MOD 32 < 32` by simp[] >>
  `w2n head MOD 32 < 256` by
    (mp_tac (Q.SPECL [`w2n (head:word8)`, `32`] MOD_LESS) >> decide_tac) >>
  simp[bls_be_cons, w2n_n2w, dimword_8, LESS_MOD] >> fs[] >>
  mp_tac (Q.SPECL [`w2n (head:word8)`, `32`] MOD_LESS) >> decide_tac
QED

Theorem bls_compressed_finite_digits[local]:
  (c:num) < 2 /\ i < 2 /\ s < 2 /\ x < 2 ** 381 /\
  u < 2 ** 381 /\ a < 2 ==>
  ((2 ** 383 * c + 2 ** 382 * i + 2 ** 381 * s + x =
    2 ** 383 + 2 ** 381 * a + u) <=>
   c = 1 /\ i = 0 /\ s = a /\ x = u)
Proof
  strip_tac >> `c = 0 \/ c = 1` by decide_tac >>
  `i = 0 \/ i = 1` by decide_tac >> `s = 0 \/ s = 1` by decide_tac >>
  `a = 0 \/ a = 1` by decide_tac >> fs[] >> decide_tac
QED

Theorem bls_compressed_infinity_digits[local]:
  (c:num) < 2 /\ i < 2 /\ s < 2 /\ x < 2 ** 381 ==>
  ((2 ** 383 * c + 2 ** 382 * i + 2 ** 381 * s + x =
    2 ** 383 + 2 ** 382) <=>
   c = 1 /\ i = 1 /\ s = 0 /\ x = 0)
Proof
  strip_tac >> `c = 0 \/ c = 1` by decide_tac >>
  `i = 0 \/ i = 1` by decide_tac >> `s = 0 \/ s = 1` by decide_tac >>
  fs[] >> decide_tac
QED

Theorem bls_compressed_relation_fields:
  LENGTH (bs:word8 list) = 48 /\ (c:num) < 2 /\ i < 2 /\ s < 2 /\
  x < 2 ** 381 /\
  num_of_be_bytes bs =
    2 ** 383 * c + 2 ** 382 * i + 2 ** 381 * s + x ==>
  (bls_g1_compressed_relation bs P <=>
   c = 1 /\
   ((i = 1 /\ s = 0 /\ x = 0 /\ P = ECInfinity) \/
    (i = 0 /\ x < bls12381p /\
     ?y. P = ECAffine x y /\
         ECAffine x y IN bls12381_g1_subgroup.carrier /\
         s = (if y > (bls12381p - 1) DIV 2 then 1n else 0n))))
Proof
  strip_tac >> Cases_on `P`
  >- (fs[bls_g1_compressed_relation_def] >>
      mp_tac bls_compressed_infinity_digits >> simp[]) >>
  rename1 `ECAffine u v` >>
  Cases_on `ECAffine u v IN bls12381_g1_subgroup.carrier`
  >- (imp_res_tac bls_subgroup_affine_facts >>
      `u < 2 ** 381` by (fs[bls12381p_def] >> decide_tac) >>
      fs[bls_g1_compressed_relation_def] >>
      mp_tac (Q.INST
        [`a` |-> `if v > (bls12381p - 1) DIV 2 then 1n else 0n`,
         `u` |-> `u`] bls_compressed_finite_digits) >>
      simp[] >> metis_tac[]) >>
  fs[bls_g1_compressed_relation_def] >> metis_tac[]
QED

Theorem bls_compressed_infinity_exact:
  bls_g1_compressed_relation bs ECInfinity <=>
  bs = 0xc0w :: REPLICATE 47 0w
Proof
  eq_tac
  >- (simp[bls_g1_compressed_relation_def] >> strip_tac >>
      irule num_of_be_bytes_injective >> simp[bls_be_cons]) >>
  strip_tac >> simp[bls_g1_compressed_relation_def, bls_be_cons]
QED

Theorem bls_decompress_cases_contract[local]:
  (c:num) < 2 /\ (i:num) < 2 /\ s < 2 /\
  t = bls12381$fadd (bls12381$fmul x (bls12381$fmul x x)) bls12381b /\
  r = fsqrt t /\
  v = (if (if r > (bls12381p - 1) DIV 2 then 1n else 0n) = s
       then r else bls12381$fsub 0 r) ==>
  ((?q. (if c <> 1 then NONE
         else if i = 1 then
           if s = 0 /\ x = 0 then SOME g1_zero else NONE
         else if x >= bls12381p then NONE
         else if bls12381$fmul r r <> t then NONE
         else if ~g1_in_subgroup (x,v,1) then NONE
         else SOME (x,v,1)) = SOME q /\ bls12381_g1_rep q P) <=>
   c = 1 /\
   ((i = 1 /\ s = 0 /\ x = 0 /\ P = ECInfinity) \/
    (i = 0 /\ x < bls12381p /\
     ?y. P = ECAffine x y /\
         ECAffine x y IN bls12381_g1_subgroup.carrier /\
         s = (if y > (bls12381p - 1) DIV 2 then 1n else 0n))))
Proof
  strip_tac >> Cases_on `c = 1` >> simp[] >> Cases_on `i = 1`
  >- (Cases_on `s = 0 /\ x = 0` >>
      simp[g1_zero_def, bls12381_g1_rep_def] >> metis_tac[]) >>
  `i = 0` by decide_tac >> Cases_on `x < bls12381p` >> simp[] >>
  `((bls12381$fmul r r = t /\ g1_in_subgroup (x,v,1) /\
     bls12381_g1_rep (x,v,1) P) <=>
    ?y. P = ECAffine x y /\
        ECAffine x y IN bls12381_g1_subgroup.carrier /\
        s = (if y > (bls12381p - 1) DIV 2 then 1n else 0n))` by
    (irule bls_finite_rep_contract >> asm_rewrite_tac[]) >>
  qpat_x_assum `(_ /\ _ /\ _ <=> _)`
    (fn th => once_rewrite_tac[GSYM th]) >> rw[] >> fs[]
QED

(* Complete mathematical equivalence, over all input lists and all native
   affine/infinity points. No raw projective-coordinate equality is used. *)
Theorem bls_g1_decompress_correct:
  (?q. g1_decompress bs = SOME q /\ bls12381_g1_rep q P) <=>
  bls_g1_compressed_relation bs P
Proof
  Cases_on `LENGTH bs = 48`
  >- (simp_tac std_ss
        [g1_decompress_def, LET_THM,
         ASSUME ``LENGTH (bs:word8 list) = 48``] >>
      qabbrev_tac `h = w2n (HD (bs:word8 list))` >>
      qabbrev_tac `c = (h DIV 128) MOD 2` >>
      qabbrev_tac `i = (h DIV 64) MOD 2` >>
      qabbrev_tac `s = (h DIV 32) MOD 2` >>
      qabbrev_tac `x = num_of_be_bytes
        ((n2w (h MOD 32):word8) :: TL bs)` >>
      qabbrev_tac `t = bls12381$fadd
        (bls12381$fmul x (bls12381$fmul x x)) bls12381b` >>
      qabbrev_tac `r = fsqrt t` >>
      qabbrev_tac `v =
        if (if r > (bls12381p - 1) DIV 2 then 1n else 0n) = s
        then r else bls12381$fsub 0 r` >>
      `c < 2 /\ i < 2 /\ s < 2 /\ x < 2 ** 381 /\
       num_of_be_bytes bs =
         2 ** 383 * c + 2 ** 382 * i + 2 ** 381 * s + x` by
        (mp_tac (Q.INST [`bs` |-> `bs:word8 list`]
           bls_compressed_fields) >>
         fs[LET_THM, Abbr`h`, Abbr`c`, Abbr`i`, Abbr`s`, Abbr`x`]) >>
      `bls_g1_compressed_relation bs P <=>
       c = 1 /\
       ((i = 1 /\ s = 0 /\ x = 0 /\ P = ECInfinity) \/
        (i = 0 /\ x < bls12381p /\
         ?y. P = ECAffine x y /\
             ECAffine x y IN bls12381_g1_subgroup.carrier /\
             s = (if y > (bls12381p - 1) DIV 2 then 1n else 0n)))` by
        (irule bls_compressed_relation_fields >> asm_rewrite_tac[]) >>
      qpat_x_assum `(bls_g1_compressed_relation bs P <=> _)`
        (fn th => rewrite_tac[th]) >>
      fs[Abbr`t`, Abbr`r`, Abbr`v`] >>
      irule (SIMP_RULE std_ss [] bls_decompress_cases_contract) >>
      simp[]) >>
  simp[g1_decompress_def, bls_g1_compressed_relation_def]
QED

Theorem bls_finite_has_rep[local]:
  x < bls12381p /\ (a:num) < 2 /\
  t = bls12381$fadd (bls12381$fmul x (bls12381$fmul x x)) bls12381b /\
  r = fsqrt t /\
  v = (if (if r > (bls12381p - 1) DIV 2 then 1n else 0n) = a
       then r else bls12381$fsub 0 r) /\
  bls12381$fmul r r = t /\ g1_in_subgroup (x,v,1) ==>
  bls12381_g1_rep (x,v,1) (ECAffine x v)
Proof
  strip_tac >>
  `((bls12381$fmul r r = t /\ g1_in_subgroup (x,v,1)) <=>
    ECAffine x v IN bls12381_g1_subgroup.carrier /\
    a = (if v > (bls12381p - 1) DIV 2 then 1n else 0n))` by
    (irule bls_finite_validation >> asm_rewrite_tac[]) >>
  `ECAffine x v IN bls12381_g1_subgroup.carrier` by metis_tac[] >>
  qpat_x_assum `t = _` kall_tac >> qpat_x_assum `r = _` kall_tac >>
  qpat_x_assum `v = _` kall_tac >> metis_tac[bls_subgroup_rep_unique]
QED

Theorem bls_cases_have_rep[local]:
  (s:num) < 2 /\
  t = bls12381$fadd (bls12381$fmul x (bls12381$fmul x x)) bls12381b /\
  r = fsqrt t /\
  v = (if (if r > (bls12381p - 1) DIV 2 then 1n else 0n) = s
       then r else bls12381$fsub 0 r) /\
  (if (c:num) <> 1 then NONE
   else if (i:num) = 1 then
     if s = 0 /\ x = 0 then SOME g1_zero else NONE
   else if x >= bls12381p then NONE
   else if bls12381$fmul r r <> t then NONE
   else if ~g1_in_subgroup (x,v,1) then NONE
   else SOME (x,v,1)) = SOME q ==>
  ?P. bls12381_g1_rep q P
Proof
  strip_tac >>
  `(x < bls12381p /\ bls12381$fmul r r = t /\
    g1_in_subgroup (x,v,1)) ==>
   bls12381_g1_rep (x,v,1) (ECAffine x v)` by
    (strip_tac >> mp_tac (Q.INST
       [`x` |-> `x`, `a` |-> `s`, `t` |-> `t`, `r` |-> `r`,
        `v` |-> `v`] bls_finite_has_rep) >> asm_rewrite_tac[]) >>
  qpat_x_assum `t = _` kall_tac >> qpat_x_assum `r = _` kall_tac >>
  qpat_x_assum `v = _` kall_tac >>
  Cases_on `c = 1` >> Cases_on `i = 1` >>
  Cases_on `s = 0 /\ x = 0` >> Cases_on `x < bls12381p` >>
  Cases_on `bls12381$fmul r r = t` >>
  Cases_on `g1_in_subgroup (x,v,1)` >> fs[] >>
  metis_tac[bls12381_g1_zero_rep]
QED

Theorem bls_g1_decompress_has_rep:
  g1_decompress bs = SOME q ==> ?P. bls12381_g1_rep q P
Proof
  Cases_on `LENGTH bs = 48`
  >- (simp_tac std_ss
        [g1_decompress_def, LET_THM,
         ASSUME ``LENGTH (bs:word8 list) = 48``] >>
      qabbrev_tac `h = w2n (HD (bs:word8 list))` >>
      qabbrev_tac `c = (h DIV 128) MOD 2` >>
      qabbrev_tac `i = (h DIV 64) MOD 2` >>
      qabbrev_tac `s = (h DIV 32) MOD 2` >>
      qabbrev_tac `x = num_of_be_bytes
        ((n2w (h MOD 32):word8) :: TL bs)` >>
      qabbrev_tac `t = bls12381$fadd
        (bls12381$fmul x (bls12381$fmul x x)) bls12381b` >>
      qabbrev_tac `r = fsqrt t` >>
      qabbrev_tac `v =
        if (if r > (bls12381p - 1) DIV 2 then 1n else 0n) = s
        then r else bls12381$fsub 0 r` >>
      strip_tac >> `s < 2` by simp[Abbr`s`] >>
      mp_tac (Q.INST [`s` |-> `s`, `t` |-> `t`, `r` |-> `r`,
        `v` |-> `v`, `c` |-> `c`, `i` |-> `i`, `x` |-> `x`,
        `q` |-> `q`] bls_cases_have_rep) >>
      fs[Abbr`t`, Abbr`r`, Abbr`v`]) >>
  simp[g1_decompress_def]
QED

Theorem bls_g1_decompress_sound:
  g1_decompress bs = SOME q ==>
  ?P. bls12381_g1_rep q P /\ bls_g1_compressed_relation bs P
Proof
  metis_tac[bls_g1_decompress_has_rep, bls_g1_decompress_correct]
QED

Theorem bls_g1_decompress_reject_iff:
  g1_decompress bs = NONE <=> ~?P. bls_g1_compressed_relation bs P
Proof
  Cases_on `g1_decompress bs` >>
  fs[GSYM bls_g1_decompress_correct] >>
  metis_tac[bls_g1_decompress_has_rep]
QED

Theorem bls_compressed_point_subgroup:
  bls_g1_compressed_relation bs P ==>
  P IN bls12381_g1_subgroup.carrier
Proof
  Cases_on `P` >> simp[bls_g1_compressed_relation_def] >> strip_tac >>
  `Group bls12381_g1_subgroup` by
    metis_tac[subgroup_is_group, bls12381_g1_subgroup_is_subgroup] >>
  `bls12381_g1_subgroup.id = ECInfinity` by
    metis_tac[subgroup_id, bls12381_g1_subgroup_is_subgroup,
              bls12381_g1_group_def, sw_group_id] >>
  metis_tac[group_id_element]
QED

Theorem bls_compressed_finite_canonical:
  bls_g1_compressed_relation bs (ECAffine x y) ==>
  LENGTH bs = 48 /\ x < bls12381p /\ x < 2 ** 381 /\ y < bls12381p
Proof
  simp[bls_g1_compressed_relation_def] >> strip_tac >>
  fs[bls12381p_def] >> decide_tac
QED

Theorem bls_compressed_subgroup_check:
  sw_on_curve bls12381_base_field bls12381_g1_a bls12381_g1_b
    (ECAffine x y) ==>
  (g1_in_subgroup (x,y,1) <=> ECAffine x y IN bls12381_g1_subgroup.carrier)
Proof
  metis_tac[bls_affine_rep, bls12381_g1_in_subgroup_correct]
QED

(* Unique mathematical point for an encoding, not signer uniqueness or a
   cryptographic binding/collision-resistance assertion. *)
Theorem bls_compressed_relation_unique:
  bls_g1_compressed_relation bs P /\ bls_g1_compressed_relation bs Q ==>
  P = Q
Proof
  metis_tac[bls_g1_decompress_correct, bls12381_g1_rep_unique,
            optionTheory.SOME_11]
QED
