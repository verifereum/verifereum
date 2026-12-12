(* Refine BLS12-381 list polynomial division, interpreting descending lists
   by reversal and chopping leading zeros. fp12_bls_divmod_refinement bridges
   the executable division to polynomial operations.
   fp12_bls_div_mod_via_desc_equation proves dividend = quotient * divisor
   + remainder for canonical coefficients and nonzero chopped divisor;
   the remainder has smaller degree, or is zero for a constant divisor. *)

Theory cryptoDegree12Division
Ancestors
  cryptoDegree12Arithmetic bls12381FieldCorrectness cryptoField
  cryptoDegree12Field
  polynomial polyWeak polyRing polyMonic polyDivision
  fieldInstances field ring arithmetic list rich_list namedPrimes

(* Descending executable lists may retain leading zero coefficients.  Their
   mathematical interpretation is therefore chopped after reversal. *)
Definition fp12_bls_desc_def:
  fp12_bls_desc xs = poly_chop (GF bls12381_p) (REVERSE xs)
End

Theorem fp12_division_bls_ring[local]:
  Ring (GF bls12381_p)
Proof
  simp[GF_ring, bls12381_p_def]
QED

Theorem fp12_division_bls_field[local]:
  Field (GF bls12381_p)
Proof
  simp[GF_field, bls12381_p_prime]
QED

Theorem fp12_weak_add_snoc[local]:
  !xs ys x y. LENGTH xs = LENGTH ys ==>
  weak_add r (SNOC x xs) (SNOC y ys) =
    SNOC (r.sum.op x y) (weak_add r xs ys)
Proof
  Induct >> Cases_on `ys` >>
  asm_simp_tac arith_ss[LENGTH, weak_add_def, SNOC]
QED

Theorem fp12_weak_add_reverse[local]:
  !xs ys. LENGTH xs = LENGTH ys ==>
  REVERSE (weak_add r xs ys) = weak_add r (REVERSE xs) (REVERSE ys)
Proof
  Induct >> Cases_on `ys` >>
  asm_simp_tac arith_ss[LENGTH, weak_add_def, REVERSE_SNOC_DEF,
    fp12_weak_add_snoc, LENGTH_REVERSE]
QED

Theorem fp12_bls_desc_poly:
  EVERY (\c. c < bls12381_p) xs ==>
  Poly (GF bls12381_p) (fp12_bls_desc xs)
Proof
  REWRITE_TAC[fp12_bls_desc_def] >> strip_tac >>
  irule poly_chop_weak_poly >> fs[weak_def_alt, GF_eval, EVERY_MEM]
QED

Theorem fp12_bls_desc_zero:
  fp12_bls_desc [] = [] /\
  !xs. fp12_bls_desc (0::xs) = fp12_bls_desc xs
Proof
  simp[fp12_bls_desc_def, GSYM SNOC_APPEND, fp12_chop_snoc_zero]
QED

Theorem fp12_bls_fsub_scalar[local]:
  x < bls12381_p /\ y < bls12381_p ==>
  bls12381$fsub x y =
    (GF bls12381_p).sum.op x ((GF bls12381_p).sum.inv y)
Proof
  metis_tac[bls12381_moduli, bls12381_fields, bls12381_fsub_field]
QED

Theorem fp12_bls_fsub_bound[local]:
  x < bls12381_p /\ y < bls12381_p ==>
  bls12381$fsub x y < bls12381_p
Proof
  metis_tac[bls12381_moduli, bls12381_fsub_closed]
QED

Theorem fp12_bls_scale_bound:
  !xs c. EVERY (\x. x < bls12381_p) (bls12381$poly_scale c xs)
Proof
  Induct >> simp[bls12381Theory.poly_scale_def,
    REWRITE_RULE[bls12381_moduli] bls12381_fmul_closed]
QED

Theorem fp12_bls_sub_desc_bound:
  !xs ys. LENGTH xs = LENGTH ys /\
  EVERY (\c. c < bls12381_p) xs /\ EVERY (\c. c < bls12381_p) ys ==>
  EVERY (\c. c < bls12381_p) (bls12381$poly_sub_desc xs ys)
Proof
  Induct >> Cases_on `ys` >>
  simp[bls12381Theory.poly_sub_desc_def, fp12_bls_fsub_bound]
QED

Theorem fp12_bls_sub_desc_weak:
  !xs ys. LENGTH xs = LENGTH ys /\
  EVERY (\c. c < bls12381_p) xs /\ EVERY (\c. c < bls12381_p) ys ==>
  bls12381$poly_sub_desc xs ys =
    weak_add (GF bls12381_p) xs (weak_neg (GF bls12381_p) ys)
Proof
  Induct >> Cases_on `ys` >>
  simp[bls12381Theory.poly_sub_desc_def, weak_add_def, weak_neg_def,
    fp12_bls_fsub_scalar]
QED

Theorem fp12_bls_fdiv_bound:
  bls12381$fdiv x y < bls12381_p
Proof
  simp[bls12381Theory.fdiv_def,
    REWRITE_RULE[bls12381_moduli] bls12381_fmul_closed]
QED

Theorem fp12_bls_fdiv_cancel:
  x < bls12381_p /\ 0 < y /\ y < bls12381_p ==>
  bls12381$fmul (bls12381$fdiv x y) y = x
Proof
  strip_tac >>
  `((y * bls12381$finv y) MOD bls12381_p) = 1` by
    metis_tac[REWRITE_RULE[bls12381_moduli] bls12381_finv_product] >>
  simp[bls12381Theory.fdiv_def, bls12381Theory.fmul_def,
    bls12381_moduli, crypto_mod_mul_lreduce] >>
  metis_tac[crypto_mod_mul_rreduce, MULT_ASSOC, MULT_COMM, LESS_MOD,
    MULT_RIGHT_1]
QED

Theorem fp12_bls_divmod_prefix:
  !xs ys acc. ys <> [] ==> !prefix.
  bls12381$poly_divmod_aux_desc xs ys (prefix ++ acc) =
    (FST (bls12381$poly_divmod_aux_desc xs ys acc),
     prefix ++ SND (bls12381$poly_divmod_aux_desc xs ys acc))
Proof
  ho_match_mp_tac bls12381Theory.poly_divmod_aux_desc_ind >>
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
  ONCE_REWRITE_TAC[bls12381Theory.poly_divmod_aux_desc_def] >>
  Cases_on `xs` >> Cases_on `ys` >> fs[] >>
  simp_tac std_ss[LET_THM] >> IF_CASES_TAC >> fs[] >>
  qpat_x_assum
    `!prefix:num list.
       bls12381$poly_divmod_aux_desc _ _ (prefix ++ _) = _`
    (qspec_then `prefix` mp_tac) >>
  simp[APPEND_ASSOC]
QED

Theorem fp12_bls_divmod_acc:
  !xs ys acc. ys <> [] ==>
  bls12381$poly_divmod_aux_desc xs ys acc =
    (FST (bls12381$poly_divmod_aux_desc xs ys []),
     acc ++ SND (bls12381$poly_divmod_aux_desc xs ys []))
Proof
  metis_tac[fp12_bls_divmod_prefix, APPEND_NIL]
QED

(* The quotient has exactly one coefficient per loop iteration, including
   zero coefficients.  No normalization is permissible inside this loop. *)
Theorem fp12_bls_divmod_lengths:
  !xs ys acc. ys <> [] ==>
  LENGTH (FST (bls12381$poly_divmod_aux_desc xs ys acc)) =
    MIN (LENGTH xs) (LENGTH ys - 1) /\
  LENGTH (SND (bls12381$poly_divmod_aux_desc xs ys acc)) =
    LENGTH acc + (LENGTH xs + 1 - LENGTH ys)
Proof
  ho_match_mp_tac bls12381Theory.poly_divmod_aux_desc_ind >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  ONCE_REWRITE_TAC[bls12381Theory.poly_divmod_aux_desc_def] >>
  Cases_on `xs` >> Cases_on `ys` >> fs[MIN_DEF] >>
  simp_tac std_ss[LET_THM] >> IF_CASES_TAC >> fs[] >>
  `LENGTH (bls12381$poly_sub_desc t
     (bls12381$poly_scale (bls12381$fdiv h h')
       (t' ++ REPLICATE (LENGTH t - LENGTH t') 0))) = LENGTH t` by
   (irule bls12381Theory.poly_sub_desc_length_eq >>
    simp[bls12381Theory.poly_scale_length] >> decide_tac) >>
  fs[] >> rw[MIN_DEF] >> decide_tac
QED

Theorem fp12_bls_desc_sub:
  LENGTH xs = LENGTH ys /\
  EVERY (\c. c < bls12381_p) xs /\ EVERY (\c. c < bls12381_p) ys ==>
  fp12_bls_desc (bls12381$poly_sub_desc xs ys) =
    poly_sub (GF bls12381_p) (fp12_bls_desc xs) (fp12_bls_desc ys)
Proof
  strip_tac >>
  asm_simp_tac std_ss[fp12_bls_sub_desc_weak, fp12_bls_desc_def,
    fp12_weak_add_reverse, weak_neg_length, weak_neg_map,
    GSYM MAP_REVERSE] >>
  asm_simp_tac std_ss[fp12_weak_add_reverse, LENGTH_MAP,
    GSYM MAP_REVERSE] >>
  irule (REWRITE_RULE[weak_neg_map] (GSYM fp12_chop_sub)) >>
  fs[fp12_division_bls_ring, EVERY_MEM]
QED

Theorem fp12_bls_desc_scale:
  c < bls12381_p /\ EVERY (\x. x < bls12381_p) xs ==>
  fp12_bls_desc (bls12381$poly_scale c xs) =
    poly_cmult (GF bls12381_p) c (fp12_bls_desc xs)
Proof
  strip_tac >>
  REWRITE_TAC[fp12_bls_desc_def, fp12_bls_list_scale, weak_cmult_map,
    GSYM MAP_REVERSE, poly_cmult_def] >>
  `Weak (GF bls12381_p) (REVERSE xs)` by
    fs[weak_def_alt, GF_eval, EVERY_MEM] >>
  metis_tac[poly_chop_cmult, fp12_division_bls_ring, GF_eval,
    weak_cmult_map]
QED

Theorem fp12_bls_step_closed:
  LENGTH ys <= LENGTH xs ==>
  LENGTH (bls12381$poly_sub_desc xs
    (bls12381$poly_scale c
      (ys ++ REPLICATE (LENGTH xs - LENGTH ys) 0))) = LENGTH xs /\
  (EVERY (\x. x < bls12381_p) xs ==>
   EVERY (\x. x < bls12381_p)
    (bls12381$poly_sub_desc xs
      (bls12381$poly_scale c
        (ys ++ REPLICATE (LENGTH xs - LENGTH ys) 0))))
Proof
  strip_tac >>
  `LENGTH (bls12381$poly_scale c
    (ys ++ REPLICATE (LENGTH xs - LENGTH ys) 0)) = LENGTH xs` by
   (simp[bls12381Theory.poly_scale_length] >> decide_tac) >>
  metis_tac[bls12381Theory.poly_sub_desc_length_eq,
    fp12_bls_scale_bound, fp12_bls_sub_desc_bound]
QED

Theorem fp12_chop_zero_cons[local]:
  !xs. poly_chop (GF p) (0::xs) =
    poly_shift (GF p) (poly_chop (GF p) xs) 1
Proof
  Cases
  >- simp[poly_shift_def, poly_chop_def, zero_poly_def, GF_eval] >>
  metis_tac[poly_chop_shift, poly_shift_1_cons, GF_zero]
QED

Theorem fp12_bls_divmod_closed:
  !xs ys acc. ys <> [] /\
  EVERY (\c. c < bls12381_p) xs /\
  EVERY (\c. c < bls12381_p) ys /\
  EVERY (\c. c < bls12381_p) acc ==>
  EVERY (\c. c < bls12381_p)
    (FST (bls12381$poly_divmod_aux_desc xs ys acc)) /\
  EVERY (\c. c < bls12381_p)
    (SND (bls12381$poly_divmod_aux_desc xs ys acc))
Proof
  ho_match_mp_tac bls12381Theory.poly_divmod_aux_desc_ind >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  ONCE_REWRITE_TAC[bls12381Theory.poly_divmod_aux_desc_def] >>
  Cases_on `xs` >> Cases_on `ys` >> fs[] >>
  simp_tac std_ss[LET_THM] >> IF_CASES_TAC >> fs[] >>
  `LENGTH t' <= LENGTH t` by decide_tac >>
  `EVERY (\x. x < bls12381_p)
    (bls12381$poly_sub_desc t
      (bls12381$poly_scale (bls12381$fdiv h h')
        (t' ++ REPLICATE (LENGTH t - LENGTH t') 0)))` by
    metis_tac[fp12_bls_step_closed] >>
  fs[EVERY_APPEND, fp12_bls_fdiv_bound]
QED

Theorem fp12_chop_left_zeros[local]:
  !n xs. poly_chop (GF p) (REPLICATE n 0 ++ xs) =
    poly_shift (GF p) (poly_chop (GF p) xs) n
Proof
  Induct >> simp[fp12_chop_zero_cons, poly_shift_0, poly_shift_SUC]
QED

Theorem fp12_bls_desc_padding:
  fp12_bls_desc (xs ++ REPLICATE n 0) =
    poly_shift (GF bls12381_p) (fp12_bls_desc xs) n
Proof
  simp[fp12_bls_desc_def, REVERSE_APPEND, REVERSE_REPLICATE,
    fp12_chop_left_zeros]
QED

Theorem fp12_bls_desc_cons:
  EVERY (\x. x < bls12381_p) xs /\ c < bls12381_p ==>
  fp12_bls_desc (c::xs) =
    poly_add (GF bls12381_p) (fp12_bls_desc xs)
      (poly_shift (GF bls12381_p) (poly_chop (GF bls12381_p) [c])
        (LENGTH xs))
Proof
  strip_tac >>
  `Weak (GF bls12381_p) (REVERSE xs)` by
    fs[weak_def_alt, GF_eval, EVERY_MEM] >>
  Cases_on `c = 0`
  >- simp[fp12_bls_desc_zero, GSYM GF_zero, poly_shift_of_zero,
    poly_chop_const_zero, poly_add_rzero, fp12_bls_desc_poly,
    fp12_division_bls_ring] >>
  `poly_chop (GF bls12381_p) (SNOC c (REVERSE xs)) =
    SNOC c (REVERSE xs)` by
   (REWRITE_TAC[poly_chop_eq] >> simp[poly_lead_def, GF_eval]) >>
  `SNOC c (REVERSE xs) =
    poly_add (GF bls12381_p) (REVERSE xs)
      (poly_shift (GF bls12381_p) [c] (LENGTH xs))` by
    metis_tac[weak_snoc_eq_add_shift, fp12_division_bls_ring, GF_eval,
      LENGTH_REVERSE] >>
  REWRITE_TAC[fp12_bls_desc_def, REVERSE_SNOC_DEF] >>
  ONCE_REWRITE_TAC[ASSUME
    ``poly_chop (GF bls12381_p) (SNOC c (REVERSE xs)) =
      SNOC c (REVERSE xs)``] >>
  ONCE_REWRITE_TAC[ASSUME
    ``SNOC c (REVERSE xs) =
      poly_add (GF bls12381_p) (REVERSE xs)
        (poly_shift (GF bls12381_p) [c] (LENGTH xs))``] >>
  asm_simp_tac std_ss[poly_chop_const_nonzero, GF_eval] >>
  irule poly_add_weak_right >>
  simp[fp12_division_bls_ring, poly_shift_weak, weak_const, GF_eval]
QED

(* A real loop iteration cancels its top coefficient, but does not chop the
   remaining list: its length supplies the exponent of the next quotient
   coefficient. *)
Theorem fp12_bls_division_step:
  LENGTH ys <= LENGTH xs /\
  EVERY (\a. a < bls12381_p) (x::xs) /\
  EVERY (\a. a < bls12381_p) (y::ys) /\ 0 < y ==>
  fp12_bls_desc
    (bls12381$poly_sub_desc xs
      (bls12381$poly_scale (bls12381$fdiv x y)
        (ys ++ REPLICATE (LENGTH xs - LENGTH ys) 0))) =
  poly_sub (GF bls12381_p) (fp12_bls_desc (x::xs))
    (poly_cmult (GF bls12381_p) (bls12381$fdiv x y)
      (poly_shift (GF bls12381_p) (fp12_bls_desc (y::ys))
        (LENGTH xs - LENGTH ys)))
Proof
  strip_tac >>
  qabbrev_tac `c = bls12381$fdiv x y` >>
  qabbrev_tac `k = LENGTH xs - LENGTH ys` >>
  `c < bls12381_p /\ bls12381$fmul c y = x` by
   (fs[Abbr`c`] >>
    metis_tac[fp12_bls_fdiv_bound, fp12_bls_fdiv_cancel, EVERY_DEF]) >>
  `EVERY (\a. a < bls12381_p)
    ((y::ys) ++ REPLICATE k 0)` by
    fs[EVERY_APPEND, EVERY_REPLICATE, bls12381_p_def] >>
  `LENGTH (x::xs) =
    LENGTH (bls12381$poly_scale c ((y::ys) ++ REPLICATE k 0))` by
   (simp[bls12381Theory.poly_scale_length, Abbr`k`] >> decide_tac) >>
  `fp12_bls_desc
    (bls12381$poly_scale c ((y::ys) ++ REPLICATE k 0)) =
    poly_cmult (GF bls12381_p) c
      (poly_shift (GF bls12381_p) (fp12_bls_desc (y::ys)) k)` by
    metis_tac[fp12_bls_desc_scale, fp12_bls_desc_padding] >>
  `fp12_bls_desc
    (bls12381$poly_sub_desc (x::xs)
      (bls12381$poly_scale c ((y::ys) ++ REPLICATE k 0))) =
    poly_sub (GF bls12381_p) (fp12_bls_desc (x::xs))
      (fp12_bls_desc
        (bls12381$poly_scale c ((y::ys) ++ REPLICATE k 0)))` by
    metis_tac[fp12_bls_desc_sub, fp12_bls_scale_bound] >>
  `bls12381$poly_sub_desc (x::xs)
    (bls12381$poly_scale c ((y::ys) ++ REPLICATE k 0)) =
    0::bls12381$poly_sub_desc xs
      (bls12381$poly_scale c (ys ++ REPLICATE k 0))` by
    simp[bls12381Theory.poly_sub_desc_def,
      bls12381Theory.poly_scale_def, bls12381Theory.fsub_def] >>
  metis_tac[fp12_bls_desc_zero]
QED

Theorem fp12_bls_shift_const_mult[local]:
  Poly (GF bls12381_p) p /\ c < bls12381_p ==>
  poly_mult (GF bls12381_p)
    (poly_shift (GF bls12381_p) (poly_chop (GF bls12381_p) [c]) k) p =
  poly_cmult (GF bls12381_p) c (poly_shift (GF bls12381_p) p k)
Proof
  strip_tac >>
  `Poly (GF bls12381_p) (poly_chop (GF bls12381_p) [c])` by
   (irule poly_chop_weak_poly >> simp[weak_def_alt, GF_eval]) >>
  `poly_mult (GF bls12381_p) (poly_chop (GF bls12381_p) [c]) p =
    poly_cmult (GF bls12381_p) c p` by
    metis_tac[poly_mult_const, poly_mult_lconst,
      fp12_division_bls_ring, GF_eval] >>
  metis_tac[poly_mult_shift_comm, poly_cmult_shift,
    fp12_division_bls_ring, GF_eval]
QED

Theorem fp12_bls_desc_cons_mult:
  EVERY (\x. x < bls12381_p) xs /\
  EVERY (\x. x < bls12381_p) ys /\ c < bls12381_p ==>
  poly_mult (GF bls12381_p) (fp12_bls_desc (c::xs))
    (fp12_bls_desc ys) =
  poly_add (GF bls12381_p)
    (poly_mult (GF bls12381_p) (fp12_bls_desc xs) (fp12_bls_desc ys))
    (poly_cmult (GF bls12381_p) c
      (poly_shift (GF bls12381_p) (fp12_bls_desc ys) (LENGTH xs)))
Proof
  strip_tac >>
  `Poly (GF bls12381_p) (fp12_bls_desc xs) /\
   Poly (GF bls12381_p) (fp12_bls_desc ys) /\
   Poly (GF bls12381_p) (poly_chop (GF bls12381_p) [c])` by
    simp[fp12_bls_desc_poly, poly_chop_weak_poly, weak_def_alt,
      GF_eval] >>
  asm_simp_tac std_ss[fp12_bls_desc_cons, poly_mult_ladd,
    poly_shift_poly, fp12_division_bls_ring, fp12_bls_shift_const_mult]
QED

Theorem fp12_bls_divmod_cons[local]:
  LENGTH ys <= LENGTH xs ==>
  bls12381$poly_divmod_aux_desc (x::xs) (y::ys) [] =
  (FST (bls12381$poly_divmod_aux_desc
     (bls12381$poly_sub_desc xs
       (bls12381$poly_scale (bls12381$fdiv x y)
         (ys ++ REPLICATE (LENGTH xs - LENGTH ys) 0))) (y::ys) []),
   bls12381$fdiv x y ::
     SND (bls12381$poly_divmod_aux_desc
       (bls12381$poly_sub_desc xs
         (bls12381$poly_scale (bls12381$fdiv x y)
           (ys ++ REPLICATE (LENGTH xs - LENGTH ys) 0))) (y::ys) []))
Proof
  strip_tac >>
  CONV_TAC
    (LAND_CONV (REWR_CONV bls12381Theory.poly_divmod_aux_desc_def)) >>
  asm_simp_tac arith_ss[LET_THM, APPEND] >>
  mp_tac (Q.SPECL
    [`bls12381$poly_sub_desc xs
      (bls12381$poly_scale (bls12381$fdiv x y)
        (ys ++ REPLICATE (LENGTH xs - LENGTH ys) 0))`,
     `y::ys`, `[bls12381$fdiv x y]`] fp12_bls_divmod_acc) >>
  simp[]
QED

Theorem fp12_poly_division_reassemble[local]:
  Ring r /\ Poly r p /\ Poly r a /\ Poly r b /\ Poly r t /\
  poly_add r a b = poly_sub r p t ==>
  p = poly_add r (poly_add r a t) b
Proof
  strip_tac >>
  `poly_add r a t = poly_add r t a` by metis_tac[poly_add_comm] >>
  `p = poly_add r t (poly_add r a b)` by
    metis_tac[poly_sub_eq_add, poly_add_poly] >>
  metis_tac[poly_add_assoc]
QED

Theorem fp12_bls_divmod_identity:
  !xs ys.
  EVERY (\c. c < bls12381_p) xs /\
  EVERY (\c. c < bls12381_p) ys /\ ys <> [] /\ HD ys <> 0 ==>
  fp12_bls_desc xs =
  poly_add (GF bls12381_p)
    (poly_mult (GF bls12381_p)
      (fp12_bls_desc
        (SND (bls12381$poly_divmod_aux_desc xs ys [])))
      (fp12_bls_desc ys))
    (fp12_bls_desc
      (FST (bls12381$poly_divmod_aux_desc xs ys [])))
Proof
  gen_tac >> completeInduct_on `LENGTH xs` >> rpt strip_tac >>
  Cases_on `xs`
  >- (ONCE_REWRITE_TAC[bls12381Theory.poly_divmod_aux_desc_def] >>
      simp[fp12_bls_desc_zero, fp12_division_bls_ring,
        fp12_bls_desc_poly] >>
      simp[poly_mult_def, weak_mult_def]) >>
  Cases_on `ys` >> fs[] >>
  (* Fix the dividend/divisor roles before referring to their heads/tails. *)
  rename1
    `bls12381$poly_divmod_aux_desc (h::t) (h'::t') []` >>
  Cases_on `LENGTH t < LENGTH t'`
  >- (qpat_x_assum `!m. _` kall_tac >>
      ONCE_REWRITE_TAC[bls12381Theory.poly_divmod_aux_desc_def] >>
      asm_simp_tac arith_ss[LET_THM] >>
      asm_simp_tac arith_ss[list_case_def, pairTheory.FST,
        pairTheory.SND] >>
      asm_simp_tac std_ss[fp12_bls_desc_zero,
        REWRITE_RULE[poly_zero] poly_mult_lzero,
        REWRITE_RULE[poly_zero] poly_add_lzero,
        fp12_bls_desc_poly, EVERY_DEF]) >>
  qpat_x_assum `!m. _` (fn ih =>
    `LENGTH t' <= LENGTH t /\ 0 < h'` by decide_tac >>
    qabbrev_tac `c = bls12381$fdiv h h'` >>
    qabbrev_tac `q = bls12381$poly_sub_desc t
      (bls12381$poly_scale c
        (t' ++ REPLICATE (LENGTH t - LENGTH t') 0))` >>
    `LENGTH q = LENGTH t /\ EVERY (\x. x < bls12381_p) q` by
     (fs[Abbr`q`] >> metis_tac[fp12_bls_step_closed]) >>
    mp_tac (Q.SPEC `LENGTH (t:num list)` ih) >> simp[] >>
    disch_then (qspec_then `q` mp_tac) >> simp[] >>
    disch_then (qspec_then `h'::t'` mp_tac) >> simp[] >>
    disch_tac) >>
  qabbrev_tac
    `qr = SND (bls12381$poly_divmod_aux_desc q (h'::t') [])` >>
  qabbrev_tac
    `rr = FST (bls12381$poly_divmod_aux_desc q (h'::t') [])` >>
  mp_tac (Q.SPECL [`q:num list`, `h'::t'`, `[]`]
    fp12_bls_divmod_closed) >>
  asm_simp_tac std_ss[EVERY_DEF, NOT_CONS_NIL] >> strip_tac >>
  mp_tac (Q.SPECL [`q:num list`, `h'::t'`, `[]`]
    fp12_bls_divmod_lengths) >>
  asm_simp_tac arith_ss[LENGTH] >> strip_tac >>
  mp_tac (Q.INST
    [`x` |-> `h:num`, `xs` |-> `t:num list`,
     `y` |-> `h':num`, `ys` |-> `t':num list`]
    fp12_bls_divmod_cons) >>
  asm_simp_tac std_ss[] >> disch_tac >>
  asm_simp_tac std_ss[pairTheory.FST, pairTheory.SND] >>
  `c < bls12381_p` by simp[Abbr`c`, fp12_bls_fdiv_bound] >>
  fs[NOT_CONS_NIL] >>
  mp_tac (Q.INST
    [`x` |-> `h:num`, `xs` |-> `t:num list`,
     `y` |-> `h':num`, `ys` |-> `t':num list`]
    fp12_bls_division_step) >>
  asm_simp_tac std_ss[EVERY_DEF] >> disch_tac >>
  asm_simp_tac std_ss[fp12_bls_desc_cons_mult, EVERY_DEF] >>
  `LENGTH t + 1 - SUC (LENGTH t') =
    LENGTH t - LENGTH t'` by decide_tac >>
  asm_simp_tac std_ss[] >>
  irule fp12_poly_division_reassemble >>
  asm_simp_tac std_ss[fp12_division_bls_ring, fp12_bls_desc_poly,
    poly_mult_poly, poly_cmult_poly, poly_shift_poly, GF_eval,
    EVERY_DEF]
QED

(* The returned quotient preserves the old accumulator as an exact list
   prefix.  Only the suffix is the quotient of the current dividend; its
   fixed length retains every zero quotient coefficient. *)
Theorem fp12_bls_divmod_accumulator:
  EVERY (\c. c < bls12381_p) xs /\
  EVERY (\c. c < bls12381_p) ys /\
  EVERY (\c. c < bls12381_p) acc /\
  ys <> [] /\ HD ys <> 0 /\
  bls12381$poly_divmod_aux_desc xs ys acc = (r,q) ==>
  ?qs.
    q = acc ++ qs /\
    LENGTH qs = LENGTH xs + 1 - LENGTH ys /\
    LENGTH r = MIN (LENGTH xs) (LENGTH ys - 1) /\
    EVERY (\c. c < bls12381_p) qs /\
    EVERY (\c. c < bls12381_p) r /\
    fp12_bls_desc xs =
      poly_add (GF bls12381_p)
        (poly_mult (GF bls12381_p)
          (fp12_bls_desc qs) (fp12_bls_desc ys))
        (fp12_bls_desc r)
Proof
  strip_tac >>
  qexists_tac `SND (bls12381$poly_divmod_aux_desc xs ys [])` >>
  `r = FST (bls12381$poly_divmod_aux_desc xs ys []) /\
   q = acc ++ SND (bls12381$poly_divmod_aux_desc xs ys [])` by
    metis_tac[fp12_bls_divmod_acc, pairTheory.PAIR_EQ] >>
  mp_tac (Q.SPECL [`xs:num list`, `ys:num list`, `[]`]
    fp12_bls_divmod_lengths) >>
  mp_tac (Q.SPECL [`xs:num list`, `ys:num list`, `[]`]
    fp12_bls_divmod_closed) >>
  asm_simp_tac arith_ss[EVERY_DEF, LENGTH, fp12_bls_divmod_identity]
QED

Theorem fp12_bls_desc_normal:
  ys <> [] /\ HD ys <> 0 ==> fp12_bls_desc ys = REVERSE ys
Proof
  strip_tac >>
  REWRITE_TAC[fp12_bls_desc_def, poly_chop_eq] >>
  simp[poly_lead_alt, poly_zero, GF_eval, LAST_REVERSE]
QED

Theorem fp12_bls_desc_degree_bound:
  poly_deg (GF bls12381_p) (fp12_bls_desc xs) <= LENGTH xs - 1
Proof
  `LENGTH (fp12_bls_desc xs) <= LENGTH xs` by
   (REWRITE_TAC[fp12_bls_desc_def] >>
    mp_tac (Q.INST [`r` |-> `GF bls12381_p`]
      (Q.ISPEC `REVERSE (xs:num list)` poly_chop_length)) >>
    simp[]) >>
  Cases_on `fp12_bls_desc xs = []` >>
  fs[poly_deg_def] >> decide_tac
QED

Theorem fp12_bls_desc_degree:
  ys <> [] /\ HD ys <> 0 ==>
  poly_deg (GF bls12381_p) (fp12_bls_desc ys) = LENGTH ys - 1
Proof
  strip_tac >>
  asm_simp_tac std_ss[fp12_bls_desc_normal, poly_deg_def,
    LENGTH_REVERSE, REVERSE_EQ_NIL] >>
  decide_tac
QED

(* HOL assigns degree zero to the zero polynomial.  Constant divisors
   therefore require an explicitly zero remainder, not a negative degree. *)
Theorem fp12_bls_remainder_degree:
  LENGTH rs < LENGTH ys /\ ys <> [] /\ HD ys <> 0 ==>
  if 0 < poly_deg (GF bls12381_p) (fp12_bls_desc ys) then
    poly_deg (GF bls12381_p) (fp12_bls_desc rs) <
      poly_deg (GF bls12381_p) (fp12_bls_desc ys)
  else fp12_bls_desc rs = []
Proof
  strip_tac >>
  `0 < LENGTH ys` by (Cases_on `ys` >> fs[]) >>
  `poly_deg (GF bls12381_p) (fp12_bls_desc ys) =
    LENGTH ys - 1` by metis_tac[fp12_bls_desc_degree] >>
  Cases_on `1 < LENGTH ys`
  >- (asm_simp_tac arith_ss[] >>
      mp_tac (Q.INST [`xs` |-> `rs:num list`]
        fp12_bls_desc_degree_bound) >>
      decide_tac) >>
  `LENGTH ys = 1` by decide_tac >>
  `rs = []` by (Cases_on `rs` >> fs[]) >>
  simp[fp12_bls_desc_def]
QED

Theorem fp12_poly_div_mod_all_eqn:
  Ring r /\ Poly r p /\ Poly r q /\ Unit r (poly_lead r q) /\
  Poly r s /\ Poly r t /\
  p = poly_add r (poly_mult r s q) t /\
  (if 0 < poly_deg r q then poly_deg r t < poly_deg r q else t = []) ==>
  poly_div r p q = s /\ poly_mod r p q = t
Proof
  strip_tac >> Cases_on `0 < poly_deg r q`
  >- metis_tac[poly_div_mod_eqn] >>
  `poly_deg r q = 0 /\ t = []` by (fs[] >> decide_tac) >>
  `poly_mod r p q = []` by metis_tac[poly_mod_by_const, poly_zero] >>
  `Poly r (poly_div r p q)` by metis_tac[poly_div_poly] >>
  `p = poly_mult r (poly_div r p q) q /\
   p = poly_mult r s q` by
    metis_tac[poly_division_all, poly_add_rzero, poly_mult_poly,
      poly_zero] >>
  metis_tac[poly_ulead_mult_rcancel]
QED

Theorem fp12_bls_desc_unit_lead:
  EVERY (\c. c < bls12381_p) ys /\ ys <> [] /\ HD ys <> 0 ==>
  Unit (GF bls12381_p) (poly_lead (GF bls12381_p) (fp12_bls_desc ys))
Proof
  strip_tac >>
  `HD ys < bls12381_p` by (Cases_on `ys` >> fs[]) >>
  `poly_lead (GF bls12381_p) (fp12_bls_desc ys) = HD ys` by
    asm_simp_tac std_ss[fp12_bls_desc_normal, poly_lead_alt,
      poly_zero, LAST_REVERSE, REVERSE_EQ_NIL] >>
  metis_tac[field_nonzero_unit, field_nonzero_eq,
    fp12_division_bls_field, GF_eval]
QED

Theorem fp12_bls_normalized_inputs:
  EVERY (\c. c < bls12381_p) xs /\
  EVERY (\c. c < bls12381_p) ys /\
  poly_chop (GF bls12381_p) ys <> [] ==>
  EVERY (\c. c < bls12381_p)
    (REVERSE (bls12381$poly_normalize_asc xs)) /\
  EVERY (\c. c < bls12381_p)
    (REVERSE (bls12381$poly_normalize_asc ys)) /\
  REVERSE (bls12381$poly_normalize_asc ys) <> [] /\
  HD (REVERSE (bls12381$poly_normalize_asc ys)) <> 0 /\
  fp12_bls_desc (REVERSE (bls12381$poly_normalize_asc xs)) =
    poly_chop (GF bls12381_p) xs /\
  fp12_bls_desc (REVERSE (bls12381$poly_normalize_asc ys)) =
    poly_chop (GF bls12381_p) ys
Proof
  REWRITE_TAC[Q.INST [`p` |-> `bls12381_p`]
    fp12_bls_normalize_asc] >>
  strip_tac >>
  `Weak (GF bls12381_p) xs /\ Weak (GF bls12381_p) ys` by
    fs[weak_def_alt, GF_eval] >>
  `Weak (GF bls12381_p) (poly_chop (GF bls12381_p) xs) /\
   Weak (GF bls12381_p) (poly_chop (GF bls12381_p) ys)` by
    metis_tac[poly_chop_weak] >>
  asm_simp_tac std_ss[fp12_bls_desc_def, REVERSE_REVERSE,
    poly_chop_chop, REVERSE_EQ_NIL, HD_REVERSE] >>
  `LAST (poly_chop (GF bls12381_p) ys) <> 0` by
    metis_tac[poly_chop_of_last_nonzero, GF_zero] >>
  fs[weak_def_alt, GF_eval, EVERY_MEM]
QED

Theorem fp12_bls_divmod_degree:
  ys <> [] /\ HD ys <> 0 ==>
  if 0 < poly_deg (GF bls12381_p) (fp12_bls_desc ys) then
    poly_deg (GF bls12381_p)
      (fp12_bls_desc
        (FST (bls12381$poly_divmod_aux_desc xs ys acc))) <
      poly_deg (GF bls12381_p) (fp12_bls_desc ys)
  else
    fp12_bls_desc
      (FST (bls12381$poly_divmod_aux_desc xs ys acc)) = []
Proof
  metis_tac[fp12_bls_remainder_degree,
    bls12381Theory.poly_divmod_aux_desc_length]
QED

Theorem fp12_bls_divmod_refinement:
  EVERY (\c. c < bls12381_p) xs /\
  EVERY (\c. c < bls12381_p) ys /\ ys <> [] /\ HD ys <> 0 ==>
  fp12_bls_desc (SND (bls12381$poly_divmod_aux_desc xs ys [])) =
    poly_div (GF bls12381_p) (fp12_bls_desc xs) (fp12_bls_desc ys) /\
  fp12_bls_desc (FST (bls12381$poly_divmod_aux_desc xs ys [])) =
    poly_mod (GF bls12381_p) (fp12_bls_desc xs) (fp12_bls_desc ys)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`xs:num list`, `ys:num list`, `[]`]
    fp12_bls_divmod_closed) >>
  asm_simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  qsuff_tac
    `poly_div (GF bls12381_p) (fp12_bls_desc xs) (fp12_bls_desc ys) =
       fp12_bls_desc (SND (bls12381$poly_divmod_aux_desc xs ys [])) /\
     poly_mod (GF bls12381_p) (fp12_bls_desc xs) (fp12_bls_desc ys) =
       fp12_bls_desc (FST (bls12381$poly_divmod_aux_desc xs ys []))`
  >- metis_tac[] >>
  irule fp12_poly_div_mod_all_eqn >>
  asm_simp_tac std_ss[fp12_division_bls_ring, fp12_bls_desc_poly,
    fp12_bls_desc_unit_lead] >>
  metis_tac[fp12_bls_divmod_identity, fp12_bls_divmod_degree]
QED

Theorem fp12_bls_div_mod_desc:
  EVERY (\c. c < bls12381_p) xs /\
  EVERY (\c. c < bls12381_p) ys /\ ys <> [] /\ HD ys <> 0 ==>
  EVERY (\c. c < bls12381_p) (bls12381$poly_div_desc xs ys) /\
  EVERY (\c. c < bls12381_p) (bls12381$poly_mod_desc xs ys) /\
  fp12_bls_desc (bls12381$poly_div_desc xs ys) =
    poly_div (GF bls12381_p) (fp12_bls_desc xs) (fp12_bls_desc ys) /\
  fp12_bls_desc (bls12381$poly_mod_desc xs ys) =
    poly_mod (GF bls12381_p) (fp12_bls_desc xs) (fp12_bls_desc ys)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`xs:num list`, `ys:num list`, `[]`]
    fp12_bls_divmod_closed) >>
  mp_tac (Q.INST [`xs` |-> `xs:num list`, `ys` |-> `ys:num list`]
    fp12_bls_divmod_refinement) >>
  fs[bls12381Theory.poly_div_desc_def, bls12381Theory.poly_mod_desc_def,
    bls12381Theory.poly_divmod_desc_def]
QED

(* Both ascending inputs are normalized by the executable wrappers before
   reversal.  Their raw outputs may still contain high zero coefficients;
   correctness is equality after chopping, never raw padded-list equality. *)
Theorem fp12_bls_div_mod_via_desc:
  EVERY (\c. c < bls12381_p) xs /\
  EVERY (\c. c < bls12381_p) ys /\
  poly_chop (GF bls12381_p) ys <> [] ==>
  EVERY (\c. c < bls12381_p) (bls12381$poly_div_via_desc xs ys) /\
  EVERY (\c. c < bls12381_p) (bls12381$poly_mod_via_desc xs ys) /\
  poly_chop (GF bls12381_p) (bls12381$poly_div_via_desc xs ys) =
    poly_div (GF bls12381_p)
      (poly_chop (GF bls12381_p) xs) (poly_chop (GF bls12381_p) ys) /\
  poly_chop (GF bls12381_p) (bls12381$poly_mod_via_desc xs ys) =
    poly_mod (GF bls12381_p)
      (poly_chop (GF bls12381_p) xs) (poly_chop (GF bls12381_p) ys)
Proof
  strip_tac >>
  mp_tac (Q.INST [`xs` |-> `xs:num list`, `ys` |-> `ys:num list`]
    fp12_bls_normalized_inputs) >>
  asm_simp_tac std_ss[] >> strip_tac >>
  mp_tac (Q.INST
    [`xs` |-> `REVERSE (bls12381$poly_normalize_asc xs)`,
     `ys` |-> `REVERSE (bls12381$poly_normalize_asc ys)`]
    fp12_bls_div_mod_desc) >>
  asm_simp_tac std_ss[] >> strip_tac >>
  fs[bls12381Theory.poly_div_via_desc_def,
    bls12381Theory.poly_mod_via_desc_def, LET_THM,
    fp12_bls_desc_def, EVERY_MEM]
QED

Theorem fp12_bls_divmod_quotient_degree:
  ys <> [] ==>
  poly_deg (GF bls12381_p)
    (fp12_bls_desc
      (SND (bls12381$poly_divmod_aux_desc xs ys []))) <=
    LENGTH xs - LENGTH ys
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`xs:num list`, `ys:num list`, `[]`]
    fp12_bls_divmod_lengths) >>
  mp_tac (Q.INST
    [`xs` |-> `SND (bls12381$poly_divmod_aux_desc xs ys [])`]
    fp12_bls_desc_degree_bound) >>
  asm_simp_tac arith_ss[LENGTH] >> decide_tac
QED

Theorem fp12_bls_div_via_desc_degree:
  poly_chop (GF bls12381_p) ys <> [] ==>
  poly_deg (GF bls12381_p)
    (poly_chop (GF bls12381_p) (bls12381$poly_div_via_desc xs ys)) <=
  poly_deg (GF bls12381_p) (poly_chop (GF bls12381_p) xs) -
    poly_deg (GF bls12381_p) (poly_chop (GF bls12381_p) ys)
Proof
  strip_tac >>
  REWRITE_TAC[bls12381Theory.poly_div_via_desc_def,
    bls12381Theory.poly_div_desc_def,
    bls12381Theory.poly_divmod_desc_def, LET_THM,
    Q.INST [`p` |-> `bls12381_p`] fp12_bls_normalize_asc] >>
  mp_tac (Q.INST
    [`xs` |-> `REVERSE (poly_chop (GF bls12381_p) xs)`,
     `ys` |-> `REVERSE (poly_chop (GF bls12381_p) ys)`]
    fp12_bls_divmod_quotient_degree) >>
  asm_simp_tac std_ss[REVERSE_EQ_NIL, LENGTH_REVERSE,
    fp12_bls_desc_def] >>
  strip_tac >>
  Cases_on `poly_chop (GF bls12381_p) xs` >>
  Cases_on `poly_chop (GF bls12381_p) ys` >>
  fs[poly_deg_def] >> decide_tac
QED

Theorem fp12_bls_div_mod_via_desc_equation:
  EVERY (\c. c < bls12381_p) xs /\
  EVERY (\c. c < bls12381_p) ys /\
  poly_chop (GF bls12381_p) ys <> [] ==>
  poly_chop (GF bls12381_p) xs =
    poly_add (GF bls12381_p)
      (poly_mult (GF bls12381_p)
        (poly_chop (GF bls12381_p) (bls12381$poly_div_via_desc xs ys))
        (poly_chop (GF bls12381_p) ys))
      (poly_chop (GF bls12381_p) (bls12381$poly_mod_via_desc xs ys)) /\
  (if 0 < poly_deg (GF bls12381_p) (poly_chop (GF bls12381_p) ys) then
    poly_deg (GF bls12381_p)
      (poly_chop (GF bls12381_p) (bls12381$poly_mod_via_desc xs ys)) <
    poly_deg (GF bls12381_p) (poly_chop (GF bls12381_p) ys)
   else
    poly_chop (GF bls12381_p) (bls12381$poly_mod_via_desc xs ys) = [])
Proof
  strip_tac >>
  mp_tac (Q.INST [`xs` |-> `xs:num list`, `ys` |-> `ys:num list`]
    fp12_bls_normalized_inputs) >>
  asm_simp_tac std_ss[] >> strip_tac >>
  mp_tac (Q.SPECL
    [`REVERSE (bls12381$poly_normalize_asc xs)`,
     `REVERSE (bls12381$poly_normalize_asc ys)`]
    fp12_bls_divmod_identity) >>
  asm_simp_tac std_ss[] >> disch_tac >>
  mp_tac (Q.INST
    [`xs` |-> `REVERSE (bls12381$poly_normalize_asc xs)`,
     `ys` |-> `REVERSE (bls12381$poly_normalize_asc ys)`,
     `acc` |-> `[]:num list`] fp12_bls_divmod_degree) >>
  asm_simp_tac std_ss[] >>
  fs[bls12381Theory.poly_div_via_desc_def,
    bls12381Theory.poly_mod_via_desc_def,
    bls12381Theory.poly_div_desc_def, bls12381Theory.poly_mod_desc_def,
    bls12381Theory.poly_divmod_desc_def, LET_THM, fp12_bls_desc_def]
QED
