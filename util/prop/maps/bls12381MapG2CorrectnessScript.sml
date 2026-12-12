(* Algebraic parameters and search semantics for the Fp2-to-G2 map.
   bls12381_map_g2_find_sqrt_selection and
   bls12381_map_g2_find_eta_selection relate represented canonical search
   lists to the first field-equation root, including the fallback when none
   exists. bls12381_map_g2_isogeny_polynomial_identity proves the normalized
   curve equation identity under ring-carrier and i^2=-1 hypotheses.
   Parameter, sign, nonresidue and rejection lemmas support the subsequent
   end-to-end refinement; this is not a hash-to-curve security theorem. *)

Theory bls12381MapG2Correctness
Ancestors
  bls12381 cryptoQuadraticCorrectness cryptoQuadraticField
  bls12381EncodingCorrectness pairingQuadraticFields
  shortWeierstrass pairingTwistInstances
  field arithmetic list pair pred_set namedPrimes polynomial ring ringLib
Libs
  ringLib cv_transLib

(* This is the field-element map of EIP-2537, not hash_to_curve.
   Primary specification:
   https://eips.ethereum.org/assets/eip-2537/field_to_curve.md
   The G2 parameters are also RFC 9380, sections 8.8.2 and E.3.
   Polynomial coefficients below are in ascending order; (a,b) is a+b*i.
   The independent literals are deliberately hexadecimal, as in EIP-2537. *)
Definition bls12381_map_g2_a_def:
  bls12381_map_g2_a = fp2_of_pair bls12381_p (0,240)
End

Definition bls12381_map_g2_b_def:
  bls12381_map_g2_b = fp2_of_pair bls12381_p (1012,1012)
End

Definition bls12381_map_g2_z_def:
  bls12381_map_g2_z =
    fp2_of_pair bls12381_p (bls12381_p - 2,bls12381_p - 1)
End

Definition bls12381_map_g2_effective_scalar_def:
  bls12381_map_g2_effective_scalar =
    0xbc69f08f2ee75b3584c6a0ea91b352888e2a8e9145ad7689986ff031508ffe1329c2f178731db956d82bf015d1212b02ec0ec69d7477c1ae954cbc06689f6a359894c0adebbf6b4e8020005aaa95551n
End

Definition bls12381_map_g2_x_num_coefficients_def:
  bls12381_map_g2_x_num_coefficients : (num # num) list = [
    (0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6,
     0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6);
    (0,
     0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71a);
    (0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71e,
     0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38d);
    (0x171d6541fa38ccfaed6dea691f5fb614cb14b4e7f4e810aa22d6108f142b85757098e38d0f671c7188e2aaaaaaaa5ed1,
     0)]
End

Definition bls12381_map_g2_x_den_coefficients_def:
  bls12381_map_g2_x_den_coefficients : (num # num) list = [
    (0,
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa63);
    (0xc,
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa9f);
    (1,0)]
End

Definition bls12381_map_g2_y_num_coefficients_def:
  bls12381_map_g2_y_num_coefficients : (num # num) list = [
    (0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706,
     0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706);
    (0,
     0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97be);
    (0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71c,
     0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38f);
    (0x124c9ad43b6cf79bfbf7043de3811ad0761b0f37a1e26286b0e977c69aa274524e79097a56dc4bd9e1b371c71c718b10,
     0)]
End

Definition bls12381_map_g2_y_den_coefficients_def:
  bls12381_map_g2_y_den_coefficients : (num # num) list = [
    (0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb,
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb);
    (0,
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa9d3);
    (0x12,
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa99);
    (1,0)]
End

Theorem bls12381_map_g2_auxiliary_parameters:
  fp2_rep bls12381_p iso_3_a bls12381_map_g2_a /\
  fp2_rep bls12381_p iso_3_b bls12381_map_g2_b /\
  fp2_rep bls12381_p iso_3_z bls12381_map_g2_z
Proof
  simp[fp2_rep_def, iso_3_a_def, iso_3_b_def, iso_3_z_def,
       bls12381_map_g2_a_def, bls12381_map_g2_b_def,
       bls12381_map_g2_z_def, bls12381Theory.fsub_def,
       bls12381_p_def, bls12381Theory.bls12381p_def]
QED

Theorem bls12381_map_g2_isogeny_parameters:
  iso_3_x_num = bls12381_map_g2_x_num_coefficients /\
  iso_3_x_den = bls12381_map_g2_x_den_coefficients /\
  iso_3_y_num = bls12381_map_g2_y_num_coefficients /\
  iso_3_y_den = bls12381_map_g2_y_den_coefficients
Proof
  EVAL_TAC
QED

Theorem bls12381_map_g2_exponent_parameters:
  16 * p2_minus_9_div_16 + 9 = bls12381_p ** 2 /\
  bls12381_p ** 2 MOD 16 = 9 /\
  h_eff_g2 = bls12381_map_g2_effective_scalar
Proof
  EVAL_TAC
QED

Theorem bls12381_map_g2_search_parameters_canonical:
  EVERY (\ab. fp2_rep bls12381_p ab (fp2_of_pair bls12381_p ab))
    roots_of_unity_8 /\
  EVERY (\ab. fp2_rep bls12381_p ab (fp2_of_pair bls12381_p ab))
    etas_g2
Proof
  simp[roots_of_unity_8_def, etas_g2_def, fp2_rep_def,
       bls12381_p_def]
QED

Theorem bls12381_map_g2_field[local]:
  Field bls12381_fp2
Proof
  metis_tac[bls12381_fp2_finite_field, FiniteField_def]
QED

Theorem bls12381_map_g2_zero:
  fp2_rep bls12381_p ab xx ==>
  (ab = bls12381$f2zero <=> xx = bls12381_fp2.sum.id)
Proof
  metis_tac[fp2_rep_unique, fp2_rep_pair_unique, bls12381_f2zero_rep]
QED

Theorem bls12381_map_g2_eq:
  bls12381$f2eq a b <=> a = b
Proof
  PairCases_on `a` >> PairCases_on `b` >>
  simp[bls12381Theory.f2eq_def]
QED

Theorem bls12381_map_g2_check:
  fp2_rep bls12381_p c cc /\ fp2_rep bls12381_p u uu /\
  fp2_rep bls12381_p v vv ==>
  (bls12381$f2eq
     (bls12381$f2sub (bls12381$f2mul (bls12381$f2mul c c) v) u)
     bls12381$f2zero <=>
   bls12381_fp2.prod.op (bls12381_fp2.prod.op cc cc) vv = uu)
Proof
  rpt strip_tac >>
  `fp2_rep bls12381_p
     (bls12381$f2sub (bls12381$f2mul (bls12381$f2mul c c) v) u)
     (bls12381_fp2.sum.op
        (bls12381_fp2.prod.op (bls12381_fp2.prod.op cc cc) vv)
        (bls12381_fp2.sum.inv uu))` by
    metis_tac[bls12381_f2mul_rep, bls12381_f2sub_rep] >>
  `uu IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier /\
   cc IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `bls12381_fp2.prod.op (bls12381_fp2.prod.op cc cc) vv
     IN bls12381_fp2.carrier /\
   bls12381_fp2.sum.inv uu IN bls12381_fp2.carrier` by
    metis_tac[field_mult_element, field_neg_element,
              bls12381_map_g2_field] >>
  `bls12381$f2sub (bls12381$f2mul (bls12381$f2mul c c) v) u =
     bls12381$f2zero <=>
   bls12381_fp2.sum.op
     (bls12381_fp2.prod.op (bls12381_fp2.prod.op cc cc) vv)
     (bls12381_fp2.sum.inv uu) = bls12381_fp2.sum.id` by
    metis_tac[bls12381_map_g2_zero] >>
  asm_simp_tac std_ss
    [bls12381_map_g2_eq, field_add_eq_zero, field_neg_eq,
     bls12381_map_g2_field] >>
  metis_tac[]
QED

(* A field equation, independent of the executable trial/subtraction check. *)
Definition bls12381_map_g2_root_test_def:
  bls12381_map_g2_root_test gg uu vv ab <=>
    let yy = bls12381_fp2.prod.op (fp2_of_pair bls12381_p ab) gg in
    bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy) vv = uu
End

(* FIND fixes first-match order as well as success. The empty-list case
   specifies the actual fallback, including u=v=0 and v=0,u<>0. *)
Theorem bls12381_map_g2_find_sqrt_selection:
  !rs.
    EVERY (\ab. fp2_rep bls12381_p ab (fp2_of_pair bls12381_p ab)) rs ==>
    !g u v gg uu vv.
      fp2_rep bls12381_p g gg /\ fp2_rep bls12381_p u uu /\
      fp2_rep bls12381_p v vv ==>
      (FST (find_sqrt_fq2 g u v rs) =
       IS_SOME (FIND (bls12381_map_g2_root_test gg uu vv) rs)) /\
      fp2_rep bls12381_p (SND (find_sqrt_fq2 g u v rs))
        (case FIND (bls12381_map_g2_root_test gg uu vv) rs of
           NONE => gg
         | SOME ab => bls12381_fp2.prod.op (fp2_of_pair bls12381_p ab) gg)
Proof
  Induct >> simp[find_sqrt_fq2_def, FIND_thm] >>
  rpt strip_tac >>
  `fp2_rep bls12381_p (bls12381$f2mul h g)
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p h) gg)` by
    metis_tac[bls12381_f2mul_rep] >>
  `bls12381$f2eq
     (bls12381$f2sub
       (bls12381$f2mul
         (bls12381$f2mul (bls12381$f2mul h g) (bls12381$f2mul h g)) v)
       u) bls12381$f2zero <=>
   bls12381_map_g2_root_test gg uu vv h` by
    (simp[bls12381_map_g2_root_test_def] >>
     metis_tac[bls12381_map_g2_check]) >>
  Cases_on `bls12381_map_g2_root_test gg uu vv h` >> fs[]
QED

Theorem bls12381_map_g2_find_eta_selection:
  !rs.
    EVERY (\ab. fp2_rep bls12381_p ab (fp2_of_pair bls12381_p ab)) rs ==>
    !g u v gg uu vv.
      fp2_rep bls12381_p g gg /\ fp2_rep bls12381_p u uu /\
      fp2_rep bls12381_p v vv ==>
      fp2_rep bls12381_p (find_eta_fq2 g u v rs)
        (case FIND (bls12381_map_g2_root_test gg uu vv) rs of
           NONE => gg
         | SOME ab => bls12381_fp2.prod.op (fp2_of_pair bls12381_p ab) gg)
Proof
  Induct >> simp[find_eta_fq2_def, FIND_thm] >>
  rpt strip_tac >>
  `fp2_rep bls12381_p (bls12381$f2mul h g)
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p h) gg)` by
    metis_tac[bls12381_f2mul_rep] >>
  `bls12381$f2eq
     (bls12381$f2sub
       (bls12381$f2mul
         (bls12381$f2mul (bls12381$f2mul h g) (bls12381$f2mul h g)) v)
       u) bls12381$f2zero <=>
   bls12381_map_g2_root_test gg uu vv h` by
    (simp[bls12381_map_g2_root_test_def] >>
     metis_tac[bls12381_map_g2_check]) >>
  Cases_on `bls12381_map_g2_root_test gg uu vv h` >> fs[]
QED


Theorem bls12381_map_g2_effective_factor_literal:
  h_eff_g2 = 3 * (15132376222941642752 ** 2 - 1) *
    305502333931268344200999753193121504214466019254188142667664032982267604182971884026507427359259977847832272839041616661285803823378372096355777062779109
Proof
  EVAL_TAC
QED

Definition bls12381_map_g2_sgn0_def:
  bls12381_map_g2_sgn0 q =
    if poly_coeff (GF bls12381_p) q 0 = 0 then
      poly_coeff (GF bls12381_p) q 1 MOD 2
    else poly_coeff (GF bls12381_p) q 0 MOD 2
End

Theorem bls12381_map_g2_sign_rep:
  fp2_rep bls12381_p ab q ==>
  bls12381$f2sgn0 ab = bls12381_map_g2_sgn0 q
Proof
  PairCases_on `ab` >>
  simp[fp2_rep_bls12381_iff, bls12381_map_g2_sgn0_def,
       bls12381Theory.f2sgn0_def] >>
  rw[]
QED

Theorem bls12381_map_g2_sign_range:
  bls12381_map_g2_sgn0 q < 2
Proof
  simp[bls12381_map_g2_sgn0_def] >> rw[]
QED

Theorem bls12381_map_g2_neg_parity[local]:
  !(p:num) a. ~EVEN p /\ a < p ==> (p-a) MOD 2 = 1 - a MOD 2
Proof
  rpt strip_tac >>
  `a <= p` by decide_tac >>
  asm_simp_tac std_ss [MOD_2, EVEN_SUB] >>
  Cases_on `EVEN a` >> simp[]
QED

Theorem bls12381_map_g2_sign_neg_pair:
  fp2_rep bls12381_p ab q /\ ab <> bls12381$f2zero ==>
  bls12381$f2sgn0 (bls12381$f2neg ab) = 1 - bls12381$f2sgn0 ab
Proof
  PairCases_on `ab` >> strip_tac >>
  `ab0 < bls12381p /\ ab1 < bls12381p` by
    fs[fp2_rep_def,
       GSYM (CONJUNCT1 bls12381FieldCorrectnessTheory.bls12381_moduli)] >>
  `~EVEN bls12381p` by EVAL_TAC >>
  `bls12381p-ab0 <> 0 /\ bls12381p-ab1 <> 0` by decide_tac >>
  Cases_on `ab0=0` >> Cases_on `ab1=0` >>
  fs[bls12381Theory.f2zero_def, bls12381Theory.f2neg_def,
     bls12381Theory.fneg_def, bls12381Theory.f2sgn0_def,
     bls12381_map_g2_neg_parity]
QED

Theorem bls12381_map_g2_scaled_isogeny_coefficients:
  MAP (\ab. bls12381$f2muls ab 9) iso_3_x_num =
    [(304,304); (0,bls12381_p-24); (12,bls12381_p-12); (1,0)] /\
  MAP (\ab. bls12381$f2muls ab 27) iso_3_y_num =
    [(752,752); (0,264); (bls12381_p-18,18); (bls12381_p-1,0)]
Proof
  simp[iso_3_x_num_def, iso_3_y_num_def, bls12381Theory.f2muls_def,
       bls12381Theory.fmul_def, bls12381Theory.bls12381p_def,
       bls12381_p_def]
QED

(* The mathematical map uses inversion and an arbitrary mathematical square
   root followed by RFC sign normalization. It does not call either of the
   executable square-root searches or the executable projective map. *)
Definition bls12381_map_g2_square_def:
  bls12381_map_g2_square xx <=>
    ?yy. yy IN bls12381_fp2.carrier /\
      bls12381_fp2.prod.op yy yy = xx
End

Definition bls12381_map_g2_curve_rhs_def:
  bls12381_map_g2_curve_rhs xx =
    bls12381_fp2.sum.op (bls12381_fp2.prod.exp xx 3)
      (bls12381_fp2.sum.op
        (bls12381_fp2.prod.op bls12381_map_g2_a xx) bls12381_map_g2_b)
End

Definition bls12381_map_g2_x1_def:
  bls12381_map_g2_x1 uu =
    let r = bls12381_fp2;
        qq = r.prod.op bls12381_map_g2_z (r.prod.op uu uu);
        ss = r.sum.op (r.prod.op qq qq) qq
    in
      if ss = r.sum.id then
        r.prod.op bls12381_map_g2_b
          ((Invertibles r.prod).inv
            (r.prod.op bls12381_map_g2_z bls12381_map_g2_a))
      else
        r.prod.op
          (r.prod.op (r.sum.inv bls12381_map_g2_b)
            ((Invertibles r.prod).inv bls12381_map_g2_a))
          (r.sum.op r.prod.id ((Invertibles r.prod).inv ss))
End

Definition bls12381_map_g2_signed_sqrt_def:
  bls12381_map_g2_signed_sqrt sign xx =
    let yy = @yy. yy IN bls12381_fp2.carrier /\
                    bls12381_fp2.prod.op yy yy = xx
    in if bls12381_map_g2_sgn0 yy = sign then yy
       else bls12381_fp2.sum.inv yy
End

Definition bls12381_map_g2_swu_def:
  bls12381_map_g2_swu uu =
    let xx1 = bls12381_map_g2_x1 uu;
        xx2 = bls12381_fp2.prod.op
          (bls12381_fp2.prod.op bls12381_map_g2_z
            (bls12381_fp2.prod.op uu uu)) xx1;
        xx = if bls12381_map_g2_square
                  (bls12381_map_g2_curve_rhs xx1) then xx1 else xx2
    in ECAffine xx
         (bls12381_map_g2_signed_sqrt (bls12381_map_g2_sgn0 uu)
            (bls12381_map_g2_curve_rhs xx))
End

Definition bls12381_map_g2_isogeny_def:
  (bls12381_map_g2_isogeny ECInfinity = ECInfinity) /\
  (bls12381_map_g2_isogeny (ECAffine xx yy) =
    let r = bls12381_fp2;
        xn = poly_eval r
          (MAP (fp2_of_pair bls12381_p)
            bls12381_map_g2_x_num_coefficients) xx;
        xd = poly_eval r
          (MAP (fp2_of_pair bls12381_p)
            bls12381_map_g2_x_den_coefficients) xx;
        yn = poly_eval r
          (MAP (fp2_of_pair bls12381_p)
            bls12381_map_g2_y_num_coefficients) xx;
        yd = poly_eval r
          (MAP (fp2_of_pair bls12381_p)
            bls12381_map_g2_y_den_coefficients) xx
    in
      if xd = r.sum.id \/ yd = r.sum.id then ECInfinity
      else ECAffine
        (r.prod.op xn ((Invertibles r.prod).inv xd))
        (r.prod.op yy (r.prod.op yn ((Invertibles r.prod).inv yd))))
End

(* This is the exact EIP scalar, with no reduction modulo the subgroup
   order and no substitution of the full cofactor. *)
Definition bls12381_map_g2_def:
  bls12381_map_g2 uu =
    bls12381_g2_group.exp
      (bls12381_map_g2_isogeny (bls12381_map_g2_swu uu))
      bls12381_map_g2_effective_scalar
End

(* A common denominator exposes the small rational coefficients of E.3.
   The numerator polynomials are respectively 9*x_num and 27*y_num;
   x_den = h^2 and y_den = h^3. *)
Overload "+"[local] = ``ring_add (r:'a Ring)``
Overload "-"[local] =
  ``\x y. ring_add (r:'a Ring) x (ring_neg r y)``
Overload "*"[local] = ``ring_mul (r:'a Ring)``
Overload "**"[local] = ``ring_pow (r:'a Ring)``

Definition bls12381_map_g2_xn_def:
  bls12381_map_g2_xn (r:'a Ring) i x =
    x ** 3 + ring_of_num r 12 * (ring_1 r - i) * x ** 2 -
    ring_of_num r 24 * i * x + ring_of_num r 304 * (ring_1 r + i)
End

Definition bls12381_map_g2_yn_def:
  bls12381_map_g2_yn (r:'a Ring) i x =
    ring_neg r (x ** 3) -
    ring_of_num r 18 * (ring_1 r - i) * x ** 2 +
    ring_of_num r 264 * i * x + ring_of_num r 752 * (ring_1 r + i)
End

Definition bls12381_map_g2_h_def:
  bls12381_map_g2_h (r:'a Ring) i x =
    x + ring_of_num r 6 * (ring_1 r - i)
End

Theorem bls12381_map_g2_isogeny_polynomial_identity:
  !(r:'a Ring) i x.
    i IN ring_carrier r /\ x IN ring_carrier r /\
    i * i = ring_neg r (ring_1 r) ==>
    (x ** 3 + ring_of_num r 240 * i * x +
       ring_of_num r 1012 * (ring_1 r + i)) *
      bls12381_map_g2_yn r i x ** 2 =
    bls12381_map_g2_xn r i x ** 3 +
      ring_of_num r 2916 * (ring_1 r + i) *
        bls12381_map_g2_h r i x ** 6
Proof
  simp_tac std_ss
    [bls12381_map_g2_xn_def, bls12381_map_g2_yn_def,
     bls12381_map_g2_h_def] >>
  rpt gen_tac >> strip_tac >>
  ringLib.RING_TAC
QED

Theorem bls12381_map_g2_isogeny_chart:
  !(r:'a Ring) aa ff gg hh tt ii yy.
    aa IN ring_carrier r /\ ff IN ring_carrier r /\
    gg IN ring_carrier r /\ hh IN ring_carrier r /\
    tt IN ring_carrier r /\ ii IN ring_carrier r /\
    yy IN ring_carrier r /\ yy * yy = aa /\
    aa * gg ** 2 =
      ff ** 3 + ring_of_num r 2916 * (ring_1 r + ii) * hh ** 6 /\
    (ring_of_num r 3 * hh) * tt = ring_1 r ==>
    (yy * gg * tt ** 3) ** 2 =
      (ff * tt ** 2) ** 3 + ring_of_num r 4 * (ring_1 r + ii)
Proof
  rpt gen_tac >> strip_tac >>
  ringLib.RING_TAC
QED

Theorem bls12381_map_g2_swu_second_polynomial:
  !(r:'a Ring) aa bb qq.
    aa IN ring_carrier r /\ bb IN ring_carrier r /\
    qq IN ring_carrier r ==>
    let ss = qq * qq + qq;
        nn = bb * (ss + ring_1 r);
        dd = ring_neg r (aa * ss)
    in (qq * nn) ** 3 + aa * (qq * nn) * dd ** 2 + bb * dd ** 3 =
       qq ** 3 * (nn ** 3 + aa * nn * dd ** 2 + bb * dd ** 3)
Proof
  simp_tac std_ss [LET_THM] >>
  ringLib.RING_TAC
QED

Theorem bls12381_map_g2_swu_projective_chart:
  !(r:'a Ring) aa bb nn dd yy.
    aa IN ring_carrier r /\ bb IN ring_carrier r /\
    nn IN ring_carrier r /\ dd IN ring_carrier r /\
    yy IN ring_carrier r /\
    yy ** 2 * dd ** 3 = nn ** 3 + aa * nn * dd ** 2 + bb * dd ** 3 ==>
    (yy * dd) ** 2 * dd = nn ** 3 + aa * nn * dd ** 2 + bb * dd ** 3
Proof
  rpt gen_tac >> strip_tac >>
  ringLib.RING_TAC
QED

Theorem bls12381_map_g2_root_square_parameters:
  MAP (\ab. bls12381$f2mul ab ab) roots_of_unity_8 =
    [bls12381$f2one; bls12381$f2neg bls12381$f2one;
     bls12381$f2neg (0,1); (0,1)]
Proof
  CONV_TAC
    (REWRITE_CONV [roots_of_unity_8_def, MAP] THENC cv_transLib.cv_eval)
QED

Theorem bls12381_map_g2_eta_parameters:
  bls12381$f2mul (EL 1 etas_g2) (EL 1 etas_g2) =
    bls12381$f2neg (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2)) /\
  bls12381$f2mul (EL 2 etas_g2) (EL 2 etas_g2) =
    bls12381$f2mul (0,1)
      (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2)) /\
  bls12381$f2mul (EL 3 etas_g2) (EL 3 etas_g2) =
    bls12381$f2neg (bls12381$f2mul (0,1)
      (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2))) /\
  bls12381$f2exp
    (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2)) 4 =
    bls12381$f2neg (bls12381$f2exp iso_3_z 12)
Proof
  (* CV's EL preconditions are discharged, not assumed. *)
  W (fn (_,tm) => mp_tac (cv_transLib.cv_eval tm)) >>
  simp[etas_g2_def]
QED

Theorem bls12381_map_g2_z_nonresidue_parameter:
  bls12381$f2exp iso_3_z ((bls12381p ** 2 - 1) DIV 2) =
    bls12381$f2neg bls12381$f2one
Proof
  CONV_TAC cv_transLib.cv_eval
QED

Theorem bls12381_map_g2_unit_exp[local]:
  xx IN bls12381_fp2.carrier /\ xx <> bls12381_fp2.sum.id ==>
  bls12381_fp2.prod.exp xx (bls12381_p ** 2 - 1) =
    bls12381_fp2.prod.id
Proof
  rpt strip_tac >>
  `xx IN (bls12381_fp2.carrier DIFF {bls12381_fp2.sum.id})` by simp[] >>
  mp_tac (Q.ISPEC `bls12381_fp2` finite_field_Fermat) >>
  simp[bls12381_fp2_finite_field, field_nonzero_eq,
       finite_field_nonzero_carrier_card, bls12381_fp2_card]
QED

Theorem bls12381_map_g2_z_euler:
  bls12381_fp2.prod.exp bls12381_map_g2_z
    ((bls12381_p ** 2 - 1) DIV 2) =
  bls12381_fp2.sum.inv bls12381_fp2.prod.id
Proof
  `fp2_rep bls12381_p iso_3_z bls12381_map_g2_z` by
    metis_tac[bls12381_map_g2_auxiliary_parameters] >>
  `fp2_rep bls12381_p
     (bls12381$f2exp iso_3_z ((bls12381p ** 2 - 1) DIV 2))
     (bls12381_fp2.prod.exp bls12381_map_g2_z
       ((bls12381p ** 2 - 1) DIV 2))` by
    metis_tac[bls12381_f2exp_rep] >>
  `fp2_rep bls12381_p (bls12381$f2neg bls12381$f2one)
     (bls12381_fp2.sum.inv bls12381_fp2.prod.id)` by
    metis_tac[bls12381_f2neg_rep, bls12381_f2one_rep] >>
  fs[bls12381_map_g2_z_nonresidue_parameter] >>
  metis_tac[fp2_rep_unique,
            bls12381FieldCorrectnessTheory.bls12381_moduli]
QED

Theorem bls12381_map_g2_z_nonsquare:
  ~bls12381_map_g2_square bls12381_map_g2_z
Proof
  `iso_3_z <> bls12381$f2zero` by
    simp[iso_3_z_def, bls12381Theory.fsub_def,
         bls12381Theory.f2zero_def, bls12381Theory.bls12381p_def] >>
  `fp2_rep bls12381_p iso_3_z bls12381_map_g2_z` by
    metis_tac[bls12381_map_g2_auxiliary_parameters] >>
  `bls12381_map_g2_z <> bls12381_fp2.sum.id` by
    metis_tac[bls12381_map_g2_zero] >>
  `bls12381_fp2.sum.inv bls12381_fp2.prod.id <>
     bls12381_fp2.prod.id` by
    (mp_tac (Q.ISPEC `bls12381_fp2` field_neg_one_eq_one) >>
     simp[bls12381_map_g2_field, bls12381_fp2_char, bls12381_p_def]) >>
  `((bls12381_p ** 2 - 1) DIV 2) +
   ((bls12381_p ** 2 - 1) DIV 2) = bls12381_p ** 2 - 1` by EVAL_TAC >>
  rw[bls12381_map_g2_square_def] >> strip_tac >>
  `yy <> bls12381_fp2.sum.id` by
    metis_tac[field_mult_lzero, bls12381_map_g2_field,
              field_zero_element] >>
  `bls12381_fp2.prod.exp yy (bls12381_p ** 2 - 1) =
     bls12381_fp2.prod.id` by metis_tac[bls12381_map_g2_unit_exp] >>
  `bls12381_fp2.prod.exp bls12381_map_g2_z
     ((bls12381_p ** 2 - 1) DIV 2) = bls12381_fp2.prod.id` by
    metis_tac[field_mult_exp, field_exp_add, bls12381_map_g2_field] >>
  metis_tac[bls12381_map_g2_z_euler]
QED

Theorem bls12381_map_g2_denominator_parameters:
  iso_3_x_den =
    [(0,bls12381_p-72); (12,bls12381_p-12); (1,0)] /\
  iso_3_y_den =
    [(bls12381_p-432,bls12381_p-432); (0,bls12381_p-216);
     (18,bls12381_p-18); (1,0)]
Proof
  EVAL_TAC
QED

Theorem bls12381_map_g2_denominator_factorization:
  !(r:'a Ring) i x.
    i IN ring_carrier r /\ x IN ring_carrier r /\
    i * i = ring_neg r (ring_1 r) ==>
    bls12381_map_g2_h r i x ** 2 =
      x ** 2 + ring_of_num r 12 * (ring_1 r - i) * x -
        ring_of_num r 72 * i /\
    bls12381_map_g2_h r i x ** 3 =
      x ** 3 + ring_of_num r 18 * (ring_1 r - i) * x ** 2 -
        ring_of_num r 216 * i * x -
        ring_of_num r 432 * (ring_1 r + i)
Proof
  simp_tac std_ss [bls12381_map_g2_h_def] >>
  rpt gen_tac >> strip_tac >> conj_tac >>
  ringLib.RING_TAC
QED

Theorem bls12381_map_g2_rejection_decode:
  bls_map_fp2_to_g2 bs = NONE <=> decode_fq2 bs = NONE
Proof
  Cases_on `decode_fq2 bs`
  >- simp[bls_map_fp2_to_g2_def] >>
  rename1 `decode_fq2 bs = SOME ab` >>
  PairCases_on `ab` >>
  `LENGTH bs = 128` by metis_tac[decode_fq2_success] >>
  simp[bls_map_fp2_to_g2_def]
QED

Theorem bls12381_map_g2_rejection:
  bls_map_fp2_to_g2 bs = NONE <=>
  ~(?aa bb. aa IN bls12381_base_field.carrier /\
            bb IN bls12381_base_field.carrier /\
            bs = encode_fq2 (aa,bb))
Proof
  rewrite_tac[bls12381_map_g2_rejection_decode] >>
  Cases_on `decode_fq2 bs`
  >- metis_tac[decode_fq2_canonical, optionTheory.NOT_NONE_SOME] >>
  rename1 `decode_fq2 bs = SOME ab` >>
  PairCases_on `ab` >> simp[] >>
  metis_tac[decode_fq2_canonical]
QED

Theorem bls12381_map_g2_signed_sqrt_root:
  bls12381_map_g2_square xx ==>
  bls12381_map_g2_signed_sqrt sign xx IN bls12381_fp2.carrier /\
  bls12381_fp2.prod.op (bls12381_map_g2_signed_sqrt sign xx)
    (bls12381_map_g2_signed_sqrt sign xx) = xx
Proof
  strip_tac >>
  `(@yy. yy IN bls12381_fp2.carrier /\
         bls12381_fp2.prod.op yy yy = xx) IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op
     (@yy. yy IN bls12381_fp2.carrier /\
           bls12381_fp2.prod.op yy yy = xx)
     (@yy. yy IN bls12381_fp2.carrier /\
           bls12381_fp2.prod.op yy yy = xx) = xx` by
    metis_tac[bls12381_map_g2_square_def, SELECT_AX] >>
  rw[bls12381_map_g2_signed_sqrt_def] >>
  metis_tac[field_neg_element, field_mult_neg_neg,
            bls12381_map_g2_field]
QED
