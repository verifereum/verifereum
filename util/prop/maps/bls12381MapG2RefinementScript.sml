(* End-to-end EIP-2537 Fp2-to-G2 map refinement.
   bls12381_map_g2_sqrt_complete characterizes represented square-root
   division success by y^2*v=u, including zero denominators.
   bls12381_map_g2_refinement relates represented Fp2 input through SWU,
   isogeny and effective clearing to the mathematical prime-order subgroup
   point. bls12381_map_fp2_to_g2_correct equates executable and specified
   byte operations; rejection is exactly wrong length (128 bytes) or either
   noncanonical Fp component. This is a field map, not hash-to-curve security. *)

Theory bls12381MapG2Refinement
Ancestors
  bls12381MapG2Correctness bls12381MapG1Correctness cryptoQuadraticCorrectness
  cryptoQuadraticArithmetic
  pairingQuadraticFields pairingTwistInstances shortWeierstrassGroup
  shortWeierstrass shortWeierstrassProjective
  bls12381G2Correctness bls12381G2GroupCorrectness
  bls12381G2ApiCorrectness bls12381TwistCardinality
  bls12381 cryptoQuadraticField bls12381FieldCorrectness namedPrimes
  bls12381EncodingCorrectness cryptoBytes
  field ring ringLib polynomial arithmetic pred_set list group divides
Libs
  ringLib cv_transLib

fun substitute_equation_premises variables theorem =
  SPEC_ALL (CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV)
    (Q.GENL variables theorem));

val fp2_ring_ops = MATCH_MP sw_ring_ops bls12381_g2_field;
val add_eqzero = SIMP_RULE std_ss [bls12381_g2_field]
  (Q.ISPEC `bls12381_fp2` field_add_eq_zero);
val neg_eq = SIMP_RULE std_ss [bls12381_g2_field]
  (Q.ISPEC `bls12381_fp2` field_neg_eq);
val neg_swap = SIMP_RULE std_ss [bls12381_g2_field]
  (Q.ISPEC `bls12381_fp2` field_neg_eq_swap);
val mult_eqzero = SIMP_RULE std_ss [bls12381_g2_field]
  (Q.ISPEC `bls12381_fp2` field_mult_eq_zero);

val fp2_closure_rules =
  map (fn th =>
    MATCH_MP (Q.ISPEC `bls12381_fp2` th) bls12381_g2_field)
    [field_exp_element, field_add_element, field_mult_element, field_neg_element,
     field_num_element, field_one_element, field_zero_element];

val fp2_carrier_tac =
  REPEAT (FIRST
    (FIRST_ASSUM ACCEPT_TAC :: CONJ_TAC :: map irule fp2_closure_rules));

val fp2_operation_rep_tac = REPEAT (FIRST
  [FIRST_ASSUM ACCEPT_TAC, CONJ_TAC,
   irule bls12381_f2add_rep, irule bls12381_f2mul_rep,
   irule bls12381_f2neg_rep,
   MATCH_ACCEPT_TAC bls12381_f2one_rep,
   MATCH_ACCEPT_TAC bls12381_f2zero_rep]);
val fp2_ring_tac =
  RULE_ASSUM_TAC (REWRITE_RULE (map GSYM (CONJUNCTS fp2_ring_ops))) >>
  REWRITE_TAC (map GSYM (CONJUNCTS fp2_ring_ops)) >>
  REPEAT (FIRST_X_ASSUM (fn th =>
    if is_eq (concl th) then MP_TAC th else NO_TAC)) >>
  W (fn (_,w) =>
    let val rt = ``toRing bls12381_fp2``
        val rv = mk_var ("fp2_ring", type_of rt)
        val th = INST [rv |-> rt]
          (ringLib.RING_RULE (subst [rt |-> rv] w))
    in MATCH_MP_TAC th >> asm_rewrite_tac[] end);


Theorem bls12381_map_g2_inverse_properties:
  zz IN bls12381_fp2.carrier /\ zz <> bls12381_fp2.sum.id ==>
  (Invertibles bls12381_fp2.prod).inv zz IN bls12381_fp2.carrier /\
  bls12381_fp2.prod.op zz ((Invertibles bls12381_fp2.prod).inv zz) =
    bls12381_fp2.prod.id
Proof
  metis_tac[field_inv_element, field_mult_rinv, field_nonzero_eq,
            bls12381_g2_field]
QED

val fp2_add_assoc = MATCH_MP
  (Q.ISPEC `bls12381_fp2` field_add_assoc)
  bls12381_g2_field;


Theorem bls12381_map_g2_rep_value[local]:
  fp2_rep bls12381_p ab aa ==> fp2_of_pair bls12381_p ab = aa
Proof
  PairCases_on `ab` >> simp[fp2_rep_def]
QED

Theorem bls12381_map_g2_imaginary_rep[local]:
  fp2_rep bls12381_p (0,1) (fp2_of_pair bls12381_p (0,1))
Proof
  simp[fp2_rep_def, bls12381_p_def]
QED

Theorem bls12381_map_g2_iso_rep_poly_closed[local]:
  !cs q. EVERY (\c. c IN bls12381_fp2.carrier) cs /\
      q IN bls12381_fp2.carrier ==>
      poly_eval bls12381_fp2 cs q IN bls12381_fp2.carrier
Proof
  Induct >> asm_simp_tac std_ss
    (fp2_closure_rules @ [EVERY_DEF, poly_eval_def])
QED

val isogeny_identity_field = SIMP_RULE std_ss [fp2_ring_ops]
  (Q.ISPEC `toRing bls12381_fp2`
    bls12381_map_g2_isogeny_polynomial_identity);
val isogeny_chart_field = SIMP_RULE std_ss [fp2_ring_ops]
  (Q.ISPEC `toRing bls12381_fp2` bls12381_map_g2_isogeny_chart);

Theorem bls12381_map_g2_aux_kernel_value:
  !(r:'a Ring) ii xx.
  ii IN ring_carrier r /\ xx IN ring_carrier r /\
  ring_mul r ii ii = ring_neg r (ring_1 r) /\
  bls12381_map_g2_h r ii xx = ring_0 r ==>
  ring_add r
    (ring_add r (ring_pow r xx 3)
      (ring_mul r (ring_mul r (ring_of_num r 240) ii) xx))
    (ring_mul r (ring_of_num r 1012) (ring_add r (ring_1 r) ii)) =
  ring_mul r (ring_of_num r 4) (ring_add r (ring_1 r) ii)
Proof
  simp_tac std_ss [bls12381_map_g2_h_def] >> ringLib.RING_TAC
QED

val kernel_value_field = SIMP_RULE std_ss [fp2_ring_ops]
  (Q.ISPEC `toRing bls12381_fp2` bls12381_map_g2_aux_kernel_value);

Theorem bls12381_map_g2_normalized_polys_closed[local]:
  ii IN bls12381_fp2.carrier /\ xx IN bls12381_fp2.carrier ==>
  bls12381_map_g2_h (toRing bls12381_fp2) ii xx IN bls12381_fp2.carrier /\
  bls12381_map_g2_xn (toRing bls12381_fp2) ii xx IN bls12381_fp2.carrier /\
  bls12381_map_g2_yn (toRing bls12381_fp2) ii xx IN bls12381_fp2.carrier
Proof
  rpt strip_tac >>
  simp_tac std_ss
    [bls12381_map_g2_h_def, bls12381_map_g2_xn_def,
     bls12381_map_g2_yn_def, fp2_ring_ops] >>
  fp2_carrier_tac
QED

Theorem bls12381_map_g2_isogeny_zero_chart[local]:
  ff IN bls12381_fp2.carrier /\ gg IN bls12381_fp2.carrier /\
  hh IN bls12381_fp2.carrier /\ tt IN bls12381_fp2.carrier /\
  ii IN bls12381_fp2.carrier /\
  bls12381_fp2.sum.op (bls12381_fp2.prod.exp ff 3)
    (bls12381_fp2.prod.op
      (bls12381_fp2.prod.op
        (bls12381_fp2.sum.exp bls12381_fp2.prod.id 2916)
        (bls12381_fp2.sum.op bls12381_fp2.prod.id ii))
      (bls12381_fp2.prod.exp hh 6)) = bls12381_fp2.sum.id /\
  bls12381_fp2.prod.op
    (bls12381_fp2.prod.op
      (bls12381_fp2.sum.exp bls12381_fp2.prod.id 3) hh) tt =
    bls12381_fp2.prod.id ==>
  bls12381_fp2.prod.exp
    (bls12381_fp2.prod.op ff (bls12381_fp2.prod.exp tt 2)) 3 =
  bls12381_fp2.sum.inv
    (bls12381_fp2.prod.op (bls12381_fp2.sum.exp bls12381_fp2.prod.id 4)
      (bls12381_fp2.sum.op bls12381_fp2.prod.id ii))
Proof
  rpt strip_tac >>
  `bls12381_fp2.sum.id =
   bls12381_fp2.sum.op
     (bls12381_fp2.prod.exp
       (bls12381_fp2.prod.op ff (bls12381_fp2.prod.exp tt 2)) 3)
     (bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 4)
       (bls12381_fp2.sum.op bls12381_fp2.prod.id ii))` by
    (mp_tac (Q.SPECL
       [`ff`, `gg`, `hh`, `tt`, `ii`, `bls12381_fp2.sum.id`]
       isogeny_chart_field) >>
     asm_simp_tac std_ss
       (fp2_closure_rules @
        [field_mult_lzero, field_zero_exp,
         bls12381_g2_field])) >>
  `bls12381_fp2.prod.exp
     (bls12381_fp2.prod.op ff (bls12381_fp2.prod.exp tt 2)) 3
     IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op
     (bls12381_fp2.sum.exp bls12381_fp2.prod.id 4)
     (bls12381_fp2.sum.op bls12381_fp2.prod.id ii)
     IN bls12381_fp2.carrier` by
    asm_simp_tac std_ss fp2_closure_rules >>
  metis_tac[add_eqzero, field_neg_neg,
            bls12381_g2_field]
QED

val square_factor_field = SIMP_RULE std_ss [fp2_ring_ops, ring_sub]
  (Q.ISPEC `toRing bls12381_fp2` bls12381_map_g2_square_factor);

Theorem bls12381_map_g2_square_roots:
  xx IN bls12381_fp2.carrier /\ yy IN bls12381_fp2.carrier /\
  bls12381_fp2.prod.exp xx 2 = bls12381_fp2.prod.exp yy 2 ==>
  xx = yy \/ xx = bls12381_fp2.sum.inv yy
Proof
  rpt strip_tac >>
  `bls12381_fp2.sum.inv yy IN bls12381_fp2.carrier /\
   bls12381_fp2.sum.op xx (bls12381_fp2.sum.inv yy)
     IN bls12381_fp2.carrier /\
   bls12381_fp2.sum.op xx yy IN bls12381_fp2.carrier` by
    metis_tac[field_neg_element, field_add_element,
              bls12381_g2_field] >>
  `bls12381_fp2.prod.op
     (bls12381_fp2.sum.op xx (bls12381_fp2.sum.inv yy))
     (bls12381_fp2.sum.op xx yy) = bls12381_fp2.sum.id` by
    (mp_tac (Q.SPECL [`xx`,`yy`] square_factor_field) >>
     asm_simp_tac std_ss
       [bls12381_g2_field, field_exp_element,
        field_add_rneg]) >>
  Cases_on `bls12381_fp2.sum.op xx (bls12381_fp2.sum.inv yy) =
              bls12381_fp2.sum.id`
  >- (DISJ1_TAC >> metis_tac[add_eqzero, neg_eq]) >>
  `bls12381_fp2.sum.op xx yy = bls12381_fp2.sum.id` by
    metis_tac[mult_eqzero] >>
  DISJ2_TAC >> metis_tac[add_eqzero, neg_swap]
QED

Theorem bls12381_map_g2_square_square[local]:
  xx IN bls12381_fp2.carrier ==>
  bls12381_fp2.prod.exp (bls12381_fp2.prod.exp xx 2) 2 =
    bls12381_fp2.prod.exp xx 4
Proof
  strip_tac >>
  `bls12381_fp2.prod.exp xx (2*2) =
   bls12381_fp2.prod.exp (bls12381_fp2.prod.exp xx 2) 2` by
    metis_tac[field_exp_mult, bls12381_g2_field] >>
  fs[]
QED

Theorem bls12381_map_g2_fourth_roots:
  xx IN bls12381_fp2.carrier /\ yy IN bls12381_fp2.carrier /\
  ii IN bls12381_fp2.carrier /\
  bls12381_fp2.prod.exp ii 2 =
    bls12381_fp2.sum.inv bls12381_fp2.prod.id /\
  bls12381_fp2.prod.exp xx 4 = bls12381_fp2.prod.exp yy 4 ==>
  xx = yy \/ xx = bls12381_fp2.sum.inv yy \/
  xx = bls12381_fp2.prod.op ii yy \/
  xx = bls12381_fp2.sum.inv (bls12381_fp2.prod.op ii yy)
Proof
  rpt strip_tac >>
  `bls12381_fp2.prod.exp xx 2 IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.exp yy 2 IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op ii yy IN bls12381_fp2.carrier` by
    metis_tac[field_exp_element, field_mult_element,
              bls12381_g2_field] >>
  `bls12381_fp2.prod.exp (bls12381_fp2.prod.exp xx 2) 2 =
   bls12381_fp2.prod.exp (bls12381_fp2.prod.exp yy 2) 2` by
    metis_tac[bls12381_map_g2_square_square] >>
  `bls12381_fp2.prod.exp xx 2 = bls12381_fp2.prod.exp yy 2 \/
   bls12381_fp2.prod.exp xx 2 =
     bls12381_fp2.sum.inv (bls12381_fp2.prod.exp yy 2)` by
    metis_tac[bls12381_map_g2_square_roots] >>
  Cases_on `bls12381_fp2.prod.exp xx 2 = bls12381_fp2.prod.exp yy 2`
  >- metis_tac[bls12381_map_g2_square_roots] >>
  `bls12381_fp2.prod.exp (bls12381_fp2.prod.op ii yy) 2 =
   bls12381_fp2.sum.inv (bls12381_fp2.prod.exp yy 2)` by
    asm_simp_tac std_ss
      [field_mult_exp, bls12381_g2_field,
       field_exp_element, field_mult_lneg, field_mult_lone,
       field_one_element] >>
  metis_tac[bls12381_map_g2_square_roots]
QED

val product_shuffle_field = SIMP_RULE std_ss [fp2_ring_ops]
  (Q.ISPEC `toRing bls12381_fp2` bls12381_map_g2_product_shuffle);

Theorem bls12381_map_g2_power_shift[local]:
  ww IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier ==>
  bls12381_fp2.prod.op (bls12381_fp2.prod.op ww vv)
    (bls12381_fp2.prod.exp vv nn) =
  bls12381_fp2.prod.op ww (bls12381_fp2.prod.exp vv (SUC nn))
Proof
  rpt strip_tac >>
  asm_simp_tac std_ss
    [field_exp_SUC, field_mult_assoc, field_exp_element,
     bls12381_g2_field]
QED

Definition bls12381_map_g2_gamma_core_def:
  bls12381_map_g2_gamma_core uu vv nn =
    bls12381_fp2.prod.op
      (bls12381_fp2.prod.exp
        (bls12381_fp2.prod.op uu (bls12381_fp2.prod.exp vv 15)) nn)
      (bls12381_fp2.prod.op uu (bls12381_fp2.prod.exp vv 7))
End

Theorem bls12381_map_g2_gamma_product:
  ww IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier ==>
  bls12381_map_g2_gamma_core (bls12381_fp2.prod.op ww vv) vv nn =
  bls12381_fp2.prod.op (bls12381_fp2.prod.exp ww (nn+1))
    (bls12381_fp2.prod.exp vv (16*nn+8))
Proof
  rpt strip_tac >>
  `bls12381_fp2.prod.op (bls12381_fp2.prod.op ww vv)
     (bls12381_fp2.prod.exp vv 15) =
     bls12381_fp2.prod.op ww (bls12381_fp2.prod.exp vv 16) /\
   bls12381_fp2.prod.op (bls12381_fp2.prod.op ww vv)
     (bls12381_fp2.prod.exp vv 7) =
     bls12381_fp2.prod.op ww (bls12381_fp2.prod.exp vv 8)` by
    metis_tac
      [CONV_RULE numLib.REDUCE_CONV
         (Q.INST [`nn` |-> `15`] bls12381_map_g2_power_shift),
       CONV_RULE numLib.REDUCE_CONV
         (Q.INST [`nn` |-> `7`] bls12381_map_g2_power_shift)] >>
  `bls12381_fp2.prod.exp
     (bls12381_fp2.prod.op ww (bls12381_fp2.prod.exp vv 16)) nn =
   bls12381_fp2.prod.op (bls12381_fp2.prod.exp ww nn)
     (bls12381_fp2.prod.exp vv (16*nn))` by
    asm_simp_tac std_ss
      [field_mult_exp, GSYM field_exp_mult, field_exp_element,
       bls12381_g2_field] >>
  `bls12381_fp2.prod.op (bls12381_fp2.prod.exp ww nn) ww =
     bls12381_fp2.prod.exp ww (nn+1)` by
    metis_tac[field_exp_add, field_exp_1,
              bls12381_g2_field] >>
  `bls12381_fp2.prod.op (bls12381_fp2.prod.exp vv (16*nn))
     (bls12381_fp2.prod.exp vv 8) =
     bls12381_fp2.prod.exp vv (16*nn+8)` by
    metis_tac[field_exp_add, bls12381_g2_field] >>
  `bls12381_fp2.prod.exp ww nn IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.exp vv (16*nn) IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.exp vv 8 IN bls12381_fp2.carrier` by
    metis_tac[field_exp_element, bls12381_g2_field] >>
  asm_simp_tac std_ss [bls12381_map_g2_gamma_core_def] >>
  metis_tac[product_shuffle_field]
QED

Theorem bls12381_map_g2_gamma_parameters[local]:
  16*p2_minus_9_div_16+8 = bls12381_p ** 2 - 1 /\
  16*(p2_minus_9_div_16+1) = bls12381_p ** 2 + 7 /\
  (bls12381_p ** 2 - 1)+8 = bls12381_p ** 2 + 7
Proof
  EVAL_TAC
QED

Theorem bls12381_map_g2_normalized_gamma:
  ww IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier /\
  vv <> bls12381_fp2.sum.id ==>
  bls12381_map_g2_gamma_core (bls12381_fp2.prod.op ww vv) vv
    p2_minus_9_div_16 =
  bls12381_fp2.prod.exp ww (p2_minus_9_div_16+1)
Proof
  rpt strip_tac >>
  `bls12381_fp2.prod.exp vv (bls12381_p ** 2 - 1) =
     bls12381_fp2.prod.id` by
    metis_tac[bls12381_map_g2_unit_exp] >>
  asm_simp_tac std_ss
    [bls12381_map_g2_gamma_product, bls12381_map_g2_gamma_parameters,
     field_exp_element, field_mult_rone,
     bls12381_g2_field]
QED

Theorem bls12381_map_g2_power_q7[local]:
  xx IN bls12381_fp2.carrier ==>
  bls12381_fp2.prod.exp xx (bls12381_p ** 2 + 7) =
    bls12381_fp2.prod.exp xx 8
Proof
  strip_tac >>
  `bls12381_p <> 0` by simp[bls12381_p_def] >>
  Cases_on `xx = bls12381_fp2.sum.id`
  >- fs[field_zero_exp, field_mult_lzero, field_zero_element,
        bls12381_g2_field] >>
  `bls12381_fp2.prod.exp xx (bls12381_p ** 2 - 1) =
     bls12381_fp2.prod.id` by
    metis_tac[bls12381_map_g2_unit_exp] >>
  `bls12381_fp2.prod.exp xx 8 IN bls12381_fp2.carrier` by
    metis_tac[field_exp_element, bls12381_g2_field] >>
  `bls12381_fp2.prod.exp xx ((bls12381_p ** 2 - 1)+8) =
   bls12381_fp2.prod.op
     (bls12381_fp2.prod.exp xx (bls12381_p ** 2 - 1))
     (bls12381_fp2.prod.exp xx 8)` by
    metis_tac[field_exp_add, bls12381_g2_field] >>
  fs[bls12381_map_g2_gamma_parameters, field_exp_element,
     field_mult_lone, bls12381_g2_field]
QED

Theorem bls12381_map_g2_gamma_power16:
  ww IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier /\
  vv <> bls12381_fp2.sum.id ==>
  bls12381_fp2.prod.exp
    (bls12381_map_g2_gamma_core (bls12381_fp2.prod.op ww vv) vv
      p2_minus_9_div_16) 16 = bls12381_fp2.prod.exp ww 8
Proof
  rpt strip_tac >>
  `(p2_minus_9_div_16+1)*16 = bls12381_p ** 2+7` by EVAL_TAC >>
  asm_simp_tac std_ss
    [bls12381_map_g2_normalized_gamma, GSYM field_exp_mult,
     field_exp_element, bls12381_map_g2_power_q7,
     bls12381_g2_field]
QED

Theorem bls12381_map_g2_power_two_eight[local]:
  xx IN bls12381_fp2.carrier ==>
  bls12381_fp2.prod.exp (bls12381_fp2.prod.exp xx 2) 8 =
    bls12381_fp2.prod.exp xx 16
Proof
  simp_tac std_ss
    [GSYM field_exp_mult, bls12381_g2_field]
QED

Theorem bls12381_map_g2_gamma_residual_eighth:
  ww IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier /\
    vv <> bls12381_fp2.sum.id /\
  gg = bls12381_map_g2_gamma_core (bls12381_fp2.prod.op ww vv) vv
               p2_minus_9_div_16 ==>
  bls12381_fp2.prod.exp
         (bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv) 8 =
       bls12381_fp2.prod.exp (bls12381_fp2.prod.op ww vv) 8
Proof
  MAP_EVERY Q.SPEC_TAC [(`gg`, `gg`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  rpt strip_tac >>
  `bls12381_map_g2_gamma_core (bls12381_fp2.prod.op ww vv) vv
     p2_minus_9_div_16 IN bls12381_fp2.carrier` by
    (asm_simp_tac std_ss [bls12381_map_g2_normalized_gamma] >>
     metis_tac[field_exp_element, bls12381_g2_field]) >>
  asm_simp_tac std_ss
    [LET_THM, field_mult_exp, field_exp_element,
     bls12381_map_g2_power_two_eight, bls12381_map_g2_gamma_power16,
     bls12381_g2_field]
QED

Theorem bls12381_map_g2_gamma_power8_square:
  ss IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier /\
  vv <> bls12381_fp2.sum.id ==>
  bls12381_fp2.prod.exp
    (bls12381_map_g2_gamma_core
      (bls12381_fp2.prod.op (bls12381_fp2.prod.exp ss 2) vv) vv
      p2_minus_9_div_16) 8 =
  bls12381_fp2.prod.exp (bls12381_fp2.prod.exp ss 2) 4
Proof
  rpt strip_tac >>
  `2*((p2_minus_9_div_16+1)*8) = bls12381_p ** 2+7 /\
   (2*(p2_minus_9_div_16+1))*8 = bls12381_p ** 2+7` by EVAL_TAC >>
  asm_simp_tac std_ss
    [bls12381_map_g2_normalized_gamma, GSYM field_exp_mult,
     field_exp_element, bls12381_map_g2_power_q7,
     bls12381_g2_field]
QED

Theorem bls12381_map_g2_power_two_four[local]:
  xx IN bls12381_fp2.carrier ==>
  bls12381_fp2.prod.exp (bls12381_fp2.prod.exp xx 2) 4 =
    bls12381_fp2.prod.exp xx 8
Proof
  simp_tac std_ss
    [GSYM field_exp_mult, bls12381_g2_field]
QED

Theorem bls12381_map_g2_gamma_residual_fourth_square:
  ss IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier /\
    vv <> bls12381_fp2.sum.id /\
  gg = bls12381_map_g2_gamma_core
               (bls12381_fp2.prod.op (bls12381_fp2.prod.exp ss 2) vv) vv
               p2_minus_9_div_16 ==>
  bls12381_fp2.prod.exp
         (bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv) 4 =
       bls12381_fp2.prod.exp
         (bls12381_fp2.prod.op (bls12381_fp2.prod.exp ss 2) vv) 4
Proof
  MAP_EVERY Q.SPEC_TAC [(`gg`, `gg`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  rpt strip_tac >>
  `bls12381_fp2.prod.exp ss 2 IN bls12381_fp2.carrier` by
    metis_tac[field_exp_element, bls12381_g2_field] >>
  `bls12381_map_g2_gamma_core
     (bls12381_fp2.prod.op (bls12381_fp2.prod.exp ss 2) vv) vv
     p2_minus_9_div_16 IN bls12381_fp2.carrier` by
    (asm_simp_tac std_ss [bls12381_map_g2_normalized_gamma] >>
     metis_tac[field_exp_element, bls12381_g2_field]) >>
  asm_simp_tac std_ss
    [LET_THM, field_mult_exp, field_exp_element,
     bls12381_map_g2_power_two_four, bls12381_map_g2_gamma_power8_square,
     bls12381_g2_field]
QED

Theorem bls12381_map_g2_imaginary_square:
  fp2_of_pair bls12381_p (0,1) IN bls12381_fp2.carrier /\
  bls12381_fp2.prod.exp (fp2_of_pair bls12381_p (0,1)) 2 =
    bls12381_fp2.sum.inv bls12381_fp2.prod.id
Proof
  `bls12381$f2mul (0,1) (0,1) = bls12381$f2neg bls12381$f2one` by
    simp[bls12381Theory.f2mul_def, bls12381Theory.fmul_def,
         bls12381Theory.fadd_def, bls12381Theory.fsub_def,
         bls12381Theory.f2neg_def, bls12381Theory.fneg_def,
         bls12381Theory.f2one_def, bls12381Theory.bls12381p_def] >>
  `fp2_of_pair bls12381_p (0,1) IN bls12381_fp2.carrier` by
    metis_tac[bls12381_map_g2_imaginary_rep, fp2_rep_bls12381_carrier] >>
  `bls12381_fp2.prod.op (fp2_of_pair bls12381_p (0,1))
     (fp2_of_pair bls12381_p (0,1)) =
     bls12381_fp2.sum.inv bls12381_fp2.prod.id` by
    metis_tac[bls12381_f2mul_rep, bls12381_f2neg_rep,
              bls12381_f2one_rep, bls12381_map_g2_imaginary_rep,
              fp2_rep_unique] >>
  metis_tac[field_exp_small, bls12381_g2_field]
QED

Theorem bls12381_map_g2_represented_square_value[local]:
  fp2_rep bls12381_p ab aa ==>
  fp2_of_pair bls12381_p (bls12381$f2mul ab ab) =
    bls12381_fp2.prod.exp aa 2
Proof
  strip_tac >>
  `aa IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `fp2_rep bls12381_p (bls12381$f2mul ab ab)
     (bls12381_fp2.prod.op aa aa)` by
    metis_tac[bls12381_f2mul_rep] >>
  metis_tac[bls12381_map_g2_rep_value, field_exp_small,
            bls12381_g2_field]
QED

Theorem bls12381_map_g2_represented_neg_value[local]:
  fp2_rep bls12381_p ab aa ==>
  fp2_of_pair bls12381_p (bls12381$f2neg ab) =
    bls12381_fp2.sum.inv aa
Proof
  metis_tac[bls12381_map_g2_rep_value, bls12381_f2neg_rep]
QED

Theorem bls12381_map_g2_power_product[local]:
  xx IN bls12381_fp2.carrier /\
  fp2_rep bls12381_p a (bls12381_fp2.prod.exp xx m) /\
  fp2_rep bls12381_p b (bls12381_fp2.prod.exp xx n) ==>
  fp2_rep bls12381_p (bls12381$f2mul a b)
    (bls12381_fp2.prod.exp xx (m+n))
Proof
  rpt strip_tac >>
  `bls12381_fp2.prod.exp xx (m+n) =
   bls12381_fp2.prod.op (bls12381_fp2.prod.exp xx m)
     (bls12381_fp2.prod.exp xx n)` by
    metis_tac[field_exp_add, bls12381_g2_field] >>
  metis_tac[bls12381_f2mul_rep]
QED

Theorem bls12381_map_g2_gamma_rep:
  fp2_rep bls12381_p u uu /\ fp2_rep bls12381_p v vv /\
  v2 = bls12381$f2mul v v /\
  v3 = bls12381$f2mul v2 v /\
  v4 = bls12381$f2mul v2 v2 /\
  v7 = bls12381$f2mul v4 v3 /\
  v8 = bls12381$f2mul v4 v4 /\
  temp1 = bls12381$f2mul u v7 /\
  temp2 = bls12381$f2mul temp1 v8 ==>
  fp2_rep bls12381_p
         (bls12381$f2mul (bls12381$f2exp temp2 p2_minus_9_div_16) temp1)
         (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16)
Proof
  MAP_EVERY Q.SPEC_TAC
    [(`temp2`, `temp2`), (`temp1`, `temp1`), (`v8`, `v8`), (`v7`, `v7`), (`v4`, `v4`), (`v3`, `v3`), (`v2`, `v2`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  rpt strip_tac >>
  `vv IN bls12381_fp2.carrier /\ uu IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `fp2_rep bls12381_p v (bls12381_fp2.prod.exp vv 1)` by
    metis_tac[field_exp_1, bls12381_g2_field] >>
  qabbrev_tac `v2 = bls12381$f2mul v v` >>
  `fp2_rep bls12381_p v2 (bls12381_fp2.prod.exp vv 2)` by
    (qunabbrev_tac `v2` >>
     irule (SIMP_RULE std_ss []
       (Q.INST [`m` |-> `1`, `n` |-> `1`]
         bls12381_map_g2_power_product)) >> fs[]) >>
  qabbrev_tac `v3 = bls12381$f2mul v2 v` >>
  `fp2_rep bls12381_p v3 (bls12381_fp2.prod.exp vv 3)` by
    (qunabbrev_tac `v3` >>
     irule (SIMP_RULE std_ss []
       (Q.INST [`m` |-> `2`, `n` |-> `1`]
         bls12381_map_g2_power_product)) >> fs[]) >>
  qabbrev_tac `v4 = bls12381$f2mul v2 v2` >>
  `fp2_rep bls12381_p v4 (bls12381_fp2.prod.exp vv 4)` by
    (qunabbrev_tac `v4` >>
     irule (SIMP_RULE std_ss []
       (Q.INST [`m` |-> `2`, `n` |-> `2`]
         bls12381_map_g2_power_product)) >> fs[]) >>
  qabbrev_tac `v7 = bls12381$f2mul v4 v3` >>
  `fp2_rep bls12381_p v7 (bls12381_fp2.prod.exp vv 7)` by
    (qunabbrev_tac `v7` >>
     irule (SIMP_RULE std_ss []
       (Q.INST [`m` |-> `4`, `n` |-> `3`]
         bls12381_map_g2_power_product)) >> fs[]) >>
  qabbrev_tac `v8 = bls12381$f2mul v4 v4` >>
  `fp2_rep bls12381_p v8 (bls12381_fp2.prod.exp vv 8)` by
    (qunabbrev_tac `v8` >>
     irule (SIMP_RULE std_ss []
       (Q.INST [`m` |-> `4`, `n` |-> `4`]
         bls12381_map_g2_power_product)) >> fs[]) >>
  `fp2_rep bls12381_p (bls12381$f2mul u v7)
     (bls12381_fp2.prod.op uu (bls12381_fp2.prod.exp vv 7))` by
    metis_tac[bls12381_f2mul_rep] >>
  `bls12381_fp2.prod.op
     (bls12381_fp2.prod.op uu (bls12381_fp2.prod.exp vv 7))
     (bls12381_fp2.prod.exp vv 8) =
     bls12381_fp2.prod.op uu (bls12381_fp2.prod.exp vv 15)` by
    asm_simp_tac std_ss
      [field_mult_assoc, GSYM field_exp_add, field_exp_element,
       bls12381_g2_field] >>
  `fp2_rep bls12381_p
     (bls12381$f2mul (bls12381$f2mul u v7) v8)
     (bls12381_fp2.prod.op uu (bls12381_fp2.prod.exp vv 15))` by
    metis_tac[bls12381_f2mul_rep] >>
  `fp2_rep bls12381_p
     (bls12381$f2mul
       (bls12381$f2exp (bls12381$f2mul (bls12381$f2mul u v7) v8)
         p2_minus_9_div_16) (bls12381$f2mul u v7))
     (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16)` by
    (simp_tac std_ss [bls12381_map_g2_gamma_core_def] >>
     metis_tac[bls12381_f2mul_rep, bls12381_f2exp_rep]) >>
  fs[LET_THM, Abbr`v2`, Abbr`v3`, Abbr`v4`, Abbr`v7`, Abbr`v8`]
QED

val bls12381_map_g2_gamma_rep_substituted =
  substitute_equation_premises [`v2`, `v3`, `v4`, `v7`, `v8`, `temp1`, `temp2`] bls12381_map_g2_gamma_rep;

val roots_canonical =
  CONJUNCT1 bls12381_map_g2_search_parameters_canonical;

Theorem bls12381_map_g2_root_square_field_table:
  MAP (\ab. bls12381_fp2.prod.exp (fp2_of_pair bls12381_p ab) 2)
    roots_of_unity_8 =
  [bls12381_fp2.prod.id;
   bls12381_fp2.sum.inv bls12381_fp2.prod.id;
   bls12381_fp2.sum.inv (fp2_of_pair bls12381_p (0,1));
   fp2_of_pair bls12381_p (0,1)]
Proof
  `MAP (\ab. bls12381_fp2.prod.exp (fp2_of_pair bls12381_p ab) 2)
     roots_of_unity_8 =
   MAP (fp2_of_pair bls12381_p)
     (MAP (\ab. bls12381$f2mul ab ab) roots_of_unity_8)` by
    (simp_tac std_ss [MAP_MAP_o, combinTheory.o_DEF] >>
     irule MAP_CONG >> rw[] >>
     irule EQ_SYM >>
     irule bls12381_map_g2_represented_square_value >>
     metis_tac[REWRITE_RULE [EVERY_MEM] roots_canonical]) >>
  `fp2_of_pair bls12381_p bls12381$f2one = bls12381_fp2.prod.id /\
   fp2_of_pair bls12381_p (bls12381$f2neg bls12381$f2one) =
     bls12381_fp2.sum.inv bls12381_fp2.prod.id /\
   fp2_of_pair bls12381_p (bls12381$f2neg (0,1)) =
     bls12381_fp2.sum.inv (fp2_of_pair bls12381_p (0,1))` by
    metis_tac[bls12381_map_g2_rep_value,
              bls12381_map_g2_represented_neg_value,
              bls12381_f2one_rep, bls12381_map_g2_imaginary_rep] >>
  fs[bls12381_map_g2_root_square_parameters]
QED

Theorem bls12381_map_g2_correction_factor[local]:
  !(r:'a Ring) rr gg vv.
    rr IN ring_carrier r /\ gg IN ring_carrier r /\
    vv IN ring_carrier r ==>
    ring_mul r (ring_pow r (ring_mul r rr gg) 2) vv =
      ring_mul r (ring_pow r rr 2)
        (ring_mul r (ring_pow r gg 2) vv)
Proof
  ringLib.RING_TAC
QED

val correction_factor_field = SIMP_RULE std_ss [fp2_ring_ops]
  (Q.ISPEC `toRing bls12381_fp2` bls12381_map_g2_correction_factor);

Theorem bls12381_map_g2_root_correctors:
  aa IN bls12381_fp2.carrier /\ uu IN bls12381_fp2.carrier /\
  bls12381_fp2.prod.exp aa 4 = bls12381_fp2.prod.exp uu 4 ==>
  MEM uu
    (MAP (\rr. bls12381_fp2.prod.op
                 (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p rr) 2) aa)
       roots_of_unity_8)
Proof
  rpt strip_tac >>
  `uu = aa \/ uu = bls12381_fp2.sum.inv aa \/
   uu = bls12381_fp2.prod.op (fp2_of_pair bls12381_p (0,1)) aa \/
   uu = bls12381_fp2.sum.inv
          (bls12381_fp2.prod.op (fp2_of_pair bls12381_p (0,1)) aa)` by
    metis_tac[bls12381_map_g2_fourth_roots,
              bls12381_map_g2_imaginary_square] >>
  `MAP (\rr. bls12381_fp2.prod.op
                (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p rr) 2) aa)
     roots_of_unity_8 =
   MAP (\cc. bls12381_fp2.prod.op cc aa)
     (MAP (\rr. bls12381_fp2.prod.exp
                  (fp2_of_pair bls12381_p rr) 2) roots_of_unity_8)` by
    simp[MAP_MAP_o, combinTheory.o_DEF] >>
  asm_simp_tac std_ss
    [bls12381_map_g2_root_square_field_table, MAP, MEM,
     field_mult_lneg, field_mult_lone, field_one_element,
     bls12381_map_g2_imaginary_square,
     bls12381_g2_field] >>
  metis_tac[]
QED

Theorem bls12381_map_g2_root_test_equation:
  fp2_of_pair bls12381_p rr IN bls12381_fp2.carrier /\
  gg IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier ==>
  (bls12381_map_g2_root_test gg uu vv rr <=>
   bls12381_fp2.prod.op
     (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p rr) 2)
     (bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv) = uu)
Proof
  rpt strip_tac >>
  `bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr) gg
     IN bls12381_fp2.carrier` by
    metis_tac[field_mult_element, bls12381_g2_field] >>
  `bls12381_fp2.prod.op
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr) gg)
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr) gg) =
   bls12381_fp2.prod.exp
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr) gg) 2` by
    metis_tac[field_exp_small, bls12381_g2_field] >>
  asm_simp_tac std_ss
    [bls12381_map_g2_root_test_def, LET_THM, correction_factor_field]
QED

Theorem bls12381_map_g2_root_correction_exists:
  gg IN bls12381_fp2.carrier /\ uu IN bls12381_fp2.carrier /\
  vv IN bls12381_fp2.carrier /\
  bls12381_fp2.prod.exp
    (bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv) 4 =
      bls12381_fp2.prod.exp uu 4 ==>
  ?rr. MEM rr roots_of_unity_8 /\ bls12381_map_g2_root_test gg uu vv rr
Proof
  rpt strip_tac >>
  `bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv
     IN bls12381_fp2.carrier` by
    metis_tac[field_exp_element, field_mult_element,
              bls12381_g2_field] >>
  `MEM uu
     (MAP (\rr. bls12381_fp2.prod.op
       (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p rr) 2)
       (bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv))
       roots_of_unity_8)` by
    metis_tac[bls12381_map_g2_root_correctors] >>
  fs[MEM_MAP] >> rename1 `MEM rr roots_of_unity_8` >>
  `fp2_rep bls12381_p rr (fp2_of_pair bls12381_p rr)` by
    metis_tac[REWRITE_RULE [EVERY_MEM] roots_canonical] >>
  `fp2_of_pair bls12381_p rr IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  qexists_tac `rr` >>
  asm_simp_tac std_ss [bls12381_map_g2_root_test_equation]
QED

Theorem bls12381_map_g2_find_sqrt_flag:
  !rs.
    EVERY (\ab. fp2_rep bls12381_p ab (fp2_of_pair bls12381_p ab)) rs ==>
    !g u v gg uu vv.
      fp2_rep bls12381_p g gg /\ fp2_rep bls12381_p u uu /\
      fp2_rep bls12381_p v vv ==>
      (FST (find_sqrt_fq2 g u v rs) <=>
       ?rr. MEM rr rs /\ bls12381_map_g2_root_test gg uu vv rr)
Proof
  Induct >> simp[find_sqrt_fq2_def] >>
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
  Cases_on `bls12381_map_g2_root_test gg uu vv h` >>
  fs[] >> metis_tac[]
QED

Theorem bls12381_map_g2_sqrt_candidate_flag:
  fp2_rep bls12381_p u uu /\ fp2_rep bls12381_p v vv ==>
  (FST (sqrt_div_fq2 u v) <=>
   ?rr. MEM rr roots_of_unity_8 /\
     bls12381_map_g2_root_test
       (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16) uu vv rr)
Proof
  rpt strip_tac >>
  simp_tac std_ss [sqrt_div_fq2_def, LET_THM] >>
  irule (MP (Q.SPEC `roots_of_unity_8`
              bls12381_map_g2_find_sqrt_flag) roots_canonical) >>
  asm_rewrite_tac[] >>
  metis_tac[SIMP_RULE std_ss [LET_THM] bls12381_map_g2_gamma_rep_substituted]
QED

Theorem bls12381_map_g2_gamma_closed:
  uu IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier ==>
  bls12381_map_g2_gamma_core uu vv nn IN bls12381_fp2.carrier
Proof
  simp_tac std_ss [bls12381_map_g2_gamma_core_def] >>
  metis_tac[field_mult_element, field_exp_element,
            bls12381_g2_field]
QED

Theorem bls12381_map_g2_sqrt_nonzero_complete:
  fp2_rep bls12381_p u uu /\ fp2_rep bls12381_p v vv /\
  vv <> bls12381_fp2.sum.id ==>
  (FST (sqrt_div_fq2 u v) <=>
   ?yy. yy IN bls12381_fp2.carrier /\
     bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy) vv = uu)
Proof
  rpt strip_tac >>
  `uu IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16
     IN bls12381_fp2.carrier` by
    metis_tac[bls12381_map_g2_gamma_closed] >>
  `(FST (sqrt_div_fq2 u v) <=>
    ?rr. MEM rr roots_of_unity_8 /\
      bls12381_map_g2_root_test
        (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16) uu vv rr)` by
    metis_tac[bls12381_map_g2_sqrt_candidate_flag] >>
  asm_simp_tac std_ss [] >> eq_tac
  >- (rpt strip_tac >> rename1 `MEM rr roots_of_unity_8` >>
      `fp2_rep bls12381_p rr (fp2_of_pair bls12381_p rr)` by
        metis_tac[REWRITE_RULE [EVERY_MEM] roots_canonical] >>
      `fp2_of_pair bls12381_p rr IN bls12381_fp2.carrier` by
        metis_tac[fp2_rep_bls12381_carrier] >>
      qexists_tac `bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr)
        (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16)` >>
      fs[bls12381_map_g2_root_test_def] >>
      metis_tac[field_mult_element, bls12381_g2_field]) >>
  rpt strip_tac >>
  rename1 `bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy) vv = uu` >>
  `uu = bls12381_fp2.prod.op (bls12381_fp2.prod.exp yy 2) vv` by
    metis_tac[field_exp_small, bls12381_g2_field] >>
  `bls12381_fp2.prod.exp
     (bls12381_fp2.prod.op
       (bls12381_fp2.prod.exp
         (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16) 2) vv) 4 =
   bls12381_fp2.prod.exp uu 4` by
    (fs[] >>
     metis_tac[SIMP_RULE std_ss [LET_THM]
       (substitute_equation_premises [`gg`] bls12381_map_g2_gamma_residual_fourth_square)]) >>
  metis_tac[bls12381_map_g2_root_correction_exists]
QED

val etas_canonical =
  CONJUNCT2 bls12381_map_g2_search_parameters_canonical;

Theorem bls12381_map_g2_eta_head_rep[local]:
  fp2_rep bls12381_p (EL 0 etas_g2)
    (fp2_of_pair bls12381_p (EL 0 etas_g2))
Proof
  simp[etas_g2_def, fp2_rep_def, bls12381_p_def]
QED

Theorem bls12381_map_g2_z_pair_rep[local]:
  fp2_rep bls12381_p iso_3_z (fp2_of_pair bls12381_p iso_3_z)
Proof
  simp[iso_3_z_def, fp2_rep_def, bls12381Theory.fsub_def,
       bls12381Theory.bls12381p_def, bls12381_p_def]
QED

Theorem bls12381_map_g2_eta_square_rep[local]:
  fp2_rep bls12381_p
    (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2))
    (bls12381_fp2.prod.exp
      (fp2_of_pair bls12381_p (EL 0 etas_g2)) 2)
Proof
  `fp2_of_pair bls12381_p (EL 0 etas_g2) IN bls12381_fp2.carrier` by
    metis_tac[bls12381_map_g2_eta_head_rep, fp2_rep_bls12381_carrier] >>
  `fp2_rep bls12381_p
     (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2))
     (bls12381_fp2.prod.op
       (fp2_of_pair bls12381_p (EL 0 etas_g2))
       (fp2_of_pair bls12381_p (EL 0 etas_g2)))` by
    metis_tac[bls12381_map_g2_eta_head_rep, bls12381_f2mul_rep] >>
  metis_tac[field_exp_small, bls12381_g2_field]
QED

val eta_kk_carrier =
  MATCH_MP fp2_rep_bls12381_carrier bls12381_map_g2_eta_square_rep;
val eta_zz_carrier =
  MATCH_MP fp2_rep_bls12381_carrier bls12381_map_g2_z_pair_rep;

Theorem bls12381_map_g2_eta_raw_square_table[local]:
  MAP (\ab. bls12381$f2mul ab ab) etas_g2 =
    [bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2);
     bls12381$f2neg
       (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2));
     bls12381$f2mul (0,1)
       (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2));
     bls12381$f2neg
       (bls12381$f2mul (0,1)
         (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2)))]
Proof
  mp_tac bls12381_map_g2_eta_parameters >> simp[etas_g2_def]
QED

Theorem bls12381_map_g2_eta_field_fourth:
  bls12381_fp2.prod.exp
    (bls12381_fp2.prod.exp
      (fp2_of_pair bls12381_p (EL 0 etas_g2)) 2) 4 =
  bls12381_fp2.sum.inv
    (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p iso_3_z) 12)
Proof
  `fp2_rep bls12381_p
     (bls12381$f2exp
       (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2)) 4)
     (bls12381_fp2.prod.exp
       (bls12381_fp2.prod.exp
         (fp2_of_pair bls12381_p (EL 0 etas_g2)) 2) 4)` by
    (irule bls12381_f2exp_rep >>
     ACCEPT_TAC bls12381_map_g2_eta_square_rep) >>
  `fp2_rep bls12381_p (bls12381$f2exp iso_3_z 12)
     (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p iso_3_z) 12)` by
    (irule bls12381_f2exp_rep >>
     ACCEPT_TAC bls12381_map_g2_z_pair_rep) >>
  `fp2_rep bls12381_p
     (bls12381$f2neg (bls12381$f2exp iso_3_z 12))
     (bls12381_fp2.sum.inv
       (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p iso_3_z) 12))` by
    metis_tac[bls12381_f2neg_rep] >>
  metis_tac[fp2_rep_unique, bls12381_map_g2_eta_parameters]
QED

Theorem bls12381_map_g2_eta_square_field_table:
  kk = bls12381_fp2.prod.exp
               (fp2_of_pair bls12381_p (EL 0 etas_g2)) 2 ==>
  MAP (\ab. bls12381_fp2.prod.exp (fp2_of_pair bls12381_p ab) 2)
      etas_g2 =
      [kk; bls12381_fp2.sum.inv kk;
       bls12381_fp2.prod.op (fp2_of_pair bls12381_p (0,1)) kk;
       bls12381_fp2.sum.inv
         (bls12381_fp2.prod.op (fp2_of_pair bls12381_p (0,1)) kk)]
Proof
  MAP_EVERY Q.SPEC_TAC [(`kk`, `kk`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  simp_tac std_ss [LET_THM] >>
  `MAP (\ab. bls12381_fp2.prod.exp (fp2_of_pair bls12381_p ab) 2)
     etas_g2 =
   MAP (fp2_of_pair bls12381_p)
     (MAP (\ab. bls12381$f2mul ab ab) etas_g2)` by
    (simp_tac std_ss [MAP_MAP_o, combinTheory.o_DEF] >>
     irule MAP_CONG >> rw[] >>
     irule EQ_SYM >>
     irule bls12381_map_g2_represented_square_value >>
     metis_tac[REWRITE_RULE [EVERY_MEM] etas_canonical]) >>
  `fp2_rep bls12381_p
     (bls12381$f2mul (0,1)
       (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2)))
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p (0,1))
       (bls12381_fp2.prod.exp
         (fp2_of_pair bls12381_p (EL 0 etas_g2)) 2))` by
    metis_tac[bls12381_f2mul_rep, bls12381_map_g2_imaginary_rep,
              bls12381_map_g2_eta_square_rep] >>
  `fp2_of_pair bls12381_p
     (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2)) =
   bls12381_fp2.prod.exp
     (fp2_of_pair bls12381_p (EL 0 etas_g2)) 2` by
    metis_tac[bls12381_map_g2_rep_value,
              bls12381_map_g2_eta_square_rep] >>
  `fp2_of_pair bls12381_p
     (bls12381$f2neg
       (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2))) =
   bls12381_fp2.sum.inv
     (bls12381_fp2.prod.exp
       (fp2_of_pair bls12381_p (EL 0 etas_g2)) 2)` by
    metis_tac[bls12381_map_g2_represented_neg_value,
              bls12381_map_g2_eta_square_rep] >>
  `fp2_of_pair bls12381_p
     (bls12381$f2mul (0,1)
       (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2))) =
   bls12381_fp2.prod.op (fp2_of_pair bls12381_p (0,1))
     (bls12381_fp2.prod.exp
       (fp2_of_pair bls12381_p (EL 0 etas_g2)) 2)` by
    metis_tac[bls12381_map_g2_rep_value] >>
  `fp2_of_pair bls12381_p
     (bls12381$f2neg
       (bls12381$f2mul (0,1)
         (bls12381$f2mul (EL 0 etas_g2) (EL 0 etas_g2)))) =
   bls12381_fp2.sum.inv
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p (0,1))
       (bls12381_fp2.prod.exp
         (fp2_of_pair bls12381_p (EL 0 etas_g2)) 2))` by
    metis_tac[bls12381_map_g2_represented_neg_value] >>
  fs[bls12381_map_g2_eta_raw_square_table]
QED

Theorem bls12381_map_g2_quotient_witness[local]:
  uu IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier /\
  vv <> bls12381_fp2.sum.id ==>
  ?ww. ww IN bls12381_fp2.carrier /\
       uu = bls12381_fp2.prod.op ww vv
Proof
  rpt strip_tac >>
  `bls12381_fp2.prod.inv vv IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op vv (bls12381_fp2.prod.inv vv) =
     bls12381_fp2.prod.id` by
    metis_tac[sw_field_prod_inv, bls12381_g2_field] >>
  `bls12381_fp2.prod.op (bls12381_fp2.prod.inv vv) vv =
     bls12381_fp2.prod.id` by
    metis_tac[field_mult_comm, bls12381_g2_field] >>
  `bls12381_fp2.prod.op
     (bls12381_fp2.prod.op uu (bls12381_fp2.prod.inv vv)) vv = uu` by
    asm_simp_tac std_ss
      [field_mult_assoc, field_mult_rone,
       bls12381_g2_field] >>
  qexists_tac `bls12381_fp2.prod.op uu (bls12381_fp2.prod.inv vv)` >>
  metis_tac[field_mult_element, bls12381_g2_field]
QED

Theorem bls12381_map_g2_gamma_eighth_arbitrary:
  uu IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier /\
    vv <> bls12381_fp2.sum.id /\
  gg = bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16 ==>
  bls12381_fp2.prod.exp
      (bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv) 8 =
    bls12381_fp2.prod.exp uu 8
Proof
  MAP_EVERY Q.SPEC_TAC [(`gg`, `gg`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  rpt strip_tac >>
  `?ww. ww IN bls12381_fp2.carrier /\
        uu = bls12381_fp2.prod.op ww vv` by
    metis_tac[bls12381_map_g2_quotient_witness] >>
  fs[] >> metis_tac[(substitute_equation_premises [`gg`] bls12381_map_g2_gamma_residual_eighth)]
QED

Theorem bls12381_map_g2_power_four_two[local]:
  xx IN bls12381_fp2.carrier ==>
  bls12381_fp2.prod.exp (bls12381_fp2.prod.exp xx 4) 2 =
    bls12381_fp2.prod.exp xx 8
Proof
  simp_tac std_ss
    [GSYM field_exp_mult, bls12381_g2_field]
QED

Theorem bls12381_map_g2_failed_root_moment:
  gg IN bls12381_fp2.carrier /\ uu IN bls12381_fp2.carrier /\
  vv IN bls12381_fp2.carrier /\
  bls12381_fp2.prod.exp
    (bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv) 8 =
    bls12381_fp2.prod.exp uu 8 /\
  ~(?rr. MEM rr roots_of_unity_8 /\
         bls12381_map_g2_root_test gg uu vv rr) ==>
  bls12381_fp2.prod.exp
    (bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv) 4 =
  bls12381_fp2.sum.inv (bls12381_fp2.prod.exp uu 4)
Proof
  rpt strip_tac >>
  `bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv
     IN bls12381_fp2.carrier` by
    metis_tac[field_mult_element, field_exp_element,
              bls12381_g2_field] >>
  `bls12381_fp2.prod.exp
     (bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv) 4
     IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.exp uu 4 IN bls12381_fp2.carrier` by
    metis_tac[field_exp_element, bls12381_g2_field] >>
  `bls12381_fp2.prod.exp
     (bls12381_fp2.prod.exp
       (bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv) 4) 2 =
   bls12381_fp2.prod.exp (bls12381_fp2.prod.exp uu 4) 2` by
    metis_tac[bls12381_map_g2_power_four_two] >>
  metis_tac[bls12381_map_g2_square_roots,
            bls12381_map_g2_root_correction_exists]
QED

Theorem bls12381_map_g2_eta_moment[local]:
  !(r:'a Ring) kk aa zz uu.
  kk IN ring_carrier r /\ aa IN ring_carrier r /\
  zz IN ring_carrier r /\ uu IN ring_carrier r /\
  ring_pow r kk 4 = ring_neg r (ring_pow r zz 12) /\
  ring_pow r aa 4 = ring_neg r (ring_pow r uu 4) ==>
  ring_pow r (ring_mul r kk aa) 4 =
    ring_pow r (ring_mul r (ring_pow r zz 3) uu) 4
Proof
  rpt gen_tac >> strip_tac >> ringLib.RING_TAC
QED

val eta_moment_field = SIMP_RULE std_ss [fp2_ring_ops]
  (Q.ISPEC `toRing bls12381_fp2` bls12381_map_g2_eta_moment);

Theorem bls12381_map_g2_eta_correctors:
  aa IN bls12381_fp2.carrier /\ uu IN bls12381_fp2.carrier /\
  bls12381_fp2.prod.exp aa 4 =
    bls12381_fp2.sum.inv (bls12381_fp2.prod.exp uu 4) ==>
  MEM (bls12381_fp2.prod.op
        (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p iso_3_z) 3) uu)
    (MAP (\rr. bls12381_fp2.prod.op
      (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p rr) 2) aa) etas_g2)
Proof
  rpt strip_tac >>
  qabbrev_tac `kk = bls12381_fp2.prod.exp
    (fp2_of_pair bls12381_p (EL 0 etas_g2)) 2` >>
  qabbrev_tac `zz = fp2_of_pair bls12381_p iso_3_z` >>
  `kk IN bls12381_fp2.carrier /\ zz IN bls12381_fp2.carrier` by
    fs[Abbr`kk`, Abbr`zz`, eta_kk_carrier, eta_zz_carrier] >>
  `bls12381_fp2.prod.op kk aa IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op (bls12381_fp2.prod.exp zz 3) uu
     IN bls12381_fp2.carrier` by
    metis_tac[field_mult_element, field_exp_element,
              bls12381_g2_field] >>
  `bls12381_fp2.prod.exp (bls12381_fp2.prod.op kk aa) 4 =
   bls12381_fp2.prod.exp
     (bls12381_fp2.prod.op (bls12381_fp2.prod.exp zz 3) uu) 4` by
    (irule eta_moment_field >> asm_rewrite_tac[] >>
     qunabbrev_tac `kk` >> qunabbrev_tac `zz` >>
     ACCEPT_TAC bls12381_map_g2_eta_field_fourth) >>
  `bls12381_fp2.prod.op (bls12381_fp2.prod.exp zz 3) uu =
     bls12381_fp2.prod.op kk aa \/
   bls12381_fp2.prod.op (bls12381_fp2.prod.exp zz 3) uu =
     bls12381_fp2.sum.inv (bls12381_fp2.prod.op kk aa) \/
   bls12381_fp2.prod.op (bls12381_fp2.prod.exp zz 3) uu =
     bls12381_fp2.prod.op (fp2_of_pair bls12381_p (0,1))
       (bls12381_fp2.prod.op kk aa) \/
   bls12381_fp2.prod.op (bls12381_fp2.prod.exp zz 3) uu =
     bls12381_fp2.sum.inv
       (bls12381_fp2.prod.op (fp2_of_pair bls12381_p (0,1))
         (bls12381_fp2.prod.op kk aa))` by
    metis_tac[bls12381_map_g2_fourth_roots,
              bls12381_map_g2_imaginary_square] >>
  `MAP (\rr. bls12381_fp2.prod.op
       (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p rr) 2) aa) etas_g2 =
   MAP (\cc. bls12381_fp2.prod.op cc aa)
     (MAP (\rr. bls12381_fp2.prod.exp
       (fp2_of_pair bls12381_p rr) 2) etas_g2)` by
    simp[MAP_MAP_o, combinTheory.o_DEF] >>
  qunabbrev_tac `kk` >> qunabbrev_tac `zz` >>
  asm_simp_tac std_ss
    [SIMP_RULE std_ss [LET_THM] (substitute_equation_premises
        [`kk`]
        bls12381_map_g2_eta_square_field_table),
     MAP, MEM, field_mult_lneg, field_mult_assoc, field_mult_element,
     field_exp_element, bls12381_map_g2_imaginary_square,
     bls12381_g2_field] >>
  metis_tac[]
QED

Theorem bls12381_map_g2_gamma_zero_denominator:
  uu IN bls12381_fp2.carrier ==>
  bls12381_map_g2_gamma_core uu bls12381_fp2.sum.id nn =
    bls12381_fp2.sum.id
Proof
  strip_tac >> Cases_on `nn = 0` >>
  asm_simp_tac std_ss
    [bls12381_map_g2_gamma_core_def, field_zero_exp,
     field_mult_rzero, field_mult_lzero, field_zero_element,
     field_one_element, bls12381_g2_field]
QED

Theorem bls12381_map_g2_root_test_zero[local]:
  fp2_of_pair bls12381_p rr IN bls12381_fp2.carrier ==>
  (bls12381_map_g2_root_test bls12381_fp2.sum.id uu
     bls12381_fp2.sum.id rr <=> uu = bls12381_fp2.sum.id)
Proof
  strip_tac >>
  asm_simp_tac std_ss
    [bls12381_map_g2_root_test_def, LET_THM,
     field_mult_rzero, field_mult_lzero, field_zero_element,
     bls12381_g2_field] >>
  metis_tac[]
QED

Theorem bls12381_map_g2_find_sqrt_fallback:
  !rs. ~FST (find_sqrt_fq2 g u v rs) ==>
       SND (find_sqrt_fq2 g u v rs) = g
Proof
  Induct >> rw[find_sqrt_fq2_def] >> fs[]
QED

Theorem bls12381_map_g2_find_sqrt_sound:
  !rs.
    EVERY (\ab. fp2_rep bls12381_p ab (fp2_of_pair bls12381_p ab)) rs ==>
    !g u v gg uu vv.
      fp2_rep bls12381_p g gg /\ fp2_rep bls12381_p u uu /\
      fp2_rep bls12381_p v vv ==>
      ?yy. fp2_rep bls12381_p (SND (find_sqrt_fq2 g u v rs)) yy /\
           (FST (find_sqrt_fq2 g u v rs) ==>
            bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy) vv = uu)
Proof
  Induct >- (simp[find_sqrt_fq2_def] >> metis_tac[]) >>
  simp[find_sqrt_fq2_def] >> rpt strip_tac >>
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
  Cases_on `bls12381_map_g2_root_test gg uu vv h`
  >- (qexists_tac `bls12381_fp2.prod.op (fp2_of_pair bls12381_p h) gg` >>
      fs[bls12381_map_g2_root_test_def]) >>
  fs[] >> metis_tac[]
QED

Theorem bls12381_map_g2_sqrt_sound:
  fp2_rep bls12381_p u uu /\ fp2_rep bls12381_p v vv ==>
  ?yy. fp2_rep bls12381_p (SND (sqrt_div_fq2 u v)) yy /\
       (FST (sqrt_div_fq2 u v) ==>
        bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy) vv = uu)
Proof
  rpt strip_tac >>
  simp_tac std_ss [sqrt_div_fq2_def, LET_THM] >>
  irule (MP (Q.SPEC `roots_of_unity_8`
              bls12381_map_g2_find_sqrt_sound) roots_canonical) >>
  CONJ_TAC
  >- (qexists_tac `bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16` >>
      irule (SIMP_RULE std_ss [LET_THM] bls12381_map_g2_gamma_rep_substituted) >>
      asm_rewrite_tac[]) >>
  asm_rewrite_tac[]
QED

Theorem bls12381_map_g2_sqrt_fallback_rep:
  fp2_rep bls12381_p u uu /\ fp2_rep bls12381_p v vv /\
  ~FST (sqrt_div_fq2 u v) ==>
  fp2_rep bls12381_p (SND (sqrt_div_fq2 u v))
    (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16)
Proof
  simp_tac std_ss [sqrt_div_fq2_def, LET_THM] >>
  rpt strip_tac >>
  asm_simp_tac std_ss [bls12381_map_g2_find_sqrt_fallback] >>
  irule (SIMP_RULE std_ss [LET_THM] bls12381_map_g2_gamma_rep_substituted) >>
  asm_rewrite_tac[]
QED

Theorem bls12381_map_g2_eta_correction_exists:
  gg IN bls12381_fp2.carrier /\ uu IN bls12381_fp2.carrier /\
  vv IN bls12381_fp2.carrier /\
  bls12381_fp2.prod.exp
    (bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv) 4 =
    bls12381_fp2.sum.inv (bls12381_fp2.prod.exp uu 4) ==>
  ?rr. MEM rr etas_g2 /\
    bls12381_map_g2_root_test gg
      (bls12381_fp2.prod.op
        (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p iso_3_z) 3) uu)
      vv rr
Proof
  rpt strip_tac >>
  `bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv
     IN bls12381_fp2.carrier` by
    metis_tac[field_exp_element, field_mult_element,
              bls12381_g2_field] >>
  `MEM (bls12381_fp2.prod.op
         (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p iso_3_z) 3) uu)
     (MAP (\rr. bls12381_fp2.prod.op
       (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p rr) 2)
       (bls12381_fp2.prod.op (bls12381_fp2.prod.exp gg 2) vv)) etas_g2)` by
    metis_tac[bls12381_map_g2_eta_correctors] >>
  fs[MEM_MAP] >> rename1 `MEM rr etas_g2` >>
  `fp2_rep bls12381_p rr (fp2_of_pair bls12381_p rr)` by
    metis_tac[REWRITE_RULE [EVERY_MEM] etas_canonical] >>
  `fp2_of_pair bls12381_p rr IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  qexists_tac `rr` >>
  asm_simp_tac std_ss [bls12381_map_g2_root_test_equation]
QED

Theorem bls12381_map_g2_eta_scale[local]:
  !(r:'a Ring) ee gg vv zz tt uu.
  ee IN ring_carrier r /\ gg IN ring_carrier r /\
  vv IN ring_carrier r /\ zz IN ring_carrier r /\
  tt IN ring_carrier r /\ uu IN ring_carrier r /\
  ring_mul r (ring_pow r (ring_mul r ee gg) 2) vv =
    ring_mul r (ring_pow r zz 3) uu ==>
  ring_mul r
    (ring_pow r (ring_mul r ee (ring_mul r gg (ring_pow r tt 3))) 2) vv =
  ring_mul r (ring_pow r (ring_mul r zz (ring_pow r tt 2)) 3) uu
Proof
  ringLib.RING_TAC
QED

val eta_scale_field = SIMP_RULE std_ss [fp2_ring_ops]
  (Q.ISPEC `toRing bls12381_fp2` bls12381_map_g2_eta_scale);

Theorem bls12381_map_g2_find_some[local]:
  !rs. (?rr. MEM rr rs /\ pp rr) ==>
       ?rr. FIND pp rs = SOME rr /\ MEM rr rs /\ pp rr
Proof
  Induct >> simp[FIND_thm] >> rw[] >> Cases_on `pp h` >>
  fs[] >> metis_tac[]
QED

Theorem bls12381_map_g2_root_test_scale:
  fp2_of_pair bls12381_p rr IN bls12381_fp2.carrier /\
  gg IN bls12381_fp2.carrier /\ uu IN bls12381_fp2.carrier /\
  vv IN bls12381_fp2.carrier /\ zz IN bls12381_fp2.carrier /\
  tt IN bls12381_fp2.carrier /\
  bls12381_map_g2_root_test gg
    (bls12381_fp2.prod.op (bls12381_fp2.prod.exp zz 3) uu) vv rr ==>
  bls12381_map_g2_root_test
    (bls12381_fp2.prod.op gg (bls12381_fp2.prod.exp tt 3))
    (bls12381_fp2.prod.op
      (bls12381_fp2.prod.exp
        (bls12381_fp2.prod.op zz (bls12381_fp2.prod.exp tt 2)) 3) uu)
    vv rr
Proof
  rpt strip_tac >>
  `bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr) gg
     IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr)
     (bls12381_fp2.prod.op gg (bls12381_fp2.prod.exp tt 3))
     IN bls12381_fp2.carrier` by
    asm_simp_tac std_ss
      [field_mult_element, field_exp_element,
       bls12381_g2_field] >>
  `bls12381_fp2.prod.op
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr) gg)
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr) gg) =
   bls12381_fp2.prod.exp
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr) gg) 2 /\
   bls12381_fp2.prod.op
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr)
       (bls12381_fp2.prod.op gg (bls12381_fp2.prod.exp tt 3)))
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr)
       (bls12381_fp2.prod.op gg (bls12381_fp2.prod.exp tt 3))) =
   bls12381_fp2.prod.exp
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr)
       (bls12381_fp2.prod.op gg (bls12381_fp2.prod.exp tt 3))) 2` by
    metis_tac[field_exp_small, bls12381_g2_field] >>
  `bls12381_fp2.prod.op
     (bls12381_fp2.prod.exp
       (bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr) gg) 2) vv =
   bls12381_fp2.prod.op (bls12381_fp2.prod.exp zz 3) uu` by
    fs[bls12381_map_g2_root_test_def] >>
  `bls12381_fp2.prod.op
     (bls12381_fp2.prod.exp
       (bls12381_fp2.prod.op (fp2_of_pair bls12381_p rr)
         (bls12381_fp2.prod.op gg (bls12381_fp2.prod.exp tt 3))) 2) vv =
   bls12381_fp2.prod.op
     (bls12381_fp2.prod.exp
       (bls12381_fp2.prod.op zz (bls12381_fp2.prod.exp tt 2)) 3) uu` by
    (irule eta_scale_field >> asm_rewrite_tac[]) >>
  asm_simp_tac std_ss [bls12381_map_g2_root_test_def, LET_THM]
QED

Theorem bls12381_map_g2_eta_scaled_exists:
  uu IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier /\
  tt IN bls12381_fp2.carrier /\ vv <> bls12381_fp2.sum.id /\
  ~(?rr. MEM rr roots_of_unity_8 /\
         bls12381_map_g2_root_test
           (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16) uu vv rr) ==>
  ?eta. MEM eta etas_g2 /\
    bls12381_map_g2_root_test
      (bls12381_fp2.prod.op
        (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16)
        (bls12381_fp2.prod.exp tt 3))
      (bls12381_fp2.prod.op
        (bls12381_fp2.prod.exp
          (bls12381_fp2.prod.op (fp2_of_pair bls12381_p iso_3_z)
            (bls12381_fp2.prod.exp tt 2)) 3) uu) vv eta
Proof
  rpt strip_tac >>
  `bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16
     IN bls12381_fp2.carrier` by
    metis_tac[bls12381_map_g2_gamma_closed] >>
  `bls12381_fp2.prod.exp
     (bls12381_fp2.prod.op
       (bls12381_fp2.prod.exp
         (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16) 2) vv) 8 =
   bls12381_fp2.prod.exp uu 8` by
    metis_tac[SIMP_RULE std_ss [LET_THM]
      (substitute_equation_premises [`gg`] bls12381_map_g2_gamma_eighth_arbitrary)] >>
  `bls12381_fp2.prod.exp
     (bls12381_fp2.prod.op
       (bls12381_fp2.prod.exp
         (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16) 2) vv) 4 =
   bls12381_fp2.sum.inv (bls12381_fp2.prod.exp uu 4)` by
    metis_tac[bls12381_map_g2_failed_root_moment] >>
  `?eta. MEM eta etas_g2 /\
     bls12381_map_g2_root_test
       (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16)
       (bls12381_fp2.prod.op
         (bls12381_fp2.prod.exp (fp2_of_pair bls12381_p iso_3_z) 3) uu)
       vv eta` by
    metis_tac[bls12381_map_g2_eta_correction_exists] >>
  `fp2_rep bls12381_p eta (fp2_of_pair bls12381_p eta)` by
    metis_tac[REWRITE_RULE [EVERY_MEM] etas_canonical] >>
  `fp2_of_pair bls12381_p eta IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  qexists_tac `eta` >> CONJ_TAC >- asm_rewrite_tac[] >>
  irule bls12381_map_g2_root_test_scale >>
  asm_simp_tac std_ss [eta_zz_carrier]
QED

Theorem bls12381_map_g2_sqrt_zero_denominator:
  fp2_rep bls12381_p u uu /\ fp2_rep bls12381_p v vv /\
  vv = bls12381_fp2.sum.id ==>
  (FST (sqrt_div_fq2 u v) <=> uu = bls12381_fp2.sum.id)
Proof
  rpt strip_tac >>
  `uu IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16 =
     bls12381_fp2.sum.id` by
    metis_tac[bls12381_map_g2_gamma_zero_denominator] >>
  `(FST (sqrt_div_fq2 u v) <=>
    ?rr. MEM rr roots_of_unity_8 /\
      bls12381_map_g2_root_test
        (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16) uu vv rr)` by
    metis_tac[bls12381_map_g2_sqrt_candidate_flag] >>
  `!rr. MEM rr roots_of_unity_8 ==>
    (bls12381_map_g2_root_test
       (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16) uu vv rr <=>
     uu = bls12381_fp2.sum.id)` by
    (rpt strip_tac >>
     `fp2_rep bls12381_p rr (fp2_of_pair bls12381_p rr)` by
       metis_tac[REWRITE_RULE [EVERY_MEM] roots_canonical] >>
     `fp2_of_pair bls12381_p rr IN bls12381_fp2.carrier` by
       metis_tac[fp2_rep_bls12381_carrier] >>
     metis_tac[bls12381_map_g2_root_test_zero]) >>
  `?rr. MEM rr roots_of_unity_8` by
    (qexists_tac `EL 0 roots_of_unity_8` >> simp[roots_of_unity_8_def]) >>
  metis_tac[]
QED

Theorem bls12381_map_g2_sqrt_complete:
  fp2_rep bls12381_p u uu /\ fp2_rep bls12381_p v vv ==>
  (FST (sqrt_div_fq2 u v) <=>
   ?yy. yy IN bls12381_fp2.carrier /\
        bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy) vv = uu)
Proof
  rpt strip_tac >> Cases_on `vv = bls12381_fp2.sum.id`
  >- (`(?yy. yy IN bls12381_fp2.carrier /\
          bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy) vv = uu) <=>
       uu = bls12381_fp2.sum.id` by
        (eq_tac
         >- (rpt strip_tac >>
             `bls12381_fp2.prod.op yy yy IN bls12381_fp2.carrier` by
               metis_tac[field_mult_element,
                         bls12381_g2_field] >>
             metis_tac[field_mult_rzero,
                       bls12381_g2_field]) >>
         strip_tac >> qexists_tac `bls12381_fp2.sum.id` >>
         asm_simp_tac std_ss
           [field_zero_element, field_mult_lzero,
            bls12381_g2_field]) >>
      metis_tac[bls12381_map_g2_sqrt_zero_denominator]) >>
  metis_tac[bls12381_map_g2_sqrt_nonzero_complete]
QED

Theorem bls12381_map_g2_find_eta_sound:
  !rs.
    EVERY (\ab. fp2_rep bls12381_p ab (fp2_of_pair bls12381_p ab)) rs ==>
    !g u v gg uu vv.
      fp2_rep bls12381_p g gg /\ fp2_rep bls12381_p u uu /\
      fp2_rep bls12381_p v vv /\
      (?rr. MEM rr rs /\ bls12381_map_g2_root_test gg uu vv rr) ==>
      ?yy. fp2_rep bls12381_p (find_eta_fq2 g u v rs) yy /\
           bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy) vv = uu
Proof
  rpt strip_tac >>
  `?eta. FIND (bls12381_map_g2_root_test gg uu vv) rs = SOME eta /\
         MEM eta rs /\ bls12381_map_g2_root_test gg uu vv eta` by
    metis_tac[bls12381_map_g2_find_some] >>
  `fp2_rep bls12381_p (find_eta_fq2 g u v rs)
     (case FIND (bls12381_map_g2_root_test gg uu vv) rs of
        NONE => gg
      | SOME ab => bls12381_fp2.prod.op (fp2_of_pair bls12381_p ab) gg)` by
    (irule bls12381_map_g2_find_eta_selection >> asm_rewrite_tac[]) >>
  qexists_tac `bls12381_fp2.prod.op (fp2_of_pair bls12381_p eta) gg` >>
  fs[bls12381_map_g2_root_test_def] >>
  qpat_x_assum `FIND _ _ = SOME _`
    (fn th => fs[th, optionTheory.option_CLAUSES])
QED

val eta_search_sound =
  MP (Q.SPEC `etas_g2` bls12381_map_g2_find_eta_sound) etas_canonical;

Theorem bls12381_map_g2_small_powers_rep[local]:
  fp2_rep bls12381_p t tt ==>
  fp2_rep bls12381_p (bls12381$f2mul t t)
    (bls12381_fp2.prod.exp tt 2) /\
  fp2_rep bls12381_p (bls12381$f2mul (bls12381$f2mul t t) t)
    (bls12381_fp2.prod.exp tt 3) /\
  fp2_rep bls12381_p (bls12381$f2mul t (bls12381$f2mul t t))
    (bls12381_fp2.prod.exp tt 3)
Proof
  strip_tac >>
  `tt IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `fp2_rep bls12381_p t (bls12381_fp2.prod.exp tt 1)` by
    metis_tac[field_exp_1, bls12381_g2_field] >>
  `fp2_rep bls12381_p (bls12381$f2mul t t)
     (bls12381_fp2.prod.exp tt 2)` by
    (irule (SIMP_RULE std_ss []
      (Q.INST [`m` |-> `1`, `n` |-> `1`]
        bls12381_map_g2_power_product)) >> fs[]) >>
  `fp2_rep bls12381_p (bls12381$f2mul (bls12381$f2mul t t) t)
     (bls12381_fp2.prod.exp tt 3)` by
    (irule (SIMP_RULE std_ss []
      (Q.INST [`m` |-> `2`, `n` |-> `1`]
        bls12381_map_g2_power_product)) >> fs[]) >>
  `fp2_rep bls12381_p (bls12381$f2mul t (bls12381$f2mul t t))
     (bls12381_fp2.prod.exp tt 3)` by
    (irule (SIMP_RULE std_ss []
      (Q.INST [`m` |-> `1`, `n` |-> `2`]
        bls12381_map_g2_power_product)) >> fs[]) >>
  asm_rewrite_tac[]
QED

Theorem bls12381_map_g2_eta_nonsquare_correct:
  fp2_rep bls12381_p u uu /\ fp2_rep bls12381_p v vv /\
    fp2_rep bls12381_p t tt /\ vv <> bls12381_fp2.sum.id /\
    ~FST (sqrt_div_fq2 u v) /\
  t2 = bls12381$f2mul t t /\
  z_t2 = bls12381$f2mul iso_3_z t2 /\
  sqrt_cand = bls12381$f2mul (SND (sqrt_div_fq2 u v))
                      (bls12381$f2mul t2 t) /\
  u_new = bls12381$f2mul
                  (bls12381$f2mul z_t2 (bls12381$f2mul z_t2 z_t2)) u ==>
  ?yy. fp2_rep bls12381_p (find_eta_fq2 sqrt_cand u_new v etas_g2) yy /\
         bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy) vv =
         bls12381_fp2.prod.op
           (bls12381_fp2.prod.exp
             (bls12381_fp2.prod.op (fp2_of_pair bls12381_p iso_3_z)
               (bls12381_fp2.prod.exp tt 2)) 3) uu
Proof
  MAP_EVERY Q.SPEC_TAC
    [(`u_new`, `u_new`), (`sqrt_cand`, `sqrt_cand`), (`z_t2`, `z_t2`), (`t2`, `t2`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  rpt strip_tac >> simp_tac std_ss [LET_THM] >>
  qabbrev_tac `t2 = bls12381$f2mul t t` >>
  qabbrev_tac `z_t2 = bls12381$f2mul iso_3_z t2` >>
  qabbrev_tac `sqrt_cand = bls12381$f2mul (SND (sqrt_div_fq2 u v))
    (bls12381$f2mul t2 t)` >>
  qabbrev_tac `u_new = bls12381$f2mul
    (bls12381$f2mul z_t2 (bls12381$f2mul z_t2 z_t2)) u` >>
  `uu IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier /\
   tt IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `fp2_rep bls12381_p (SND (sqrt_div_fq2 u v))
     (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16)` by
    metis_tac[bls12381_map_g2_sqrt_fallback_rep] >>
  `fp2_rep bls12381_p t2 (bls12381_fp2.prod.exp tt 2) /\
   fp2_rep bls12381_p (bls12381$f2mul t2 t)
     (bls12381_fp2.prod.exp tt 3)` by
    (fs[Abbr`t2`] >> metis_tac[bls12381_map_g2_small_powers_rep]) >>
  `fp2_rep bls12381_p z_t2
     (bls12381_fp2.prod.op (fp2_of_pair bls12381_p iso_3_z)
       (bls12381_fp2.prod.exp tt 2))` by
    (qunabbrev_tac `z_t2` >>
     metis_tac[bls12381_map_g2_z_pair_rep, bls12381_f2mul_rep]) >>
  `fp2_rep bls12381_p sqrt_cand
     (bls12381_fp2.prod.op
       (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16)
       (bls12381_fp2.prod.exp tt 3))` by
    (qunabbrev_tac `sqrt_cand` >> metis_tac[bls12381_f2mul_rep]) >>
  `fp2_rep bls12381_p u_new
     (bls12381_fp2.prod.op
       (bls12381_fp2.prod.exp
         (bls12381_fp2.prod.op (fp2_of_pair bls12381_p iso_3_z)
           (bls12381_fp2.prod.exp tt 2)) 3) uu)` by
    (qunabbrev_tac `u_new` >>
     `fp2_rep bls12381_p
        (bls12381$f2mul z_t2 (bls12381$f2mul z_t2 z_t2))
        (bls12381_fp2.prod.exp
          (bls12381_fp2.prod.op (fp2_of_pair bls12381_p iso_3_z)
            (bls12381_fp2.prod.exp tt 2)) 3)` by
       metis_tac[bls12381_map_g2_small_powers_rep] >>
     metis_tac[bls12381_f2mul_rep]) >>
  `~(?rr. MEM rr roots_of_unity_8 /\
      bls12381_map_g2_root_test
        (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16) uu vv rr)` by
    metis_tac[bls12381_map_g2_sqrt_candidate_flag] >>
  `?eta. MEM eta etas_g2 /\
     bls12381_map_g2_root_test
       (bls12381_fp2.prod.op
         (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16)
         (bls12381_fp2.prod.exp tt 3))
       (bls12381_fp2.prod.op
         (bls12381_fp2.prod.exp
           (bls12381_fp2.prod.op (fp2_of_pair bls12381_p iso_3_z)
             (bls12381_fp2.prod.exp tt 2)) 3) uu) vv eta` by
    (irule bls12381_map_g2_eta_scaled_exists >> asm_rewrite_tac[]) >>
  metis_tac[Q.SPECL
    [`sqrt_cand`, `u_new`, `v`,
     `bls12381_fp2.prod.op
       (bls12381_map_g2_gamma_core uu vv p2_minus_9_div_16)
       (bls12381_fp2.prod.exp tt 3)`,
     `bls12381_fp2.prod.op
       (bls12381_fp2.prod.exp
         (bls12381_fp2.prod.op (fp2_of_pair bls12381_p iso_3_z)
           (bls12381_fp2.prod.exp tt 2)) 3) uu`,
     `vv`] eta_search_sound]
QED

Theorem bls12381_map_g2_auxiliary_nonzero:
  bls12381_map_g2_a IN bls12381_fp2.carrier /\
  bls12381_map_g2_b IN bls12381_fp2.carrier /\
  bls12381_map_g2_z IN bls12381_fp2.carrier /\
  bls12381_map_g2_a <> bls12381_fp2.sum.id /\
  bls12381_map_g2_b <> bls12381_fp2.sum.id /\
  bls12381_map_g2_z <> bls12381_fp2.sum.id
Proof
  `iso_3_a <> bls12381$f2zero /\ iso_3_b <> bls12381$f2zero /\
   iso_3_z <> bls12381$f2zero` by EVAL_TAC >>
  metis_tac[bls12381_map_g2_auxiliary_parameters,
            bls12381_g2_coordinate_zero, fp2_rep_bls12381_carrier]
QED

Theorem bls12381_map_g2_swu_denominator_test:
  ss IN bls12381_fp2.carrier ==>
  (bls12381_fp2.sum.inv (bls12381_fp2.prod.op bls12381_map_g2_a ss) =
     bls12381_fp2.sum.id <=> ss = bls12381_fp2.sum.id)
Proof
  strip_tac >> mp_tac bls12381_map_g2_auxiliary_nonzero >>
  rpt strip_tac >>
  asm_simp_tac std_ss
    [field_neg_eq_zero, field_mult_eq_zero, field_mult_element,
     bls12381_g2_field]
QED

Theorem bls12381_map_g2_swu_denominator_total:
  ss IN bls12381_fp2.carrier /\
  dd = (if bls12381_fp2.sum.inv (bls12381_fp2.prod.op bls12381_map_g2_a ss) =
           bls12381_fp2.sum.id then
        bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a
      else bls12381_fp2.sum.inv (bls12381_fp2.prod.op bls12381_map_g2_a ss)) ==>
  dd IN bls12381_fp2.carrier /\ dd <> bls12381_fp2.sum.id /\
    bls12381_fp2.prod.exp dd 3 IN bls12381_fp2.carrier /\
    bls12381_fp2.prod.exp dd 3 <> bls12381_fp2.sum.id
Proof
  MAP_EVERY Q.SPEC_TAC [(`dd`, `dd`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >> mp_tac bls12381_map_g2_auxiliary_nonzero >>
  DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC) >>
  `bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a
     IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a <>
     bls12381_fp2.sum.id` by
    asm_simp_tac std_ss
      [field_mult_element, field_mult_eq_zero,
       bls12381_g2_field] >>
  `bls12381_fp2.sum.inv (bls12381_fp2.prod.op bls12381_map_g2_a ss)
     IN bls12381_fp2.carrier` by
    asm_simp_tac std_ss
      [field_neg_element, field_mult_element,
       bls12381_g2_field] >>
  simp_tac std_ss [LET_THM] >>
  Cases_on `bls12381_fp2.sum.inv
    (bls12381_fp2.prod.op bls12381_map_g2_a ss) =
      bls12381_fp2.sum.id` >>
  asm_simp_tac std_ss
    [field_exp_element, field_exp_eq_zero,
     bls12381_g2_field]
QED

val bls12381_map_g2_swu_denominator_total_substituted =
  substitute_equation_premises [`dd`] bls12381_map_g2_swu_denominator_total;

Theorem bls12381_map_g2_exception_square_parameter:
  xx = bls12381$f2div iso_3_b
               (bls12381$f2mul iso_3_z iso_3_a) /\
  rhs = bls12381$f2add (bls12381$f2mul (bls12381$f2mul xx xx) xx)
                (bls12381$f2add (bls12381$f2mul iso_3_a xx) iso_3_b) ==>
  FST (sqrt_div_fq2 rhs bls12381$f2one)
Proof
  MAP_EVERY Q.SPEC_TAC [(`rhs`, `rhs`), (`xx`, `xx`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  CONV_TAC cv_transLib.cv_eval
QED

Theorem bls12381_map_g2_rep_exists:
  qq IN bls12381_fp2.carrier ==> ?ab. fp2_rep bls12381_p ab qq
Proof
  strip_tac >>
  qexists_tac `(poly_coeff (GF bls12381_p) qq 0,
               poly_coeff (GF bls12381_p) qq 1)` >>
  asm_simp_tac std_ss [fp2_rep_bls12381_iff]
QED

Theorem bls12381_map_g2_sign_neg:
  yy IN bls12381_fp2.carrier /\ yy <> bls12381_fp2.sum.id ==>
  bls12381_map_g2_sgn0 (bls12381_fp2.sum.inv yy) =
    1 - bls12381_map_g2_sgn0 yy
Proof
  rpt strip_tac >>
  `?ab. fp2_rep bls12381_p ab yy` by
    metis_tac[bls12381_map_g2_rep_exists] >>
  `ab <> bls12381$f2zero` by metis_tac[bls12381_g2_coordinate_zero] >>
  `fp2_rep bls12381_p (bls12381$f2neg ab) (bls12381_fp2.sum.inv yy)` by
    metis_tac[bls12381_f2neg_rep] >>
  metis_tac[bls12381_map_g2_sign_rep, bls12381_map_g2_sign_neg_pair]
QED

Theorem bls12381_map_g2_signed_sqrt_sign:
  bls12381_map_g2_square qq /\ qq <> bls12381_fp2.sum.id /\ sign < 2 ==>
  bls12381_map_g2_sgn0 (bls12381_map_g2_signed_sqrt sign qq) = sign
Proof
  rpt strip_tac >>
  `(@yy. yy IN bls12381_fp2.carrier /\
         bls12381_fp2.prod.op yy yy = qq) IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op
     (@yy. yy IN bls12381_fp2.carrier /\
           bls12381_fp2.prod.op yy yy = qq)
     (@yy. yy IN bls12381_fp2.carrier /\
           bls12381_fp2.prod.op yy yy = qq) = qq` by
    metis_tac[bls12381_map_g2_square_def, SELECT_AX] >>
  `(@yy. yy IN bls12381_fp2.carrier /\
         bls12381_fp2.prod.op yy yy = qq) <>
     bls12381_fp2.sum.id` by
    metis_tac[field_mult_eq_zero, bls12381_g2_field] >>
  rw[bls12381_map_g2_signed_sqrt_def] >>
  asm_simp_tac std_ss [bls12381_map_g2_sign_neg] >>
  `bls12381_map_g2_sgn0
     (@yy. yy IN bls12381_fp2.carrier /\
           bls12381_fp2.prod.op yy yy = qq) < 2` by
    metis_tac[bls12381_map_g2_sign_range] >>
  decide_tac
QED

Theorem bls12381_map_g2_exception_square:
  bls12381_map_g2_square
    (bls12381_map_g2_curve_rhs
      (bls12381_fp2.prod.op bls12381_map_g2_b
        ((Invertibles bls12381_fp2.prod).inv
          (bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a))))
Proof
  qabbrev_tac `x0 = bls12381_fp2.prod.op bls12381_map_g2_b
    ((Invertibles bls12381_fp2.prod).inv
      (bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a))` >>
  qabbrev_tac `x = bls12381$f2div iso_3_b
    (bls12381$f2mul iso_3_z iso_3_a)` >>
  qabbrev_tac `rhs = bls12381$f2add
    (bls12381$f2mul (bls12381$f2mul x x) x)
    (bls12381$f2add (bls12381$f2mul iso_3_a x) iso_3_b)` >>
  `bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a
     IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a <>
     bls12381_fp2.sum.id` by
    (mp_tac bls12381_map_g2_auxiliary_nonzero >> strip_tac >>
     asm_simp_tac std_ss
       [field_mult_element, field_mult_eq_zero,
        bls12381_g2_field]) >>
  `fp2_rep bls12381_p (bls12381$f2mul iso_3_z iso_3_a)
     (bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a)` by
    metis_tac[bls12381_map_g2_auxiliary_parameters, bls12381_f2mul_rep] >>
  `fp2_rep bls12381_p x x0` by
    (qunabbrev_tac `x` >> qunabbrev_tac `x0` >>
     metis_tac[bls12381_map_g2_auxiliary_parameters, bls12381_f2div_rep]) >>
  `fp2_rep bls12381_p (bls12381$f2mul (bls12381$f2mul x x) x)
     (bls12381_fp2.prod.exp x0 3)` by
    metis_tac[bls12381_map_g2_small_powers_rep] >>
  `fp2_rep bls12381_p (bls12381$f2mul iso_3_a x)
     (bls12381_fp2.prod.op bls12381_map_g2_a x0)` by
    metis_tac[bls12381_map_g2_auxiliary_parameters, bls12381_f2mul_rep] >>
  `fp2_rep bls12381_p
     (bls12381$f2add (bls12381$f2mul iso_3_a x) iso_3_b)
     (bls12381_fp2.sum.op
       (bls12381_fp2.prod.op bls12381_map_g2_a x0) bls12381_map_g2_b)` by
    metis_tac[bls12381_map_g2_auxiliary_parameters, bls12381_f2add_rep] >>
  `fp2_rep bls12381_p rhs (bls12381_map_g2_curve_rhs x0)` by
    (qunabbrev_tac `rhs` >>
     simp_tac std_ss [bls12381_map_g2_curve_rhs_def] >>
     metis_tac[bls12381_f2add_rep]) >>
  `FST (sqrt_div_fq2 rhs bls12381$f2one)` by
    (qunabbrev_tac `rhs` >> qunabbrev_tac `x` >>
     ACCEPT_TAC (SIMP_RULE std_ss [LET_THM]
       (substitute_equation_premises [`xx`, `rhs`] bls12381_map_g2_exception_square_parameter))) >>
  `?yy. yy IN bls12381_fp2.carrier /\
     bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy)
       bls12381_fp2.prod.id = bls12381_map_g2_curve_rhs x0` by
    metis_tac[bls12381_map_g2_sqrt_complete, bls12381_f2one_rep] >>
  `bls12381_fp2.prod.op yy yy IN bls12381_fp2.carrier` by
    asm_simp_tac std_ss
      [field_mult_element, bls12381_g2_field] >>
  simp_tac std_ss [bls12381_map_g2_square_def] >>
  qexists_tac `yy` >> asm_rewrite_tac[] >>
  metis_tac[field_mult_rone, bls12381_g2_field]
QED

Theorem bls12381_map_g2_no_fixed_sign[local]:
  !n:num. n < 2 ==> n <> 1-n
Proof
  rw[] >> `n = 0 \/ n = 1` by decide_tac >> fs[]
QED

Theorem bls12381_map_g2_signed_root_unique:
  xx IN bls12381_fp2.carrier /\ yy IN bls12381_fp2.carrier /\
  yy <> bls12381_fp2.sum.id /\
  bls12381_fp2.prod.op xx xx = bls12381_fp2.prod.op yy yy /\
  bls12381_map_g2_sgn0 xx = bls12381_map_g2_sgn0 yy ==>
  xx = yy
Proof
  rpt strip_tac >>
  `xx = yy \/ xx = bls12381_fp2.sum.inv yy` by
    metis_tac[bls12381_map_g2_square_roots, field_exp_small,
              bls12381_g2_field] >>
  fs[] >>
  `bls12381_map_g2_sgn0 (bls12381_fp2.sum.inv yy) =
     1 - bls12381_map_g2_sgn0 yy` by
    metis_tac[bls12381_map_g2_sign_neg] >>
  metis_tac[bls12381_map_g2_no_fixed_sign, bls12381_map_g2_sign_range]
QED

Theorem bls12381_map_g2_scalar_add_raw[local]:
  !n. bls12381$f2add bls12381$f2one (n MOD bls12381_p,0) =
      (SUC n MOD bls12381_p,0)
Proof
  gen_tac >>
  `1 MOD bls12381_p = 1` by simp[bls12381_p_def] >>
  mp_tac (Q.SPECL [`bls12381_p`, `1`, `n`] MOD_PLUS) >>
  simp[bls12381Theory.f2add_def, bls12381Theory.f2one_def,
       bls12381Theory.fadd_def,
       bls12381FieldCorrectnessTheory.bls12381_moduli, ADD1, ADD_COMM]
QED

Theorem bls12381_map_g2_numeral_rep:
  !n. fp2_rep bls12381_p (n MOD bls12381_p,0)
        (bls12381_fp2.sum.exp bls12381_fp2.prod.id n)
Proof
  Induct
  >- simp[field_num_0, GSYM bls12381Theory.f2zero_def,
          bls12381_f2zero_rep] >>
  `fp2_rep bls12381_p
     (bls12381$f2add bls12381$f2one (n MOD bls12381_p,0))
     (bls12381_fp2.sum.op bls12381_fp2.prod.id
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id n))` by
    metis_tac[bls12381_f2add_rep, bls12381_f2one_rep] >>
  fs[bls12381_map_g2_scalar_add_raw, field_num_SUC,
     bls12381_g2_field]
QED

Theorem bls12381_map_g2_ring_parameters:
  bls12381_map_g2_a =
    bls12381_fp2.prod.op
      (bls12381_fp2.sum.exp bls12381_fp2.prod.id 240)
      (fp2_of_pair bls12381_p (0,1)) /\
  bls12381_map_g2_b =
    bls12381_fp2.prod.op
      (bls12381_fp2.sum.exp bls12381_fp2.prod.id 1012)
      (bls12381_fp2.sum.op bls12381_fp2.prod.id
        (fp2_of_pair bls12381_p (0,1))) /\
  bls12381_g2_b =
    bls12381_fp2.prod.op
      (bls12381_fp2.sum.exp bls12381_fp2.prod.id 4)
      (bls12381_fp2.sum.op bls12381_fp2.prod.id
        (fp2_of_pair bls12381_p (0,1)))
Proof
  `bls12381$f2mul (240,0) (0,1) = iso_3_a /\
   bls12381$f2mul (1012,0)
     (bls12381$f2add bls12381$f2one (0,1)) = iso_3_b /\
   bls12381$f2mul (4,0)
     (bls12381$f2add bls12381$f2one (0,1)) = g2_b` by EVAL_TAC >>
  `fp2_rep bls12381_p (240,0)
     (bls12381_fp2.sum.exp bls12381_fp2.prod.id 240)` by
    (mp_tac (Q.SPEC `240` bls12381_map_g2_numeral_rep) >>
     simp[bls12381_p_def]) >>
  `fp2_rep bls12381_p (1012,0)
     (bls12381_fp2.sum.exp bls12381_fp2.prod.id 1012)` by
    (mp_tac (Q.SPEC `1012` bls12381_map_g2_numeral_rep) >>
     simp[bls12381_p_def]) >>
  `fp2_rep bls12381_p (4,0)
     (bls12381_fp2.sum.exp bls12381_fp2.prod.id 4)` by
    (mp_tac (Q.SPEC `4` bls12381_map_g2_numeral_rep) >>
     simp[bls12381_p_def]) >>
  `fp2_rep bls12381_p (bls12381$f2add bls12381$f2one (0,1))
     (bls12381_fp2.sum.op bls12381_fp2.prod.id
       (fp2_of_pair bls12381_p (0,1)))` by
    metis_tac[bls12381_f2add_rep, bls12381_f2one_rep,
              bls12381_map_g2_imaginary_rep] >>
  `fp2_rep bls12381_p iso_3_a
     (bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 240)
       (fp2_of_pair bls12381_p (0,1)))` by
    metis_tac[bls12381_f2mul_rep, bls12381_map_g2_imaginary_rep] >>
  `fp2_rep bls12381_p iso_3_b
     (bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 1012)
       (bls12381_fp2.sum.op bls12381_fp2.prod.id
         (fp2_of_pair bls12381_p (0,1))))` by
    metis_tac[bls12381_f2mul_rep] >>
  `fp2_rep bls12381_p g2_b
     (bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 4)
       (bls12381_fp2.sum.op bls12381_fp2.prod.id
         (fp2_of_pair bls12381_p (0,1))))` by
    metis_tac[bls12381_f2mul_rep] >>
  metis_tac[fp2_rep_unique, bls12381_map_g2_auxiliary_parameters,
            bls12381_g2_parameters]
QED

Theorem bls12381_map_g2_aux_rhs_nonzero:
  !xx. xx IN bls12381_fp2.carrier ==>
       bls12381_map_g2_curve_rhs xx <> bls12381_fp2.sum.id
Proof
  rpt strip_tac >>
  mp_tac bls12381_map_g2_auxiliary_nonzero >> strip_tac >>
  qabbrev_tac `ii = fp2_of_pair bls12381_p (0,1)` >>
  qabbrev_tac `hh = bls12381_map_g2_h (toRing bls12381_fp2) ii xx` >>
  qabbrev_tac `ff = bls12381_map_g2_xn (toRing bls12381_fp2) ii xx` >>
  qabbrev_tac `gg = bls12381_map_g2_yn (toRing bls12381_fp2) ii xx` >>
  `ii IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op ii ii =
     bls12381_fp2.sum.inv bls12381_fp2.prod.id` by
    (qunabbrev_tac `ii` >>
     metis_tac[bls12381_map_g2_imaginary_square, field_exp_small,
               bls12381_g2_field]) >>
  `bls12381_map_g2_a =
     bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 240) ii /\
   bls12381_map_g2_b =
     bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 1012)
       (bls12381_fp2.sum.op bls12381_fp2.prod.id ii) /\
   bls12381_g2_b =
     bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 4)
       (bls12381_fp2.sum.op bls12381_fp2.prod.id ii)` by
    fs[Abbr`ii`, bls12381_map_g2_ring_parameters] >>
  `hh IN bls12381_fp2.carrier /\ ff IN bls12381_fp2.carrier /\
   gg IN bls12381_fp2.carrier` by
    (qunabbrev_tac `hh` >> qunabbrev_tac `ff` >> qunabbrev_tac `gg` >>
     irule bls12381_map_g2_normalized_polys_closed >> asm_rewrite_tac[]) >>
  `bls12381_fp2.prod.exp xx 3 IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op bls12381_map_g2_a xx
     IN bls12381_fp2.carrier` by fp2_carrier_tac >>
  qabbrev_tac `cc = bls12381_fp2.sum.op
    (bls12381_fp2.sum.op (bls12381_fp2.prod.exp xx 3)
      (bls12381_fp2.prod.op
        (bls12381_fp2.prod.op
          (bls12381_fp2.sum.exp bls12381_fp2.prod.id 240) ii) xx))
    (bls12381_fp2.prod.op
      (bls12381_fp2.sum.exp bls12381_fp2.prod.id 1012)
      (bls12381_fp2.sum.op bls12381_fp2.prod.id ii))` >>
  `cc = bls12381_fp2.sum.id` by
    (qunabbrev_tac `cc` >>
     mp_tac (Q.SPECL
       [`bls12381_fp2.prod.exp xx 3`,
        `bls12381_fp2.prod.op bls12381_map_g2_a xx`,
        `bls12381_map_g2_b`] fp2_add_assoc) >>
     fs[bls12381_map_g2_curve_rhs_def]) >>
  Cases_on `hh = bls12381_fp2.sum.id`
  >- (`cc =
       bls12381_fp2.prod.op
         (bls12381_fp2.sum.exp bls12381_fp2.prod.id 4)
         (bls12381_fp2.sum.op bls12381_fp2.prod.id ii)` by
        (qunabbrev_tac `cc` >> qunabbrev_tac `hh` >>
         irule kernel_value_field >> asm_rewrite_tac[]) >>
      `bls12381_g2_b = bls12381_fp2.sum.id` by metis_tac[] >>
      mp_tac (Q.SPEC `bls12381_fp2.sum.id`
        bls12381_g2_cubic_nonresidue) >>
      asm_simp_tac std_ss
        (fp2_closure_rules @
         [field_zero_exp, field_mult_lzero, field_neg_zero,
          bls12381_g2_field])) >>
  `bls12381_fp2.sum.exp bls12381_fp2.prod.id 3
     IN bls12381_fp2.carrier /\
   bls12381_fp2.sum.exp bls12381_fp2.prod.id 3 <>
     bls12381_fp2.sum.id` by
    (`fp2_rep bls12381_p (3,0)
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 3)` by
       (mp_tac (Q.SPEC `3` bls12381_map_g2_numeral_rep) >>
        simp[bls12381_p_def]) >>
     `(3,0) <> bls12381$f2zero` by simp[bls12381Theory.f2zero_def] >>
     metis_tac[fp2_rep_bls12381_carrier, bls12381_g2_coordinate_zero]) >>
  `bls12381_fp2.prod.op
     (bls12381_fp2.sum.exp bls12381_fp2.prod.id 3) hh
     IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op
     (bls12381_fp2.sum.exp bls12381_fp2.prod.id 3) hh <>
     bls12381_fp2.sum.id` by
    asm_simp_tac std_ss (mult_eqzero :: fp2_closure_rules) >>
  `?tt. tt IN bls12381_fp2.carrier /\
     bls12381_fp2.prod.op
       (bls12381_fp2.prod.op
         (bls12381_fp2.sum.exp bls12381_fp2.prod.id 3) hh) tt =
       bls12381_fp2.prod.id` by
    (qexists_tac `bls12381_fp2.prod.inv
       (bls12381_fp2.prod.op
         (bls12381_fp2.sum.exp bls12381_fp2.prod.id 3) hh)` >>
     metis_tac[sw_field_prod_inv, bls12381_g2_field]) >>
  `bls12381_fp2.prod.op cc (bls12381_fp2.prod.exp gg 2) =
   bls12381_fp2.sum.op (bls12381_fp2.prod.exp ff 3)
     (bls12381_fp2.prod.op
       (bls12381_fp2.prod.op
         (bls12381_fp2.sum.exp bls12381_fp2.prod.id 2916)
         (bls12381_fp2.sum.op bls12381_fp2.prod.id ii))
       (bls12381_fp2.prod.exp hh 6))` by
    (qunabbrev_tac `cc` >> qunabbrev_tac `ff` >>
     qunabbrev_tac `gg` >> qunabbrev_tac `hh` >>
     irule isogeny_identity_field >> asm_rewrite_tac[]) >>
  `bls12381_fp2.sum.op (bls12381_fp2.prod.exp ff 3)
     (bls12381_fp2.prod.op
       (bls12381_fp2.prod.op
         (bls12381_fp2.sum.exp bls12381_fp2.prod.id 2916)
         (bls12381_fp2.sum.op bls12381_fp2.prod.id ii))
       (bls12381_fp2.prod.exp hh 6)) = bls12381_fp2.sum.id` by
    (`bls12381_fp2.prod.exp gg 2 IN bls12381_fp2.carrier` by
       fp2_carrier_tac >>
     `bls12381_fp2.prod.op cc (bls12381_fp2.prod.exp gg 2) =
        bls12381_fp2.sum.id` by
       metis_tac[field_mult_lzero, bls12381_g2_field] >>
     metis_tac[]) >>
  `bls12381_fp2.prod.exp
     (bls12381_fp2.prod.op ff (bls12381_fp2.prod.exp tt 2)) 3 =
     bls12381_fp2.sum.inv bls12381_g2_b` by
    (mp_tac bls12381_map_g2_isogeny_zero_chart >> metis_tac[]) >>
  `bls12381_fp2.prod.op ff (bls12381_fp2.prod.exp tt 2)
     IN bls12381_fp2.carrier` by fp2_carrier_tac >>
  metis_tac[bls12381_g2_cubic_nonresidue]
QED

val fp2_add_comm = MATCH_MP
  (Q.ISPEC `bls12381_fp2` field_add_comm)
  bls12381_g2_field;

Theorem bls12381_map_g2_swu_arithmetic:
  fp2_rep bls12381_p t tt /\
  t2 = bls12381$f2mul t t /\
  z_t2 = bls12381$f2mul iso_3_z t2 /\
  temp = bls12381$f2add z_t2 (bls12381$f2mul z_t2 z_t2) /\
  d0 = bls12381$f2neg (bls12381$f2mul iso_3_a temp) /\
  n = bls12381$f2mul iso_3_b (bls12381$f2add temp bls12381$f2one) /\
  d = (if bls12381$f2eq d0 bls12381$f2zero then
              bls12381$f2mul iso_3_z iso_3_a else d0) /\
  v = bls12381$f2mul (bls12381$f2mul d d) d /\
  cu = bls12381$f2add
          (bls12381$f2mul (bls12381$f2mul n n) n)
          (bls12381$f2add
            (bls12381$f2mul iso_3_a
              (bls12381$f2mul n (bls12381$f2mul d d)))
            (bls12381$f2mul iso_3_b v)) /\
  qq = bls12381_fp2.prod.op bls12381_map_g2_z
               (bls12381_fp2.prod.exp tt 2) /\
  ss = bls12381_fp2.sum.op (bls12381_fp2.prod.exp qq 2) qq /\
  nn = bls12381_fp2.prod.op bls12381_map_g2_b
               (bls12381_fp2.sum.op ss bls12381_fp2.prod.id) /\
  dd = (if ss = bls12381_fp2.sum.id then
               bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a
             else bls12381_fp2.sum.inv
               (bls12381_fp2.prod.op bls12381_map_g2_a ss)) /\
  vv = bls12381_fp2.prod.exp dd 3 /\
  uu = bls12381_fp2.sum.op (bls12381_fp2.prod.exp nn 3)
          (bls12381_fp2.sum.op
            (bls12381_fp2.prod.op bls12381_map_g2_a
              (bls12381_fp2.prod.op nn (bls12381_fp2.prod.exp dd 2)))
            (bls12381_fp2.prod.op bls12381_map_g2_b vv)) ==>
  fp2_rep bls12381_p n nn /\ fp2_rep bls12381_p d dd /\
    fp2_rep bls12381_p v vv /\ fp2_rep bls12381_p cu uu /\
    dd <> bls12381_fp2.sum.id /\ vv <> bls12381_fp2.sum.id
Proof
  MAP_EVERY Q.SPEC_TAC
    [(`uu`, `uu`), (`vv`, `vv`), (`dd`, `dd`), (`nn`, `nn`), (`ss`, `ss`), (`qq`, `qq`), (`cu`, `cu`), (`v`, `v`), (`d`, `d`), (`n`, `n`), (`d0`, `d0`), (`temp`, `temp`), (`z_t2`, `z_t2`), (`t2`, `t2`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >> simp_tac std_ss [LET_THM] >>
  qabbrev_tac `qq = bls12381_fp2.prod.op bls12381_map_g2_z
    (bls12381_fp2.prod.exp tt 2)` >>
  qabbrev_tac `ss = bls12381_fp2.sum.op (bls12381_fp2.prod.exp qq 2) qq` >>
  qabbrev_tac `nn = bls12381_fp2.prod.op bls12381_map_g2_b
    (bls12381_fp2.sum.op ss bls12381_fp2.prod.id)` >>
  qabbrev_tac `dd = if ss = bls12381_fp2.sum.id then
    bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a
    else bls12381_fp2.sum.inv
      (bls12381_fp2.prod.op bls12381_map_g2_a ss)` >>
  qabbrev_tac `vv = bls12381_fp2.prod.exp dd 3` >>
  qabbrev_tac `uu = bls12381_fp2.sum.op (bls12381_fp2.prod.exp nn 3)
    (bls12381_fp2.sum.op
      (bls12381_fp2.prod.op bls12381_map_g2_a
        (bls12381_fp2.prod.op nn (bls12381_fp2.prod.exp dd 2)))
      (bls12381_fp2.prod.op bls12381_map_g2_b vv))` >>
  qabbrev_tac `t2 = bls12381$f2mul t t` >>
  qabbrev_tac `z_t2 = bls12381$f2mul iso_3_z t2` >>
  qabbrev_tac `temp = bls12381$f2add z_t2 (bls12381$f2mul z_t2 z_t2)` >>
  qabbrev_tac `d0 = bls12381$f2neg (bls12381$f2mul iso_3_a temp)` >>
  qabbrev_tac `n = bls12381$f2mul iso_3_b
    (bls12381$f2add temp bls12381$f2one)` >>
  qabbrev_tac `d = if bls12381$f2eq d0 bls12381$f2zero then
    bls12381$f2mul iso_3_z iso_3_a else d0` >>
  qabbrev_tac `v = bls12381$f2mul (bls12381$f2mul d d) d` >>
  qabbrev_tac `cu = bls12381$f2add
    (bls12381$f2mul (bls12381$f2mul n n) n)
    (bls12381$f2add
      (bls12381$f2mul iso_3_a
        (bls12381$f2mul n (bls12381$f2mul d d)))
      (bls12381$f2mul iso_3_b v))` >>
  mp_tac bls12381_map_g2_auxiliary_parameters >> strip_tac >>
  `fp2_rep bls12381_p t2 (bls12381_fp2.prod.exp tt 2)` by
    (qunabbrev_tac `t2` >>
     metis_tac[bls12381_map_g2_small_powers_rep]) >>
  `fp2_rep bls12381_p z_t2 qq` by
    (qunabbrev_tac `z_t2` >> qunabbrev_tac `qq` >>
     fp2_operation_rep_tac) >>
  `fp2_rep bls12381_p (bls12381$f2mul z_t2 z_t2)
     (bls12381_fp2.prod.exp qq 2)` by
    metis_tac[bls12381_map_g2_small_powers_rep] >>
  `fp2_rep bls12381_p temp
     (bls12381_fp2.sum.op qq (bls12381_fp2.prod.exp qq 2))` by
    (qunabbrev_tac `temp` >> fp2_operation_rep_tac) >>
  `qq IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.exp qq 2 IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `bls12381_fp2.sum.op qq (bls12381_fp2.prod.exp qq 2) = ss` by
    (qunabbrev_tac `ss` >>
     mp_tac (Q.SPECL [`qq`, `bls12381_fp2.prod.exp qq 2`] fp2_add_comm) >>
     asm_rewrite_tac[]) >>
  `fp2_rep bls12381_p temp ss` by metis_tac[] >>
  `ss IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `fp2_rep bls12381_p d0
     (bls12381_fp2.sum.inv
       (bls12381_fp2.prod.op bls12381_map_g2_a ss))` by
    (qunabbrev_tac `d0` >> fp2_operation_rep_tac) >>
  `fp2_rep bls12381_p n nn` by
    (qunabbrev_tac `n` >> qunabbrev_tac `nn` >>
     fp2_operation_rep_tac) >>
  `(bls12381$f2eq d0 bls12381$f2zero <=>
    ss = bls12381_fp2.sum.id)` by
    metis_tac[bls12381_map_g2_eq, bls12381_g2_coordinate_zero,
              bls12381_map_g2_swu_denominator_test] >>
  `fp2_rep bls12381_p d dd` by
    (qunabbrev_tac `d` >> qunabbrev_tac `dd` >>
     Cases_on `ss = bls12381_fp2.sum.id` >>
     asm_simp_tac std_ss [] >> fp2_operation_rep_tac) >>
  `dd IN bls12381_fp2.carrier /\ dd <> bls12381_fp2.sum.id /\
   vv IN bls12381_fp2.carrier /\ vv <> bls12381_fp2.sum.id` by
    (qunabbrev_tac `vv` >> qunabbrev_tac `dd` >>
     mp_tac (SIMP_RULE std_ss [LET_THM]
       bls12381_map_g2_swu_denominator_total_substituted) >>
     asm_simp_tac std_ss [bls12381_map_g2_swu_denominator_test]) >>
  `fp2_rep bls12381_p (bls12381$f2mul d d)
     (bls12381_fp2.prod.exp dd 2) /\
   fp2_rep bls12381_p v vv` by
    (qunabbrev_tac `v` >> qunabbrev_tac `vv` >>
     metis_tac[bls12381_map_g2_small_powers_rep]) >>
  `fp2_rep bls12381_p (bls12381$f2mul (bls12381$f2mul n n) n)
     (bls12381_fp2.prod.exp nn 3)` by
    metis_tac[bls12381_map_g2_small_powers_rep] >>
  `fp2_rep bls12381_p cu uu` by
    (qunabbrev_tac `cu` >> qunabbrev_tac `uu` >>
     fp2_operation_rep_tac) >>
  asm_rewrite_tac[]
QED

val swu_inverse_chart_field = SIMP_RULE std_ss [fp2_ring_ops]
  (Q.ISPEC `toRing bls12381_fp2` bls12381_map_g2_swu_inverse_chart);

Theorem bls12381_map_g2_x1_chart_formula[local]:
  ss IN bls12381_fp2.carrier /\
  nn = bls12381_fp2.prod.op bls12381_map_g2_b
          (bls12381_fp2.sum.op ss bls12381_fp2.prod.id) /\
  dd = (if ss = bls12381_fp2.sum.id then
          bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a
          else bls12381_fp2.sum.inv
            (bls12381_fp2.prod.op bls12381_map_g2_a ss)) ==>
  bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd) =
      if ss = bls12381_fp2.sum.id then
        bls12381_fp2.prod.op bls12381_map_g2_b
          ((Invertibles bls12381_fp2.prod).inv
            (bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a))
      else bls12381_fp2.prod.op
        (bls12381_fp2.prod.op (bls12381_fp2.sum.inv bls12381_map_g2_b)
          ((Invertibles bls12381_fp2.prod).inv bls12381_map_g2_a))
        (bls12381_fp2.sum.op bls12381_fp2.prod.id
          ((Invertibles bls12381_fp2.prod).inv ss))
Proof
  MAP_EVERY Q.SPEC_TAC [(`dd`, `dd`), (`nn`, `nn`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >> mp_tac bls12381_map_g2_auxiliary_nonzero >> strip_tac >>
  simp_tac std_ss [LET_THM] >>
  qabbrev_tac `nn = bls12381_fp2.prod.op bls12381_map_g2_b
    (bls12381_fp2.sum.op ss bls12381_fp2.prod.id)` >>
  qabbrev_tac `dd = if ss = bls12381_fp2.sum.id then
    bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a
    else bls12381_fp2.sum.inv
      (bls12381_fp2.prod.op bls12381_map_g2_a ss)` >>
  `dd IN bls12381_fp2.carrier /\ dd <> bls12381_fp2.sum.id` by
    (qunabbrev_tac `dd` >>
     mp_tac (SIMP_RULE std_ss [LET_THM]
       bls12381_map_g2_swu_denominator_total_substituted) >>
     asm_simp_tac std_ss [bls12381_map_g2_swu_denominator_test]) >>
  `(Invertibles bls12381_fp2.prod).inv dd IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op dd ((Invertibles bls12381_fp2.prod).inv dd) =
     bls12381_fp2.prod.id` by
    metis_tac[bls12381_map_g2_inverse_properties] >>
  `(Invertibles bls12381_fp2.prod).inv bls12381_map_g2_a
     IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op bls12381_map_g2_a
     ((Invertibles bls12381_fp2.prod).inv bls12381_map_g2_a) =
       bls12381_fp2.prod.id` by
    metis_tac[bls12381_map_g2_inverse_properties] >>
  Cases_on `ss = bls12381_fp2.sum.id` >-
    (qunabbrev_tac `nn` >> qunabbrev_tac `dd` >>
     asm_simp_tac std_ss (fp2_closure_rules @
       [field_add_lzero, field_mult_rone,
        bls12381_g2_field])) >>
  asm_simp_tac std_ss [] >>
  `(Invertibles bls12381_fp2.prod).inv ss IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op ss ((Invertibles bls12381_fp2.prod).inv ss) =
     bls12381_fp2.prod.id` by
    metis_tac[bls12381_map_g2_inverse_properties] >>
  `dd = bls12381_fp2.sum.inv
    (bls12381_fp2.prod.op bls12381_map_g2_a ss)` by fs[Abbr`dd`] >>
  `bls12381_fp2.prod.op
    (bls12381_fp2.sum.inv (bls12381_fp2.prod.op bls12381_map_g2_a ss))
    ((Invertibles bls12381_fp2.prod).inv dd) =
      bls12381_fp2.prod.id` by metis_tac[] >>
  qunabbrev_tac `nn` >>
  mp_tac (Q.SPECL
    [`bls12381_map_g2_a`, `ss`, `bls12381_map_g2_b`,
     `(Invertibles bls12381_fp2.prod).inv bls12381_map_g2_a`,
     `(Invertibles bls12381_fp2.prod).inv ss`,
     `(Invertibles bls12381_fp2.prod).inv dd`] swu_inverse_chart_field) >>
  metis_tac[]
QED

Theorem bls12381_map_g2_x1_chart:
  tt IN bls12381_fp2.carrier /\
  qq = bls12381_fp2.prod.op bls12381_map_g2_z
          (bls12381_fp2.prod.exp tt 2) /\
  ss = bls12381_fp2.sum.op (bls12381_fp2.prod.exp qq 2) qq /\
  nn = bls12381_fp2.prod.op bls12381_map_g2_b
          (bls12381_fp2.sum.op ss bls12381_fp2.prod.id) /\
  dd = (if ss = bls12381_fp2.sum.id then
          bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a
          else bls12381_fp2.sum.inv
            (bls12381_fp2.prod.op bls12381_map_g2_a ss)) ==>
  nn IN bls12381_fp2.carrier /\ dd IN bls12381_fp2.carrier /\
    dd <> bls12381_fp2.sum.id /\
    bls12381_map_g2_x1 tt =
      bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd)
Proof
  MAP_EVERY Q.SPEC_TAC [(`dd`, `dd`), (`nn`, `nn`), (`ss`, `ss`), (`qq`, `qq`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >> mp_tac bls12381_map_g2_auxiliary_nonzero >> strip_tac >>
  simp_tac std_ss [LET_THM] >>
  qabbrev_tac `qq = bls12381_fp2.prod.op bls12381_map_g2_z
    (bls12381_fp2.prod.exp tt 2)` >>
  qabbrev_tac `ss = bls12381_fp2.sum.op (bls12381_fp2.prod.exp qq 2) qq` >>
  qabbrev_tac `nn = bls12381_fp2.prod.op bls12381_map_g2_b
    (bls12381_fp2.sum.op ss bls12381_fp2.prod.id)` >>
  qabbrev_tac `dd = if ss = bls12381_fp2.sum.id then
    bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a
    else bls12381_fp2.sum.inv
      (bls12381_fp2.prod.op bls12381_map_g2_a ss)` >>
  `qq IN bls12381_fp2.carrier` by
    (qunabbrev_tac `qq` >> fp2_carrier_tac) >>
  `ss IN bls12381_fp2.carrier` by
    (qunabbrev_tac `ss` >> fp2_carrier_tac) >>
  `nn IN bls12381_fp2.carrier` by
    (qunabbrev_tac `nn` >> fp2_carrier_tac) >>
  `dd IN bls12381_fp2.carrier /\ dd <> bls12381_fp2.sum.id` by
    (qunabbrev_tac `dd` >>
     mp_tac (SIMP_RULE std_ss [LET_THM]
       bls12381_map_g2_swu_denominator_total_substituted) >>
     asm_simp_tac std_ss [bls12381_map_g2_swu_denominator_test]) >>
  `bls12381_fp2.prod.op tt tt = bls12381_fp2.prod.exp tt 2 /\
   bls12381_fp2.prod.op qq qq = bls12381_fp2.prod.exp qq 2` by
    metis_tac[field_exp_small, bls12381_g2_field] >>
  `bls12381_map_g2_x1 tt = if ss = bls12381_fp2.sum.id then
     bls12381_fp2.prod.op bls12381_map_g2_b
       ((Invertibles bls12381_fp2.prod).inv
         (bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a))
   else bls12381_fp2.prod.op
     (bls12381_fp2.prod.op (bls12381_fp2.sum.inv bls12381_map_g2_b)
       ((Invertibles bls12381_fp2.prod).inv bls12381_map_g2_a))
     (bls12381_fp2.sum.op bls12381_fp2.prod.id
       ((Invertibles bls12381_fp2.prod).inv ss))` by
    (qunabbrev_tac `ss` >> qunabbrev_tac `qq` >>
     simp_tac std_ss [bls12381_map_g2_x1_def, LET_THM] >>
     asm_rewrite_tac[]) >>
  `bls12381_map_g2_x1 tt =
     bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd)` by
    (qunabbrev_tac `nn` >> qunabbrev_tac `dd` >>
     mp_tac (SIMP_RULE std_ss [LET_THM]
       (substitute_equation_premises [`nn`, `dd`] bls12381_map_g2_x1_chart_formula)) >> metis_tac[]) >>
  asm_rewrite_tac[]
QED

Theorem bls12381_map_g2_swu_curve_factor[local]:
  !(r:'a Ring) aa bb nn dd idd xx.
  aa IN ring_carrier r /\ bb IN ring_carrier r /\
      nn IN ring_carrier r /\ dd IN ring_carrier r /\
      idd IN ring_carrier r /\ ring_mul r dd idd = ring_1 r /\
  xx = ring_mul r nn idd ==>
  ring_add r (ring_pow r nn 3)
        (ring_add r (ring_mul r aa (ring_mul r nn (ring_pow r dd 2)))
          (ring_mul r bb (ring_pow r dd 3))) =
      ring_mul r (ring_pow r dd 3)
        (ring_add r (ring_pow r xx 3) (ring_add r (ring_mul r aa xx) bb))
Proof
  Unwind.UNWIND_FORALL_TAC >>
  simp_tac std_ss [LET_THM] >> ringLib.RING_TAC
QED

Theorem bls12381_map_g2_swu_second_branch[local]:
  !(r:'a Ring) aa bb qq ss nn dd uu.
  aa IN ring_carrier r /\ bb IN ring_carrier r /\
      qq IN ring_carrier r /\
  ss = ring_add r (ring_pow r qq 2) qq /\
  nn = ring_mul r bb (ring_add r ss (ring_1 r)) /\
  dd = ring_neg r (ring_mul r aa ss) /\
  uu = ring_add r (ring_pow r nn 3)
            (ring_add r (ring_mul r aa (ring_mul r nn (ring_pow r dd 2)))
              (ring_mul r bb (ring_pow r dd 3))) ==>
  ring_add r (ring_pow r (ring_mul r nn qq) 3)
        (ring_add r
          (ring_mul r aa (ring_mul r (ring_mul r nn qq) (ring_pow r dd 2)))
          (ring_mul r bb (ring_pow r dd 3))) =
        ring_mul r (ring_pow r qq 3) uu
Proof
  Unwind.UNWIND_FORALL_TAC >>
  simp_tac std_ss [LET_THM] >> ringLib.RING_TAC
QED

val fp2_rcancel = MATCH_MP
  (Q.ISPEC `bls12381_fp2` field_mult_rcancel)
  bls12381_g2_field;

Theorem bls12381_map_g2_product_cancel[local]:
  vv IN bls12381_fp2.carrier /\ yy IN bls12381_fp2.carrier /\
  zz IN bls12381_fp2.carrier /\ vv <> bls12381_fp2.sum.id ==>
  (bls12381_fp2.prod.op yy vv = bls12381_fp2.prod.op zz vv <=> yy = zz)
Proof
  rpt strip_tac >> mp_tac (Q.SPECL [`vv`, `yy`, `zz`] fp2_rcancel) >>
  asm_simp_tac std_ss [field_nonzero_eq,
    bls12381_g2_field]
QED

Theorem bls12381_map_g2_rhs_closed[local]:
  xx IN bls12381_fp2.carrier ==>
  bls12381_map_g2_curve_rhs xx IN bls12381_fp2.carrier
Proof
  strip_tac >> mp_tac bls12381_map_g2_auxiliary_nonzero >> strip_tac >>
  rewrite_tac [bls12381_map_g2_curve_rhs_def] >> fp2_carrier_tac
QED

val swu_curve_factor_field = SIMP_RULE std_ss [fp2_ring_ops, LET_THM]
  (Q.ISPEC `toRing bls12381_fp2` (CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV) bls12381_map_g2_swu_curve_factor));
val swu_second_branch_field = SIMP_RULE std_ss [fp2_ring_ops, LET_THM]
  (Q.ISPEC `toRing bls12381_fp2` (CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV) bls12381_map_g2_swu_second_branch));

Theorem bls12381_map_g2_curve_ratio[local]:
  nn IN bls12381_fp2.carrier /\ dd IN bls12381_fp2.carrier /\
    dd <> bls12381_fp2.sum.id /\
  xx = bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd) /\
  vv = bls12381_fp2.prod.exp dd 3 /\
  uu = bls12381_fp2.sum.op (bls12381_fp2.prod.exp nn 3)
          (bls12381_fp2.sum.op
            (bls12381_fp2.prod.op bls12381_map_g2_a
              (bls12381_fp2.prod.op nn (bls12381_fp2.prod.exp dd 2)))
            (bls12381_fp2.prod.op bls12381_map_g2_b vv)) ==>
  xx IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier /\
    vv <> bls12381_fp2.sum.id /\ uu IN bls12381_fp2.carrier /\
    uu = bls12381_fp2.prod.op vv (bls12381_map_g2_curve_rhs xx)
Proof
  MAP_EVERY Q.SPEC_TAC [(`uu`, `uu`), (`vv`, `vv`), (`xx`, `xx`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  rpt strip_tac >>
  mp_tac bls12381_map_g2_auxiliary_nonzero >> strip_tac >>
  simp_tac std_ss [LET_THM] >>
  qabbrev_tac `xx = bls12381_fp2.prod.op nn
    ((Invertibles bls12381_fp2.prod).inv dd)` >>
  qabbrev_tac `vv = bls12381_fp2.prod.exp dd 3` >>
  qabbrev_tac `uu = bls12381_fp2.sum.op (bls12381_fp2.prod.exp nn 3)
    (bls12381_fp2.sum.op
      (bls12381_fp2.prod.op bls12381_map_g2_a
        (bls12381_fp2.prod.op nn (bls12381_fp2.prod.exp dd 2)))
      (bls12381_fp2.prod.op bls12381_map_g2_b vv))` >>
  `(Invertibles bls12381_fp2.prod).inv dd IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op dd ((Invertibles bls12381_fp2.prod).inv dd) =
     bls12381_fp2.prod.id` by
    metis_tac[bls12381_map_g2_inverse_properties] >>
  `xx IN bls12381_fp2.carrier` by
    (qunabbrev_tac `xx` >> fp2_carrier_tac) >>
  `vv IN bls12381_fp2.carrier` by
    (qunabbrev_tac `vv` >> fp2_carrier_tac) >>
  `vv <> bls12381_fp2.sum.id` by
    (qunabbrev_tac `vv` >>
     metis_tac[field_exp_eq_zero, bls12381_g2_field]) >>
  `uu IN bls12381_fp2.carrier` by
    (qunabbrev_tac `uu` >> fp2_carrier_tac) >>
  `uu = bls12381_fp2.prod.op vv (bls12381_map_g2_curve_rhs xx)` by
    (qunabbrev_tac `uu` >> qunabbrev_tac `vv` >> qunabbrev_tac `xx` >>
     mp_tac (Q.SPECL
       [`bls12381_map_g2_a`, `bls12381_map_g2_b`, `nn`, `dd`,
        `(Invertibles bls12381_fp2.prod).inv dd`] swu_curve_factor_field) >>
     asm_simp_tac std_ss [GSYM bls12381_map_g2_curve_rhs_def]) >>
  asm_rewrite_tac[]
QED

val bls12381_map_g2_curve_ratio_substituted =
  substitute_equation_premises [`xx`, `vv`, `uu`] bls12381_map_g2_curve_ratio;

Theorem bls12381_map_g2_square_ratio[local]:
  uu IN bls12381_fp2.carrier /\ vv IN bls12381_fp2.carrier /\
  ww IN bls12381_fp2.carrier /\ vv <> bls12381_fp2.sum.id /\
  uu = bls12381_fp2.prod.op vv ww ==>
  ((?yy. yy IN bls12381_fp2.carrier /\
      bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy) vv = uu) <=>
   bls12381_map_g2_square ww)
Proof
  rpt strip_tac >>
  simp_tac std_ss [bls12381_map_g2_square_def] >>
  eq_tac >-
    (rpt strip_tac >>
     `bls12381_fp2.prod.op yy yy IN bls12381_fp2.carrier` by
       fp2_carrier_tac >>
     `bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy) vv =
       bls12381_fp2.prod.op ww vv` by
       metis_tac[field_mult_comm, bls12381_g2_field] >>
     `bls12381_fp2.prod.op yy yy = ww` by
       metis_tac[bls12381_map_g2_product_cancel] >>
     qexists_tac `yy` >> asm_rewrite_tac[]) >>
  rpt strip_tac >> qexists_tac `yy` >> asm_rewrite_tac[] >>
  metis_tac[field_mult_comm, bls12381_g2_field]
QED

Theorem bls12381_map_g2_signed_pair[local]:
  fp2_rep bls12381_p t tt /\ fp2_rep bls12381_p y yy /\
    yy <> bls12381_fp2.sum.id /\
  y' = (if bls12381$f2sgn0 t <> bls12381$f2sgn0 y
          then bls12381$f2neg y else y) /\
  yy' = (if bls12381_map_g2_sgn0 tt <> bls12381_map_g2_sgn0 yy
          then bls12381_fp2.sum.inv yy else yy) ==>
  fp2_rep bls12381_p y' yy' /\
    bls12381_fp2.prod.op yy' yy' = bls12381_fp2.prod.op yy yy /\
    bls12381_map_g2_sgn0 yy' = bls12381_map_g2_sgn0 tt
Proof
  MAP_EVERY Q.SPEC_TAC [(`yy'`, `yy'`), (`y'`, `y'`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >>
  `tt IN bls12381_fp2.carrier /\ yy IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `bls12381$f2sgn0 t = bls12381_map_g2_sgn0 tt /\
   bls12381$f2sgn0 y = bls12381_map_g2_sgn0 yy` by
    metis_tac[bls12381_map_g2_sign_rep] >>
  simp_tac std_ss [LET_THM] >>
  Cases_on `bls12381_map_g2_sgn0 tt <> bls12381_map_g2_sgn0 yy` >>
  asm_rewrite_tac[] >-
    (conj_tac >- metis_tac[bls12381_f2neg_rep] >>
     conj_tac >-
       metis_tac[field_mult_neg_neg, bls12381_g2_field] >>
     asm_simp_tac std_ss [bls12381_map_g2_sign_neg] >>
     `bls12381_map_g2_sgn0 tt < 2 /\ bls12381_map_g2_sgn0 yy < 2` by
       metis_tac[bls12381_map_g2_sign_range] >>
     decide_tac) >>
  fs[]
QED

Theorem bls12381_map_g2_signed_root_characterization[local]:
  ww IN bls12381_fp2.carrier /\ ww <> bls12381_fp2.sum.id /\
  yy IN bls12381_fp2.carrier /\ bls12381_fp2.prod.op yy yy = ww /\
  bls12381_map_g2_sgn0 yy = sign /\ sign < 2 ==>
  yy = bls12381_map_g2_signed_sqrt sign ww
Proof
  rpt strip_tac >>
  `bls12381_map_g2_square ww` by
    metis_tac[bls12381_map_g2_square_def] >>
  `bls12381_map_g2_signed_sqrt sign ww IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op (bls12381_map_g2_signed_sqrt sign ww)
     (bls12381_map_g2_signed_sqrt sign ww) = ww` by
    metis_tac[bls12381_map_g2_signed_sqrt_root] >>
  `yy <> bls12381_fp2.sum.id` by
    metis_tac[field_mult_lzero, bls12381_g2_field] >>
  `bls12381_map_g2_sgn0 (bls12381_map_g2_signed_sqrt sign ww) = sign` by
    metis_tac[bls12381_map_g2_signed_sqrt_sign] >>
  metis_tac[bls12381_map_g2_signed_root_unique]
QED

Theorem bls12381_map_g2_sqrt_choice[local]:
  fp2_rep bls12381_p u uu /\ fp2_rep bls12381_p v vv /\
  nn IN bls12381_fp2.carrier /\ dd IN bls12381_fp2.carrier /\
  dd <> bls12381_fp2.sum.id /\
  vv = bls12381_fp2.prod.exp dd 3 /\
  uu = bls12381_fp2.sum.op (bls12381_fp2.prod.exp nn 3)
    (bls12381_fp2.sum.op
      (bls12381_fp2.prod.op bls12381_map_g2_a
        (bls12381_fp2.prod.op nn (bls12381_fp2.prod.exp dd 2)))
      (bls12381_fp2.prod.op bls12381_map_g2_b vv)) ==>
  (FST (sqrt_div_fq2 u v) <=>
   bls12381_map_g2_square
     (bls12381_map_g2_curve_rhs
       (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd))))
Proof
  rpt strip_tac >>
  mp_tac (SIMP_RULE std_ss [LET_THM] bls12381_map_g2_curve_ratio_substituted) >>
  asm_rewrite_tac[] >> strip_tac >>
  `bls12381_map_g2_curve_rhs
    (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd))
      IN bls12381_fp2.carrier` by
    metis_tac[bls12381_map_g2_rhs_closed] >>
  mp_tac (Q.INST
    [`ww` |-> `bls12381_map_g2_curve_rhs
      (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd))`]
    bls12381_map_g2_square_ratio) >>
  metis_tac[bls12381_map_g2_sqrt_complete]
QED

Theorem bls12381_map_g2_root_chart[local]:
  nn IN bls12381_fp2.carrier /\ dd IN bls12381_fp2.carrier /\
  yy IN bls12381_fp2.carrier /\ dd <> bls12381_fp2.sum.id /\
  bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy)
    (bls12381_fp2.prod.exp dd 3) =
  bls12381_fp2.sum.op (bls12381_fp2.prod.exp nn 3)
    (bls12381_fp2.sum.op
      (bls12381_fp2.prod.op bls12381_map_g2_a
        (bls12381_fp2.prod.op nn (bls12381_fp2.prod.exp dd 2)))
      (bls12381_fp2.prod.op bls12381_map_g2_b
        (bls12381_fp2.prod.exp dd 3))) ==>
  bls12381_fp2.prod.op yy yy =
    bls12381_map_g2_curve_rhs
      (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd))
Proof
  rpt strip_tac >>
  mp_tac (SIMP_RULE std_ss [LET_THM] bls12381_map_g2_curve_ratio_substituted) >>
  asm_rewrite_tac[] >> strip_tac >>
  `bls12381_map_g2_curve_rhs
    (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd))
      IN bls12381_fp2.carrier` by
    metis_tac[bls12381_map_g2_rhs_closed] >>
  `bls12381_fp2.prod.op yy yy IN bls12381_fp2.carrier` by
    fp2_carrier_tac >>
  `bls12381_fp2.prod.op (bls12381_fp2.prod.op yy yy)
    (bls12381_fp2.prod.exp dd 3) =
   bls12381_fp2.prod.op
    (bls12381_map_g2_curve_rhs
      (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd)))
    (bls12381_fp2.prod.exp dd 3)` by
    metis_tac[field_mult_comm, bls12381_g2_field] >>
  metis_tac[bls12381_map_g2_product_cancel]
QED

Theorem bls12381_map_g2_swu_math_shape[local]:
  tt IN bls12381_fp2.carrier /\
  qq = bls12381_fp2.prod.op bls12381_map_g2_z
          (bls12381_fp2.prod.exp tt 2) /\
  xx1 = bls12381_map_g2_x1 tt /\
  xx = (if bls12381_map_g2_square (bls12381_map_g2_curve_rhs xx1)
          then xx1 else bls12381_fp2.prod.op qq xx1) ==>
  bls12381_map_g2_swu tt = ECAffine xx
      (bls12381_map_g2_signed_sqrt (bls12381_map_g2_sgn0 tt)
        (bls12381_map_g2_curve_rhs xx))
Proof
  MAP_EVERY Q.SPEC_TAC [(`xx`, `xx`), (`xx1`, `xx1`), (`qq`, `qq`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >>
  `bls12381_fp2.prod.op tt tt = bls12381_fp2.prod.exp tt 2` by
    metis_tac[field_exp_small, bls12381_g2_field] >>
  simp_tac std_ss [LET_THM, bls12381_map_g2_swu_def] >>
  asm_rewrite_tac[]
QED

Theorem bls12381_map_g2_repair_square[local]:
  ss = bls12381_fp2.sum.id /\
  nn = bls12381_fp2.prod.op bls12381_map_g2_b
          (bls12381_fp2.sum.op ss bls12381_fp2.prod.id) /\
  dd = (if ss = bls12381_fp2.sum.id then
          bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a
          else bls12381_fp2.sum.inv
            (bls12381_fp2.prod.op bls12381_map_g2_a ss)) ==>
  bls12381_map_g2_square (bls12381_map_g2_curve_rhs
      (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd)))
Proof
  MAP_EVERY Q.SPEC_TAC [(`dd`, `dd`), (`nn`, `nn`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >> mp_tac bls12381_map_g2_auxiliary_nonzero >> strip_tac >>
  asm_simp_tac std_ss
    [LET_THM, field_add_lzero, field_mult_rone, field_one_element,
     bls12381_g2_field, bls12381_map_g2_exception_square]
QED

Theorem bls12381_map_g2_curve_rhs_bridge[local]:
  xx IN bls12381_fp2.carrier ==>
  sw_curve_rhs bls12381_fp2 bls12381_map_g2_a bls12381_map_g2_b xx =
    bls12381_map_g2_curve_rhs xx
Proof
  strip_tac >> mp_tac bls12381_map_g2_auxiliary_nonzero >> strip_tac >>
  `bls12381_fp2.prod.exp xx 3 IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op bls12381_map_g2_a xx
     IN bls12381_fp2.carrier` by fp2_carrier_tac >>
  rewrite_tac[sw_curve_rhs_def, bls12381_map_g2_curve_rhs_def] >>
  asm_simp_tac std_ss [field_add_assoc, bls12381_g2_field]
QED

Theorem bls12381_map_g2_auxiliary_point[local]:
  xx IN bls12381_fp2.carrier /\ yy IN bls12381_fp2.carrier /\
  bls12381_fp2.prod.op yy yy = bls12381_map_g2_curve_rhs xx ==>
  sw_on_curve bls12381_fp2 bls12381_map_g2_a bls12381_map_g2_b
    (ECAffine xx yy)
Proof
  rpt strip_tac >>
  asm_simp_tac std_ss
    [sw_on_curve_ECAffine, bls12381_map_g2_curve_rhs_bridge,
     field_exp_small, bls12381_g2_field]
QED

Theorem bls12381_map_g2_chart_rep[local]:
  nn IN bls12381_fp2.carrier /\ dd IN bls12381_fp2.carrier /\
  yy IN bls12381_fp2.carrier /\ dd <> bls12381_fp2.sum.id /\
  bls12381_fp2.prod.op yy yy = bls12381_map_g2_curve_rhs
    (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd)) ==>
  sw_projective_rep bls12381_fp2 bls12381_map_g2_a bls12381_map_g2_b
    (nn, bls12381_fp2.prod.op yy dd, dd)
    (ECAffine
      (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd)) yy)
Proof
  rpt strip_tac >>
  `(Invertibles bls12381_fp2.prod).inv dd IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op dd ((Invertibles bls12381_fp2.prod).inv dd) =
     bls12381_fp2.prod.id` by
    metis_tac[bls12381_map_g2_inverse_properties] >>
  `bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd)
     IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op yy dd IN bls12381_fp2.carrier` by
    fp2_carrier_tac >>
  `sw_on_curve bls12381_fp2 bls12381_map_g2_a bls12381_map_g2_b
    (ECAffine
      (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd))
      yy)` by metis_tac[bls12381_map_g2_auxiliary_point] >>
  `yy = bls12381_fp2.prod.op (bls12381_fp2.prod.op yy dd)
    ((Invertibles bls12381_fp2.prod).inv dd)` by
    metis_tac[field_mult_assoc, field_mult_rone,
      bls12381_g2_field] >>
  asm_simp_tac std_ss [sw_projective_rep_affine]
QED

Theorem bls12381_map_g2_signed_y_rep[local]:
  fp2_rep bls12381_p t tt /\ fp2_rep bls12381_p y yy /\
  xx IN bls12381_fp2.carrier /\
  bls12381_fp2.prod.op yy yy = bls12381_map_g2_curve_rhs xx ==>
  fp2_rep bls12381_p
    (if bls12381$f2sgn0 t <> bls12381$f2sgn0 y then bls12381$f2neg y else y)
    (bls12381_map_g2_signed_sqrt (bls12381_map_g2_sgn0 tt)
      (bls12381_map_g2_curve_rhs xx))
Proof
  rpt strip_tac >>
  `tt IN bls12381_fp2.carrier /\ yy IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `bls12381_map_g2_curve_rhs xx IN bls12381_fp2.carrier` by
    metis_tac[bls12381_map_g2_rhs_closed] >>
  `bls12381_map_g2_curve_rhs xx <> bls12381_fp2.sum.id` by
    metis_tac[bls12381_map_g2_aux_rhs_nonzero] >>
  `yy <> bls12381_fp2.sum.id` by
    metis_tac[field_mult_lzero, bls12381_g2_field] >>
  mp_tac (substitute_equation_premises [`y'`, `yy'`] bls12381_map_g2_signed_pair) >>
  asm_simp_tac std_ss [LET_THM] >> strip_tac >>
  qabbrev_tac `yy' = if bls12381_map_g2_sgn0 tt <> bls12381_map_g2_sgn0 yy
    then bls12381_fp2.sum.inv yy else yy` >>
  `yy' IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `yy' = bls12381_map_g2_signed_sqrt (bls12381_map_g2_sgn0 tt)
    (bls12381_map_g2_curve_rhs xx)` by
    metis_tac[bls12381_map_g2_signed_root_characterization,
      bls12381_map_g2_sign_range] >>
  metis_tac[]
QED

Theorem bls12381_map_g2_selected_branch_rep[local]:
  fp2_rep bls12381_p t tt /\ fp2_rep bls12381_p n nn /\
  fp2_rep bls12381_p d dd /\ fp2_rep bls12381_p y yy /\
  dd <> bls12381_fp2.sum.id /\
  bls12381_fp2.prod.op yy yy = bls12381_map_g2_curve_rhs
    (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd)) ==>
  ?xv yv zv.
    fp2_rep bls12381_p n xv /\
    fp2_rep bls12381_p
      (bls12381$f2mul
        (if bls12381$f2sgn0 t <> bls12381$f2sgn0 y
         then bls12381$f2neg y else y) d) yv /\
    fp2_rep bls12381_p d zv /\ zv <> bls12381_fp2.sum.id /\
    sw_projective_rep bls12381_fp2 bls12381_map_g2_a bls12381_map_g2_b
      (xv,yv,zv)
      (ECAffine
        (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd))
        (bls12381_map_g2_signed_sqrt (bls12381_map_g2_sgn0 tt)
          (bls12381_map_g2_curve_rhs
            (bls12381_fp2.prod.op nn
              ((Invertibles bls12381_fp2.prod).inv dd)))))
Proof
  rpt strip_tac >>
  `nn IN bls12381_fp2.carrier /\ dd IN bls12381_fp2.carrier /\
   yy IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `(Invertibles bls12381_fp2.prod).inv dd IN bls12381_fp2.carrier` by
    metis_tac[bls12381_map_g2_inverse_properties] >>
  qabbrev_tac `xc = bls12381_fp2.prod.op nn
    ((Invertibles bls12381_fp2.prod).inv dd)` >>
  `xc IN bls12381_fp2.carrier` by
    (qunabbrev_tac `xc` >> fp2_carrier_tac) >>
  qabbrev_tac `ys = bls12381_map_g2_signed_sqrt
    (bls12381_map_g2_sgn0 tt) (bls12381_map_g2_curve_rhs xc)` >>
  `fp2_rep bls12381_p
    (if bls12381$f2sgn0 t <> bls12381$f2sgn0 y
     then bls12381$f2neg y else y) ys` by
    (qunabbrev_tac `ys` >> metis_tac[bls12381_map_g2_signed_y_rep]) >>
  `ys IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `bls12381_map_g2_square (bls12381_map_g2_curve_rhs xc)` by
    metis_tac[bls12381_map_g2_square_def] >>
  `bls12381_fp2.prod.op ys ys = bls12381_map_g2_curve_rhs xc` by
    (qunabbrev_tac `ys` >>
     metis_tac[bls12381_map_g2_signed_sqrt_root]) >>
  qexists_tac `nn` >>
  qexists_tac `bls12381_fp2.prod.op ys dd` >> qexists_tac `dd` >>
  asm_rewrite_tac[] >> conj_tac >- metis_tac[bls12381_f2mul_rep] >>
  qunabbrev_tac `xc` >>
  irule bls12381_map_g2_chart_rep >> asm_rewrite_tac[]
QED

Theorem bls12381_sswu_g2_rep:
  fp2_rep bls12381_p t tt /\
  x = FST (sswu_g2 t) /\
  y = FST (SND (sswu_g2 t)) /\
  z = SND (SND (sswu_g2 t)) ==>
  ?xx yy zz.
      fp2_rep bls12381_p x xx /\ fp2_rep bls12381_p y yy /\
      fp2_rep bls12381_p z zz /\ zz <> bls12381_fp2.sum.id /\
      sw_projective_rep bls12381_fp2 bls12381_map_g2_a bls12381_map_g2_b
        (xx,yy,zz) (bls12381_map_g2_swu tt)
Proof
  MAP_EVERY Q.SPEC_TAC [(`z`, `z`), (`y`, `y`), (`x`, `x`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >>
  `let (x,y,z) = sswu_g2 t in
  ?xx yy zz.
    fp2_rep bls12381_p x xx /\ fp2_rep bls12381_p y yy /\
    fp2_rep bls12381_p z zz /\ zz <> bls12381_fp2.sum.id /\
    sw_projective_rep bls12381_fp2 bls12381_map_g2_a bls12381_map_g2_b
      (xx,yy,zz) (bls12381_map_g2_swu tt)`
    suffices_by simp_tac std_ss [LET_THM, pairTheory.ELIM_UNCURRY] >>
  `tt IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  mp_tac (substitute_equation_premises
        [`t2`, `z_t2`, `temp`, `d0`, `n`, `d`, `v`, `cu`, `qq`, `ss`, `nn`, `dd`, `vv`, `uu`]
        bls12381_map_g2_swu_arithmetic) >>
  asm_simp_tac std_ss [LET_THM] >> strip_tac >>
  simp_tac std_ss [sswu_g2_def, LET_THM] >> pairarg_tac >> fs[] >>
  qabbrev_tac `qq = bls12381_fp2.prod.op bls12381_map_g2_z
    (bls12381_fp2.prod.exp tt 2)` >>
  qabbrev_tac `ss = bls12381_fp2.sum.op (bls12381_fp2.prod.exp qq 2) qq` >>
  qabbrev_tac `nn = bls12381_fp2.prod.op bls12381_map_g2_b
    (bls12381_fp2.sum.op ss bls12381_fp2.prod.id)` >>
  qabbrev_tac `dd = if ss = bls12381_fp2.sum.id then
    bls12381_fp2.prod.op bls12381_map_g2_z bls12381_map_g2_a
    else bls12381_fp2.sum.inv
      (bls12381_fp2.prod.op bls12381_map_g2_a ss)` >>
  qabbrev_tac `vv = bls12381_fp2.prod.exp dd 3` >>
  qabbrev_tac `uu = bls12381_fp2.sum.op (bls12381_fp2.prod.exp nn 3)
    (bls12381_fp2.sum.op
      (bls12381_fp2.prod.op bls12381_map_g2_a
        (bls12381_fp2.prod.op nn (bls12381_fp2.prod.exp dd 2)))
      (bls12381_fp2.prod.op bls12381_map_g2_b vv))` >>
  qabbrev_tac `t2 = bls12381$f2mul t t` >>
  qabbrev_tac `z_t2 = bls12381$f2mul iso_3_z t2` >>
  qabbrev_tac `temp = bls12381$f2add z_t2 (bls12381$f2mul z_t2 z_t2)` >>
  qabbrev_tac `d0 = bls12381$f2neg (bls12381$f2mul iso_3_a temp)` >>
  qabbrev_tac `n = bls12381$f2mul iso_3_b
    (bls12381$f2add temp bls12381$f2one)` >>
  qabbrev_tac `d = if bls12381$f2eq d0 bls12381$f2zero then
    bls12381$f2mul iso_3_z iso_3_a else d0` >>
  qabbrev_tac `v = bls12381$f2mul (bls12381$f2mul d d) d` >>
  qabbrev_tac `cu = bls12381$f2add
    (bls12381$f2mul (bls12381$f2mul n n) n)
    (bls12381$f2add
      (bls12381$f2mul iso_3_a (bls12381$f2mul n (bls12381$f2mul d d)))
      (bls12381$f2mul iso_3_b v))` >>
  pairarg_tac >> fs[] >>
  `nn IN bls12381_fp2.carrier /\ dd IN bls12381_fp2.carrier /\
   vv IN bls12381_fp2.carrier /\ uu IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  mp_tac bls12381_map_g2_auxiliary_nonzero >> strip_tac >>
  `fp2_rep bls12381_p t2 (bls12381_fp2.prod.exp tt 2)` by
    (qunabbrev_tac `t2` >>
     metis_tac[bls12381_map_g2_small_powers_rep]) >>
  `fp2_rep bls12381_p z_t2 qq` by
    (qunabbrev_tac `z_t2` >> qunabbrev_tac `qq` >>
     metis_tac[bls12381_f2mul_rep, bls12381_map_g2_auxiliary_parameters]) >>
  `qq IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `ss IN bls12381_fp2.carrier` by
    (qunabbrev_tac `ss` >> fp2_carrier_tac) >>
  `bls12381_map_g2_x1 tt =
    bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd)` by
    (mp_tac (SIMP_RULE std_ss [LET_THM] (substitute_equation_premises
        [`qq`, `ss`, `nn`, `dd`]
        bls12381_map_g2_x1_chart)) >>
     fs[Abbr`qq`, Abbr`ss`, Abbr`nn`, Abbr`dd`]) >>
  `(Invertibles bls12381_fp2.prod).inv dd IN bls12381_fp2.carrier` by
    metis_tac[bls12381_map_g2_inverse_properties] >>
  `bls12381_map_g2_x1 tt IN bls12381_fp2.carrier` by
    (`bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd)
       IN bls12381_fp2.carrier` by fp2_carrier_tac >>
     metis_tac[]) >>
  `(is_root <=> bls12381_map_g2_square
    (bls12381_map_g2_curve_rhs (bls12381_map_g2_x1 tt)))` by
    (mp_tac (Q.INST [`u` |-> `cu`] bls12381_map_g2_sqrt_choice) >>
     fs[Abbr`vv`, Abbr`uu`]) >>
  `bls12381_map_g2_swu tt =
    ECAffine
      (if is_root then bls12381_map_g2_x1 tt
       else bls12381_fp2.prod.op qq (bls12381_map_g2_x1 tt))
      (bls12381_map_g2_signed_sqrt (bls12381_map_g2_sgn0 tt)
        (bls12381_map_g2_curve_rhs
          (if is_root then bls12381_map_g2_x1 tt
           else bls12381_fp2.prod.op qq (bls12381_map_g2_x1 tt))))` by
    (mp_tac (substitute_equation_premises [`qq`, `xx1`, `xx`] bls12381_map_g2_swu_math_shape) >>
     fs[LET_THM, Abbr`qq`]) >>
  `?yc. fp2_rep bls12381_p y_cand yc /\
    (is_root ==> bls12381_fp2.prod.op (bls12381_fp2.prod.op yc yc) vv = uu)` by
    (mp_tac (Q.INST [`u` |-> `cu`] bls12381_map_g2_sqrt_sound) >> fs[]) >>
  `fp2_of_pair bls12381_p iso_3_z = bls12381_map_g2_z` by
    metis_tac[bls12381_map_g2_auxiliary_parameters,
      bls12381_map_g2_rep_value] >>
  qabbrev_tac `y_eta = find_eta_fq2
    (bls12381$f2mul y_cand (bls12381$f2mul t2 t))
    (bls12381$f2mul (bls12381$f2mul z_t2 (bls12381$f2mul z_t2 z_t2)) cu)
    v etas_g2` >>
  Cases_on `is_root` >> fs[] >-
    (qpat_x_assum `_ = x` (fn th => SUBST_ALL_TAC (SYM th)) >>
     qpat_x_assum `_ = y` (fn th => SUBST_ALL_TAC (SYM th)) >>
     qpat_x_assum `_ = z` (fn th => SUBST_ALL_TAC (SYM th)) >>
     `yc IN bls12381_fp2.carrier` by
       metis_tac[fp2_rep_bls12381_carrier] >>
     `bls12381_fp2.prod.op yc yc = bls12381_map_g2_curve_rhs
       (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd))` by
       (irule bls12381_map_g2_root_chart >>
        asm_rewrite_tac[] >> fs[Abbr`vv`, Abbr`uu`]) >>
     mp_tac (Q.INST [`y` |-> `y_cand`, `yy` |-> `yc`]
       bls12381_map_g2_selected_branch_rep) >>
     asm_simp_tac std_ss []) >>
  qpat_x_assum `_ = x` (fn th => SUBST_ALL_TAC (SYM th)) >>
  qpat_x_assum `_ = y` (fn th => SUBST_ALL_TAC (SYM th)) >>
  qpat_x_assum `_ = z` (fn th => SUBST_ALL_TAC (SYM th)) >>
  `ss <> bls12381_fp2.sum.id` by
    (strip_tac >>
     mp_tac (SIMP_RULE std_ss [LET_THM] (substitute_equation_premises
        [`nn`, `dd`]
        bls12381_map_g2_repair_square)) >>
     fs[Abbr`nn`, Abbr`dd`] >> metis_tac[]) >>
  `bls12381_fp2.sum.op
    (bls12381_fp2.prod.exp (bls12381_fp2.prod.op nn qq) 3)
    (bls12381_fp2.sum.op
      (bls12381_fp2.prod.op bls12381_map_g2_a
        (bls12381_fp2.prod.op (bls12381_fp2.prod.op nn qq)
          (bls12381_fp2.prod.exp dd 2)))
      (bls12381_fp2.prod.op bls12381_map_g2_b
        (bls12381_fp2.prod.exp dd 3))) =
    bls12381_fp2.prod.op (bls12381_fp2.prod.exp qq 3) uu` by
    (mp_tac (Q.SPECL
      [`bls12381_map_g2_a`, `bls12381_map_g2_b`, `qq`]
      swu_second_branch_field) >>
     fs[Abbr`ss`, Abbr`nn`, Abbr`dd`, Abbr`uu`, Abbr`vv`] >>
     metis_tac[]) >>
  `?ye. fp2_rep bls12381_p y_eta ye /\
    bls12381_fp2.prod.op (bls12381_fp2.prod.op ye ye) vv =
      bls12381_fp2.prod.op (bls12381_fp2.prod.exp qq 3) uu` by
    (qunabbrev_tac `y_eta` >>
     mp_tac (Q.INST [`u` |-> `cu`] (substitute_equation_premises
        [`t2`, `z_t2`, `sqrt_cand`, `u_new`]
        bls12381_map_g2_eta_nonsquare_correct)) >>
     fs[LET_THM, Abbr`t2`, Abbr`z_t2`, Abbr`qq`] >> metis_tac[]) >>
  `ye IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op nn qq IN bls12381_fp2.carrier` by
    (conj_tac >- metis_tac[fp2_rep_bls12381_carrier] >>
     fp2_carrier_tac) >>
  `fp2_rep bls12381_p (bls12381$f2mul n z_t2)
    (bls12381_fp2.prod.op nn qq)` by metis_tac[bls12381_f2mul_rep] >>
  `bls12381_fp2.prod.op ye ye = bls12381_map_g2_curve_rhs
    (bls12381_fp2.prod.op (bls12381_fp2.prod.op nn qq)
      ((Invertibles bls12381_fp2.prod).inv dd))` by
    (irule bls12381_map_g2_root_chart >>
     asm_rewrite_tac[] >> fs[Abbr`vv`] >> metis_tac[]) >>
  `bls12381_fp2.prod.op (bls12381_fp2.prod.op nn qq)
    ((Invertibles bls12381_fp2.prod).inv dd) =
   bls12381_fp2.prod.op qq
    (bls12381_fp2.prod.op nn ((Invertibles bls12381_fp2.prod).inv dd))` by
    metis_tac[field_mult_assoc, field_mult_comm,
      bls12381_g2_field] >>
  mp_tac (Q.INST
    [`n` |-> `bls12381$f2mul n z_t2`,
     `nn` |-> `bls12381_fp2.prod.op nn qq`,
     `y` |-> `y_eta`, `yy` |-> `ye`]
    bls12381_map_g2_selected_branch_rep) >>
  asm_simp_tac std_ss []
QED

val bls12381_sswu_g2_rep_substituted =
  substitute_equation_premises [`x`, `y`, `z`] bls12381_sswu_g2_rep;

Theorem bls12381_map_g2_swu_total:
  tt IN bls12381_fp2.carrier ==>
  sw_on_curve bls12381_fp2 bls12381_map_g2_a bls12381_map_g2_b
    (bls12381_map_g2_swu tt)
Proof
  strip_tac >>
  `?t. fp2_rep bls12381_p t tt` by
    metis_tac[bls12381_map_g2_rep_exists] >>
  Cases_on `sswu_g2 t` >>
  rename1 `sswu_g2 t = (x,yz)` >> Cases_on `yz` >>
  rename1 `sswu_g2 t = (x,y,z)` >>
  mp_tac bls12381_sswu_g2_rep_substituted >>
  asm_simp_tac std_ss [LET_THM] >> strip_tac >>
  metis_tac[sw_projective_rep_member, sw_points_member]
QED

Theorem bls12381_map_g2_horner3_rep:
  fp2_rep bls12381_p c0 cc0 /\ fp2_rep bls12381_p c1 cc1 /\
  fp2_rep bls12381_p c2 cc2 /\ fp2_rep bls12381_p c3 cc3 /\
  fp2_rep bls12381_p x xx /\ fp2_rep bls12381_p z zz ==>
  fp2_rep bls12381_p
    (eval_iso_poly_fq2 c3 [c2;c1;c0]
      [z; bls12381$f2mul z z;
       bls12381$f2mul (bls12381$f2mul z z) z] x)
    (bls12381_fp2.sum.op
      (bls12381_fp2.prod.op
        (bls12381_fp2.sum.op
          (bls12381_fp2.prod.op
            (bls12381_fp2.sum.op (bls12381_fp2.prod.op cc3 xx)
              (bls12381_fp2.prod.op zz cc2)) xx)
          (bls12381_fp2.prod.op (bls12381_fp2.prod.exp zz 2) cc1)) xx)
      (bls12381_fp2.prod.op (bls12381_fp2.prod.exp zz 3) cc0))
Proof
  rpt strip_tac >>
  `fp2_rep bls12381_p (bls12381$f2mul z z)
     (bls12381_fp2.prod.exp zz 2) /\
   fp2_rep bls12381_p (bls12381$f2mul (bls12381$f2mul z z) z)
     (bls12381_fp2.prod.exp zz 3)` by
    metis_tac[bls12381_map_g2_small_powers_rep] >>
  simp_tac std_ss [eval_iso_poly_fq2_def] >>
  fp2_operation_rep_tac
QED

Theorem bls12381_map_g2_horner2_rep:
  fp2_rep bls12381_p c0 cc0 /\ fp2_rep bls12381_p c1 cc1 /\
  fp2_rep bls12381_p c2 cc2 /\
  fp2_rep bls12381_p x xx /\ fp2_rep bls12381_p z zz ==>
  fp2_rep bls12381_p
    (eval_iso_poly_fq2 c2 [c1;c0]
      [z; bls12381$f2mul z z;
       bls12381$f2mul (bls12381$f2mul z z) z] x)
    (bls12381_fp2.sum.op
      (bls12381_fp2.prod.op
        (bls12381_fp2.sum.op (bls12381_fp2.prod.op cc2 xx)
          (bls12381_fp2.prod.op zz cc1)) xx)
      (bls12381_fp2.prod.op (bls12381_fp2.prod.exp zz 2) cc0))
Proof
  rpt strip_tac >>
  `fp2_rep bls12381_p (bls12381$f2mul z z)
     (bls12381_fp2.prod.exp zz 2)` by
    metis_tac[bls12381_map_g2_small_powers_rep] >>
  simp_tac std_ss [eval_iso_poly_fq2_def] >>
  fp2_operation_rep_tac
QED

Theorem bls12381_map_g2_isogeny_coefficients_canonical:
  EVERY (\ab. fp2_rep bls12381_p ab (fp2_of_pair bls12381_p ab))
    (iso_3_x_num ++ iso_3_x_den ++ iso_3_y_num ++ iso_3_y_den)
Proof
  simp[iso_3_x_num_def, iso_3_x_den_def, iso_3_y_num_def,
       iso_3_y_den_def, fp2_rep_def, bls12381_p_def,
       bls12381Theory.bls12381p_def]
QED

Theorem bls12381_map_g2_homogeneous3_chart:
  !(r:'a Ring) c0 c1 c2 c3 xx zz iz qq hh.
  c0 IN ring_carrier r /\ c1 IN ring_carrier r /\
    c2 IN ring_carrier r /\ c3 IN ring_carrier r /\
    xx IN ring_carrier r /\ zz IN ring_carrier r /\
    iz IN ring_carrier r /\ ring_mul r zz iz = ring_1 r /\
  qq = ring_mul r xx iz /\
  hh = ring_add r
          (ring_mul r
            (ring_add r
              (ring_mul r
                (ring_add r (ring_mul r c3 xx) (ring_mul r zz c2)) xx)
              (ring_mul r (ring_pow r zz 2) c1)) xx)
          (ring_mul r (ring_pow r zz 3) c0) ==>
  ring_mul r hh (ring_pow r iz 3) =
      ring_add r c0
        (ring_mul r
          (ring_add r c1
            (ring_mul r (ring_add r c2 (ring_mul r c3 qq)) qq)) qq)
Proof
  Unwind.UNWIND_FORALL_TAC >>
  simp_tac std_ss [LET_THM] >> ringLib.RING_TAC
QED

Theorem bls12381_map_g2_homogeneous2_chart:
  !(r:'a Ring) c0 c1 c2 xx zz iz qq hh.
  c0 IN ring_carrier r /\ c1 IN ring_carrier r /\
    c2 IN ring_carrier r /\ xx IN ring_carrier r /\
    zz IN ring_carrier r /\ iz IN ring_carrier r /\
    ring_mul r zz iz = ring_1 r /\
  qq = ring_mul r xx iz /\
  hh = ring_add r
          (ring_mul r
            (ring_add r (ring_mul r c2 xx) (ring_mul r zz c1)) xx)
          (ring_mul r (ring_pow r zz 2) c0) ==>
  ring_mul r hh (ring_pow r iz 2) =
      ring_add r c0 (ring_mul r (ring_add r c1 (ring_mul r c2 qq)) qq)
Proof
  Unwind.UNWIND_FORALL_TAC >>
  simp_tac std_ss [LET_THM] >> ringLib.RING_TAC
QED

(* RFC 9380 E.3: certify the fixed Fp2 coefficients before using the
   normalized degree-three rational-map identities. *)

Theorem bls12381_map_g2_iso_curve_numeral_value[local]:
  !n. n < bls12381_p ==>
    fp2_of_pair bls12381_p (n,0) =
      bls12381_fp2.sum.exp bls12381_fp2.prod.id n
Proof
  rpt strip_tac >> irule bls12381_map_g2_rep_value >>
  mp_tac (Q.SPEC `n` bls12381_map_g2_numeral_rep) >>
  asm_simp_tac std_ss [MOD_LESS]
QED
Theorem bls12381_map_g2_iso_curve_scale_value[local]:
  fp2_rep bls12381_p ab aa /\ n < bls12381_p ==>
    fp2_of_pair bls12381_p (bls12381$f2muls ab n) =
      bls12381_fp2.prod.op aa
        (bls12381_fp2.sum.exp bls12381_fp2.prod.id n)
Proof
  rpt strip_tac >>
  `fp2_rep bls12381_p (bls12381$f2muls ab n)
    (bls12381_fp2.prod.op aa (fp2_of_pair bls12381_p (n,0)))` by
    metis_tac[bls12381_f2muls_rep] >>
  metis_tac[bls12381_map_g2_iso_curve_numeral_value,
            bls12381_map_g2_rep_value]
QED

(* Construct only small raw arithmetic certificates, then lift them through
   the native representation theorems. No field exponent is evaluated. *)
fun bls12381_map_g2_iso_curve_rep tm =
  let
    fun binary th = MATCH_MP th (CONJ
      (bls12381_map_g2_iso_curve_rep (rand(rator tm)))
      (bls12381_map_g2_iso_curve_rep (rand tm)))
    fun binop opr = can (fn t => if aconv (rator(rator t)) opr
      then () else raise Fail "operator") tm
  in
    if binop ``bls12381_fp2.sum.op`` then binary bls12381_f2add_rep
    else if binop ``bls12381_fp2.prod.op`` then binary bls12381_f2mul_rep
    else if is_comb tm andalso
            aconv (rator tm) ``bls12381_fp2.sum.inv`` then
      MATCH_MP bls12381_f2neg_rep
        (bls12381_map_g2_iso_curve_rep (rand tm))
    else if aconv tm ``bls12381_fp2.prod.id`` then bls12381_f2one_rep
    else if aconv tm ``fp2_of_pair bls12381_p (0,1)`` then
      bls12381_map_g2_imaginary_rep
    else if binop ``bls12381_fp2.sum.exp`` andalso
            aconv (rand(rator tm)) ``bls12381_fp2.prod.id`` then
      let val th = SPEC (rand tm) bls12381_map_g2_numeral_rep
      in CONV_RULE (LAND_CONV EVAL) th end
    else raise Fail "isogeny coefficient expression"
  end;
fun bls12381_map_g2_iso_curve_value tm =
  let val rep = bls12381_map_g2_iso_curve_rep tm
      val rep = CONV_RULE (LAND_CONV EVAL) rep
  in MATCH_MP bls12381_map_g2_rep_value rep end;
val bls12381_map_g2_iso_curve_coefficient_values = map
  bls12381_map_g2_iso_curve_value
  [``bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 304)
       (bls12381_fp2.sum.op bls12381_fp2.prod.id
         (fp2_of_pair bls12381_p (0,1)))``,
   ``bls12381_fp2.sum.inv (bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 24)
       (fp2_of_pair bls12381_p (0,1)))``,
   ``bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 12)
       (bls12381_fp2.sum.op bls12381_fp2.prod.id
         (bls12381_fp2.sum.inv (fp2_of_pair bls12381_p (0,1))))``,
   ``bls12381_fp2.prod.id``,
   ``bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 752)
       (bls12381_fp2.sum.op bls12381_fp2.prod.id
         (fp2_of_pair bls12381_p (0,1)))``,
   ``bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 264)
       (fp2_of_pair bls12381_p (0,1))``,
   ``bls12381_fp2.sum.inv (bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 18)
       (bls12381_fp2.sum.op bls12381_fp2.prod.id
         (bls12381_fp2.sum.inv (fp2_of_pair bls12381_p (0,1)))))``,
   ``bls12381_fp2.sum.inv bls12381_fp2.prod.id``,
   ``bls12381_fp2.sum.inv (bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 72)
       (fp2_of_pair bls12381_p (0,1)))``,
   ``bls12381_fp2.sum.inv (bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 432)
       (bls12381_fp2.sum.op bls12381_fp2.prod.id
         (fp2_of_pair bls12381_p (0,1))))``,
   ``bls12381_fp2.sum.inv (bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 216)
       (fp2_of_pair bls12381_p (0,1)))``,
   ``bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 18)
       (bls12381_fp2.sum.op bls12381_fp2.prod.id
         (bls12381_fp2.sum.inv (fp2_of_pair bls12381_p (0,1))))``];

fun bls12381_map_g2_iso_curve_scaled_values table n =
  let
    val raw = rhs(concl(EVAL table))
    val coeffs = fst(listSyntax.dest_list raw)
    val bound = EQT_ELIM(EVAL
      (mk_comb(mk_comb(``$< :num->num->bool``,n),``bls12381_p``)))
    fun one ab =
      let
        val canonical = prove(
          list_mk_comb(``fp2_rep bls12381_p``,
            [ab,mk_comb(``fp2_of_pair bls12381_p``,ab)]),
          simp[fp2_rep_def,bls12381_p_def])
        val th = MATCH_MP (INST [``ab:num#num`` |-> ab,
             ``aa:num list`` |-> mk_comb(``fp2_of_pair bls12381_p``,ab),
             ``n:num`` |-> n] bls12381_map_g2_iso_curve_scale_value)
             (CONJ canonical bound)
        val th = CONV_RULE (LAND_CONV (RAND_CONV EVAL)) th
      in REWRITE_RULE bls12381_map_g2_iso_curve_coefficient_values th end
  in map one coeffs end;
val bls12381_map_g2_iso_curve_scaled_x =
  bls12381_map_g2_iso_curve_scaled_values ``iso_3_x_num`` ``9:num``;
val bls12381_map_g2_iso_curve_scaled_y =
  bls12381_map_g2_iso_curve_scaled_values ``iso_3_y_num`` ``27:num``;

Theorem bls12381_map_g2_iso_curve_horner_scale[local]:
  !(r:'a Ring) c0 c1 c2 c3 x k.
    c0 IN ring_carrier r /\ c1 IN ring_carrier r /\
    c2 IN ring_carrier r /\ c3 IN ring_carrier r /\
    x IN ring_carrier r /\ k IN ring_carrier r ==>
    ring_mul r
      (ring_add r c0 (ring_mul r
        (ring_add r c1 (ring_mul r
          (ring_add r c2 (ring_mul r c3 x)) x)) x)) k =
    ring_add r (ring_mul r c0 k) (ring_mul r
      (ring_add r (ring_mul r c1 k) (ring_mul r
        (ring_add r (ring_mul r c2 k)
          (ring_mul r (ring_mul r c3 k) x)) x)) x)
Proof
  ringLib.RING_TAC
QED
val bls12381_map_g2_iso_curve_horner_scale_field =
  SIMP_RULE std_ss [fp2_ring_ops]
    (Q.ISPEC `toRing bls12381_fp2`
      bls12381_map_g2_iso_curve_horner_scale);
val bls12381_map_g2_iso_curve_coeff_carriers =
  let val th = SIMP_RULE std_ss
        [iso_3_x_num_def,iso_3_x_den_def,iso_3_y_num_def,
         iso_3_y_den_def,APPEND,EVERY_DEF]
        bls12381_map_g2_isogeny_coefficients_canonical
  in map (MATCH_MP fp2_rep_bls12381_carrier) (CONJUNCTS th) end;

val bls12381_map_g2_iso_curve_denominator_field =
  SIMP_RULE std_ss [fp2_ring_ops]
    (Q.ISPEC `toRing bls12381_fp2`
      bls12381_map_g2_denominator_factorization);
Theorem bls12381_map_g2_iso_curve_normalized:
  !x. x IN bls12381_fp2.carrier ==>
    bls12381_fp2.prod.op
      (poly_eval bls12381_fp2
        (MAP (fp2_of_pair bls12381_p)
          bls12381_map_g2_x_num_coefficients) x)
      (bls12381_fp2.sum.exp bls12381_fp2.prod.id 9) =
        bls12381_map_g2_xn (toRing bls12381_fp2)
          (fp2_of_pair bls12381_p (0,1)) x /\
    bls12381_fp2.prod.op
      (poly_eval bls12381_fp2
        (MAP (fp2_of_pair bls12381_p)
          bls12381_map_g2_y_num_coefficients) x)
      (bls12381_fp2.sum.exp bls12381_fp2.prod.id 27) =
        bls12381_map_g2_yn (toRing bls12381_fp2)
          (fp2_of_pair bls12381_p (0,1)) x /\
    poly_eval bls12381_fp2
      (MAP (fp2_of_pair bls12381_p)
        bls12381_map_g2_x_den_coefficients) x =
      bls12381_fp2.prod.exp
        (bls12381_map_g2_h (toRing bls12381_fp2)
          (fp2_of_pair bls12381_p (0,1)) x) 2 /\
    poly_eval bls12381_fp2
      (MAP (fp2_of_pair bls12381_p)
        bls12381_map_g2_y_den_coefficients) x =
      bls12381_fp2.prod.exp
        (bls12381_map_g2_h (toRing bls12381_fp2)
          (fp2_of_pair bls12381_p (0,1)) x) 3
Proof
  gen_tac >> strip_tac >>
  `fp2_of_pair bls12381_p (0,1) IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op (fp2_of_pair bls12381_p (0,1))
     (fp2_of_pair bls12381_p (0,1)) =
     bls12381_fp2.sum.inv bls12381_fp2.prod.id` by
    metis_tac[bls12381_map_g2_imaginary_square,field_exp_small,
              bls12381_g2_field] >>
  map_every assume_tac bls12381_map_g2_iso_curve_coeff_carriers >>
  asm_simp_tac std_ss
    (fp2_closure_rules @
     [GSYM bls12381_map_g2_isogeny_parameters,
      EVAL ``iso_3_x_den``,EVAL ``iso_3_y_den``,
      iso_3_x_num_def,iso_3_y_num_def,MAP,poly_eval_def,
      field_mult_lzero,field_add_rzero,
      bls12381_g2_field,
      bls12381_map_g2_iso_curve_horner_scale_field]) >>
  simp_tac std_ss
    (map GSYM (bls12381_map_g2_iso_curve_scaled_x @
               bls12381_map_g2_iso_curve_scaled_y) @
     bls12381_map_g2_iso_curve_coefficient_values) >>
  asm_simp_tac std_ss
    [bls12381_map_g2_iso_curve_denominator_field,
     bls12381_map_g2_xn_def,bls12381_map_g2_yn_def,
     fp2_ring_ops] >>
  REPEAT(FIRST_X_ASSUM (fn th =>
    if is_eq(concl th) then kall_tac th else NO_TAC)) >>
  rpt conj_tac >> fp2_ring_tac
QED

Theorem bls12381_map_g2_iso_curve_normalized_closed[local]:
  !x. x IN bls12381_fp2.carrier ==>
    bls12381_map_g2_h (toRing bls12381_fp2)
      (fp2_of_pair bls12381_p (0,1)) x IN bls12381_fp2.carrier /\
    bls12381_map_g2_xn (toRing bls12381_fp2)
      (fp2_of_pair bls12381_p (0,1)) x IN bls12381_fp2.carrier /\
    bls12381_map_g2_yn (toRing bls12381_fp2)
      (fp2_of_pair bls12381_p (0,1)) x IN bls12381_fp2.carrier
Proof
  metis_tac[bls12381_map_g2_normalized_polys_closed,
            bls12381_map_g2_imaginary_square]
QED

Theorem bls12381_map_g2_iso_curve_polys_closed[local]:
  !x. x IN bls12381_fp2.carrier ==>
    poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
      bls12381_map_g2_x_num_coefficients) x IN bls12381_fp2.carrier /\
    poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
      bls12381_map_g2_x_den_coefficients) x IN bls12381_fp2.carrier /\
    poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
      bls12381_map_g2_y_num_coefficients) x IN bls12381_fp2.carrier /\
    poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
      bls12381_map_g2_y_den_coefficients) x IN bls12381_fp2.carrier
Proof
  gen_tac >> strip_tac >> rpt conj_tac >>
  irule bls12381_map_g2_iso_rep_poly_closed >>
  asm_rewrite_tac[] >>
  map_every assume_tac bls12381_map_g2_iso_curve_coeff_carriers >>
  asm_simp_tac std_ss
    [GSYM bls12381_map_g2_isogeny_parameters,
     iso_3_x_num_def,iso_3_x_den_def,iso_3_y_num_def,
     iso_3_y_den_def,MAP,EVERY_DEF]
QED

Theorem bls12381_map_g2_iso_curve_denominator_kernel:
  !x. x IN bls12381_fp2.carrier ==>
    ((poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
        bls12381_map_g2_x_den_coefficients) x = bls12381_fp2.sum.id \/
      poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
        bls12381_map_g2_y_den_coefficients) x = bls12381_fp2.sum.id) <=>
     bls12381_map_g2_h (toRing bls12381_fp2)
       (fp2_of_pair bls12381_p (0,1)) x = bls12381_fp2.sum.id)
Proof
  gen_tac >> strip_tac >>
  mp_tac (Q.SPEC `x` bls12381_map_g2_iso_curve_normalized) >>
  mp_tac (Q.SPEC `x` bls12381_map_g2_iso_curve_normalized_closed) >>
  asm_simp_tac std_ss [] >> rpt strip_tac >>
  asm_simp_tac std_ss
    [field_exp_eq_zero,bls12381_g2_field]
QED

Theorem bls12381_map_g2_iso_curve_fraction_x[local]:
  !(r:'a Ring) a h d t.
    a IN ring_carrier r /\ h IN ring_carrier r /\
    d IN ring_carrier r /\ t IN ring_carrier r /\
    ring_mul r (ring_pow r h 2) d = ring_1 r /\
    ring_mul r (ring_mul r (ring_of_num r 3) h) t = ring_1 r ==>
    ring_mul r a d =
      ring_mul r (ring_mul r a (ring_of_num r 9)) (ring_pow r t 2)
Proof
  rpt gen_tac >> strip_tac >> ringLib.RING_TAC
QED
Theorem bls12381_map_g2_iso_curve_fraction_y[local]:
  !(r:'a Ring) b h e t y.
    b IN ring_carrier r /\ h IN ring_carrier r /\
    e IN ring_carrier r /\ t IN ring_carrier r /\ y IN ring_carrier r /\
    ring_mul r (ring_pow r h 3) e = ring_1 r /\
    ring_mul r (ring_mul r (ring_of_num r 3) h) t = ring_1 r ==>
    ring_mul r y (ring_mul r b e) =
      ring_mul r (ring_mul r y (ring_mul r b (ring_of_num r 27)))
        (ring_pow r t 3)
Proof
  rpt gen_tac >> strip_tac >> ringLib.RING_TAC
QED
val bls12381_map_g2_iso_curve_fraction_x_field =
  SIMP_RULE std_ss [fp2_ring_ops]
    (Q.ISPEC `toRing bls12381_fp2` bls12381_map_g2_iso_curve_fraction_x);
val bls12381_map_g2_iso_curve_fraction_y_field =
  SIMP_RULE std_ss [fp2_ring_ops]
    (Q.ISPEC `toRing bls12381_fp2` bls12381_map_g2_iso_curve_fraction_y);

Theorem bls12381_map_g2_iso_curve_three_nonzero[local]:
  bls12381_fp2.sum.exp bls12381_fp2.prod.id 3
       IN bls12381_fp2.carrier /\
    bls12381_fp2.sum.exp bls12381_fp2.prod.id 3 <>
       bls12381_fp2.sum.id
Proof
  `fp2_rep bls12381_p (3,0)
    (bls12381_fp2.sum.exp bls12381_fp2.prod.id 3)` by
    (mp_tac(Q.SPEC `3` bls12381_map_g2_numeral_rep) >>
     simp[bls12381_p_def]) >>
  `(3,0) <> bls12381$f2zero` by simp[bls12381Theory.f2zero_def] >>
  metis_tac[fp2_rep_bls12381_carrier,bls12381_g2_coordinate_zero]
QED

Theorem bls12381_map_g2_iso_curve_preserves:
  !P.
    sw_on_curve bls12381_fp2 bls12381_map_g2_a bls12381_map_g2_b P ==>
    sw_on_curve bls12381_fp2 bls12381_g2_a bls12381_g2_b
      (bls12381_map_g2_isogeny P)
Proof
  Cases
  >- simp[bls12381_map_g2_isogeny_def,sw_on_curve_def] >>
  rename1 `ECAffine x y` >>
  simp_tac std_ss [sw_on_curve_def] >> strip_tac >>
  `bls12381_fp2.prod.op y y =
    sw_curve_rhs bls12381_fp2 bls12381_map_g2_a bls12381_map_g2_b x` by
    metis_tac[field_exp_small,bls12381_g2_field] >>
  simp_tac std_ss [bls12381_map_g2_isogeny_def,LET_THM] >>
  qabbrev_tac `nx = poly_eval bls12381_fp2
    (MAP (fp2_of_pair bls12381_p) bls12381_map_g2_x_num_coefficients) x` >>
  qabbrev_tac `dx = poly_eval bls12381_fp2
    (MAP (fp2_of_pair bls12381_p) bls12381_map_g2_x_den_coefficients) x` >>
  qabbrev_tac `ny = poly_eval bls12381_fp2
    (MAP (fp2_of_pair bls12381_p) bls12381_map_g2_y_num_coefficients) x` >>
  qabbrev_tac `dy = poly_eval bls12381_fp2
    (MAP (fp2_of_pair bls12381_p) bls12381_map_g2_y_den_coefficients) x` >>
  Cases_on `dx = bls12381_fp2.sum.id \/ dy = bls12381_fp2.sum.id`
  >- asm_simp_tac std_ss [sw_on_curve_def] >>
  asm_simp_tac std_ss [] >>
  qabbrev_tac `ii = fp2_of_pair bls12381_p (0,1)` >>
  qabbrev_tac `hh = bls12381_map_g2_h (toRing bls12381_fp2) ii x` >>
  qabbrev_tac `ff = bls12381_map_g2_xn (toRing bls12381_fp2) ii x` >>
  qabbrev_tac `gg = bls12381_map_g2_yn (toRing bls12381_fp2) ii x` >>
  `ii IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op ii ii =
     bls12381_fp2.sum.inv bls12381_fp2.prod.id` by
    (qunabbrev_tac `ii` >>
     metis_tac[bls12381_map_g2_imaginary_square,field_exp_small,
               bls12381_g2_field]) >>
  `hh IN bls12381_fp2.carrier /\ ff IN bls12381_fp2.carrier /\
   gg IN bls12381_fp2.carrier` by
    (qunabbrev_tac `hh` >> qunabbrev_tac `ff` >> qunabbrev_tac `gg` >>
     qunabbrev_tac `ii` >>
     metis_tac[bls12381_map_g2_iso_curve_normalized_closed]) >>
  `nx IN bls12381_fp2.carrier /\ dx IN bls12381_fp2.carrier /\
   ny IN bls12381_fp2.carrier /\ dy IN bls12381_fp2.carrier` by
    (qunabbrev_tac `nx` >> qunabbrev_tac `dx` >>
     qunabbrev_tac `ny` >> qunabbrev_tac `dy` >>
     metis_tac[bls12381_map_g2_iso_curve_polys_closed]) >>
  `bls12381_fp2.prod.op nx
      (bls12381_fp2.sum.exp bls12381_fp2.prod.id 9) = ff /\
   bls12381_fp2.prod.op ny
      (bls12381_fp2.sum.exp bls12381_fp2.prod.id 27) = gg /\
   dx = bls12381_fp2.prod.exp hh 2 /\
   dy = bls12381_fp2.prod.exp hh 3` by
    (qunabbrev_tac `nx` >> qunabbrev_tac `dx` >>
     qunabbrev_tac `ny` >> qunabbrev_tac `dy` >>
     qunabbrev_tac `ff` >> qunabbrev_tac `gg` >>
     qunabbrev_tac `hh` >> qunabbrev_tac `ii` >>
     metis_tac[bls12381_map_g2_iso_curve_normalized]) >>
  `hh <> bls12381_fp2.sum.id` by
    (strip_tac >> fs[field_zero_exp,bls12381_g2_field]) >>
  `bls12381_fp2.prod.op
     (bls12381_fp2.sum.exp bls12381_fp2.prod.id 3) hh
       IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op
     (bls12381_fp2.sum.exp bls12381_fp2.prod.id 3) hh <>
       bls12381_fp2.sum.id` by
    metis_tac[bls12381_map_g2_iso_curve_three_nonzero,
      field_mult_element,field_mult_eq_zero,bls12381_g2_field] >>
  qabbrev_tac `tt = (Invertibles bls12381_fp2.prod).inv
    (bls12381_fp2.prod.op
      (bls12381_fp2.sum.exp bls12381_fp2.prod.id 3) hh)` >>
  `tt IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op
     (bls12381_fp2.prod.op
       (bls12381_fp2.sum.exp bls12381_fp2.prod.id 3) hh) tt =
       bls12381_fp2.prod.id` by
    (qunabbrev_tac `tt` >>
     metis_tac[bls12381_map_g2_inverse_properties]) >>
  `(Invertibles bls12381_fp2.prod).inv dx IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op dx ((Invertibles bls12381_fp2.prod).inv dx) =
     bls12381_fp2.prod.id /\
   (Invertibles bls12381_fp2.prod).inv dy IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op dy ((Invertibles bls12381_fp2.prod).inv dy) =
     bls12381_fp2.prod.id` by
    metis_tac[bls12381_map_g2_inverse_properties] >>
  `bls12381_fp2.prod.op nx ((Invertibles bls12381_fp2.prod).inv dx) =
     bls12381_fp2.prod.op ff (bls12381_fp2.prod.exp tt 2)` by
    (mp_tac (Q.SPECL
       [`nx`,`hh`,`(Invertibles bls12381_fp2.prod).inv dx`,`tt`]
       bls12381_map_g2_iso_curve_fraction_x_field) >>
     impl_tac
     >- (rpt conj_tac >> TRY(first_assum ACCEPT_TAC) >>
         qpat_x_assum `dx = _` (fn th => rewrite_tac[GSYM th]) >>
         first_assum ACCEPT_TAC) >>
     disch_then (fn th => rewrite_tac[th]) >> asm_rewrite_tac[]) >>
  `bls12381_fp2.prod.op y
     (bls12381_fp2.prod.op ny ((Invertibles bls12381_fp2.prod).inv dy)) =
     bls12381_fp2.prod.op (bls12381_fp2.prod.op y gg)
       (bls12381_fp2.prod.exp tt 3)` by
    (mp_tac (Q.SPECL
       [`ny`,`hh`,`(Invertibles bls12381_fp2.prod).inv dy`,`tt`,`y`]
       bls12381_map_g2_iso_curve_fraction_y_field) >>
     impl_tac
     >- (rpt conj_tac >> TRY(first_assum ACCEPT_TAC) >>
         qpat_x_assum `dy = _` (fn th => rewrite_tac[GSYM th]) >>
         first_assum ACCEPT_TAC) >>
     disch_then (fn th => rewrite_tac[th]) >> asm_rewrite_tac[]) >>
  `bls12381_fp2.prod.op (bls12381_fp2.prod.op y y)
      (bls12381_fp2.prod.exp gg 2) =
    bls12381_fp2.sum.op (bls12381_fp2.prod.exp ff 3)
      (bls12381_fp2.prod.op
        (bls12381_fp2.prod.op
          (bls12381_fp2.sum.exp bls12381_fp2.prod.id 2916)
          (bls12381_fp2.sum.op bls12381_fp2.prod.id ii))
        (bls12381_fp2.prod.exp hh 6))` by
    (mp_tac (Q.SPECL [`ii`,`x`]
       isogeny_identity_field) >>
     fs[Abbr`ff`,Abbr`gg`,Abbr`hh`,
        sw_curve_rhs_def,bls12381_map_g2_ring_parameters,
        Abbr`ii`,field_exp_small,bls12381_g2_field]) >>
  `bls12381_fp2.prod.exp
     (bls12381_fp2.prod.op (bls12381_fp2.prod.op y gg)
       (bls12381_fp2.prod.exp tt 3)) 2 =
    bls12381_fp2.sum.op
     (bls12381_fp2.prod.exp
       (bls12381_fp2.prod.op ff (bls12381_fp2.prod.exp tt 2)) 3)
     bls12381_g2_b` by
    (mp_tac (Q.SPECL [`ff`,`gg`,`hh`,`tt`,`ii`,`y`]
       isogeny_chart_field) >>
     asm_simp_tac std_ss (fp2_closure_rules @
       [bls12381_map_g2_ring_parameters,Abbr`ii`])) >>
  asm_simp_tac std_ss
    (fp2_closure_rules @
     [sw_on_curve_def,sw_curve_rhs_def,bls12381_g2_a_zero,
      field_mult_lzero,field_add_rzero,bls12381_g2_field])
QED

Theorem bls12381_map_g2_iso_curve_numeral_nonzero[local]:
  !n. 0 < n /\ n < bls12381_p ==>
    bls12381_fp2.sum.exp bls12381_fp2.prod.id n IN bls12381_fp2.carrier /\
    bls12381_fp2.sum.exp bls12381_fp2.prod.id n <> bls12381_fp2.sum.id
Proof
  rpt strip_tac >>
  `fp2_rep bls12381_p (n,0)
    (bls12381_fp2.sum.exp bls12381_fp2.prod.id n)` by
    (mp_tac(Q.SPEC `n` bls12381_map_g2_numeral_rep) >>
     asm_simp_tac std_ss [MOD_LESS]) >>
  `(n,0) <> bls12381$f2zero` by
    simp[bls12381Theory.f2zero_def] >>
  metis_tac[fp2_rep_bls12381_carrier,bls12381_g2_coordinate_zero]
QED
Theorem bls12381_map_g2_iso_curve_unscale[local]:
  !a k. a IN bls12381_fp2.carrier /\ k IN bls12381_fp2.carrier /\
      k <> bls12381_fp2.sum.id ==>
    a = bls12381_fp2.prod.op (bls12381_fp2.prod.op a k)
      ((Invertibles bls12381_fp2.prod).inv k)
Proof
  rpt strip_tac >>
  `(Invertibles bls12381_fp2.prod).inv k IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.op k ((Invertibles bls12381_fp2.prod).inv k) =
     bls12381_fp2.prod.id` by
    metis_tac[bls12381_map_g2_inverse_properties] >>
  asm_simp_tac std_ss
    [field_mult_assoc,field_mult_rone,bls12381_g2_field]
QED
Theorem bls12381_map_g2_iso_curve_rational_normalized:
  !x. x IN bls12381_fp2.carrier ==>
    poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
      bls12381_map_g2_x_num_coefficients) x =
      bls12381_fp2.prod.op
        (bls12381_map_g2_xn (toRing bls12381_fp2)
          (fp2_of_pair bls12381_p (0,1)) x)
        ((Invertibles bls12381_fp2.prod).inv
          (bls12381_fp2.sum.exp bls12381_fp2.prod.id 9)) /\
    poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
      bls12381_map_g2_y_num_coefficients) x =
      bls12381_fp2.prod.op
        (bls12381_map_g2_yn (toRing bls12381_fp2)
          (fp2_of_pair bls12381_p (0,1)) x)
        ((Invertibles bls12381_fp2.prod).inv
          (bls12381_fp2.sum.exp bls12381_fp2.prod.id 27))
Proof
  gen_tac >> strip_tac >>
  map_every assume_tac
    [MATCH_MP (Q.SPEC `9` bls12381_map_g2_iso_curve_numeral_nonzero)
       (EQT_ELIM(EVAL ``(0:num) < 9 /\ 9 < bls12381_p``)),
     MATCH_MP (Q.SPEC `27` bls12381_map_g2_iso_curve_numeral_nonzero)
       (EQT_ELIM(EVAL ``(0:num) < 27 /\ 27 < bls12381_p``))] >>
  mp_tac(Q.SPEC `x` bls12381_map_g2_iso_curve_normalized) >>
  mp_tac(Q.SPEC `x` bls12381_map_g2_iso_curve_polys_closed) >>
  asm_simp_tac std_ss [] >> rpt (disch_then strip_assume_tac) >>
  conj_tac
  >- (mp_tac(Q.SPECL
        [`poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
          bls12381_map_g2_x_num_coefficients) x`,
         `bls12381_fp2.sum.exp bls12381_fp2.prod.id 9`]
        bls12381_map_g2_iso_curve_unscale) >>
      asm_simp_tac std_ss []) >>
  mp_tac(Q.SPECL
    [`poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
      bls12381_map_g2_y_num_coefficients) x`,
     `bls12381_fp2.sum.exp bls12381_fp2.prod.id 27`]
    bls12381_map_g2_iso_curve_unscale) >>
  asm_simp_tac std_ss []
QED


(* Lift homogeneous Horner evaluation through canonical Fp2 coordinates,
   retaining quotient semantics at infinity and each zero denominator. *)

(* Transfer either homogeneous Horner representation by a polynomial identity;
   no inverse or nonzero-scale premise is needed, including at zz = 0. *)
fun fp2_horner_scaled_tac horner_rep =
  strip_tac >> imp_res_tac fp2_rep_bls12381_carrier >>
  mp_tac (Q.INST [`xx` |-> `bls12381_fp2.prod.op zz qq`] horner_rep) >>
  asm_rewrite_tac[] >>
  match_mp_tac (METIS_PROVE [] ``a = b ==> (P a ==> P b)``) >>
  simp_tac std_ss [poly_eval_def] >>
  asm_simp_tac std_ss (fp2_closure_rules @
    [bls12381_g2_field, field_mult_rzero, field_add_rzero]) >>
  fp2_ring_tac;

Theorem bls12381_map_g2_iso_rep_horner3_scaled[local]:
  fp2_rep bls12381_p c0 cc0 /\ fp2_rep bls12381_p c1 cc1 /\
    fp2_rep bls12381_p c2 cc2 /\ fp2_rep bls12381_p c3 cc3 /\
    qq IN bls12381_fp2.carrier /\
    fp2_rep bls12381_p x (bls12381_fp2.prod.op zz qq) /\
    fp2_rep bls12381_p z zz ==>
    fp2_rep bls12381_p
      (eval_iso_poly_fq2 c3 [c2;c1;c0]
        [z; bls12381$f2mul z z;
         bls12381$f2mul (bls12381$f2mul z z) z] x)
      (bls12381_fp2.prod.op (bls12381_fp2.prod.exp zz 3)
        (poly_eval bls12381_fp2 [cc0;cc1;cc2;cc3] qq))
Proof
  fp2_horner_scaled_tac bls12381_map_g2_horner3_rep
QED
Theorem bls12381_map_g2_iso_rep_horner2_scaled[local]:
  fp2_rep bls12381_p c0 cc0 /\ fp2_rep bls12381_p c1 cc1 /\
    fp2_rep bls12381_p c2 cc2 /\ qq IN bls12381_fp2.carrier /\
    fp2_rep bls12381_p x (bls12381_fp2.prod.op zz qq) /\
    fp2_rep bls12381_p z zz ==>
    fp2_rep bls12381_p
      (eval_iso_poly_fq2 c2 [c1;c0]
        [z; bls12381$f2mul z z;
         bls12381$f2mul (bls12381$f2mul z z) z] x)
      (bls12381_fp2.prod.op (bls12381_fp2.prod.exp zz 2)
        (poly_eval bls12381_fp2 [cc0;cc1;cc2] qq))
Proof
  fp2_horner_scaled_tac bls12381_map_g2_horner2_rep
QED

val bls12381_map_g2_iso_rep_coefficients = SIMP_RULE std_ss
  [EVERY_APPEND, EVERY_DEF, iso_3_x_num_def, iso_3_x_den_def,
   iso_3_y_num_def, iso_3_y_den_def]
  bls12381_map_g2_isogeny_coefficients_canonical;
fun bls12381_map_g2_iso_rep_table table def parameter n fixed =
  let
    val literal = rhs (concl def)
    val cs = fst (listSyntax.dest_list literal)
    val inst = INST (List.concat (List.tabulate(n+1, fn i =>
      let val c = List.nth(cs,i) in
        [mk_var("c" ^ Int.toString i, ``:num # num``) |-> c,
         mk_var("cc" ^ Int.toString i, ``:num list``) |->
           mk_comb(``fp2_of_pair bls12381_p``,c)]
      end))) fixed
    val inst = SIMP_RULE std_ss
      (CONJUNCTS bls12381_map_g2_iso_rep_coefficients) inst
    val nt = numSyntax.term_of_int n
    val hd = SIMP_CONV list_ss [def] (listSyntax.mk_el(nt,table))
    val tl = SIMP_CONV list_ss [def]
      (mk_comb(``REVERSE:(num # num) list -> (num # num) list``,
        listSyntax.mk_take(nt,table)))
    val mapped = SIMP_CONV list_ss [def]
      (mk_comb(``MAP (fp2_of_pair bls12381_p)``,table))
  in REWRITE_RULE [GSYM hd, GSYM tl, GSYM mapped, parameter] inst end;
val bls12381_map_g2_iso_rep_xnum =
  bls12381_map_g2_iso_rep_table ``iso_3_x_num`` iso_3_x_num_def
    (CONJUNCT1 bls12381_map_g2_isogeny_parameters) 3
    bls12381_map_g2_iso_rep_horner3_scaled;
val bls12381_map_g2_iso_rep_xden =
  bls12381_map_g2_iso_rep_table ``iso_3_x_den`` iso_3_x_den_def
    (CONJUNCT1 (CONJUNCT2 bls12381_map_g2_isogeny_parameters)) 2
    bls12381_map_g2_iso_rep_horner2_scaled;
val bls12381_map_g2_iso_rep_ynum =
  bls12381_map_g2_iso_rep_table ``iso_3_y_num`` iso_3_y_num_def
    (CONJUNCT1 (CONJUNCT2 (CONJUNCT2
      bls12381_map_g2_isogeny_parameters))) 3
    bls12381_map_g2_iso_rep_horner3_scaled;
val bls12381_map_g2_iso_rep_yden =
  bls12381_map_g2_iso_rep_table ``iso_3_y_den`` iso_3_y_den_def
    (CONJUNCT2 (CONJUNCT2 (CONJUNCT2
      bls12381_map_g2_isogeny_parameters))) 3
    bls12381_map_g2_iso_rep_horner3_scaled;

val bls12381_map_g2_iso_rep_polys_closed =
  SPEC ``q:num list`` bls12381_map_g2_iso_curve_polys_closed;
Theorem bls12381_map_g2_iso_rep_output_algebra[local]:
  !(r:'a Ring) z a b c d v.
    z IN ring_carrier r /\ a IN ring_carrier r /\
    b IN ring_carrier r /\ c IN ring_carrier r /\
    d IN ring_carrier r /\ v IN ring_carrier r ==>
    ring_mul r (ring_mul r (ring_pow r z 3) a)
      (ring_mul r (ring_mul r (ring_pow r z 3) d) z) =
      ring_mul r (ring_pow r z 7) (ring_mul r a d) /\
    ring_mul r
      (ring_mul r (ring_mul r (ring_pow r z 3) c) (ring_mul r z v))
      (ring_mul r (ring_mul r (ring_pow r z 2) b) z) =
      ring_mul r (ring_pow r z 7) (ring_mul r (ring_mul r v c) b) /\
    ring_mul r (ring_mul r (ring_mul r (ring_pow r z 2) b) z)
      (ring_mul r (ring_mul r (ring_pow r z 3) d) z) =
      ring_mul r (ring_pow r z 7) (ring_mul r b d)
Proof
  ringLib.RING_TAC
QED
val bls12381_map_g2_iso_rep_output_field = SIMP_RULE std_ss
  [fp2_ring_ops]
  (Q.ISPEC `toRing bls12381_fp2`
    bls12381_map_g2_iso_rep_output_algebra);
Theorem bls12381_map_g2_iso_rep_scaled_coordinates[local]:
  u IN bls12381_fp2.carrier /\ v IN bls12381_fp2.carrier /\
      fp2_rep bls12381_p x (bls12381_fp2.prod.op zz u) /\
      fp2_rep bls12381_p y (bls12381_fp2.prod.op zz v) /\
      fp2_rep bls12381_p z zz /\
  xn = poly_eval bls12381_fp2
            (MAP (fp2_of_pair bls12381_p)
              bls12381_map_g2_x_num_coefficients) u /\
  xd = poly_eval bls12381_fp2
            (MAP (fp2_of_pair bls12381_p)
              bls12381_map_g2_x_den_coefficients) u /\
  yn = poly_eval bls12381_fp2
            (MAP (fp2_of_pair bls12381_p)
              bls12381_map_g2_y_num_coefficients) u /\
  yd = poly_eval bls12381_fp2
            (MAP (fp2_of_pair bls12381_p)
              bls12381_map_g2_y_den_coefficients) u /\
  k = bls12381_fp2.prod.exp zz 7 /\
  out = iso_map_g2 (x,y,z) ==>
  fp2_rep bls12381_p (FST out)
           (bls12381_fp2.prod.op k (bls12381_fp2.prod.op xn yd)) /\
         fp2_rep bls12381_p (FST (SND out))
           (bls12381_fp2.prod.op k
             (bls12381_fp2.prod.op (bls12381_fp2.prod.op v yn) xd)) /\
         fp2_rep bls12381_p (SND (SND out))
           (bls12381_fp2.prod.op k (bls12381_fp2.prod.op xd yd))
Proof
  MAP_EVERY Q.SPEC_TAC
    [(`out`, `out`), (`k`, `k`), (`yd`, `yd`), (`yn`, `yn`), (`xd`, `xd`), (`xn`, `xn`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >>
  `zz IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  imp_res_tac bls12381_map_g2_iso_rep_polys_closed >>
  mp_tac (Q.SPECL [`zz`,
    `poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
      bls12381_map_g2_x_num_coefficients) u`,
    `poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
      bls12381_map_g2_x_den_coefficients) u`,
    `poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
      bls12381_map_g2_y_num_coefficients) u`,
    `poly_eval bls12381_fp2 (MAP (fp2_of_pair bls12381_p)
      bls12381_map_g2_y_den_coefficients) u`, `v`]
    bls12381_map_g2_iso_rep_output_field) >>
  asm_rewrite_tac[] >> strip_tac >>
  simp_tac std_ss [LET_THM, iso_map_g2_def] >>
  rewrite_tac (CONJUNCTS bls12381_map_g2_isogeny_parameters) >>
  REPEAT (qpat_x_assum `_ = _` (fn th => rewrite_tac[GSYM th])) >>
  REPEAT (FIRST [CONJ_TAC, FIRST_ASSUM ACCEPT_TAC,
    irule bls12381_f2mul_rep,
    irule bls12381_map_g2_iso_rep_xnum,
    irule bls12381_map_g2_iso_rep_xden,
    irule bls12381_map_g2_iso_rep_ynum,
    irule bls12381_map_g2_iso_rep_yden])
QED

Theorem bls12381_map_g2_iso_rep_ratio[local]:
  a IN bls12381_fp2.carrier /\ d IN bls12381_fp2.carrier /\
    e IN bls12381_fp2.carrier /\ d <> bls12381_fp2.sum.id /\
    e <> bls12381_fp2.sum.id ==>
    bls12381_fp2.prod.op (bls12381_fp2.prod.op e a)
      ((Invertibles bls12381_fp2.prod).inv
        (bls12381_fp2.prod.op e d)) =
    bls12381_fp2.prod.op a ((Invertibles bls12381_fp2.prod).inv d)
Proof
  metis_tac[field_div_cancel, field_div_def, field_nonzero_eq,
    bls12381_g2_field]
QED
Theorem bls12381_map_g2_iso_rep_lift[local]:
  fp2_rep bls12381_p x xx /\ fp2_rep bls12381_p y yy /\
    fp2_rep bls12381_p z zz /\
    sw_projective_rep bls12381_fp2 bls12381_g2_a bls12381_g2_b
      (xx,yy,zz) P ==> bls12381_g2_rep (x,y,z) P
Proof
  strip_tac >> Cases_on `z = bls12381$f2zero` >>
  asm_simp_tac std_ss [bls12381_g2_rep_def]
  >- metis_tac[bls12381_g2_coordinate_zero, sw_projective_rep_def,
       sw_projective_to_point_def] >>
  metis_tac[]
QED
Theorem bls12381_map_g2_iso_rep_fraction[local]:
  a IN bls12381_fp2.carrier /\ b IN bls12381_fp2.carrier /\
    d IN bls12381_fp2.carrier /\ e IN bls12381_fp2.carrier /\
    k IN bls12381_fp2.carrier /\ k <> bls12381_fp2.sum.id /\
    fp2_rep bls12381_p x
      (bls12381_fp2.prod.op k (bls12381_fp2.prod.op a e)) /\
    fp2_rep bls12381_p y
      (bls12381_fp2.prod.op k (bls12381_fp2.prod.op b d)) /\
    fp2_rep bls12381_p z
      (bls12381_fp2.prod.op k (bls12381_fp2.prod.op d e)) /\
    sw_on_curve bls12381_fp2 bls12381_g2_a bls12381_g2_b
      (if d = bls12381_fp2.sum.id \/ e = bls12381_fp2.sum.id
       then ECInfinity else ECAffine
         (bls12381_fp2.prod.op a
           ((Invertibles bls12381_fp2.prod).inv d))
         (bls12381_fp2.prod.op b
           ((Invertibles bls12381_fp2.prod).inv e))) ==>
    bls12381_g2_rep (x,y,z)
      (if d = bls12381_fp2.sum.id \/ e = bls12381_fp2.sum.id
       then ECInfinity else ECAffine
         (bls12381_fp2.prod.op a
           ((Invertibles bls12381_fp2.prod).inv d))
         (bls12381_fp2.prod.op b
           ((Invertibles bls12381_fp2.prod).inv e)))
Proof
  strip_tac >>
  Cases_on `d = bls12381_fp2.sum.id`
  >- (`bls12381_fp2.prod.op k (bls12381_fp2.prod.op d e) =
         bls12381_fp2.sum.id` by
        asm_simp_tac std_ss [bls12381_g2_field,
          field_mult_lzero, field_mult_rzero] >>
      fs[bls12381_g2_rep_infinity] >>
      metis_tac[bls12381_g2_coordinate_zero]) >>
  Cases_on `e = bls12381_fp2.sum.id`
  >- (`bls12381_fp2.prod.op k (bls12381_fp2.prod.op d e) =
         bls12381_fp2.sum.id` by
        asm_simp_tac std_ss [bls12381_g2_field,
          field_mult_lzero, field_mult_rzero] >>
      fs[bls12381_g2_rep_infinity] >>
      metis_tac[bls12381_g2_coordinate_zero]) >>
  fs[] >>
  irule bls12381_map_g2_iso_rep_lift >>
  qexistsl_tac
    [`bls12381_fp2.prod.op k (bls12381_fp2.prod.op a e)`,
     `bls12381_fp2.prod.op k (bls12381_fp2.prod.op b d)`,
     `bls12381_fp2.prod.op k (bls12381_fp2.prod.op d e)`] >>
  asm_rewrite_tac[] >>
  irule (REWRITE_RULE [sw_projective_scale_def]
    (Q.INST [`p` |-> `(uu,vv,ww)`] sw_projective_rep_scale)) >>
  asm_rewrite_tac[bls12381_g2_field] >>
  asm_simp_tac std_ss (fp2_closure_rules @
    [sw_projective_rep_affine, field_mult_eq_zero,
     bls12381_g2_field]) >>
  asm_simp_tac std_ss [sw_on_curve_def] >>
  metis_tac[bls12381_map_g2_iso_rep_ratio, field_mult_comm,
    bls12381_g2_field]
QED

Theorem bls12381_map_g2_iso_rep_mul_zero[local]:
  !a. bls12381$f2mul a bls12381$f2zero = bls12381$f2zero /\
        bls12381$f2mul bls12381$f2zero a = bls12381$f2zero
Proof
  gen_tac >> PairCases_on `a` >> simp[f2mul_def, f2zero_def, fmul_def,
    fadd_def, fsub_def, LET_THM]
QED
Theorem bls12381_map_g2_iso_rep_infinity[local]:
  !x y. bls12381_g2_rep
      (iso_map_g2 (x,y,bls12381$f2zero)) ECInfinity
Proof
  simp[iso_map_g2_def, LET_THM, bls12381_map_g2_iso_rep_mul_zero,
    bls12381_g2_rep_infinity]
QED
Theorem bls12381_map_g2_iso_rep_unscale[local]:
  xx IN bls12381_fp2.carrier /\ zz IN bls12381_fp2.carrier /\
    zz <> bls12381_fp2.sum.id ==>
    bls12381_fp2.prod.op zz
      (bls12381_fp2.prod.op xx
        ((Invertibles bls12381_fp2.prod).inv zz)) = xx
Proof
  strip_tac >>
  `(Invertibles bls12381_fp2.prod).inv zz IN bls12381_fp2.carrier` by
    metis_tac[field_inv_element, field_nonzero_eq,
      bls12381_g2_field] >>
  metis_tac[field_mult_linv_assoc, field_mult_comm,
    field_nonzero_eq, bls12381_g2_field]
QED
Theorem bls12381_map_g2_iso_rep_isogeny_fraction[local]:
  u IN bls12381_fp2.carrier /\ v IN bls12381_fp2.carrier /\
  xn = poly_eval bls12381_fp2
            (MAP (fp2_of_pair bls12381_p)
              bls12381_map_g2_x_num_coefficients) u /\
  xd = poly_eval bls12381_fp2
            (MAP (fp2_of_pair bls12381_p)
              bls12381_map_g2_x_den_coefficients) u /\
  yn = poly_eval bls12381_fp2
            (MAP (fp2_of_pair bls12381_p)
              bls12381_map_g2_y_num_coefficients) u /\
  yd = poly_eval bls12381_fp2
            (MAP (fp2_of_pair bls12381_p)
              bls12381_map_g2_y_den_coefficients) u ==>
  bls12381_map_g2_isogeny (ECAffine u v) = if xd = bls12381_fp2.sum.id \/ yd = bls12381_fp2.sum.id
         then ECInfinity else ECAffine
           (bls12381_fp2.prod.op xn
             ((Invertibles bls12381_fp2.prod).inv xd))
           (bls12381_fp2.prod.op (bls12381_fp2.prod.op v yn)
             ((Invertibles bls12381_fp2.prod).inv yd))
Proof
  MAP_EVERY Q.SPEC_TAC [(`yd`, `yd`), (`yn`, `yn`), (`xd`, `xd`), (`xn`, `xn`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >>
  imp_res_tac bls12381_map_g2_iso_rep_polys_closed >>
  rw[bls12381_map_g2_isogeny_def, LET_THM] >>
  metis_tac[field_mult_assoc, field_inv_element, field_nonzero_eq,
    bls12381_g2_field]
QED

val bls12381_map_g2_iso_rep_isogeny_fraction_substituted =
  substitute_equation_premises [`xn`, `xd`, `yn`, `yd`] bls12381_map_g2_iso_rep_isogeny_fraction;

(* The image-on-curve premise is intentional. The independent preservation
   theorem discharges it when this representation lemma is integrated. *)
Theorem bls12381_map_g2_iso_rep_scaled[local]:
  u IN bls12381_fp2.carrier /\ v IN bls12381_fp2.carrier /\
    fp2_rep bls12381_p x (bls12381_fp2.prod.op zz u) /\
    fp2_rep bls12381_p y (bls12381_fp2.prod.op zz v) /\
    fp2_rep bls12381_p z zz /\ zz <> bls12381_fp2.sum.id /\
    sw_on_curve bls12381_fp2 bls12381_g2_a bls12381_g2_b
      (bls12381_map_g2_isogeny (ECAffine u v)) ==>
    bls12381_g2_rep (iso_map_g2 (x,y,z))
      (bls12381_map_g2_isogeny (ECAffine u v))
Proof
  strip_tac >>
  `zz IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  `bls12381_fp2.prod.exp zz 7 IN bls12381_fp2.carrier /\
   bls12381_fp2.prod.exp zz 7 <> bls12381_fp2.sum.id` by
    metis_tac[field_exp_element, field_exp_eq_zero,
      bls12381_g2_field] >>
  mp_tac (Q.INST [`u` |-> `u`, `v` |-> `v`]
    (substitute_equation_premises
        [`xn`, `xd`, `yn`, `yd`, `k`, `out`]
        bls12381_map_g2_iso_rep_scaled_coordinates)) >>
  asm_simp_tac std_ss [LET_THM] >> strip_tac >>
  imp_res_tac bls12381_map_g2_iso_rep_polys_closed >>
  FULL_SIMP_TAC std_ss
    [bls12381_map_g2_iso_rep_isogeny_fraction_substituted, LET_THM] >>
  irule (SIMP_RULE std_ss [pairTheory.PAIR]
    (Q.INST
      [`x` |-> `FST (iso_map_g2 (x,y,z))`,
       `y` |-> `FST (SND (iso_map_g2 (x,y,z)))`,
       `z` |-> `SND (SND (iso_map_g2 (x,y,z)))`]
      bls12381_map_g2_iso_rep_fraction)) >>
  asm_simp_tac std_ss fp2_closure_rules >>
  conj_tac
  >- (qexists_tac `bls12381_fp2.prod.exp zz 7` >>
      asm_rewrite_tac[]) >>
  qpat_x_assum
    `sw_on_curve _ _ _ (bls12381_map_g2_isogeny _)` mp_tac >>
  asm_simp_tac std_ss
    [bls12381_map_g2_iso_rep_isogeny_fraction_substituted, LET_THM]
QED

Theorem bls12381_map_g2_iso_rep_actual:
  fp2_rep bls12381_p x xx /\ fp2_rep bls12381_p y yy /\
    fp2_rep bls12381_p z zz /\
    sw_projective_rep bls12381_fp2 bls12381_map_g2_a
      bls12381_map_g2_b (xx,yy,zz) P /\
    sw_on_curve bls12381_fp2 bls12381_g2_a bls12381_g2_b
      (bls12381_map_g2_isogeny P) ==>
    bls12381_g2_rep (iso_map_g2 (x,y,z))
      (bls12381_map_g2_isogeny P)
Proof
  strip_tac >> Cases_on `P`
  >- (`zz = bls12381_fp2.sum.id` by
        metis_tac[sw_projective_rep_infinity,
          bls12381_g2_field] >>
      `z = bls12381$f2zero` by
        metis_tac[bls12381_g2_coordinate_zero] >>
      asm_simp_tac std_ss
        [bls12381_map_g2_isogeny_def, bls12381_map_g2_iso_rep_infinity]) >>
  rename1 `ECAffine u v` >>
  FULL_SIMP_TAC std_ss [sw_projective_rep_affine] >>
  `u IN bls12381_fp2.carrier /\ v IN bls12381_fp2.carrier` by
    metis_tac[sw_on_curve_def] >>
  `bls12381_fp2.prod.op zz u = xx /\
   bls12381_fp2.prod.op zz v = yy` by
    metis_tac[bls12381_map_g2_iso_rep_unscale] >>
  mp_tac (Q.INST [`u` |-> `u`, `v` |-> `v`, `zz` |-> `zz`]
    bls12381_map_g2_iso_rep_scaled) >>
  asm_rewrite_tac[]
QED


Theorem bls12381_iso_map_g2_rep:
  fp2_rep bls12381_p x xx /\ fp2_rep bls12381_p y yy /\
  fp2_rep bls12381_p z zz /\
  sw_projective_rep bls12381_fp2 bls12381_map_g2_a bls12381_map_g2_b
    (xx,yy,zz) P ==>
  bls12381_g2_rep (iso_map_g2 (x,y,z)) (bls12381_map_g2_isogeny P)
Proof
  rpt strip_tac >>
  `sw_on_curve bls12381_fp2 bls12381_map_g2_a bls12381_map_g2_b P` by
    metis_tac[sw_projective_rep_member, sw_points_member] >>
  `sw_on_curve bls12381_fp2 bls12381_g2_a bls12381_g2_b
    (bls12381_map_g2_isogeny P)` by
    metis_tac[bls12381_map_g2_iso_curve_preserves] >>
  metis_tac[bls12381_map_g2_iso_rep_actual]
QED

Theorem bls12381_map_g2_isogeny_swu_rep:
  fp2_rep bls12381_p t tt ==>
  bls12381_g2_rep (iso_map_g2 (sswu_g2 t))
    (bls12381_map_g2_isogeny (bls12381_map_g2_swu tt))
Proof
  strip_tac >> Cases_on `sswu_g2 t` >>
  rename1 `sswu_g2 t = (x,yz)` >> Cases_on `yz` >>
  rename1 `sswu_g2 t = (x,y,z)` >>
  mp_tac bls12381_sswu_g2_rep_substituted >>
  asm_simp_tac std_ss [LET_THM] >> strip_tac >>
  metis_tac[bls12381_iso_map_g2_rep]
QED

Theorem bls12381_map_g2_effective_clearing:
  P IN bls12381_g2_group.carrier ==>
  bls12381_g2_group.exp P h_eff_g2 IN bls12381_g2_subgroup.carrier
Proof
  strip_tac >>
  `Group bls12381_g2_group /\ FiniteGroup bls12381_g2_group` by
    metis_tac[bls12381_g2_finite_group, FiniteAbelianGroup_def,
              AbelianGroup_def, FiniteGroup_def] >>
  `bls12381_g2_group.exp P h_eff_g2 IN bls12381_g2_group.carrier` by
    metis_tac[group_exp_element] >>
  `h_eff_g2 = (3 * (15132376222941642752 ** 2 - 1)) *
     bls12381_g2_full_cofactor` by
    (rewrite_tac
       [bls12381TwistCardinalityCertificatesTheory.bls12381_g2_full_cofactor_def] >>
     ACCEPT_TAC bls12381_map_g2_effective_factor_literal) >>
  `CARD bls12381_g2_group.carrier divides (h_eff_g2 * bls12381n)` by
    (rewrite_tac [bls12381_g2_group_card, divides_def] >>
     qexists_tac `3 * (15132376222941642752 ** 2 - 1)` >>
     asm_simp_tac std_ss [bls12381_moduli, MULT_ASSOC]) >>
  `bls12381_g2_group.exp P (h_eff_g2 * bls12381n) =
     bls12381_g2_group.id` by
    metis_tac[group_order_divides_exp, group_order_divides,
              DIVIDES_TRANS] >>
  `bls12381_g2_group.id = ECInfinity` by
    simp[bls12381_g2_group_def, sw_group_id] >>
  `bls12381_g2_group.exp
     (bls12381_g2_group.exp P h_eff_g2) bls12381n = ECInfinity` by
    metis_tac[group_exp_mult] >>
  metis_tac[bls12381_g2_subgroup_torsion]
QED

Theorem bls12381_map_g2_effective_rep:
  bls12381_g2_rep p P ==>
  bls12381_g2_rep (g2_mul p h_eff_g2)
    (bls12381_g2_group.exp P h_eff_g2) /\
  bls12381_g2_group.exp P h_eff_g2 IN bls12381_g2_subgroup.carrier
Proof
  metis_tac[bls12381_g2_mul_rep, bls12381_g2_rep_member,
            bls12381_map_g2_effective_clearing]
QED

Theorem bls12381_map_g2_effective_encode:
  bls12381_g2_rep p P ==>
  encode_g2 (g2_mul p h_eff_g2) =
    bls12381_g2_bytes (bls12381_g2_group.exp P h_eff_g2) /\
  bls12381_g2_group.exp P h_eff_g2 IN bls12381_g2_subgroup.carrier
Proof
  metis_tac[bls12381_map_g2_effective_rep, bls12381_encode_g2_correct]
QED

Theorem bls12381_map_g2_refinement:
  fp2_rep bls12381_p t tt ==>
  bls12381_g2_rep (g2_mul (iso_map_g2 (sswu_g2 t)) h_eff_g2)
    (bls12381_map_g2 tt) /\
  bls12381_map_g2 tt IN bls12381_g2_subgroup.carrier
Proof
  strip_tac >>
  `bls12381_g2_rep (iso_map_g2 (sswu_g2 t))
    (bls12381_map_g2_isogeny (bls12381_map_g2_swu tt))` by
    metis_tac[bls12381_map_g2_isogeny_swu_rep] >>
  metis_tac[bls12381_map_g2_effective_rep, bls12381_map_g2_def,
    bls12381_map_g2_exponent_parameters]
QED

Theorem bls12381_map_g2_subgroup:
  tt IN bls12381_fp2.carrier ==>
  bls12381_map_g2 tt IN bls12381_g2_subgroup.carrier
Proof
  strip_tac >>
  `?t. fp2_rep bls12381_p t tt` by
    metis_tac[bls12381_map_g2_rep_exists] >>
  metis_tac[bls12381_map_g2_refinement]
QED

Theorem bls12381_map_g2_encoded:
  fp2_rep bls12381_p t tt ==>
  encode_g2 (g2_mul (iso_map_g2 (sswu_g2 t)) h_eff_g2) =
    bls12381_g2_bytes (bls12381_map_g2 tt)
Proof
  metis_tac[bls12381_map_g2_refinement, bls12381_encode_g2_correct]
QED

(* EIP-2537 MAP_FP2_TO_G2 consumes c0 || c1, each a canonical
   64-byte big-endian field element, and emits the independent G2 codec.
   This is a field-element map, not message expansion or hash-to-curve. *)
Definition bls12381_map_fp2_to_g2_spec_def:
  bls12381_map_fp2_to_g2_spec (input:word8 list) =
    let c0 = num_of_be_bytes (TAKE 64 input);
        c1 = num_of_be_bytes (DROP 64 input) in
    if LENGTH input = 128 /\
       c0 IN bls12381_base_field.carrier /\
       c1 IN bls12381_base_field.carrier
    then SOME (bls12381_g2_bytes
      (bls12381_map_g2 (fp2_of_pair bls12381_p (c0,c1))))
    else NONE
End

Theorem bls12381_map_fp2_to_g2_spec_rejection:
  bls12381_map_fp2_to_g2_spec input = NONE <=>
  LENGTH input <> 128 \/
  ~(num_of_be_bytes (TAKE 64 input) IN bls12381_base_field.carrier) \/
  ~(num_of_be_bytes (DROP 64 input) IN bls12381_base_field.carrier)
Proof
  simp_tac std_ss [bls12381_map_fp2_to_g2_spec_def, LET_THM] >>
  metis_tac[]
QED

Theorem bls12381_map_fp2_to_g2_correct:
  bls12381$bls_map_fp2_to_g2 input = bls12381_map_fp2_to_g2_spec input
Proof
  simp_tac std_ss [bls12381_map_fp2_to_g2_spec_def, LET_THM] >>
  IF_CASES_TAC >-
    (fs[] >>
     `decode_fq2 input =
       SOME (num_of_be_bytes (TAKE 64 input),
             num_of_be_bytes (DROP 64 input))` by
       metis_tac[decode_fq2_success] >>
     `fp2_rep bls12381_p
       (num_of_be_bytes (TAKE 64 input), num_of_be_bytes (DROP 64 input))
       (fp2_of_pair bls12381_p
         (num_of_be_bytes (TAKE 64 input),
          num_of_be_bytes (DROP 64 input)))` by
       metis_tac[decode_fq2_field_success] >>
     asm_simp_tac std_ss [bls12381Theory.bls_map_fp2_to_g2_def, LET_THM] >>
     metis_tac[bls12381_map_g2_encoded]) >>
  `decode_fq2 input = NONE` by
    (Cases_on `decode_fq2 input` >- simp_tac std_ss [] >>
     rename1 `decode_fq2 input = SOME ab` >> PairCases_on `ab` >>
     fs[decode_fq2_success] >> metis_tac[]) >>
  asm_simp_tac std_ss [bls12381Theory.bls_map_fp2_to_g2_def]
QED

(* Retain the word-polymorphic rejection contract through the decoder;
   the successful byte-level refinement above is not sufficient here. *)
Theorem bls12381_map_fp2_to_g2_rejection:
  bls12381$bls_map_fp2_to_g2 input = NONE <=>
  LENGTH input <> 128 \/
  ~(num_of_be_bytes (TAKE 64 input) IN bls12381_base_field.carrier) \/
  ~(num_of_be_bytes (DROP 64 input) IN bls12381_base_field.carrier)
Proof
  rewrite_tac[bls12381_map_g2_rejection_decode] >>
  Cases_on `decode_fq2 input` >-
    (simp_tac std_ss [] >>
     metis_tac[decode_fq2_success, optionTheory.option_CLAUSES]) >>
  rename1 `decode_fq2 input = SOME ab` >> PairCases_on `ab` >>
  fs[decode_fq2_success] >> metis_tac[]
QED

Theorem bls12381_map_fp2_to_g2_canonical:
  a IN bls12381_base_field.carrier /\ b IN bls12381_base_field.carrier ==>
  bls12381$bls_map_fp2_to_g2 (encode_fq2 (a,b)) =
    SOME (bls12381_g2_bytes
      (bls12381_map_g2 (fp2_of_pair bls12381_p (a,b)))) /\
  bls12381_map_g2 (fp2_of_pair bls12381_p (a,b))
    IN bls12381_g2_subgroup.carrier
Proof
  strip_tac >>
  `decode_fq2 (encode_fq2 (a,b)) = SOME (a,b)` by
    metis_tac[decode_encode_fq2] >>
  `LENGTH (encode_fq2 (a,b)) = 128` by metis_tac[decode_fq2_success] >>
  `fp2_rep bls12381_p (a,b) (fp2_of_pair bls12381_p (a,b))` by
    metis_tac[decode_fq2_field_success] >>
  conj_tac >-
    (asm_simp_tac std_ss [bls12381Theory.bls_map_fp2_to_g2_def, LET_THM] >>
     metis_tac[bls12381_map_g2_encoded]) >>
  metis_tac[bls12381_map_g2_refinement]
QED
