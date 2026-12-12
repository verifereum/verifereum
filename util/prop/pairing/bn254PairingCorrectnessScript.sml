(* Executable bn254 Miller-loop and final pairing refinement.
   bn254_pairing_rep represents the G2-first mathematical pairing
   on valid affine wire inputs and a G2 subgroup point;
   bn254_pairing_is_one equates executable equality to one with
   mathematical identity. Loop invariants retain the actual normalization
   rather than inferring bilinearity from a scalar encoding. *)

Theory bn254PairingCorrectness
Ancestors
  cryptoDegree12Multiplication cryptoDegree12Arithmetic cryptoPairingGroups
  cryptoPairingModel cryptoDegree12Field
  bn254 pairingDegree12Fields namedPrimes field ring arithmetic list
  cryptoDegree12Inverse pairingTwistMorphisms
  shortWeierstrassGroup shortWeierstrass group gcd divides
  cryptoExtensionEmbedding bn254G1Instance bn254Correctness namedPrimeFields
  fieldMap fieldInstances ellipticMorphisms polyWeak polynomial
  bn254Degree12Certificate
  cryptoPairingNaturality cryptoPairingCocycle bn254G2Subgroup
  pairingTwistInstances
  bn254PairingFunctions
  cryptoPairingMiller bn254G2Correctness cryptoFrobeniusCorrectness
  bn254PairingEndomorphism
  cryptoFinalExponentiation

(* The leading bit at index 64 is implicit: the executable starts at Q and
   processes indices 63 down to zero.  These scalar facts support the full
   point and field-accumulator invariants proved below. *)
Theorem bn254_pairing_loop_scalar:
  bn254$ate_loop_count = 6 * 4965661367192848881 + 2 /\
  bn254$log_ate_loop_count = 63 /\
  2 ** 64 <= bn254$ate_loop_count /\
  bn254$ate_loop_count < 2 ** 65 /\
  FOLDL (\n b. 2*n+b) 1
    (GENLIST (\j. (bn254$ate_loop_count DIV (2 ** (63-j))) MOD 2) 64) =
    bn254$ate_loop_count
Proof
  EVAL_TAC
QED

Theorem bn254_pairing_binary_step:
  !n i:num.
  2 * (n DIV (2 ** SUC i)) + (n DIV (2 ** i)) MOD 2 =
    n DIV (2 ** i)
Proof
  rpt strip_tac >>
  `0 < 2 ** i` by simp[] >>
  `n DIV (2 ** SUC i) = (n DIV (2 ** i)) DIV 2` by
    simp[DIV_DIV_DIV_MULT, EXP, MULT_COMM] >>
  asm_rewrite_tac[] >>
  metis_tac[DIVISION, MULT_COMM, DECIDE ``0 < (2:num)``]
QED

Theorem bn254_pairing_prefix_range:
  !i. i < 65 ==>
      0 < bn254$ate_loop_count DIV (2 ** i) /\
      bn254$ate_loop_count DIV (2 ** i) < bn254_n
Proof
  REWRITE_TAC[bn254Theory.ate_loop_count_def, bn254_n_def] >>
  CONV_TAC
    (REPEATC (numLib.BOUNDED_FORALL_CONV numLib.REDUCE_CONV)) >>
  simp[]
QED

(* The vertical branch is a genuine field-level line evaluation, with no
   executable inverse or division correctness premise. *)
Theorem bn254_pairing_line_vertical:
  fp12_rep bn254_p x1 X1 /\ fp12_rep bn254_p y1 Y1 /\
  fp12_rep bn254_p x2 X2 /\ fp12_rep bn254_p y2 Y2 /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt /\
  X1 = X2 /\ Y1 <> Y2 ==>
  fp12_rep bn254_p
    (bn254$poly12_linefunc (x1,y1) (x2,y2) (xt,yt))
    (pairing_vertical bn254_fp12 (ECAffine X1 Y1) Xt)
Proof
  REWRITE_TAC[pairing_vertical_def] >>
  rpt strip_tac >>
  `x1 = x2 /\ y1 <> y2` by
    metis_tac[fp12_rep_unique, fp12_rep_tuple_unique] >>
  asm_simp_tac std_ss[bn254Theory.poly12_linefunc_def] >>
  metis_tac[fp12_bn_sub]
QED

Theorem bn254_pairing_miller_infinity:
  bn254$miller_loop bn254$f2zero bn254$f2zero p = bn254$poly12_one /\
  bn254$miller_loop qx qy (0,0) = bn254$poly12_one
Proof
  Cases_on `p` >> simp[bn254Theory.miller_loop_def]
QED

Theorem bn254_pairing_loop_parameter:
  bn254$ate_loop_count = Num (6 * pairing_bn_parameter + 2)
Proof
  REWRITE_TAC[bn254Theory.ate_loop_count_def] >>
  ACCEPT_TAC pairing_bn_loop_parameter
QED

Theorem bn254_pairing_infinity:
  bn254$pairing bn254$f2zero bn254$f2zero p = bn254$poly12_one /\
  bn254$pairing qx qy (0,0) = bn254$poly12_one
Proof
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `fp12_rep bn254_p
    (bn254$final_exponentiation bn254$poly12_one)
    bn254_fp12.prod.id` by
    metis_tac[fp12_rep_bn254_final_exponentiation,
              fp12_bn254_identities, field_one_exp] >>
  `bn254$final_exponentiation bn254$poly12_one = bn254$poly12_one` by
    metis_tac[fp12_rep_tuple_unique, fp12_bn254_identities] >>
  Cases_on `p` >>
  asm_simp_tac std_ss[bn254Theory.pairing_def, bn254Theory.miller_loop_def]
QED

(* Private executable helpers have exactly the finite-input domains below.
   Tuplezero is an infinity wire, never an affine curve point.  Tangent and
   secant lines have the negative of the model chord sign; vertical lines
   have the model sign and canonical Xt - U order. *)

Theorem bn254_pairing_helper_field[local]:
  Field bn254_fp12
Proof
  metis_tac[bn254_fp12_finite_field, finite_field_is_field]
QED

Theorem bn254_pairing_helper_two[local]:
  bn254_fp12.sum.exp bn254_fp12.prod.id 2 <> bn254_fp12.sum.id
Proof
  mp_tac (Q.SPECL [`2`,`0`]
    (MATCH_MP field_num_eq bn254_pairing_helper_field)) >>
  simp[bn254_fp12_char, bn254_p_def, field_num_0]
QED

Theorem bn254_pairing_helper_double_domain:
  Y IN bn254_fp12.carrier /\ Y <> bn254_fp12.sum.id ==>
  bn254_fp12.sum.op Y Y <> bn254_fp12.sum.id /\
  Y <> bn254_fp12.sum.inv Y /\
  bn254_fp12.sum.op Y Y =
    bn254_fp12.prod.op
      (bn254_fp12.sum.exp bn254_fp12.prod.id 2) Y
Proof
  strip_tac >>
  `bn254_fp12.sum.op Y Y =
   bn254_fp12.prod.op (bn254_fp12.sum.exp bn254_fp12.prod.id 2) Y` by
    asm_simp_tac std_ss[field_num_2, field_mult_ladd,
      field_mult_lone, bn254_pairing_helper_field, field_one_element] >>
  `bn254_fp12.sum.op Y Y <> bn254_fp12.sum.id` by
    metis_tac[field_mult_eq_zero, field_num_element,
      bn254_pairing_helper_field, bn254_pairing_helper_two] >>
  metis_tac[field_add_eq_zero, bn254_pairing_helper_field]
QED

Theorem bn254_pairing_helper_secant_slope[local]:
  X1 IN bn254_fp12.carrier /\ X2 IN bn254_fp12.carrier /\ X1 <> X2 ==>
  sw_slope bn254_fp12 bn254_fp12.sum.id X1 Y1 X2 Y2 =
    bn254_fp12.prod.op
      (bn254_fp12.sum.op Y2 (bn254_fp12.sum.inv Y1))
      ((Invertibles bn254_fp12.prod).inv
        (bn254_fp12.sum.op X2 (bn254_fp12.sum.inv X1)))
Proof
  strip_tac >>
  `bn254_fp12.sum.op X2 (bn254_fp12.sum.inv X1) IN bn254_fp12.carrier /\
   bn254_fp12.sum.op X2 (bn254_fp12.sum.inv X1) <> bn254_fp12.sum.id` by
    metis_tac[field_sub_element, field_sub_eq_zero, field_sub_def,
      bn254_pairing_helper_field] >>
  asm_simp_tac std_ss[sw_slope_secant, sw_field_prod_inv_eq,
    bn254_pairing_helper_field]
QED

Theorem bn254_pairing_helper_tangent_slope[local]:
  U IN bn254_fp12.carrier /\ Y IN bn254_fp12.carrier /\
  Y <> bn254_fp12.sum.id ==>
  sw_slope bn254_fp12 bn254_fp12.sum.id U Y U Y =
    bn254_fp12.prod.op
      (bn254_fp12.prod.op (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
        (bn254_fp12.prod.op U U))
      ((Invertibles bn254_fp12.prod).inv (bn254_fp12.sum.op Y Y))
Proof
  strip_tac >>
  `bn254_fp12.sum.op Y Y <> bn254_fp12.sum.id /\
   Y <> bn254_fp12.sum.inv Y /\
   bn254_fp12.sum.op Y Y =
     bn254_fp12.prod.op (bn254_fp12.sum.exp bn254_fp12.prod.id 2) Y` by
    metis_tac[bn254_pairing_helper_double_domain] >>
  `bn254_fp12.sum.op Y Y IN bn254_fp12.carrier` by
    metis_tac[field_add_element, bn254_pairing_helper_field] >>
  `bn254_fp12.prod.op (bn254_fp12.sum.exp bn254_fp12.prod.id 2) Y
     IN bn254_fp12.carrier /\
   bn254_fp12.prod.op (bn254_fp12.sum.exp bn254_fp12.prod.id 2) Y <>
     bn254_fp12.sum.id` by metis_tac[] >>
  asm_simp_tac std_ss[sw_slope_tangent, field_exp_small,
    field_add_rzero, field_mult_element, field_num_element,
    bn254_pairing_helper_field, sw_field_prod_inv_eq]
QED

Theorem bn254_pairing_helper_three_rep[local]:
  fp12_rep bn254_p (bn254$poly12_embed_fq 3)
    (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
Proof
  `bn254$poly12_embed_fq 3 = bn254$poly12_add bn254$poly12_one
     (bn254$poly12_add bn254$poly12_one bn254$poly12_one)` by EVAL_TAC >>
  asm_rewrite_tac[] >>
  `bn254_fp12.sum.exp bn254_fp12.prod.id 3 =
   bn254_fp12.sum.op bn254_fp12.prod.id
     (bn254_fp12.sum.op bn254_fp12.prod.id bn254_fp12.prod.id)` by
    (ONCE_REWRITE_TAC [DECIDE ``3 = SUC 2``] >>
     simp_tac std_ss[field_num_SUC, field_num_2,
       bn254_pairing_helper_field]) >>
  asm_rewrite_tac[] >>
  metis_tac[fp12_bn254_identities, fp12_bn_add]
QED

val bn254_pairing_rep_tac =
  rpt (FIRST [FIRST_ASSUM ACCEPT_TAC, ACCEPT_TAC bn254_pairing_helper_three_rep,
    conj_tac, irule fp12_bn_add, irule fp12_bn_sub,
    irule fp12_rep_bn254_sqr, irule fp12_rep_bn254_mul,
    irule bn254_poly12_div_rep]);

Theorem bn254_pairing_tangent_slope_rep:
  fp12_rep bn254_p x U /\ fp12_rep bn254_p y V /\
  V <> bn254_fp12.sum.id ==>
  fp12_rep bn254_p
    (bn254$poly12_div
      (bn254$poly12_mul (bn254$poly12_embed_fq 3) (bn254$poly12_sqr x))
      (bn254$poly12_add y y))
    (sw_slope bn254_fp12 bn254_fp12.sum.id U V U V)
Proof
  strip_tac >>
  `U IN bn254_fp12.carrier /\ V IN bn254_fp12.carrier` by
    metis_tac[fp12_rep_bn254_iff] >>
  `bn254_fp12.sum.op V V <> bn254_fp12.sum.id` by
    metis_tac[bn254_pairing_helper_double_domain] >>
  asm_simp_tac std_ss[bn254_pairing_helper_tangent_slope] >>
  bn254_pairing_rep_tac
QED

Theorem bn254_pairing_secant_slope_rep:
  fp12_rep bn254_p x1 U /\ fp12_rep bn254_p y1 V /\
  fp12_rep bn254_p x2 U2 /\ fp12_rep bn254_p y2 V2 /\ U <> U2 ==>
  fp12_rep bn254_p
    (bn254$poly12_div (bn254$poly12_sub y2 y1) (bn254$poly12_sub x2 x1))
    (sw_slope bn254_fp12 bn254_fp12.sum.id U V U2 V2)
Proof
  strip_tac >>
  `U IN bn254_fp12.carrier /\ U2 IN bn254_fp12.carrier` by
    metis_tac[fp12_rep_bn254_iff] >>
  `bn254_fp12.sum.op U2 (bn254_fp12.sum.inv U) <> bn254_fp12.sum.id` by
    metis_tac[field_sub_eq_zero, field_sub_def, bn254_pairing_helper_field] >>
  asm_simp_tac std_ss[bn254_pairing_helper_secant_slope] >>
  bn254_pairing_rep_tac
QED

Definition bn254_pairing_finite_rep_def:
  bn254_pairing_finite_rep (x,y) P <=>
    ?U V. P = ECAffine U V /\ fp12_rep bn254_p x U /\
      fp12_rep bn254_p y V /\ P IN bn254_fp12_curve_group.carrier
End

Definition bn254_pairing_wire_rep_def:
  (bn254_pairing_wire_rep p ECInfinity <=>
     p = (bn254$poly12_zero,bn254$poly12_zero)) /\
  (bn254_pairing_wire_rep p (ECAffine U V) <=>
     bn254_pairing_finite_rep p (ECAffine U V))
End

Theorem bn254_pairing_finite_rep_affine:
  bn254_pairing_finite_rep (x,y) (ECAffine U V) <=>
  fp12_rep bn254_p x U /\ fp12_rep bn254_p y V /\
  ECAffine U V IN bn254_fp12_curve_group.carrier
Proof
  simp[bn254_pairing_finite_rep_def]
QED

Theorem bn254_pairing_helper_group[local]:
  Group bn254_fp12_curve_group
Proof
  simp[bn254_fp12_curve_group_def, short_weierstrass_group, bn254_fp12_curve]
QED

Theorem bn254_pairing_helper_slope_closed[local]:
  fp12_rep bn254_p m M ==> M IN bn254_fp12.carrier
Proof
  simp[fp12_rep_bn254_iff]
QED

Theorem bn254_pairing_double_x[local]:
  U IN bn254_fp12.carrier /\ M IN bn254_fp12.carrier ==>
  sw_add_x bn254_fp12 M U U =
    bn254_fp12.sum.op (bn254_fp12.prod.op M M)
      (bn254_fp12.sum.inv (bn254_fp12.sum.op U U))
Proof
  strip_tac >>
  asm_simp_tac std_ss[sw_add_x_def, field_exp_small,
    field_sub_def, field_neg_add, field_add_assoc, field_neg_element,
    field_mult_element, bn254_pairing_helper_field]
QED

Theorem bn254_pairing_helper_zero[local]:
  bn254_fp12.sum.id = []
Proof
  EVAL_TAC
QED

Theorem bn254_pairing_double_coordinates:
  fp12_rep bn254_p x U /\ fp12_rep bn254_p y V /\
  V <> bn254_fp12.sum.id ==>
  let M = sw_slope bn254_fp12 bn254_fp12.sum.id U V U V in
  fp12_rep bn254_p (FST (bn254$poly12_double (x,y)))
    (sw_add_x bn254_fp12 M U U) /\
  fp12_rep bn254_p (SND (bn254$poly12_double (x,y)))
    (sw_add_y bn254_fp12 M U V (sw_add_x bn254_fp12 M U U))
Proof
  simp_tac std_ss[LET_THM] >> strip_tac >>
  `fp12_rep bn254_p
    (bn254$poly12_div
      (bn254$poly12_mul (bn254$poly12_embed_fq 3) (bn254$poly12_sqr x))
      (bn254$poly12_add y y))
    (sw_slope bn254_fp12 bn254_fp12.sum.id U V U V)` by
      metis_tac[bn254_pairing_tangent_slope_rep] >>
  `U IN bn254_fp12.carrier /\
   sw_slope bn254_fp12 bn254_fp12.sum.id U V U V IN bn254_fp12.carrier` by
    metis_tac[fp12_rep_bn254_iff] >>
  asm_simp_tac std_ss[bn254Theory.poly12_double_def, LET_THM,
    pairTheory.FST, pairTheory.SND, bn254_pairing_double_x,
    sw_add_y_def, field_sub_def] >>
  bn254_pairing_rep_tac
QED

Theorem bn254_pairing_add_secant_coordinates:
  fp12_rep bn254_p x1 U /\ fp12_rep bn254_p y1 V /\
  fp12_rep bn254_p x2 U2 /\ fp12_rep bn254_p y2 V2 /\ U <> U2 ==>
  let M = sw_slope bn254_fp12 bn254_fp12.sum.id U V U2 V2 in
  fp12_rep bn254_p (FST (bn254$poly12_point_add (x1,y1) (x2,y2)))
    (sw_add_x bn254_fp12 M U U2) /\
  fp12_rep bn254_p (SND (bn254$poly12_point_add (x1,y1) (x2,y2)))
    (sw_add_y bn254_fp12 M U V (sw_add_x bn254_fp12 M U U2))
Proof
  simp_tac std_ss[LET_THM] >> strip_tac >>
  `x1 <> x2` by metis_tac[fp12_rep_unique] >>
  `fp12_rep bn254_p
    (bn254$poly12_div (bn254$poly12_sub y2 y1) (bn254$poly12_sub x2 x1))
    (sw_slope bn254_fp12 bn254_fp12.sum.id U V U2 V2)` by
      metis_tac[bn254_pairing_secant_slope_rep] >>
  `sw_slope bn254_fp12 bn254_fp12.sum.id U V U2 V2 IN bn254_fp12.carrier` by
    metis_tac[fp12_rep_bn254_iff] >>
  asm_simp_tac std_ss[bn254Theory.poly12_point_add_def, LET_THM,
    pairTheory.FST, pairTheory.SND, sw_add_x_def, sw_add_y_def,
    field_sub_def, field_exp_small, bn254_pairing_helper_field] >>
  bn254_pairing_rep_tac
QED

Theorem bn254_pairing_double_finite:
  bn254_pairing_finite_rep (x,y) (ECAffine U V) /\
  V <> bn254_fp12.sum.id ==>
  bn254_pairing_finite_rep (bn254$poly12_double (x,y))
    (bn254_fp12_curve_group.op (ECAffine U V) (ECAffine U V))
Proof
  simp_tac std_ss[bn254_pairing_finite_rep_affine] >> strip_tac >>
  `U IN bn254_fp12.carrier /\ V IN bn254_fp12.carrier` by
    metis_tac[fp12_rep_bn254_iff] >>
  `V <> bn254_fp12.sum.inv V` by
    metis_tac[bn254_pairing_helper_double_domain] >>
  `bn254_fp12_curve_group.op (ECAffine U V) (ECAffine U V)
     IN bn254_fp12_curve_group.carrier` by
    metis_tac[groupTheory.group_op_element, bn254_pairing_helper_group] >>
  mp_tac bn254_pairing_double_coordinates >>
  asm_simp_tac std_ss[LET_THM] >> strip_tac >>
  Cases_on `bn254$poly12_double (x,y)` >>
  rev_full_simp_tac std_ss[bn254_pairing_finite_rep_affine,
    bn254_fp12_curve_group_def, sw_group_op, sw_add_def, LET_THM,
    pairTheory.FST, pairTheory.SND, GSYM bn254_pairing_helper_zero]
QED

Theorem bn254_pairing_add_secant_finite:
  bn254_pairing_finite_rep (x1,y1) (ECAffine U V) /\
  bn254_pairing_finite_rep (x2,y2) (ECAffine U2 V2) /\ U <> U2 ==>
  bn254_pairing_finite_rep (bn254$poly12_point_add (x1,y1) (x2,y2))
    (bn254_fp12_curve_group.op (ECAffine U V) (ECAffine U2 V2))
Proof
  simp_tac std_ss[bn254_pairing_finite_rep_affine] >> strip_tac >>
  `bn254_fp12_curve_group.op (ECAffine U V) (ECAffine U2 V2)
     IN bn254_fp12_curve_group.carrier` by
    metis_tac[groupTheory.group_op_element, bn254_pairing_helper_group] >>
  mp_tac bn254_pairing_add_secant_coordinates >>
  asm_simp_tac std_ss[LET_THM] >> strip_tac >>
  Cases_on `bn254$poly12_point_add (x1,y1) (x2,y2)` >>
  rev_full_simp_tac std_ss[bn254_pairing_finite_rep_affine,
    bn254_fp12_curve_group_def, sw_group_op, sw_add_def, LET_THM,
    pairTheory.FST, pairTheory.SND, GSYM bn254_pairing_helper_zero]
QED

Theorem bn254_pairing_add_equal_finite:
  bn254_pairing_finite_rep (x1,y1) (ECAffine U V) /\
  bn254_pairing_finite_rep (x2,y2) (ECAffine U V) /\
  V <> bn254_fp12.sum.id ==>
  bn254_pairing_finite_rep (bn254$poly12_point_add (x1,y1) (x2,y2))
    (bn254_fp12_curve_group.op (ECAffine U V) (ECAffine U V))
Proof
  strip_tac >> `x1 = x2 /\ y1 = y2` by
    metis_tac[bn254_pairing_finite_rep_affine, fp12_rep_tuple_unique] >>
  asm_simp_tac std_ss[bn254Theory.poly12_point_add_def] >>
  metis_tac[bn254_pairing_double_finite]
QED

Theorem bn254_pairing_add_opposite_wire:
  bn254_pairing_finite_rep (x1,y1) (ECAffine U V) /\
  bn254_pairing_finite_rep (x2,y2) (ECAffine U V2) /\ V <> V2 ==>
  bn254_pairing_wire_rep (bn254$poly12_point_add (x1,y1) (x2,y2))
    (bn254_fp12_curve_group.op (ECAffine U V) (ECAffine U V2))
Proof
  simp_tac std_ss[bn254_pairing_finite_rep_affine] >> strip_tac >>
  `x1 = x2 /\ y1 <> y2` by
    metis_tac[fp12_rep_tuple_unique, fp12_rep_unique] >>
  `sw_on_curve bn254_fp12 [] [3] (ECAffine U V) /\
   sw_on_curve bn254_fp12 [] [3] (ECAffine U V2)` by
    fs[bn254_fp12_curve_group_def, sw_group_carrier, sw_points_def] >>
  `bn254_fp12_curve_group.op (ECAffine U V) (ECAffine U V2) = ECInfinity` by
    (simp_tac std_ss[bn254_fp12_curve_group_def, sw_group_op] >>
     metis_tac[sw_add_same_x_distinct, bn254_fp12_curve]) >>
  asm_simp_tac std_ss[bn254Theory.poly12_point_add_def,
    bn254_pairing_wire_rep_def]
QED

Theorem bn254_pairing_finite_wire:
  bn254_pairing_finite_rep p P ==> bn254_pairing_wire_rep p P
Proof
  Cases_on `p` >> Cases_on `P` >>
  simp[bn254_pairing_finite_rep_def, bn254_pairing_wire_rep_def]
QED

Theorem bn254_pairing_point_add_refines:
  bn254_pairing_finite_rep (x1,y1) (ECAffine U V) /\
  bn254_pairing_finite_rep (x2,y2) (ECAffine U2 V2) /\
  (U = U2 /\ V = V2 ==> V <> bn254_fp12.sum.id) ==>
  bn254_pairing_wire_rep (bn254$poly12_point_add (x1,y1) (x2,y2))
    (bn254_fp12_curve_group.op (ECAffine U V) (ECAffine U2 V2))
Proof
  strip_tac >> Cases_on `U = U2` >> Cases_on `V = V2` >>
  fs[] >> metis_tac[bn254_pairing_add_secant_finite,
    bn254_pairing_add_equal_finite, bn254_pairing_add_opposite_wire,
    bn254_pairing_finite_wire]
QED

Theorem bn254_pairing_helper_reverse_sub[local]:
  Field (r:'a ring) /\ a IN r.carrier /\ b IN r.carrier ==>
  r.sum.op a (r.sum.inv b) = r.sum.inv (r.sum.op b (r.sum.inv a))
Proof
  simp[field_neg_add, field_neg_neg, field_add_comm, field_neg_element]
QED

Theorem bn254_pairing_helper_line_sign[local]:
  U IN bn254_fp12.carrier /\ V IN bn254_fp12.carrier /\
  Xt IN bn254_fp12.carrier /\ Yt IN bn254_fp12.carrier /\
  M IN bn254_fp12.carrier ==>
  bn254_fp12.sum.op
    (bn254_fp12.prod.op M (bn254_fp12.sum.op Xt (bn254_fp12.sum.inv U)))
    (bn254_fp12.sum.inv (bn254_fp12.sum.op Yt (bn254_fp12.sum.inv V))) =
  bn254_fp12.sum.inv (pairing_affine_line bn254_fp12 M U V Xt Yt)
Proof
  strip_tac >> simp_tac std_ss[pairing_affine_line_def] >>
  irule bn254_pairing_helper_reverse_sub >>
  metis_tac[field_add_element, field_neg_element, field_mult_element,
    bn254_pairing_helper_field]
QED

Theorem bn254_pairing_line_tangent:
  fp12_rep bn254_p x U /\ fp12_rep bn254_p y V /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt /\
  V <> bn254_fp12.sum.id ==>
  fp12_rep bn254_p (bn254$poly12_linefunc (x,y) (x,y) (xt,yt))
    (bn254_fp12.sum.inv
      (pairing_chord bn254_fp12 bn254_fp12.sum.id
        (ECAffine U V) (ECAffine U V) Xt Yt))
Proof
  strip_tac >>
  `fp12_rep bn254_p
    (bn254$poly12_div
      (bn254$poly12_mul (bn254$poly12_embed_fq 3) (bn254$poly12_sqr x))
      (bn254$poly12_add y y))
    (sw_slope bn254_fp12 bn254_fp12.sum.id U V U V)` by
      metis_tac[bn254_pairing_tangent_slope_rep] >>
  `U IN bn254_fp12.carrier /\ V IN bn254_fp12.carrier /\
   Xt IN bn254_fp12.carrier /\ Yt IN bn254_fp12.carrier /\
   sw_slope bn254_fp12 bn254_fp12.sum.id U V U V IN bn254_fp12.carrier` by
    metis_tac[fp12_rep_bn254_iff] >>
  `V <> bn254_fp12.sum.inv V` by
    metis_tac[bn254_pairing_helper_double_domain] >>
  asm_simp_tac std_ss[bn254Theory.poly12_linefunc_def, LET_THM,
    pairing_chord_def, GSYM bn254_pairing_helper_line_sign] >>
  bn254_pairing_rep_tac
QED

Theorem bn254_pairing_line_secant:
  fp12_rep bn254_p x1 U /\ fp12_rep bn254_p y1 V /\
  fp12_rep bn254_p x2 U2 /\ fp12_rep bn254_p y2 V2 /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt /\ U <> U2 ==>
  fp12_rep bn254_p (bn254$poly12_linefunc (x1,y1) (x2,y2) (xt,yt))
    (bn254_fp12.sum.inv
      (pairing_chord bn254_fp12 bn254_fp12.sum.id
        (ECAffine U V) (ECAffine U2 V2) Xt Yt))
Proof
  strip_tac >>
  `x1 <> x2` by metis_tac[fp12_rep_unique] >>
  `fp12_rep bn254_p
    (bn254$poly12_div (bn254$poly12_sub y2 y1) (bn254$poly12_sub x2 x1))
    (sw_slope bn254_fp12 bn254_fp12.sum.id U V U2 V2)` by
      metis_tac[bn254_pairing_secant_slope_rep] >>
  `U IN bn254_fp12.carrier /\ V IN bn254_fp12.carrier /\
   Xt IN bn254_fp12.carrier /\ Yt IN bn254_fp12.carrier /\
   sw_slope bn254_fp12 bn254_fp12.sum.id U V U2 V2 IN bn254_fp12.carrier` by
    metis_tac[fp12_rep_bn254_iff] >>
  asm_simp_tac std_ss[bn254Theory.poly12_linefunc_def, LET_THM,
    pairing_chord_def, GSYM bn254_pairing_helper_line_sign] >>
  bn254_pairing_rep_tac
QED

Theorem bn254_pairing_line_vertical_chord:
  bn254_pairing_finite_rep (x1,y1) (ECAffine U V) /\
  bn254_pairing_finite_rep (x2,y2) (ECAffine U V2) /\ V <> V2 /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt ==>
  fp12_rep bn254_p (bn254$poly12_linefunc (x1,y1) (x2,y2) (xt,yt))
    (pairing_chord bn254_fp12 bn254_fp12.sum.id
      (ECAffine U V) (ECAffine U V2) Xt Yt)
Proof
  simp_tac std_ss[bn254_pairing_finite_rep_affine] >> strip_tac >>
  `x1 = x2 /\ y1 <> y2` by
    metis_tac[fp12_rep_unique, fp12_rep_tuple_unique] >>
  `sw_on_curve bn254_fp12 [] [3] (ECAffine U V) /\
   sw_on_curve bn254_fp12 [] [3] (ECAffine U V2)` by
    fs[bn254_fp12_curve_group_def, sw_group_carrier, sw_points_def] >>
  `V2 = bn254_fp12.sum.inv V` by
    metis_tac[sw_same_x_on_curve, bn254_fp12_curve] >>
  `V IN bn254_fp12.carrier` by metis_tac[fp12_rep_bn254_iff] >>
  `V = bn254_fp12.sum.inv V2` by
    metis_tac[field_neg_neg, bn254_pairing_helper_field] >>
  qpat_x_assum `V2 = bn254_fp12.sum.inv V` kall_tac >>
  asm_simp_tac std_ss[bn254Theory.poly12_linefunc_def,
    pairing_chord_def, pairing_vertical_def] >>
  bn254_pairing_rep_tac
QED

Theorem bn254_pairing_zero_not_curve[local]:
  ECAffine [] [] NOTIN bn254_fp12_curve_group.carrier
Proof
  `[3] IN bn254_fp12.carrier` by
    metis_tac[bn254_fp12_curve, ShortWeierstrassCurve_def] >>
  `(3::bn254_fp12.sum.id) IN bn254_fp12.carrier` by
    metis_tac[bn254_pairing_helper_zero] >>
  simp_tac std_ss[bn254_fp12_curve_group_def, sw_group_carrier,
    sw_affine_mem, sw_curve_rhs_def, GSYM bn254_pairing_helper_zero] >>
  asm_simp_tac std_ss[field_zero_element, field_zero_exp, field_mult_rzero,
    field_add_lzero, bn254_pairing_helper_field] >>
  simp[bn254_pairing_helper_zero]
QED

Theorem bn254_pairing_finite_not_wire_infinity:
  ~bn254_pairing_finite_rep (bn254$poly12_zero,bn254$poly12_zero) P
Proof
  Cases_on `P` >> simp_tac std_ss[bn254_pairing_finite_rep_def] >>
  metis_tac[fp12_rep_unique, fp12_bn254_identities,
    bn254_pairing_helper_zero, bn254_pairing_zero_not_curve]
QED

Theorem bn254_pairing_line_equal:
  fp12_rep bn254_p x1 U /\ fp12_rep bn254_p y1 V /\
  fp12_rep bn254_p x2 U /\ fp12_rep bn254_p y2 V /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt /\
  V <> bn254_fp12.sum.id ==>
  fp12_rep bn254_p (bn254$poly12_linefunc (x1,y1) (x2,y2) (xt,yt))
    (bn254_fp12.sum.inv
      (pairing_chord bn254_fp12 bn254_fp12.sum.id
        (ECAffine U V) (ECAffine U V) Xt Yt))
Proof
  strip_tac >> `x1 = x2 /\ y1 = y2` by
    metis_tac[fp12_rep_tuple_unique] >>
  metis_tac[bn254_pairing_line_tangent]
QED

(* Private Miller-helper domains follow from the admitted prime torsion;
   they are not restrictions on the full extension-field curve. *)
Theorem bn254_pairing_correction_coprime:
  coprime bn254_n (bn254$ate_loop_count ** 6 + 1)
Proof
  EVAL_TAC
QED

Theorem bn254_pairing_torsion_order:
  Group (g:'a group) /\ x IN g.carrier /\ x<>g.id /\
  g.exp x bn254_n=g.id ==> order g x=bn254_n
Proof
  strip_tac >>
  `order g x divides bn254_n` by metis_tac[group_order_divides_exp] >>
  `order g x=1 \/ order g x=bn254_n` by
    metis_tac[bn254_n_prime,prime_def] >>
  metis_tac[group_order_eq_1]
QED
Theorem bn254_pairing_torsion_prefix_nonzero:
  Group (g:'a group) /\ x IN g.carrier /\ x<>g.id /\
  g.exp x bn254_n=g.id /\ 0<m /\ m<bn254_n ==>
  g.exp x m<>g.id
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  `order g x=bn254_n` by metis_tac[bn254_pairing_torsion_order] >>
  `bn254_n divides m` by metis_tac[group_order_divides_exp] >>
  `bn254_n<=m` by metis_tac[DIVIDES_LE] >> decide_tac
QED
Theorem bn254_pairing_torsion_double_nonzero:
  Group (g:'a group) /\ x IN g.carrier /\ x<>g.id /\
  g.exp x bn254_n=g.id ==> g.exp x 2<>g.id
Proof
  strip_tac >>
  `(0:num)<2 /\ 2<bn254_n` by EVAL_TAC >>
  metis_tac[bn254_pairing_torsion_prefix_nonzero]
QED

(* Odd-prime torsion discharges the private tangent exclusions.  Base G1
   enters Fp12 through its native constant-polynomial field inclusion. *)
Theorem bn254_pairing_torsion_affine_y_nonzero:
  ShortWeierstrassCurve (r:'a field) a b /\
  ECAffine x y IN sw_points r a b /\
  (sw_group r a b).exp (ECAffine x y) bn254_n=ECInfinity ==>
  y<>r.sum.id
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  `Field r /\ Group (sw_group r a b)` by
    metis_tac[ShortWeierstrassCurve_def,short_weierstrass_group] >>
  `ECAffine x r.sum.id IN (sw_group r a b).carrier /\
   ECAffine x r.sum.id<>(sw_group r a b).id` by
    simp[sw_group_carrier,sw_group_id] >>
  `(sw_group r a b).exp (ECAffine x r.sum.id) 2<>ECInfinity` by
    metis_tac[bn254_pairing_torsion_double_nonzero,sw_group_id] >>
  `(sw_group r a b).exp (ECAffine x r.sum.id) 2=ECInfinity` by
   (ONCE_REWRITE_TAC[numLib.num_CONV ``2:num``] >>
    ASM_SIMP_TAC std_ss [group_exp_SUC,group_exp_1,sw_group_op,
      sw_add_affine_vertical,field_neg_zero]) >>
  metis_tac[]
QED




Theorem bn254_pairing_sixth_exponent:
  bn254_p * bn254_p * bn254_p * bn254_p * bn254_p * bn254_p =
    bn254_p ** 6
Proof EVAL_TAC
QED
Theorem bn254_pairing_frobenius_iterate_sixth:
  P IN bn254_fp12_curve_group.carrier ==>
  sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
   (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
    (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
     (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
      (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
       (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p) P))))) =
  sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) P
Proof
  Cases_on `P` >> simp[sw_map_point_def] >> strip_tac >>
  fs[bn254_fp12_curve_group_def,sw_group_carrier,sw_points_member,sw_on_curve_def] >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field,finite_field_is_field] >>
  ASM_SIMP_TAC std_ss [GSYM field_exp_mult,field_exp_element,MULT_ASSOC,
    bn254_pairing_sixth_exponent]
QED


Theorem bn254_pairing_curve_identity:
  bn254_fp12_curve_group.id=ECInfinity
Proof
  simp[bn254_fp12_curve_group_def,sw_group_id]
QED
Theorem bn254_pairing_exp_two:
  P IN bn254_fp12_curve_group.carrier ==>
  bn254_fp12_curve_group.exp P 2=bn254_fp12_curve_group.op P P
Proof
  strip_tac >> `(2:num)=1+1` by decide_tac >>
  metis_tac[group_exp_add,group_exp_1,bn254_pairing_helper_group]
QED
Theorem bn254_pairing_exp_annihilated:
  P IN bn254_fp12_curve_group.carrier /\
  bn254_fp12_curve_group.exp P bn254_n=ECInfinity ==>
  bn254_fp12_curve_group.exp (bn254_fp12_curve_group.exp P m) bn254_n=
    ECInfinity
Proof
  strip_tac >>
  `bn254_fp12_curve_group.exp (bn254_fp12_curve_group.exp P m) bn254_n=
   bn254_fp12_curve_group.exp (bn254_fp12_curve_group.exp P bn254_n) m` by
    metis_tac[group_exp_mult,MULT_COMM,bn254_pairing_helper_group] >>
  metis_tac[group_id_exp,bn254_pairing_helper_group,bn254_pairing_curve_identity]
QED
Theorem bn254_pairing_wire_finite:
  bn254_pairing_wire_rep p P /\ P<>ECInfinity ==>
  bn254_pairing_finite_rep p P
Proof
  Cases_on `P` >> simp[bn254_pairing_wire_rep_def]
QED
Theorem bn254_pairing_finite_torsion_double:
  bn254_pairing_finite_rep p P /\
  bn254_fp12_curve_group.exp P bn254_n=ECInfinity ==>
  bn254_pairing_finite_rep (bn254$poly12_double p)
    (bn254_fp12_curve_group.exp P 2)
Proof
  Cases_on `p` >> Cases_on `P` >>
  simp_tac std_ss[bn254_pairing_finite_rep_def,sw_point_11,sw_point_distinct] >>
  rename1 `bn254$poly12_double (px,py)` >>
  rename1 `bn254_fp12_curve_group.exp (ECAffine U V) bn254_n=ECInfinity` >>
  rpt strip_tac >>
  `V<>bn254_fp12.sum.id` by
    metis_tac[bn254_pairing_torsion_affine_y_nonzero,
      bn254_fp12_curve,bn254_fp12_curve_group_def,sw_group_carrier] >>
  metis_tac[bn254_pairing_double_finite,bn254_pairing_finite_rep_affine,
    bn254_pairing_exp_two]
QED

(* The actual binary loop keeps a finite, mathematical [prefix]Q point.
   This is independent of its arbitrary field accumulator/evaluation input;
   the Miller-function value bridge is a separate obligation. *)
Theorem bn254_pairing_finite_member:
  bn254_pairing_finite_rep p P ==>
  P IN bn254_fp12_curve_group.carrier /\ P<>ECInfinity
Proof
  Cases_on `p` >> Cases_on `P` >>
  simp[bn254_pairing_finite_rep_def]
QED
Theorem bn254_pairing_finite_torsion_add:
  bn254_pairing_finite_rep p P /\ bn254_pairing_finite_rep q Q /\
  bn254_fp12_curve_group.exp P bn254_n=ECInfinity /\
  bn254_fp12_curve_group.op P Q<>ECInfinity ==>
  bn254_pairing_finite_rep (bn254$poly12_point_add p q)
    (bn254_fp12_curve_group.op P Q)
Proof
  Cases_on `p` >> Cases_on `q` >> Cases_on `P` >> Cases_on `Q` >>
  simp_tac std_ss[bn254_pairing_finite_rep_def,sw_point_11,sw_point_distinct] >>
  rename1 `bn254$poly12_point_add (px,py) (qx,qy)` >>
  rename1 `bn254_fp12_curve_group.exp (ECAffine U V) bn254_n=ECInfinity` >>
  rename1 `bn254_fp12_curve_group.op (ECAffine U V) (ECAffine U2 V2)<>ECInfinity` >>
  rpt strip_tac >>
  `V<>bn254_fp12.sum.id` by
    metis_tac[bn254_pairing_torsion_affine_y_nonzero,
      bn254_fp12_curve,bn254_fp12_curve_group_def,sw_group_carrier] >>
  metis_tac[bn254_pairing_point_add_refines,bn254_pairing_finite_rep_affine,
    bn254_pairing_wire_finite]
QED
Theorem bn254_pairing_point_step:
  bn254_pairing_finite_rep q Q /\
  bn254_fp12_curve_group.exp Q bn254_n=ECInfinity /\
  bn254_pairing_finite_rep r (bn254_fp12_curve_group.exp Q m) /\
  0<m /\ 2*m+1<bn254_n ==>
  bn254_pairing_finite_rep
    (if b then bn254$poly12_point_add (bn254$poly12_double r) q
     else bn254$poly12_double r)
    (bn254_fp12_curve_group.exp Q (2*m+(if b then 1 else 0)))
Proof
  strip_tac >>
  `Q IN bn254_fp12_curve_group.carrier /\ Q<>ECInfinity` by
    metis_tac[bn254_pairing_finite_member] >>
  `bn254_fp12_curve_group.exp
    (bn254_fp12_curve_group.exp Q m) bn254_n=ECInfinity` by
    metis_tac[bn254_pairing_exp_annihilated] >>
  `bn254_fp12_curve_group.exp
    (bn254_fp12_curve_group.exp Q m) 2=
    bn254_fp12_curve_group.exp Q (2*m)` by
    metis_tac[group_exp_mult,MULT_COMM,bn254_pairing_helper_group] >>
  `bn254_pairing_finite_rep (bn254$poly12_double r)
    (bn254_fp12_curve_group.exp Q (2*m))` by
    metis_tac[bn254_pairing_finite_torsion_double] >>
  `bn254_fp12_curve_group.op (bn254_fp12_curve_group.exp Q (2*m)) Q=
    bn254_fp12_curve_group.exp Q (2*m+1)` by
    metis_tac[group_exp_add,group_exp_1,bn254_pairing_helper_group] >>
  `0<2*m+1` by decide_tac >>
  `bn254_fp12_curve_group.exp Q (2*m+1)<>ECInfinity` by
    metis_tac[bn254_pairing_torsion_prefix_nonzero,
      bn254_pairing_helper_group,bn254_pairing_curve_identity] >>
  `bn254_fp12_curve_group.exp
    (bn254_fp12_curve_group.exp Q (2*m)) bn254_n=ECInfinity` by
    metis_tac[bn254_pairing_exp_annihilated] >>
  `bn254_pairing_finite_rep
    (bn254$poly12_point_add (bn254$poly12_double r) q)
    (bn254_fp12_curve_group.exp Q (2*m+1))` by
    metis_tac[bn254_pairing_finite_torsion_add] >>
  Cases_on `b` >> fs[]
QED
Theorem bn254_pairing_prefix_step:
  !i. i<64 ==>
  0<bn254$ate_loop_count DIV (2 ** SUC i) /\
  2*(bn254$ate_loop_count DIV (2 ** SUC i))+1<bn254_n /\
  2*(bn254$ate_loop_count DIV (2 ** SUC i))+
   (if ODD (bn254$ate_loop_count DIV (2 ** i)) then 1 else 0)=
    bn254$ate_loop_count DIV (2 ** i)
Proof
  REWRITE_TAC[bn254Theory.ate_loop_count_def,bn254_n_def] >>
  CONV_TAC(REPEATC(numLib.BOUNDED_FORALL_CONV numLib.REDUCE_CONV)) >> simp[]
QED


Theorem bn254_pairing_prefix_point_step:
  bn254_pairing_finite_rep q Q /\
  bn254_fp12_curve_group.exp Q bn254_n=ECInfinity /\
  bn254_pairing_finite_rep r
    (bn254_fp12_curve_group.exp Q
      (bn254$ate_loop_count DIV (2 ** SUC i))) /\ i<64 ==>
  bn254_pairing_finite_rep
    (if ODD (bn254$ate_loop_count DIV (2 ** i)) then
       bn254$poly12_point_add (bn254$poly12_double r) q
     else bn254$poly12_double r)
    (bn254_fp12_curve_group.exp Q (bn254$ate_loop_count DIV (2 ** i)))
Proof
  metis_tac[bn254_pairing_point_step,bn254_pairing_prefix_step]
QED
Theorem bn254_pairing_miller_iter_point:
  !i r q f p Q.
  i<64 /\ bn254_pairing_finite_rep q Q /\
  bn254_fp12_curve_group.exp Q bn254_n=ECInfinity /\
  bn254_pairing_finite_rep r
    (bn254_fp12_curve_group.exp Q
      (bn254$ate_loop_count DIV (2 ** SUC i))) ==>
  bn254_pairing_finite_rep
    (FST (bn254$poly12_miller_iter r q f p bn254$ate_loop_count i))
    (bn254_fp12_curve_group.exp Q bn254$ate_loop_count)
Proof
  Induct >-
   (rpt gen_tac >> strip_tac >>
    `bn254_pairing_finite_rep
      (if ODD (bn254$ate_loop_count DIV (2 ** 0)) then
         bn254$poly12_point_add (bn254$poly12_double r) q
       else bn254$poly12_double r)
      (bn254_fp12_curve_group.exp Q (bn254$ate_loop_count DIV (2 ** 0)))` by
      metis_tac[bn254_pairing_prefix_point_step,DECIDE ``(0:num)<64``] >>
    Cases_on `ODD bn254$ate_loop_count` >> fs[] >>
    ONCE_REWRITE_TAC[bn254Theory.poly12_miller_iter_def] >>
    ASM_SIMP_TAC (srw_ss()) [LET_THM]) >>
  rpt gen_tac >> strip_tac >>
  `i<64` by decide_tac >>
  `bn254_pairing_finite_rep
    (if ODD (bn254$ate_loop_count DIV (2 ** SUC i)) then
       bn254$poly12_point_add (bn254$poly12_double r) q
     else bn254$poly12_double r)
    (bn254_fp12_curve_group.exp Q
      (bn254$ate_loop_count DIV (2 ** SUC i)))` by
    metis_tac[bn254_pairing_prefix_point_step] >>
  Cases_on `ODD (bn254$ate_loop_count DIV (2 ** SUC i))` >> fs[] >>
  ONCE_REWRITE_TAC[bn254Theory.poly12_miller_iter_def] >>
  ASM_SIMP_TAC (srw_ss()) [LET_THM]
QED
Theorem bn254_pairing_miller_iter_initial_point:
  bn254_pairing_finite_rep q Q /\
  bn254_fp12_curve_group.exp Q bn254_n=ECInfinity ==>
  bn254_pairing_finite_rep
    (FST (bn254$poly12_miller_iter q q f p bn254$ate_loop_count 63))
    (bn254_fp12_curve_group.exp Q bn254$ate_loop_count)
Proof
  strip_tac >>
  `bn254$ate_loop_count DIV (2 ** SUC 63)=1` by EVAL_TAC >>
  `bn254_fp12_curve_group.exp Q 1=Q` by
    metis_tac[group_exp_1,bn254_pairing_helper_group,bn254_pairing_finite_member] >>
  mp_tac (Q.SPECL [`63`,`q`,`q`,`f`,`p`,`Q`]
    bn254_pairing_miller_iter_point) >>
  ASM_SIMP_TAC (srw_ss()) []
QED

(* These refinements compare finalE classes of actual line evaluations
   with the independent geometric factors.  Neither omitted verticals nor
   the executable nonvertical line sign is silently identified. *)
Theorem bn254_pairing_prime_coefficients:
  bn254_fp12.sum.exp bn254_fp12.prod.id 0=[] /\
  bn254_fp12.sum.exp bn254_fp12.prod.id 3=[3]
Proof
  `(0:num) IN bn254_base_field.carrier /\ 3 IN bn254_base_field.carrier` by
    simp[bn254_base_field_def,GF_eval,bn254_p_def] >>
  mp_tac (Q.INST [`c`|->`0:num`] bn254_pairing_base_field_num) >>
  mp_tac (Q.INST [`c`|->`3:num`] bn254_pairing_base_field_num) >>
  ASM_SIMP_TAC (srw_ss()) [poly_chop_def,zero_poly_def,GF_eval]
QED
Theorem bn254_pairing_field_endo_coefficients:
  FieldHomo f bn254_fp12 bn254_fp12 ==> f []=[] /\ f [3]=[3]
Proof
  strip_tac >>
  mp_tac (Q.ISPECL [`bn254_fp12`,`bn254_fp12`,`f:num list->num list`]
    field_homo_num) >>
  ASM_SIMP_TAC std_ss [bn254_pairing_helper_field] >>
  disch_then (fn th => mp_tac (Q.SPEC `0:num` th) >>
    mp_tac (Q.SPEC `3:num` th)) >>
  simp[bn254_pairing_prime_coefficients]
QED
Theorem bn254_pairing_frobenius_power_field_homo:
  FieldHomo (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p k))
    bn254_fp12 bn254_fp12
Proof
  mp_tac (Q.ISPECL [`bn254_fp12`,`k:num`]
    (Q.GENL [`r`,`k`] pairing_field_frobenius_homo)) >>
  simp[bn254_fp12_finite_field,bn254_fp12_char]
QED
Theorem bn254_pairing_frobenius_power_group_homo:
  GroupHomo
    (sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p k)))
    bn254_fp12_curve_group bn254_fp12_curve_group
Proof
  `bn254_fp12.prod.exp [] (arithmetic$EXP bn254_p k)=[] /\
   bn254_fp12.prod.exp [3] (arithmetic$EXP bn254_p k)=[3]` by
   (mp_tac (Q.INST
      [`f`|->`\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p k)`]
      bn254_pairing_field_endo_coefficients) >>
    simp[bn254_pairing_frobenius_power_field_homo]) >>
  REWRITE_TAC[bn254_fp12_curve_group_def] >>
  irule pairing_field_homo_curve_endo >>
  ASM_SIMP_TAC std_ss[bn254_fp12_curve,bn254_pairing_frobenius_power_field_homo]
QED
Theorem bn254_pairing_frobenius_group_homo:
  GroupHomo (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p))
    bn254_fp12_curve_group bn254_fp12_curve_group
Proof
  mp_tac (Q.INST [`k`|->`1:num`] bn254_pairing_frobenius_power_group_homo) >> simp[]
QED


Theorem bn254_pairing_twist_infinity_iff:
  (bn254_twist_embedding Q=ECInfinity) <=> (Q=ECInfinity)
Proof
  Cases_on `Q` >>
  simp[bn254_twist_embedding_def,sw_map_point_def,
    ellipticScalingTheory.sw_scale_point_def]
QED
Theorem bn254_pairing_twist_source_torsion:
  Q IN bn254_g2_subgroup.carrier ==>
  bn254_twist_embedding Q IN bn254_fp12_curve_group.carrier /\
  bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254_n=ECInfinity
Proof
  strip_tac >>
  `Q IN bn254_g2_group.carrier` by
    metis_tac[bn254_g2_subgroup_is_subgroup,subgroup_carrier_subset,
      pred_setTheory.SUBSET_DEF] >>
  `bn254_g2_group.exp Q bn254_n=ECInfinity` by
    metis_tac[bn254_g2_subgroup_identity] >>
  metis_tac[bn254_twist_embedding_group_homo,group_homo_element,
    bn254_twist_embedding_scalar,bn254_pairing_twist_infinity_iff]
QED
Theorem bn254_pairing_twist_source_domain:
  Q IN bn254_g2_subgroup.carrier /\ Q<>ECInfinity ==>
  bn254_twist_embedding Q IN bn254_fp12_curve_group.carrier /\
  bn254_twist_embedding Q<>ECInfinity /\
  bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254_n=ECInfinity /\
  sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 6))
    (bn254_twist_embedding Q)=
  bn254_fp12_curve_group.inv (bn254_twist_embedding Q)
Proof
  strip_tac >>
  `Q IN bn254_g2_group.carrier` by
    metis_tac[bn254_g2_subgroup_is_subgroup,subgroup_carrier_subset,
      pred_setTheory.SUBSET_DEF] >>
  `bn254_twist_embedding Q IN bn254_fp12_curve_group.carrier /\
   bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254_n=ECInfinity` by
    metis_tac[bn254_pairing_twist_source_torsion] >>
  `bn254_fp12_curve_group.inv (bn254_twist_embedding Q)=
    sw_neg bn254_fp12 (bn254_twist_embedding Q)` by
    metis_tac[sw_group_inv,bn254_fp12_curve,bn254_fp12_curve_group_def,
      sw_group_carrier] >>
  metis_tac[bn254_twist_frobenius_sixth,bn254_pairing_twist_infinity_iff]
QED


Theorem bn254_pairing_base_infinity_iff:
  (bn254_pairing_base_embedding P=ECInfinity) <=> (P=ECInfinity)
Proof
  Cases_on `P` >> simp[bn254_pairing_base_embedding_def,sw_map_point_def]
QED
Theorem bn254_pairing_evaluation_domain:
  P IN bn254_g1_group.carrier /\ P<>ECInfinity ==>
  bn254_pairing_base_embedding P IN bn254_fp12_curve_group.carrier /\
  bn254_pairing_base_embedding P<>ECInfinity /\
  sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6))
    (bn254_pairing_base_embedding P)=bn254_pairing_base_embedding P /\
  sw_neg bn254_fp12 (bn254_pairing_base_embedding P)<>
    bn254_pairing_base_embedding P
Proof
  strip_tac >>
  `bn254_pairing_base_embedding P IN bn254_fp12_curve_group.carrier /\
   bn254_fp12_curve_group.exp (bn254_pairing_base_embedding P) bn254_n=
     ECInfinity` by
    metis_tac[bn254_pairing_base_embedding_member,
      bn254_pairing_base_embedding_annihilated] >>
  `bn254_pairing_base_embedding P<>ECInfinity` by
    metis_tac[bn254_pairing_base_infinity_iff] >>
  `bn254_fp12_curve_group.inv (bn254_pairing_base_embedding P)=
    sw_neg bn254_fp12 (bn254_pairing_base_embedding P)` by
    metis_tac[sw_group_inv,bn254_fp12_curve,bn254_fp12_curve_group_def,
      sw_group_carrier] >>
  `bn254_fp12_curve_group.exp (bn254_pairing_base_embedding P) 2<>
    ECInfinity` by
    metis_tac[bn254_pairing_torsion_double_nonzero,
      bn254_pairing_helper_group,bn254_pairing_curve_identity] >>
  `sw_neg bn254_fp12 (bn254_pairing_base_embedding P)<>
    bn254_pairing_base_embedding P` by
    metis_tac[group_rinv,bn254_pairing_exp_two,
      bn254_pairing_helper_group,bn254_pairing_curve_identity] >>
  metis_tac[bn254_pairing_base_embedding_frobenius_sixth]
QED
Theorem bn254_pairing_correction_nonzero:
  Q IN bn254_g2_subgroup.carrier /\ Q<>ECInfinity ==>
  bn254_fp12_curve_group.op
    (bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254$ate_loop_count)
    (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
      (bn254_twist_embedding Q)) <> ECInfinity
Proof
  strip_tac >>
  `bn254_twist_embedding Q IN bn254_fp12_curve_group.carrier /\
   bn254_twist_embedding Q<>ECInfinity /\
   bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254_n=ECInfinity /\
   sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6))
     (bn254_twist_embedding Q)=
    bn254_fp12_curve_group.inv (bn254_twist_embedding Q)` by
    metis_tac[bn254_pairing_twist_source_domain] >>
  metis_tac[pairing_sixth_antifixed_correction_nonzero,
    bn254_pairing_helper_group,bn254_pairing_curve_identity,
    bn254_pairing_frobenius_group_homo,bn254_pairing_correction_coprime,
    bn254_pairing_frobenius_iterate_sixth]
QED


Theorem bn254_pairing_line_reduced:
  bn254_pairing_finite_rep r P /\ bn254_pairing_finite_rep q Q /\
  bn254_fp12_curve_group.exp P bn254_n=ECInfinity /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt ==>
  ?l. fp12_rep bn254_p (bn254$poly12_linefunc r q (xt,yt)) l /\
      bn254_pairing_final l=
      bn254_pairing_final
        (pairing_chord bn254_fp12 bn254_fp12.sum.id P Q Xt Yt)
Proof
  Cases_on `r` >> Cases_on `q` >> Cases_on `P` >> Cases_on `Q` >>
  simp_tac std_ss[bn254_pairing_finite_rep_def,sw_point_11,sw_point_distinct] >>
  rename1 `bn254$poly12_linefunc (rx,ry) (qx,qy) (xt,yt)` >>
  rename1 `bn254_fp12_curve_group.exp (ECAffine U V) bn254_n=ECInfinity` >>
  rename1 `pairing_chord bn254_fp12 bn254_fp12.sum.id
    (ECAffine U V) (ECAffine U2 V2) Xt Yt` >>
  rpt strip_tac >>
  `V<>bn254_fp12.sum.id` by
    metis_tac[bn254_pairing_torsion_affine_y_nonzero,
      bn254_fp12_curve,bn254_fp12_curve_group_def,sw_group_carrier] >>
  `pairing_chord bn254_fp12 bn254_fp12.sum.id
     (ECAffine U V) (ECAffine U2 V2) Xt Yt IN bn254_fp12.carrier` by
    metis_tac[pairing_chord_carrier,fp12_rep_bn254_iff,
      bn254_fp12_curve,bn254_fp12_curve_group_def,sw_group_carrier,
      sw_points_member,bn254_pairing_helper_zero] >>
  Cases_on `U=U2` >> Cases_on `V=V2` >> fs[] >>
  metis_tac[bn254_pairing_line_equal,bn254_pairing_line_secant,
    bn254_pairing_line_vertical_chord,bn254_pairing_finite_rep_affine,
    bn254_pairing_final_neg]
QED


Theorem bn254_pairing_chord_carrier:
  bn254_pairing_finite_rep r P /\ bn254_pairing_finite_rep q Q /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt ==>
  pairing_chord bn254_fp12 bn254_fp12.sum.id P Q Xt Yt IN bn254_fp12.carrier
Proof
  metis_tac[pairing_chord_carrier,fp12_rep_bn254_iff,
    bn254_pairing_finite_member,bn254_fp12_curve,
    bn254_fp12_curve_group_def,sw_group_carrier,sw_points_member,bn254_pairing_helper_zero]
QED
Theorem bn254_pairing_factor_affine:
  bn254_pairing_finite_rep r P /\ bn254_pairing_finite_rep q Q ==>
  pairing_factor bn254_fp12 bn254_fp12.sum.id
    (bn254_fp12.sum.exp bn254_fp12.prod.id 3) P Q Xt Yt =
  (pairing_chord bn254_fp12 bn254_fp12.sum.id P Q Xt Yt,
   pairing_vertical bn254_fp12 (bn254_fp12_curve_group.op P Q) Xt)
Proof
  strip_tac >> `P<>ECInfinity /\ Q<>ECInfinity` by
    metis_tac[bn254_pairing_finite_member] >>
  ASM_SIMP_TAC std_ss[pairing_factor_def,bn254_fp12_curve_group_def,
    sw_group_op,bn254_pairing_prime_coefficients,bn254_pairing_helper_zero]
QED
Theorem bn254_pairing_line_factor_reduced:
  bn254_pairing_finite_rep r P /\ bn254_pairing_finite_rep q Q /\
  bn254_fp12_curve_group.exp P bn254_n=ECInfinity /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt /\
  pairing_vertical bn254_fp12 (bn254_fp12_curve_group.op P Q) Xt
    IN ring_nonzero bn254_fp12 /\
  bn254_fp12.prod.exp
    (pairing_vertical bn254_fp12 (bn254_fp12_curve_group.op P Q) Xt)
    (arithmetic$EXP bn254_p 6)=
    pairing_vertical bn254_fp12 (bn254_fp12_curve_group.op P Q) Xt /\
  pairing_fraction_value bn254_fp12
    (pairing_factor bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) P Q Xt Yt)=SOME w ==>
  ?l. fp12_rep bn254_p (bn254$poly12_linefunc r q (xt,yt)) l /\
      bn254_pairing_final l=bn254_pairing_final w
Proof
  strip_tac >>
  `pairing_chord bn254_fp12 bn254_fp12.sum.id P Q Xt Yt
    IN bn254_fp12.carrier` by metis_tac[bn254_pairing_chord_carrier] >>
  `pairing_factor bn254_fp12 bn254_fp12.sum.id
    (bn254_fp12.sum.exp bn254_fp12.prod.id 3) P Q Xt Yt =
   (pairing_chord bn254_fp12 bn254_fp12.sum.id P Q Xt Yt,
    pairing_vertical bn254_fp12 (bn254_fp12_curve_group.op P Q) Xt)` by
    metis_tac[bn254_pairing_factor_affine] >>
  `pairing_vertical bn254_fp12 (bn254_fp12_curve_group.op P Q) Xt<>
    bn254_fp12.sum.id` by
    metis_tac[field_nonzero_eq,bn254_pairing_helper_field] >>
  `w=bn254_fp12.prod.op
    (pairing_chord bn254_fp12 bn254_fp12.sum.id P Q Xt Yt)
    (Inv bn254_fp12
      (pairing_vertical bn254_fp12 (bn254_fp12_curve_group.op P Q) Xt))` by
    fs[pairing_fraction_value_def] >>
  metis_tac[bn254_pairing_line_reduced,bn254_pairing_final_vertical_elimination]
QED


(* Final-image representation forgets only distinctions killed by the
   final exponent.  Multiplication and squaring preserve this relation
   before it is connected to the geometric Miller fractions below. *)
Definition bn254_pairing_final_rep_def:
  bn254_pairing_final_rep t a <=>
    ?x. fp12_rep bn254_p t x /\ bn254_pairing_final x=a
End

Theorem bn254_pairing_final_rep_exact:
  fp12_rep bn254_p t x ==>
  bn254_pairing_final_rep t (bn254_pairing_final x)
Proof
  metis_tac[bn254_pairing_final_rep_def]
QED
Theorem bn254_pairing_final_rep_mul:
  bn254_pairing_final_rep t a /\ bn254_pairing_final_rep u b ==>
  bn254_pairing_final_rep (bn254$poly12_mul t u) (bn254_fp12.prod.op a b)
Proof
  REWRITE_TAC[bn254_pairing_final_rep_def] >> rpt strip_tac >>
  metis_tac[fp12_rep_bn254_iff,fp12_rep_bn254_mul,bn254_pairing_final_mult]
QED
Theorem bn254_pairing_final_rep_sqr:
  bn254_pairing_final_rep t a ==>
  bn254_pairing_final_rep (bn254$poly12_sqr t) (bn254_fp12.prod.op a a)
Proof
  REWRITE_TAC[bn254_pairing_final_rep_def] >> rpt strip_tac >>
  metis_tac[fp12_rep_bn254_iff,fp12_rep_bn254_sqr,bn254_pairing_final_mult]
QED
Theorem bn254_pairing_line_factor_final_rep:
  bn254_pairing_finite_rep r P /\ bn254_pairing_finite_rep q Q /\
  bn254_fp12_curve_group.exp P bn254_n=ECInfinity /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt /\
  pairing_vertical bn254_fp12 (bn254_fp12_curve_group.op P Q) Xt
    IN ring_nonzero bn254_fp12 /\
  bn254_fp12.prod.exp
    (pairing_vertical bn254_fp12 (bn254_fp12_curve_group.op P Q) Xt)
    (arithmetic$EXP bn254_p 6)=
    pairing_vertical bn254_fp12 (bn254_fp12_curve_group.op P Q) Xt /\
  pairing_fraction_value bn254_fp12
    (pairing_factor bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) P Q Xt Yt)=SOME w ==>
  bn254_pairing_final_rep (bn254$poly12_linefunc r q (xt,yt))
    (bn254_pairing_final w)
Proof
  metis_tac[bn254_pairing_line_factor_reduced,bn254_pairing_final_rep_def]
QED

Theorem bn254_pairing_base_wire_infinity_iff:
  (bn254_pairing_base_embedding (bn254_wire_point p)=ECInfinity) <=>
  p=(0,0)
Proof
  Cases_on `p` >> rw[bn254_pairing_base_embedding_def,
    bn254_wire_point_def,sw_map_point_def]
QED

Theorem bn254_pairing_twist_wire_infinity_iff:
  (bn254_twist_embedding (bn254_g2_wire_point q)=ECInfinity) <=>
  q=(bn254$f2zero,bn254$f2zero)
Proof
  Cases_on `q` >> rw[bn254_g2_wire_point_def,bn254_twist_embedding_def,
    combinTheory.o_THM,sw_map_point_def,ellipticScalingTheory.sw_scale_point_def]
QED

Theorem bn254_pairing_base_input_finite:
  bn254$validAffine (px,py) /\ (px,py)<>(0,0) ==>
  bn254_pairing_finite_rep
    (bn254$poly12_embed_fq px,bn254$poly12_embed_fq py)
    (bn254_pairing_base_embedding (bn254_wire_point (px,py)))
Proof
  strip_tac >>
  `px<bn254_p /\ py<bn254_p /\
   bn254_wire_point (px,py) IN bn254_g1_group.carrier` by
    metis_tac[bn254_valid_affine,bn254_params] >>
  `bn254_pairing_base_embedding (bn254_wire_point (px,py)) =
   ECAffine (bn254_fp12.sum.exp bn254_fp12.prod.id px)
     (bn254_fp12.sum.exp bn254_fp12.prod.id py)` by
    (mp_tac (Q.INST [`P`|->`bn254_wire_point (px,py)`]
       bn254_pairing_base_embedding_num) >>
     asm_simp_tac std_ss[bn254_wire_point_def,sw_map_point_def]) >>
  metis_tac[bn254_pairing_finite_rep_affine,
    fp12_rep_bn254_embed_fq,bn254_pairing_base_embedding_member]
QED

Theorem bn254_pairing_base_input_finite_iff:
  bn254$validAffine (px,py) ==>
  (bn254_pairing_finite_rep
    (bn254$poly12_embed_fq px,bn254$poly12_embed_fq py)
    (bn254_pairing_base_embedding (bn254_wire_point (px,py))) <=>
   (px,py)<>(0,0))
Proof
  metis_tac[bn254_pairing_base_input_finite,
    bn254_pairing_base_wire_infinity_iff,bn254_pairing_finite_member]
QED

Theorem bn254_pairing_twist_input_finite:
  bn254$validAffineF2 (qx,qy) /\
  (qx,qy)<>(bn254$f2zero,bn254$f2zero) ==>
  bn254_pairing_finite_rep
    (bn254$poly12_twist_x qx,bn254$poly12_twist_y qy)
    (bn254_twist_embedding (bn254_g2_wire_point (qx,qy)))
Proof
  PairCases_on `qx` >> PairCases_on `qy` >> strip_tac >>
  `fp2_rep bn254_p (qx0,qx1) (fp2_of_pair bn254_p (qx0,qx1)) /\
   fp2_rep bn254_p (qy0,qy1) (fp2_of_pair bn254_p (qy0,qy1)) /\
   bn254_g2_wire_point ((qx0,qx1),(qy0,qy1)) IN
     bn254_g2_group.carrier` by
    metis_tac[bn254_g2_valid_affine,bn254_g2_canonical_rep] >>
  `bn254_twist_embedding
     (bn254_g2_wire_point ((qx0,qx1),(qy0,qy1))) =
   ECAffine
     (fp12_of_tuple bn254_p (bn254$poly12_twist_x (qx0,qx1)))
     (fp12_of_tuple bn254_p (bn254$poly12_twist_y (qy0,qy1)))` by
    (asm_simp_tac std_ss[bn254_g2_wire_point_def] >>
     metis_tac[fp12_rep_bn254_twist_point]) >>
  `bn254_twist_embedding
     (bn254_g2_wire_point ((qx0,qx1),(qy0,qy1))) IN
     bn254_fp12_curve_group.carrier` by
    metis_tac[bn254_twist_embedding_group_homo,group_homo_element] >>
  `fp12_rep bn254_p (bn254$poly12_twist_x (qx0,qx1))
     (fp12_of_tuple bn254_p (bn254$poly12_twist_x (qx0,qx1))) /\
   fp12_rep bn254_p (bn254$poly12_twist_y (qy0,qy1))
     (fp12_of_tuple bn254_p (bn254$poly12_twist_y (qy0,qy1)))` by
    metis_tac[fp12_rep_bn254_twist_x,fp12_rep_bn254_twist_y,fp12_rep_def] >>
  metis_tac[bn254_pairing_finite_rep_affine]
QED

Theorem bn254_pairing_twist_input_finite_iff:
  bn254$validAffineF2 (qx,qy) ==>
  (bn254_pairing_finite_rep
    (bn254$poly12_twist_x qx,bn254$poly12_twist_y qy)
    (bn254_twist_embedding (bn254_g2_wire_point (qx,qy))) <=>
   (qx,qy)<>(bn254$f2zero,bn254$f2zero))
Proof
  metis_tac[bn254_pairing_twist_input_finite,
    bn254_pairing_twist_wire_infinity_iff,bn254_pairing_finite_member]
QED

Theorem bn254_pairing_base_input_wire:
  bn254$validAffine (px,py) ==>
  bn254_pairing_wire_rep
    (bn254$poly12_embed_fq px,bn254$poly12_embed_fq py)
    (bn254_pairing_base_embedding (bn254_wire_point (px,py)))
Proof
  strip_tac >> Cases_on `(px,py)=(0,0)`
  >- (fs[bn254_wire_point_def,bn254_pairing_base_embedding_infinity,
         bn254_pairing_wire_rep_def] >>
      EVAL_TAC) >>
  metis_tac[bn254_pairing_base_input_finite,bn254_pairing_finite_wire]
QED

Theorem bn254_pairing_twist_input_wire:
  bn254$validAffineF2 (qx,qy) ==>
  bn254_pairing_wire_rep
    (bn254$poly12_twist_x qx,bn254$poly12_twist_y qy)
    (bn254_twist_embedding (bn254_g2_wire_point (qx,qy)))
Proof
  strip_tac >> Cases_on `(qx,qy)=(bn254$f2zero,bn254$f2zero)`
  >- (fs[bn254_g2_wire_point_def,fp12_bn254_twist_infinity,
         bn254_pairing_wire_rep_def,bn254Theory.f2zero_def]) >>
  metis_tac[bn254_pairing_twist_input_finite,bn254_pairing_finite_wire]
QED

Theorem bn254_pairing_frobenius_finite:
  bn254_pairing_finite_rep (tx,ty) Q ==>
  bn254_pairing_finite_rep
    (bn254$poly12_frobenius_p1 tx,bn254$poly12_frobenius_p1 ty)
    (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p) Q)
Proof
  Cases_on `Q` >> simp_tac std_ss[bn254_pairing_finite_rep_def] >>
  rpt strip_tac >>
  `sw_map_point (\z. bn254_fp12.prod.exp z bn254_p) (ECAffine U V)
    IN bn254_fp12_curve_group.carrier` by
    metis_tac[bn254_pairing_frobenius_group_homo,group_homo_element] >>
  fs[sw_map_point_def,bn254_pairing_finite_rep_affine] >>
  metis_tac[fp12_rep_bn254_frobenius_p1]
QED

Theorem bn254_pairing_neg_finite:
  bn254_pairing_finite_rep (tx,ty) Q ==>
  bn254_pairing_finite_rep (tx,bn254$poly12_sub bn254$poly12_zero ty)
    (sw_neg bn254_fp12 Q)
Proof
  Cases_on `Q` >> simp_tac std_ss[bn254_pairing_finite_rep_def] >>
  rpt strip_tac >>
  `sw_neg bn254_fp12 (ECAffine U V) IN bn254_fp12_curve_group.carrier` by
    metis_tac[sw_group_inv,group_inv_element,
      bn254_fp12_curve,bn254_fp12_curve_group_def,sw_group_carrier,
      short_weierstrass_group] >>
  fs[sw_neg_def,bn254_pairing_finite_rep_affine] >>
  metis_tac[fp12_bn_neg]
QED

Theorem bn254_pairing_frobenius_second_finite:
  bn254_pairing_finite_rep (tx,ty) Q ==>
  bn254_pairing_finite_rep
    (bn254$poly12_frobenius_p2 tx,bn254$poly12_frobenius_p2 ty)
    (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2)) Q)
Proof
  Cases_on `Q` >> simp_tac std_ss[bn254_pairing_finite_rep_def] >>
  rpt strip_tac >>
  `sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2)) (ECAffine U V)
    IN bn254_fp12_curve_group.carrier` by
    metis_tac[bn254_pairing_frobenius_power_group_homo,group_homo_element] >>
  fs[sw_map_point_def,bn254_pairing_finite_rep_affine] >>
  metis_tac[fp12_rep_bn254_frobenius_p2]
QED

Theorem bn254_pairing_miller_q2_finite:
  bn254_pairing_finite_rep (tx,ty) Q ==>
  bn254_pairing_finite_rep
    (bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p1 tx),
     bn254$poly12_sub bn254$poly12_zero
       (bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p1 ty)))
    (sw_neg bn254_fp12
      (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2)) Q))
Proof
  REWRITE_TAC[GSYM bn254Theory.poly12_frobenius_p2_def] >>
  metis_tac[bn254_pairing_neg_finite,bn254_pairing_frobenius_second_finite]
QED

Theorem bn254_pairing_correction_torsion:
  Q IN bn254_g2_subgroup.carrier ==>
  bn254_fp12_curve_group.exp
    (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
      (bn254_twist_embedding Q)) bn254_n=ECInfinity /\
  bn254_fp12_curve_group.exp
    (sw_neg bn254_fp12
      (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
        (bn254_twist_embedding Q))) bn254_n=ECInfinity /\
  bn254_fp12_curve_group.exp
    (bn254_fp12_curve_group.op
      (bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254$ate_loop_count)
      (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
        (bn254_twist_embedding Q))) bn254_n=ECInfinity
Proof
  strip_tac >>
  `Group bn254_fp12_curve_group /\ bn254_fp12_curve_group.id=ECInfinity` by
    simp[bn254_fp12_curve_group_def,short_weierstrass_group,bn254_fp12_curve,
      sw_group_id] >>
  `bn254_twist_embedding Q IN bn254_fp12_curve_group.carrier /\
   bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254_n=ECInfinity` by
    metis_tac[bn254_pairing_twist_source_torsion] >>
  `sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
      (bn254_twist_embedding Q) =
   bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254_p /\
   sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
      (bn254_twist_embedding Q) =
   bn254_fp12_curve_group.exp (bn254_twist_embedding Q) (bn254_p ** 2)` by
    metis_tac[bn254_embedded_frobenius_scalar,bn254_embedded_frobenius_iterates] >>
  `bn254_fp12_curve_group.exp (bn254_twist_embedding Q) (bn254_p ** 2)
     IN bn254_fp12_curve_group.carrier` by metis_tac[group_exp_element] >>
  `sw_neg bn254_fp12
      (bn254_fp12_curve_group.exp (bn254_twist_embedding Q) (bn254_p ** 2)) =
   bn254_fp12_curve_group.inv
      (bn254_fp12_curve_group.exp (bn254_twist_embedding Q) (bn254_p ** 2))` by
    metis_tac[sw_group_inv,bn254_fp12_curve,bn254_fp12_curve_group_def,
      sw_group_carrier] >>
  `bn254_fp12_curve_group.op
      (bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254$ate_loop_count)
      (bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254_p) =
   bn254_fp12_curve_group.exp (bn254_twist_embedding Q)
      (bn254$ate_loop_count+bn254_p)` by metis_tac[group_exp_add] >>
  asm_rewrite_tac[] >>
  metis_tac[bn254_pairing_exp_annihilated,group_inv_exp,group_inv_id]
QED

Theorem bn254_pairing_correction_inputs:
  bn254$validAffineF2 (qx,qy) /\
  (qx,qy)<>(bn254$f2zero,bn254$f2zero) ==>
  bn254_pairing_finite_rep
    (bn254$poly12_frobenius_p1 (bn254$poly12_twist_x qx),
     bn254$poly12_frobenius_p1 (bn254$poly12_twist_y qy))
    (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
      (bn254_twist_embedding (bn254_g2_wire_point (qx,qy)))) /\
  bn254_pairing_finite_rep
    (bn254$poly12_frobenius_p1
       (bn254$poly12_frobenius_p1 (bn254$poly12_twist_x qx)),
     bn254$poly12_sub bn254$poly12_zero
       (bn254$poly12_frobenius_p1
         (bn254$poly12_frobenius_p1 (bn254$poly12_twist_y qy))))
    (sw_neg bn254_fp12
      (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
        (bn254_twist_embedding (bn254_g2_wire_point (qx,qy)))))
Proof
  metis_tac[bn254_pairing_twist_input_finite,
    bn254_pairing_frobenius_finite,bn254_pairing_miller_q2_finite]
QED

Theorem bn254_pairing_first_correction_point:
  Q IN bn254_g2_subgroup.carrier /\ Q<>ECInfinity /\
  bn254_pairing_finite_rep (tx,ty) (bn254_twist_embedding Q) /\
  bn254_pairing_finite_rep r
    (bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254$ate_loop_count) ==>
  bn254_pairing_finite_rep
    (bn254$poly12_point_add r
      (bn254$poly12_frobenius_p1 tx,bn254$poly12_frobenius_p1 ty))
    (bn254_fp12_curve_group.op
      (bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254$ate_loop_count)
      (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
        (bn254_twist_embedding Q)))
Proof
  metis_tac[bn254_pairing_frobenius_finite,
    bn254_pairing_finite_torsion_add,bn254_pairing_correction_nonzero,
    bn254_pairing_twist_source_torsion,bn254_pairing_exp_annihilated]
QED

Theorem bn254_pairing_miller_first_correction_point:
  Q IN bn254_g2_subgroup.carrier /\ Q<>ECInfinity /\
  bn254_pairing_finite_rep (tx,ty) (bn254_twist_embedding Q) ==>
  bn254_pairing_finite_rep
    (bn254$poly12_point_add
      (FST (bn254$poly12_miller_iter (tx,ty) (tx,ty) f p bn254$ate_loop_count 63))
      (bn254$poly12_frobenius_p1 tx,bn254$poly12_frobenius_p1 ty))
    (bn254_fp12_curve_group.op
      (bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254$ate_loop_count)
      (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
        (bn254_twist_embedding Q)))
Proof
  metis_tac[bn254_pairing_first_correction_point,
    bn254_pairing_miller_iter_initial_point,bn254_pairing_twist_source_torsion]
QED

(* The second correction only evaluates a line from finite R1 and -Phi^2 Q.
   No finiteness assumption is imposed on their sum R2. *)

(* Geometric Miller domains collect source closure, factor regularity and
   the fixed nonzero vertical denominators needed for final-image steps. *)
Theorem bn254_pairing_model_curve:
  ShortWeierstrassCurve bn254_fp12 bn254_fp12.sum.id
    (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
Proof
  simp[bn254_pairing_helper_zero,bn254_pairing_prime_coefficients,bn254_fp12_curve]
QED
Theorem bn254_pairing_model_group:
  sw_group bn254_fp12 bn254_fp12.sum.id
    (bn254_fp12.sum.exp bn254_fp12.prod.id 3)=bn254_fp12_curve_group
Proof
  simp[bn254_fp12_curve_group_def,bn254_pairing_helper_zero,bn254_pairing_prime_coefficients]
QED
Definition bn254_pairing_miller_domain_def:
  bn254_pairing_miller_domain src Q Xt Yt <=>
  ECInfinity IN src /\ Q IN src /\
  (!U. U IN src ==> sw_on_curve bn254_fp12 bn254_fp12.sum.id
    (bn254_fp12.sum.exp bn254_fp12.prod.id 3) U) /\
  (!U V. U IN src /\ V IN src ==>
    sw_add bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) U V IN src) /\
  sw_on_curve bn254_fp12 bn254_fp12.sum.id
    (bn254_fp12.sum.exp bn254_fp12.prod.id 3) (ECAffine Xt Yt) /\
  (!U V. U IN src /\ V IN src ==>
    pairing_fraction_regular bn254_fp12
      (pairing_factor bn254_fp12 bn254_fp12.sum.id
        (bn254_fp12.sum.exp bn254_fp12.prod.id 3) U V Xt Yt)) /\
  (!U. U IN src ==>
    pairing_vertical bn254_fp12 U Xt IN ring_nonzero bn254_fp12 /\
    bn254_fp12.prod.exp (pairing_vertical bn254_fp12 U Xt)
      (arithmetic$EXP bn254_p 6)=pairing_vertical bn254_fp12 U Xt)
End

Theorem bn254_pairing_domain_scalar:
  bn254_pairing_miller_domain src Q Xt Yt ==>
  bn254_fp12_curve_group.exp Q n IN src
Proof
  metis_tac[pairing_closed_source_scalar,bn254_pairing_miller_domain_def,
    bn254_pairing_model_group]
QED
Theorem bn254_pairing_domain_fraction_regular:
  bn254_pairing_miller_domain src Q Xt Yt ==>
  pairing_fraction_regular bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q n Xt Yt)
Proof
  metis_tac[pairing_closed_source_miller_regular,pairing_miller_fraction_regular,
    bn254_pairing_miller_domain_def,bn254_pairing_helper_field]
QED
Theorem bn254_pairing_domain_value:
  bn254_pairing_miller_domain src Q Xt Yt ==>
  ?u. pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q n Xt Yt)=SOME u /\
    u IN ring_nonzero bn254_fp12
Proof
  REWRITE_TAC[bn254_pairing_miller_domain_def] >> rpt strip_tac >>
  mp_tac (Q.ISPECL
    [`bn254_fp12`,`bn254_fp12.sum.id`,
     `bn254_fp12.sum.exp bn254_fp12.prod.id 3`,`Q:num list sw_point`,
     `src:num list sw_point->bool`,`Xt:num list`,`Yt:num list`]
    (Q.GENL [`r`,`a`,`b`,`P`,`src`,`x`,`y`]
      pairing_closed_source_miller_value)) >>
  ASM_REWRITE_TAC[bn254_pairing_helper_field] >>
  disch_then (qspec_then `n:num` ACCEPT_TAC)
QED
Theorem bn254_pairing_domain_value_nonzero:
  bn254_pairing_miller_domain src Q Xt Yt /\
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q n Xt Yt)=SOME u ==>
  u IN ring_nonzero bn254_fp12
Proof
  metis_tac[bn254_pairing_domain_value,optionTheory.SOME_11]
QED
Theorem bn254_pairing_domain_factor_value:
  bn254_pairing_miller_domain src Q Xt Yt /\ U IN src /\ V IN src ==>
  ?w. pairing_fraction_value bn254_fp12
    (pairing_factor bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) U V Xt Yt)=SOME w /\
    w IN ring_nonzero bn254_fp12
Proof
  REWRITE_TAC[bn254_pairing_miller_domain_def] >> rpt strip_tac >>
  metis_tac[pairing_fraction_regular_value,bn254_pairing_helper_field]
QED
Theorem bn254_pairing_domain_double_value:
  bn254_pairing_miller_domain src Q Xt Yt /\
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q n Xt Yt)=SOME u /\
  pairing_fraction_value bn254_fp12
    (pairing_factor bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
      (bn254_fp12_curve_group.exp Q n)
      (bn254_fp12_curve_group.exp Q n) Xt Yt)=SOME w ==>
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q (2*n) Xt Yt)=
  SOME (bn254_fp12.prod.op (bn254_fp12.prod.op u u) w)
Proof
  strip_tac >> fs[bn254_pairing_miller_domain_def] >>
  `(2:num)*n=n+n` by decide_tac >>
  mp_tac (Q.ISPECL
    [`bn254_fp12`,`bn254_fp12.sum.id`,
     `bn254_fp12.sum.exp bn254_fp12.prod.id 3`,`Q:num list sw_point`,
     `src:num list sw_point->bool`,`Xt:num list`,`Yt:num list`]
    (Q.GENL [`r`,`a`,`b`,`P`,`src`,`x`,`y`]
      pairing_miller_fraction_double)) >>
  ASM_SIMP_TAC (srw_ss()) [bn254_pairing_model_curve] >>
  disch_then (qspecl_then [`n:num`,`u:num list`,`w:num list`] mp_tac) >>
  ASM_REWRITE_TAC[bn254_pairing_model_group]
QED
Theorem bn254_pairing_domain_step_value:
  bn254_pairing_miller_domain src Q Xt Yt /\
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q n Xt Yt)=SOME u /\
  pairing_fraction_value bn254_fp12
    (pairing_factor bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
      (bn254_fp12_curve_group.exp Q n) Q Xt Yt)=SOME w ==>
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q (n+1) Xt Yt)=
  SOME (bn254_fp12.prod.op u w)
Proof
  strip_tac >>
  `pairing_fraction_regular bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q n Xt Yt)` by
    metis_tac[bn254_pairing_domain_fraction_regular] >>
  `bn254_fp12_curve_group.exp Q n IN src` by
    metis_tac[bn254_pairing_domain_scalar] >>
  `pairing_fraction_regular bn254_fp12
    (pairing_factor bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
      (bn254_fp12_curve_group.exp Q n) Q Xt Yt)` by
   (fs[bn254_pairing_miller_domain_def] >> metis_tac[]) >>
  `n+1=SUC n` by decide_tac >>
  mp_tac (Q.ISPECL
    [`bn254_fp12`,`bn254_fp12.sum.id`,
     `bn254_fp12.sum.exp bn254_fp12.prod.id 3`,`Q:num list sw_point`,
     `n:num`,`Xt:num list`,`Yt:num list`,`u:num list`,`w:num list`]
    (Q.GENL [`r`,`a`,`b`,`P`,`n`,`x`,`y`,`u`,`v`]
      pairing_miller_fraction_step_value)) >>
  ASM_REWRITE_TAC[bn254_pairing_helper_field,bn254_pairing_model_group]
QED

Theorem bn254_pairing_domain_generator:
  bn254_pairing_miller_domain src Q Xt Yt ==>
  Q IN bn254_fp12_curve_group.carrier
Proof
  fs[bn254_pairing_miller_domain_def] >>
  metis_tac[bn254_pairing_model_group,sw_group_carrier,sw_points_member]
QED
Theorem bn254_pairing_domain_value_carrier:
  bn254_pairing_miller_domain src Q Xt Yt /\
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q m Xt Yt)=SOME u ==>
  u IN bn254_fp12.carrier
Proof
  metis_tac[bn254_pairing_domain_value_nonzero,field_nonzero_eq,bn254_pairing_helper_field]
QED
Theorem bn254_pairing_miller_double_cell:
  bn254_pairing_miller_domain src Q Xt Yt /\
  bn254_fp12_curve_group.exp Q bn254_n=ECInfinity /\
  bn254_pairing_finite_rep r (bn254_fp12_curve_group.exp Q m) /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt /\
  bn254_pairing_final_rep f (bn254_pairing_final u) /\
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q m Xt Yt)=SOME u ==>
  ?v. pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q (2*m) Xt Yt)=SOME v /\
    bn254_pairing_final_rep
      (bn254$poly12_mul (bn254$poly12_sqr f)
        (bn254$poly12_linefunc r r (xt,yt))) (bn254_pairing_final v) /\
    bn254_pairing_finite_rep (bn254$poly12_double r)
      (bn254_fp12_curve_group.exp Q (2*m))
Proof
  strip_tac >>
  `Q IN bn254_fp12_curve_group.carrier` by
    metis_tac[bn254_pairing_domain_generator] >>
  `bn254_fp12_curve_group.exp Q m IN src /\
   bn254_fp12_curve_group.exp Q (2*m) IN src` by
    metis_tac[bn254_pairing_domain_scalar] >>
  `bn254_fp12_curve_group.exp
    (bn254_fp12_curve_group.exp Q m) bn254_n=ECInfinity` by
    metis_tac[bn254_pairing_exp_annihilated] >>
  `bn254_fp12_curve_group.exp (bn254_fp12_curve_group.exp Q m) 2=
    bn254_fp12_curve_group.exp Q (2*m)` by
    metis_tac[group_exp_mult,MULT_COMM,bn254_pairing_helper_group] >>
  `bn254_fp12_curve_group.op
    (bn254_fp12_curve_group.exp Q m) (bn254_fp12_curve_group.exp Q m)=
    bn254_fp12_curve_group.exp Q (2*m)` by
    metis_tac[bn254_pairing_exp_two,bn254_pairing_finite_member] >>
  `bn254_pairing_finite_rep (bn254$poly12_double r)
    (bn254_fp12_curve_group.exp Q (2*m))` by
    metis_tac[bn254_pairing_finite_torsion_double] >>
  `?w. pairing_fraction_value bn254_fp12
    (pairing_factor bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
      (bn254_fp12_curve_group.exp Q m)
      (bn254_fp12_curve_group.exp Q m) Xt Yt)=SOME w /\
    w IN ring_nonzero bn254_fp12` by
    metis_tac[bn254_pairing_domain_factor_value] >>
  `pairing_vertical bn254_fp12
    (bn254_fp12_curve_group.op
      (bn254_fp12_curve_group.exp Q m) (bn254_fp12_curve_group.exp Q m)) Xt
      IN ring_nonzero bn254_fp12 /\
   bn254_fp12.prod.exp
    (pairing_vertical bn254_fp12
      (bn254_fp12_curve_group.op
        (bn254_fp12_curve_group.exp Q m) (bn254_fp12_curve_group.exp Q m)) Xt)
      (arithmetic$EXP bn254_p 6)=
    pairing_vertical bn254_fp12
      (bn254_fp12_curve_group.op
        (bn254_fp12_curve_group.exp Q m) (bn254_fp12_curve_group.exp Q m)) Xt` by
   (fs[bn254_pairing_miller_domain_def] >> metis_tac[]) >>
  `bn254_pairing_final_rep (bn254$poly12_linefunc r r (xt,yt))
    (bn254_pairing_final w)` by
    metis_tac[bn254_pairing_line_factor_final_rep] >>
  `u IN bn254_fp12.carrier /\ w IN bn254_fp12.carrier` by
    metis_tac[bn254_pairing_domain_value_carrier,field_nonzero_eq,bn254_pairing_helper_field] >>
  qexists_tac `bn254_fp12.prod.op (bn254_fp12.prod.op u u) w` >>
  conj_tac >- metis_tac[bn254_pairing_domain_double_value] >>
  conj_tac >-
   (`bn254_pairing_final (bn254_fp12.prod.op (bn254_fp12.prod.op u u) w)=
     bn254_fp12.prod.op
       (bn254_fp12.prod.op (bn254_pairing_final u) (bn254_pairing_final u))
       (bn254_pairing_final w)` by
      ASM_SIMP_TAC std_ss[bn254_pairing_final_mult,field_mult_element,bn254_pairing_helper_field] >>
    metis_tac[bn254_pairing_final_rep_sqr,bn254_pairing_final_rep_mul]) >>
  asm_rewrite_tac[]
QED

Theorem bn254_pairing_miller_add_cell:
  bn254_pairing_miller_domain src Q Xt Yt /\
  bn254_fp12_curve_group.exp Q bn254_n=ECInfinity /\
  bn254_pairing_finite_rep r (bn254_fp12_curve_group.exp Q m) /\
  bn254_pairing_finite_rep q Q /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt /\
  bn254_pairing_final_rep f (bn254_pairing_final u) /\
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q m Xt Yt)=SOME u ==>
  ?v. pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q (m+1) Xt Yt)=SOME v /\
    bn254_pairing_final_rep
      (bn254$poly12_mul f (bn254$poly12_linefunc r q (xt,yt)))
      (bn254_pairing_final v)
Proof
  strip_tac >>
  `Q IN bn254_fp12_curve_group.carrier` by
    metis_tac[bn254_pairing_domain_generator] >>
  `bn254_fp12_curve_group.exp Q m IN src /\ Q IN src /\
   bn254_fp12_curve_group.exp Q (m+1) IN src` by
   (fs[bn254_pairing_miller_domain_def] >>
    metis_tac[pairing_closed_source_scalar,bn254_pairing_model_group]) >>
  `bn254_fp12_curve_group.exp
    (bn254_fp12_curve_group.exp Q m) bn254_n=ECInfinity` by
    metis_tac[bn254_pairing_exp_annihilated] >>
  `bn254_fp12_curve_group.op (bn254_fp12_curve_group.exp Q m) Q=
    bn254_fp12_curve_group.exp Q (m+1)` by
    metis_tac[group_exp_add,group_exp_1,bn254_pairing_helper_group] >>
  `?w. pairing_fraction_value bn254_fp12
    (pairing_factor bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
      (bn254_fp12_curve_group.exp Q m) Q Xt Yt)=SOME w /\
    w IN ring_nonzero bn254_fp12` by
    metis_tac[bn254_pairing_domain_factor_value] >>
  `pairing_vertical bn254_fp12
    (bn254_fp12_curve_group.op (bn254_fp12_curve_group.exp Q m) Q) Xt
      IN ring_nonzero bn254_fp12 /\
   bn254_fp12.prod.exp
    (pairing_vertical bn254_fp12
      (bn254_fp12_curve_group.op (bn254_fp12_curve_group.exp Q m) Q) Xt)
      (arithmetic$EXP bn254_p 6)=
    pairing_vertical bn254_fp12
      (bn254_fp12_curve_group.op (bn254_fp12_curve_group.exp Q m) Q) Xt` by
   (fs[bn254_pairing_miller_domain_def] >> metis_tac[]) >>
  `bn254_pairing_final_rep (bn254$poly12_linefunc r q (xt,yt))
    (bn254_pairing_final w)` by
    metis_tac[bn254_pairing_line_factor_final_rep] >>
  `u IN bn254_fp12.carrier /\ w IN bn254_fp12.carrier` by
    metis_tac[bn254_pairing_domain_value_carrier,field_nonzero_eq,bn254_pairing_helper_field] >>
  qexists_tac `bn254_fp12.prod.op u w` >>
  conj_tac >- metis_tac[bn254_pairing_domain_step_value] >>
  `bn254_pairing_final (bn254_fp12.prod.op u w)=
    bn254_fp12.prod.op (bn254_pairing_final u) (bn254_pairing_final w)` by
    ASM_SIMP_TAC std_ss[bn254_pairing_final_mult] >>
  metis_tac[bn254_pairing_final_rep_mul]
QED

Theorem bn254_pairing_miller_binary_cell:
  bn254_pairing_miller_domain src Q Xt Yt /\
  bn254_fp12_curve_group.exp Q bn254_n=ECInfinity /\
  bn254_pairing_finite_rep q Q /\
  bn254_pairing_finite_rep r (bn254_fp12_curve_group.exp Q m) /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt /\
  bn254_pairing_final_rep f (bn254_pairing_final u) /\
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q m Xt Yt)=SOME u /\
  0<m /\ 2*m+1<bn254_n ==>
  ?v. pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
      Q (2*m+(if b then 1 else 0)) Xt Yt)=SOME v /\
    bn254_pairing_final_rep
     (if b then
        bn254$poly12_mul
          (bn254$poly12_mul (bn254$poly12_sqr f)
            (bn254$poly12_linefunc r r (xt,yt)))
          (bn254$poly12_linefunc (bn254$poly12_double r) q (xt,yt))
      else bn254$poly12_mul (bn254$poly12_sqr f)
        (bn254$poly12_linefunc r r (xt,yt)))
      (bn254_pairing_final v) /\
    bn254_pairing_finite_rep
      (if b then bn254$poly12_point_add (bn254$poly12_double r) q
       else bn254$poly12_double r)
      (bn254_fp12_curve_group.exp Q (2*m+(if b then 1 else 0)))
Proof
  strip_tac >>
  mp_tac bn254_pairing_miller_double_cell >> ASM_REWRITE_TAC[] >>
  disch_then (qx_choose_then `ud` strip_assume_tac) >>
  mp_tac (Q.INST
    [`m`|->`2*m`,`r`|->`bn254$poly12_double r`,`u`|->`ud`,
     `f`|->`bn254$poly12_mul (bn254$poly12_sqr f)
       (bn254$poly12_linefunc r r (xt,yt))`]
    bn254_pairing_miller_add_cell) >>
  ASM_REWRITE_TAC[] >> disch_then (qx_choose_then `va` strip_assume_tac) >>
  mp_tac bn254_pairing_point_step >> ASM_REWRITE_TAC[] >> strip_tac >>
  Cases_on `b` >> ASM_SIMP_TAC std_ss[ADD_0] >> metis_tac[]
QED
(* Binary-cell composition and the descending-prefix invariant follow the
   executable bit order, carrying both the point and final-image value. *)
Theorem bn254_pairing_miller_prefix_cell:
  bn254_pairing_miller_domain src Q Xt Yt /\
  bn254_fp12_curve_group.exp Q bn254_n=ECInfinity /\
  bn254_pairing_finite_rep q Q /\ i<64 /\
  bn254_pairing_finite_rep r
    (bn254_fp12_curve_group.exp Q (bn254$ate_loop_count DIV (2 ** SUC i))) /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt /\
  bn254_pairing_final_rep f (bn254_pairing_final u) /\
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q
      (bn254$ate_loop_count DIV (2 ** SUC i)) Xt Yt)=SOME u ==>
  ?v. pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
      Q (bn254$ate_loop_count DIV (2 ** i)) Xt Yt)=SOME v /\
    bn254_pairing_final_rep
     (if ODD (bn254$ate_loop_count DIV (2 ** i)) then
        bn254$poly12_mul
          (bn254$poly12_mul (bn254$poly12_sqr f)
            (bn254$poly12_linefunc r r (xt,yt)))
          (bn254$poly12_linefunc (bn254$poly12_double r) q (xt,yt))
      else bn254$poly12_mul (bn254$poly12_sqr f)
        (bn254$poly12_linefunc r r (xt,yt)))
      (bn254_pairing_final v) /\
    bn254_pairing_finite_rep
      (if ODD (bn254$ate_loop_count DIV (2 ** i)) then
         bn254$poly12_point_add (bn254$poly12_double r) q
       else bn254$poly12_double r)
      (bn254_fp12_curve_group.exp Q (bn254$ate_loop_count DIV (2 ** i)))
Proof
  strip_tac >> mp_tac (Q.SPEC `i:num` bn254_pairing_prefix_step) >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  mp_tac (Q.INST
    [`m`|->`bn254$ate_loop_count DIV (2 ** SUC i)`,
     `b`|->`ODD (bn254$ate_loop_count DIV (2 ** i))`]
    bn254_pairing_miller_binary_cell) >>
  ASM_REWRITE_TAC[]
QED

Theorem bn254_pairing_miller_iter_value:
  !i r q f xt yt Q src Xt Yt u.
  i<64 /\ bn254_pairing_miller_domain src Q Xt Yt /\
  bn254_fp12_curve_group.exp Q bn254_n=ECInfinity /\
  bn254_pairing_finite_rep q Q /\
  bn254_pairing_finite_rep r
    (bn254_fp12_curve_group.exp Q (bn254$ate_loop_count DIV (2 ** SUC i))) /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt /\
  bn254_pairing_final_rep f (bn254_pairing_final u) /\
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q
      (bn254$ate_loop_count DIV (2 ** SUC i)) Xt Yt)=SOME u ==>
  ?v. pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q bn254$ate_loop_count Xt Yt)=
      SOME v /\
    bn254_pairing_final_rep
      (SND (bn254$poly12_miller_iter r q f (xt,yt) bn254$ate_loop_count i))
      (bn254_pairing_final v)
Proof
  Induct >-
   (rpt gen_tac >> strip_tac >>
    mp_tac (Q.INST [`i`|->`0:num`] bn254_pairing_miller_prefix_cell) >>
    ASM_REWRITE_TAC[DECIDE ``(0:num)<64``] >>
    disch_then (qx_choose_then `vs` strip_assume_tac) >>
    qexists_tac `vs` >> Cases_on `ODD bn254$ate_loop_count` >> fs[] >>
    ONCE_REWRITE_TAC[bn254Theory.poly12_miller_iter_def] >>
    ASM_SIMP_TAC (srw_ss()) [LET_THM]) >>
  rpt gen_tac >> strip_tac >> `i<64` by decide_tac >>
  mp_tac (Q.INST [`i`|->`SUC i`] bn254_pairing_miller_prefix_cell) >>
  ASM_REWRITE_TAC[] >>
  disch_then (qx_choose_then `vs` strip_assume_tac) >>
  Cases_on `ODD (bn254$ate_loop_count DIV (2 ** SUC i))` >> fs[] >>
  ONCE_REWRITE_TAC[bn254Theory.poly12_miller_iter_def] >>
  ASM_SIMP_TAC (srw_ss()) [LET_THM] >> metis_tac[]
QED
Theorem bn254_pairing_miller_one_value:
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q 1 Xt Yt)=
    SOME bn254_fp12.prod.id
Proof
  REWRITE_TAC[numLib.num_CONV ``1:num``,pairing_miller_fraction_def,
    group_exp_0,sw_group_id,pairing_factor_infinity,
    pairing_fraction_mul_def,pairing_fraction_value_def] >>
  simp[bn254_pairing_helper_field,field_mult_lone,field_one_element,field_inv_one]
QED
Theorem bn254_pairing_miller_iter_initial_value:
  bn254_pairing_miller_domain src Q Xt Yt /\
  bn254_fp12_curve_group.exp Q bn254_n=ECInfinity /\
  bn254_pairing_finite_rep q Q /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt ==>
  ?v. pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q bn254$ate_loop_count Xt Yt)=
      SOME v /\
    bn254_pairing_final_rep
      (SND (bn254$poly12_miller_iter q q bn254$poly12_one (xt,yt)
        bn254$ate_loop_count 63)) (bn254_pairing_final v)
Proof
  strip_tac >>
  `bn254$ate_loop_count DIV (2 ** SUC 63)=1` by EVAL_TAC >>
  `bn254_fp12_curve_group.exp Q 1=Q` by
    metis_tac[group_exp_1,bn254_pairing_helper_group,bn254_pairing_finite_member] >>
  `bn254_pairing_final_rep bn254$poly12_one
    (bn254_pairing_final bn254_fp12.prod.id)` by
    metis_tac[bn254_pairing_final_rep_exact,fp12_bn254_identities] >>
  mp_tac (Q.SPECL [`63`,`q`,`q`,`bn254$poly12_one`,`xt`,`yt`,`Q`,`src`,
    `Xt`,`Yt`,`bn254_fp12.prod.id`] bn254_pairing_miller_iter_value) >>
  ASM_SIMP_TAC (srw_ss()) [bn254_pairing_miller_one_value]
QED


(* The independent anti-invariant source and fixed G1 evaluation discharge
   pole-freeness for every source factor, not merely the visited loop states. *)
Definition bn254_pairing_anti_source_def:
  bn254_pairing_anti_source = pairing_antifixed_source bn254_fp12
    bn254_fp12.sum.id (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
    (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6))
End

Theorem bn254_pairing_sixth_endo_params:
  FieldHomo (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6))
    bn254_fp12 bn254_fp12 /\
  bn254_fp12.prod.exp bn254_fp12.sum.id (arithmetic$EXP bn254_p 6)=
    bn254_fp12.sum.id /\
  bn254_fp12.prod.exp (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
    (arithmetic$EXP bn254_p 6)=bn254_fp12.sum.exp bn254_fp12.prod.id 3
Proof
  ASSUME_TAC (Q.INST [`k`|->`6:num`]
    bn254_pairing_frobenius_power_field_homo) >>
  ASM_REWRITE_TAC[] >> conj_tac >-
   (mp_tac (Q.ISPECL [`bn254_fp12`,`bn254_fp12`,
     `\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6)`]
      field_homo_zero) >>
    ASM_SIMP_TAC std_ss [bn254_pairing_helper_field]) >>
  mp_tac (Q.ISPECL [`bn254_fp12`,`bn254_fp12`,
    `\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6)`]
     field_homo_num) >>
  ASM_SIMP_TAC std_ss [bn254_pairing_helper_field] >>
  disch_then (qspec_then `3:num` ACCEPT_TAC)
QED
Theorem bn254_pairing_anti_source_closed:
  ECInfinity IN bn254_pairing_anti_source /\
  (!U. U IN bn254_pairing_anti_source ==>
    sw_on_curve bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) U) /\
  (!U V. U IN bn254_pairing_anti_source /\ V IN bn254_pairing_anti_source ==>
    sw_add bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) U V IN
        bn254_pairing_anti_source)
Proof
  REWRITE_TAC[bn254_pairing_anti_source_def] >>
  mp_tac (Q.ISPECL [`bn254_fp12`,`bn254_fp12.sum.id`,
    `bn254_fp12.sum.exp bn254_fp12.prod.id 3`,
    `\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6)`]
    (Q.GENL [`r`,`a`,`b`,`h`] pairing_antifixed_source_closed)) >>
  simp[bn254_pairing_model_curve,bn254_pairing_sixth_endo_params,
    sw_points_member]
QED
Theorem bn254_pairing_model_inverse:
  U IN bn254_fp12_curve_group.carrier ==>
  bn254_fp12_curve_group.inv U=sw_neg bn254_fp12 U
Proof
  metis_tac[sw_group_inv,bn254_pairing_model_curve,
    bn254_pairing_model_group,sw_group_carrier]
QED
Theorem bn254_pairing_anti_domain:
  P IN bn254_g1_group.carrier /\ P<>ECInfinity /\
  bn254_pairing_base_embedding P=ECAffine Xt Yt /\
  Q IN bn254_fp12_curve_group.carrier /\
  sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6)) Q=
    sw_neg bn254_fp12 Q ==>
  bn254_pairing_miller_domain bn254_pairing_anti_source Q Xt Yt
Proof
  strip_tac >>
  `sw_on_curve bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) (ECAffine Xt Yt) /\
   bn254_fp12.prod.exp Xt (arithmetic$EXP bn254_p 6)=Xt /\
   bn254_fp12.prod.exp Yt (arithmetic$EXP bn254_p 6)=Yt /\
   Yt<>bn254_fp12.sum.inv Yt` by
   (mp_tac bn254_pairing_evaluation_domain >> ASM_REWRITE_TAC[] >>
    ASM_SIMP_TAC (srw_ss()) [GSYM bn254_pairing_model_group,
      sw_group_carrier,sw_points_member,sw_map_point_def,sw_neg_def] >>
    metis_tac[]) >>
  REWRITE_TAC[bn254_pairing_miller_domain_def] >> rpt conj_tac >| [
    metis_tac[bn254_pairing_anti_source_closed],
    fs[bn254_pairing_anti_source_def,pairing_antifixed_source_def,
      GSYM bn254_pairing_model_group,sw_group_carrier],
    metis_tac[bn254_pairing_anti_source_closed],
    metis_tac[bn254_pairing_anti_source_closed],
    ASM_REWRITE_TAC[],
    mp_tac (Q.ISPECL [`bn254_fp12`,`bn254_fp12.sum.id`,
      `bn254_fp12.sum.exp bn254_fp12.prod.id 3`,
      `\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6)`,
      `Xt:num list`,`Yt:num list`]
      (Q.GENL [`r`,`a`,`b`,`h`,`x`,`y`] pairing_antifixed_source_regular)) >>
    ASM_SIMP_TAC std_ss [bn254_pairing_model_curve,
      bn254_pairing_sixth_endo_params,GSYM bn254_pairing_anti_source_def],
    qx_gen_tac `U` >> strip_tac >>
    `U IN sw_points bn254_fp12 bn254_fp12.sum.id
       (bn254_fp12.sum.exp bn254_fp12.prod.id 3) /\
     sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6)) U=
       sw_neg bn254_fp12 U` by
      fs[bn254_pairing_anti_source_def,pairing_antifixed_source_def] >>
    `Xt IN bn254_fp12.carrier` by fs[sw_on_curve_def] >>
    conj_tac >-
     (mp_tac (Q.ISPECL [`bn254_fp12`,`bn254_fp12.sum.id`,
        `bn254_fp12.sum.exp bn254_fp12.prod.id 3`,
        `\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6)`,
        `U:num list sw_point`,`Xt:num list`,`Yt:num list`]
        (Q.GENL [`r`,`a`,`b`,`h`,`P`,`x`,`y`]
          pairing_antifixed_vertical_regular)) >>
      ASM_SIMP_TAC std_ss [bn254_pairing_model_curve,
        bn254_pairing_sixth_endo_params]) >>
    mp_tac (Q.ISPECL [`bn254_fp12`,`bn254_fp12.sum.id`,
      `bn254_fp12.sum.exp bn254_fp12.prod.id 3`,
      `\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6)`,
      `U:num list sw_point`,`Xt:num list`]
      (Q.GENL [`r`,`a`,`b`,`h`,`P`,`x`] pairing_antifixed_vertical_fixed)) >>
    ASM_SIMP_TAC std_ss [bn254_pairing_sixth_endo_params,bn254_pairing_helper_field]
  ]
QED
Theorem bn254_pairing_concrete_domain:
  P IN bn254_g1_group.carrier /\ P<>ECInfinity /\
  Q IN bn254_g2_subgroup.carrier /\ Q<>ECInfinity /\
  bn254_pairing_base_embedding P=ECAffine Xt Yt ==>
  bn254_pairing_miller_domain bn254_pairing_anti_source
    (bn254_twist_embedding Q) Xt Yt
Proof
  strip_tac >>
  `bn254_twist_embedding Q IN bn254_fp12_curve_group.carrier /\
   sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6))
     (bn254_twist_embedding Q)=
       bn254_fp12_curve_group.inv (bn254_twist_embedding Q)` by
    metis_tac[bn254_pairing_twist_source_domain] >>
  mp_tac (Q.INST [`Q`|->`bn254_twist_embedding Q`]
    bn254_pairing_anti_domain) >>
  ASM_SIMP_TAC std_ss [bn254_pairing_model_inverse]
QED

Theorem bn254_pairing_anti_source_iff:
  U IN bn254_pairing_anti_source <=>
  U IN bn254_fp12_curve_group.carrier /\
  sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6)) U=
    sw_neg bn254_fp12 U
Proof
  simp[bn254_pairing_anti_source_def,pairing_antifixed_source_def,
    GSYM bn254_pairing_model_group,sw_group_carrier]
QED
Theorem bn254_pairing_anti_source_inverse:
  U IN bn254_pairing_anti_source ==>
  sw_neg bn254_fp12 U IN bn254_pairing_anti_source
Proof
  strip_tac >>
  `Group bn254_fp12_curve_group` by
    metis_tac[short_weierstrass_group,bn254_pairing_model_curve,
      bn254_pairing_model_group] >>
  `U IN bn254_fp12_curve_group.carrier /\
   sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6)) U=
     sw_neg bn254_fp12 U` by
    fs[bn254_pairing_anti_source_def,pairing_antifixed_source_def,
      GSYM bn254_pairing_model_group,sw_group_carrier] >>
  ASSUME_TAC (Q.INST [`k`|->`6:num`]
    bn254_pairing_frobenius_power_group_homo) >>
  `sw_neg bn254_fp12 U=bn254_fp12_curve_group.inv U` by
    metis_tac[bn254_pairing_model_inverse] >>
  `sw_neg bn254_fp12 U IN bn254_fp12_curve_group.carrier` by
    metis_tac[group_inv_element] >>
  `sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 6))
    (sw_neg bn254_fp12 U)=sw_neg bn254_fp12 (sw_neg bn254_fp12 U)` by
    metis_tac[group_homo_inv,bn254_pairing_model_inverse] >>
  REWRITE_TAC[bn254_pairing_anti_source_iff] >> ASM_REWRITE_TAC[]
QED
Theorem bn254_pairing_correction_source:
  Q IN bn254_g2_subgroup.carrier /\
  bn254_pairing_miller_domain bn254_pairing_anti_source
    (bn254_twist_embedding Q) Xt Yt ==>
  sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
      (bn254_twist_embedding Q) IN bn254_pairing_anti_source /\
  sw_neg bn254_fp12
    (sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 2))
      (bn254_twist_embedding Q)) IN bn254_pairing_anti_source
Proof
  strip_tac >>
  `sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
      (bn254_twist_embedding Q)=
      bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254_p /\
   sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 2))
      (bn254_twist_embedding Q)=
      bn254_fp12_curve_group.exp (bn254_twist_embedding Q)
        (arithmetic$EXP bn254_p 2)` by
    metis_tac[bn254_embedded_frobenius_scalar,bn254_embedded_frobenius_iterates] >>
  metis_tac[bn254_pairing_domain_scalar,bn254_pairing_anti_source_inverse]
QED

Theorem bn254_pairing_model_add:
  bn254_fp12_curve_group.op = sw_add bn254_fp12 bn254_fp12.sum.id
    (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
Proof
  simp[GSYM bn254_pairing_model_group,sw_group_def]
QED
Theorem bn254_pairing_domain_add:
  bn254_pairing_miller_domain src Q Xt Yt /\ U IN src /\ V IN src ==>
  bn254_fp12_curve_group.op U V IN src
Proof
  REWRITE_TAC[bn254_pairing_model_add,bn254_pairing_miller_domain_def] >>
  metis_tac[]
QED
Theorem bn254_pairing_domain_line_cell:
  bn254_pairing_miller_domain src Q Xt Yt /\ U IN src /\ V IN src /\
  bn254_fp12_curve_group.exp U bn254_n=ECInfinity /\
  bn254_pairing_finite_rep r U /\ bn254_pairing_finite_rep q V /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt ==>
  ?w. pairing_fraction_value bn254_fp12
    (pairing_factor bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) U V Xt Yt)=SOME w /\
    w IN ring_nonzero bn254_fp12 /\
    bn254_pairing_final_rep (bn254$poly12_linefunc r q (xt,yt))
      (bn254_pairing_final w)
Proof
  strip_tac >>
  mp_tac bn254_pairing_domain_factor_value >> ASM_REWRITE_TAC[] >>
  disch_then (qx_choose_then `w` strip_assume_tac) >>
  `bn254_fp12_curve_group.op U V IN src` by
    metis_tac[bn254_pairing_domain_add] >>
  `pairing_vertical bn254_fp12 (bn254_fp12_curve_group.op U V) Xt
      IN ring_nonzero bn254_fp12 /\
   bn254_fp12.prod.exp
     (pairing_vertical bn254_fp12 (bn254_fp12_curve_group.op U V) Xt)
     (arithmetic$EXP bn254_p 6)=
       pairing_vertical bn254_fp12 (bn254_fp12_curve_group.op U V) Xt` by
    metis_tac[bn254_pairing_miller_domain_def] >>
  qexists_tac `w` >> ASM_REWRITE_TAC[] >>
  metis_tac[bn254_pairing_line_factor_final_rep]
QED

Theorem bn254_pairing_miller_corrections_value:
  bn254_pairing_miller_domain src Q Xt Yt /\
  bn254_fp12_curve_group.exp Q bn254_n=ECInfinity /\
  U IN src /\ V IN src /\
  bn254_pairing_finite_rep r
    (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) /\
  bn254_pairing_finite_rep q1 U /\ bn254_pairing_finite_rep q2 V /\
  bn254_pairing_finite_rep r1
    (bn254_fp12_curve_group.op
      (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) U) /\
  bn254_fp12_curve_group.exp
    (bn254_fp12_curve_group.op
      (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) U) bn254_n=ECInfinity /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt /\
  bn254_pairing_final_rep f (bn254_pairing_final u) /\
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q bn254$ate_loop_count Xt Yt)=SOME u ==>
  ?w. pairing_fraction_value bn254_fp12
    (pairing_fraction_mul bn254_fp12
      (pairing_fraction_mul bn254_fp12
        (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
          (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q bn254$ate_loop_count Xt Yt)
        (pairing_factor bn254_fp12 bn254_fp12.sum.id
          (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
          (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) U Xt Yt))
      (pairing_factor bn254_fp12 bn254_fp12.sum.id
        (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
        (bn254_fp12_curve_group.op
          (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) U) V Xt Yt))=SOME w /\
    bn254_pairing_final_rep
      (bn254$poly12_mul
        (bn254$poly12_mul f (bn254$poly12_linefunc r q1 (xt,yt)))
        (bn254$poly12_linefunc r1 q2 (xt,yt))) (bn254_pairing_final w)
Proof
  strip_tac >>
  `Q IN bn254_fp12_curve_group.carrier` by
    metis_tac[bn254_pairing_domain_generator] >>
  `bn254_fp12_curve_group.exp
    (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) bn254_n=ECInfinity` by
    metis_tac[bn254_pairing_exp_annihilated] >>
  `bn254_fp12_curve_group.exp Q bn254$ate_loop_count IN src` by
    metis_tac[bn254_pairing_domain_scalar] >>
  `bn254_fp12_curve_group.op
    (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) U IN src` by
    metis_tac[bn254_pairing_domain_add] >>
  mp_tac (Q.INST
    [`U`|->`bn254_fp12_curve_group.exp Q bn254$ate_loop_count`,
     `V`|->`U:num list sw_point`,`q`|->`q1`] bn254_pairing_domain_line_cell) >>
  ASM_REWRITE_TAC[] >> disch_then (qx_choose_then `w1` strip_assume_tac) >>
  mp_tac (Q.INST
    [`U`|->`bn254_fp12_curve_group.op
       (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) U`,
     `r`|->`r1`,`q`|->`q2`] bn254_pairing_domain_line_cell) >>
  ASM_REWRITE_TAC[] >> disch_then (qx_choose_then `w2` strip_assume_tac) >>
  `u IN bn254_fp12.carrier /\ w1 IN bn254_fp12.carrier /\
   w2 IN bn254_fp12.carrier` by
    metis_tac[bn254_pairing_domain_value_carrier,field_nonzero_eq,bn254_pairing_helper_field] >>
  `bn254_pairing_final_rep
      (bn254$poly12_mul f (bn254$poly12_linefunc r q1 (xt,yt)))
      (bn254_pairing_final (bn254_fp12.prod.op u w1))` by
   (ASM_SIMP_TAC std_ss [bn254_pairing_final_mult] >>
    irule bn254_pairing_final_rep_mul >> ASM_REWRITE_TAC[]) >>
  `bn254_fp12.prod.op u w1 IN bn254_fp12.carrier` by
    metis_tac[field_mult_element,bn254_pairing_helper_field] >>
  `bn254_pairing_final_rep
      (bn254$poly12_mul
        (bn254$poly12_mul f (bn254$poly12_linefunc r q1 (xt,yt)))
        (bn254$poly12_linefunc r1 q2 (xt,yt)))
      (bn254_pairing_final
        (bn254_fp12.prod.op (bn254_fp12.prod.op u w1) w2))` by
   (`bn254_pairing_final (bn254_fp12.prod.op (bn254_fp12.prod.op u w1) w2)=
      bn254_fp12.prod.op
        (bn254_pairing_final (bn254_fp12.prod.op u w1))
        (bn254_pairing_final w2)` by
      metis_tac[bn254_pairing_final_mult] >>
    ASM_REWRITE_TAC[] >>
    irule bn254_pairing_final_rep_mul >> ASM_REWRITE_TAC[]) >>
  qexists_tac `bn254_fp12.prod.op (bn254_fp12.prod.op u w1) w2` >>
  ASM_REWRITE_TAC[] >>
  `pairing_fraction_regular bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q bn254$ate_loop_count Xt Yt)` by
    metis_tac[bn254_pairing_domain_fraction_regular] >>
  `pairing_fraction_regular bn254_fp12
      (pairing_factor bn254_fp12 bn254_fp12.sum.id
        (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
        (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) U Xt Yt) /\
   pairing_fraction_regular bn254_fp12
      (pairing_factor bn254_fp12 bn254_fp12.sum.id
        (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
        (bn254_fp12_curve_group.op
          (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) U) V Xt Yt)` by
    metis_tac[bn254_pairing_miller_domain_def] >>
  `pairing_fraction_regular bn254_fp12
    (pairing_fraction_mul bn254_fp12
      (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
        (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q bn254$ate_loop_count Xt Yt)
      (pairing_factor bn254_fp12 bn254_fp12.sum.id
        (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
        (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) U Xt Yt))` by
   (irule pairing_fraction_regular_mul >>
    ASM_REWRITE_TAC[bn254_pairing_helper_field]) >>
  `pairing_fraction_value bn254_fp12
    (pairing_fraction_mul bn254_fp12
      (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
        (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q bn254$ate_loop_count Xt Yt)
      (pairing_factor bn254_fp12 bn254_fp12.sum.id
        (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
        (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) U Xt Yt))=
      SOME (bn254_fp12.prod.op u w1)` by
   (irule pairing_fraction_mul_value >>
    ASM_REWRITE_TAC[bn254_pairing_helper_field]) >>
  irule pairing_fraction_mul_value >>
  ASM_REWRITE_TAC[bn254_pairing_helper_field]
QED

Theorem bn254_pairing_miller_corrections_optimal:
  Q<>ECInfinity /\
  bn254_pairing_miller_domain src Q Xt Yt /\
  bn254_fp12_curve_group.exp Q bn254_n=ECInfinity /\
  (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p) Q) IN src /\ (sw_neg bn254_fp12 (sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 2)) Q)) IN src /\
  bn254_pairing_finite_rep r
    (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) /\
  bn254_pairing_finite_rep q1 (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p) Q) /\ bn254_pairing_finite_rep q2 (sw_neg bn254_fp12 (sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 2)) Q)) /\
  bn254_pairing_finite_rep r1
    (bn254_fp12_curve_group.op
      (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p) Q)) /\
  bn254_fp12_curve_group.exp
    (bn254_fp12_curve_group.op
      (bn254_fp12_curve_group.exp Q bn254$ate_loop_count) (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p) Q)) bn254_n=ECInfinity /\
  fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt /\
  bn254_pairing_final_rep f (bn254_pairing_final u) /\
  pairing_fraction_value bn254_fp12
    (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) Q bn254$ate_loop_count Xt Yt)=SOME u ==>
  ?a. bn254_pairing_final_rep
    (bn254$poly12_mul
      (bn254$poly12_mul f (bn254$poly12_linefunc r q1 (xt,yt)))
      (bn254$poly12_linefunc r1 q2 (xt,yt))) a /\
    bn254_geometric_optimal_ate Q (ECAffine Xt Yt)=SOME a
Proof
  strip_tac >>
  mp_tac (Q.INST [`U`|->`sw_map_point (\z. bn254_fp12.prod.exp z bn254_p) Q`,
    `V`|->`sw_neg bn254_fp12 (sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 2)) Q)`]
    bn254_pairing_miller_corrections_value) >>
  ASM_REWRITE_TAC[] >> disch_then (qx_choose_then `w` strip_assume_tac) >>
  `pairing_fraction_value bn254_fp12
    (bn254_geometric_optimal_miller Q (ECAffine Xt Yt))=SOME w` by
   (ASM_SIMP_TAC std_ss [bn254_geometric_optimal_miller_def,LET_THM,
     bn254_pairing_model_group,GSYM bn254_pairing_model_add,
     GSYM bn254Theory.ate_loop_count_def]) >>
  qexists_tac `bn254_pairing_final w` >>
  ASM_SIMP_TAC (srw_ss()) [bn254_geometric_optimal_ate_def,
    bn254_pairing_final_quotient]
QED

Theorem bn254_pairing_miller_finite_caller:
  P IN bn254_g1_group.carrier /\ P<>ECInfinity /\
  Q IN bn254_g2_subgroup.carrier /\ Q<>ECInfinity /\
  bn254_pairing_finite_rep (xt,yt) (bn254_pairing_base_embedding P) /\
  bn254_pairing_finite_rep (tx,ty) (bn254_twist_embedding Q) ==>
  ?a. bn254_pairing_final_rep
    (let rf=bn254$poly12_miller_iter (tx,ty) (tx,ty) bn254$poly12_one
          (xt,yt) bn254$ate_loop_count 63;
         q1=(bn254$poly12_frobenius_p1 tx,bn254$poly12_frobenius_p1 ty);
         q2=(bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p1 tx),
             bn254$poly12_sub bn254$poly12_zero
               (bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p1 ty)))
     in bn254$poly12_mul
       (bn254$poly12_mul (SND rf)
         (bn254$poly12_linefunc (FST rf) q1 (xt,yt)))
       (bn254$poly12_linefunc (bn254$poly12_point_add (FST rf) q1) q2 (xt,yt))) a /\
    bn254_geometric_optimal_ate (bn254_twist_embedding Q)
      (bn254_pairing_base_embedding P)=SOME a
Proof
  strip_tac >>
  `?Xt Yt. bn254_pairing_base_embedding P=ECAffine Xt Yt /\
    fp12_rep bn254_p xt Xt /\ fp12_rep bn254_p yt Yt` by
    metis_tac[bn254_pairing_finite_rep_def] >>
  `bn254_pairing_miller_domain bn254_pairing_anti_source
    (bn254_twist_embedding Q) Xt Yt` by
    metis_tac[bn254_pairing_concrete_domain] >>
  `bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254_n=ECInfinity /\
   bn254_twist_embedding Q<>ECInfinity` by
    metis_tac[bn254_pairing_twist_source_domain] >>
  mp_tac (Q.INST [`src`|->`bn254_pairing_anti_source`,
    `Q`|->`bn254_twist_embedding Q`,`q`|->`(tx,ty)`]
    bn254_pairing_miller_iter_initial_value) >>
  ASM_REWRITE_TAC[] >> disch_then (qx_choose_then `u` strip_assume_tac) >>
  `bn254_pairing_finite_rep
     (FST (bn254$poly12_miller_iter (tx,ty) (tx,ty) bn254$poly12_one
       (xt,yt) bn254$ate_loop_count 63))
     (bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254$ate_loop_count)` by
    metis_tac[bn254_pairing_miller_iter_initial_point] >>
  `bn254_pairing_finite_rep
     (bn254$poly12_frobenius_p1 tx,bn254$poly12_frobenius_p1 ty)
     (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p) (bn254_twist_embedding Q)) /\
   bn254_pairing_finite_rep
     (bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p1 tx),
      bn254$poly12_sub bn254$poly12_zero
        (bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p1 ty)))
     (sw_neg bn254_fp12
       (sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 2))
         (bn254_twist_embedding Q)))` by
    metis_tac[bn254_pairing_frobenius_finite,bn254_pairing_miller_q2_finite] >>
  `bn254_pairing_finite_rep
     (bn254$poly12_point_add
       (FST (bn254$poly12_miller_iter (tx,ty) (tx,ty) bn254$poly12_one
         (xt,yt) bn254$ate_loop_count 63))
       (bn254$poly12_frobenius_p1 tx,bn254$poly12_frobenius_p1 ty))
     (bn254_fp12_curve_group.op
       (bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254$ate_loop_count)
       (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
         (bn254_twist_embedding Q)))` by
    metis_tac[bn254_pairing_miller_first_correction_point] >>
  `sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
      (bn254_twist_embedding Q) IN bn254_pairing_anti_source /\
   sw_neg bn254_fp12
     (sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p 2))
       (bn254_twist_embedding Q)) IN bn254_pairing_anti_source` by
    metis_tac[bn254_pairing_correction_source] >>
  `bn254_fp12_curve_group.exp
    (bn254_fp12_curve_group.op
      (bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254$ate_loop_count)
      (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
        (bn254_twist_embedding Q))) bn254_n=ECInfinity` by
    metis_tac[bn254_pairing_correction_torsion] >>
  SIMP_TAC std_ss [LET_THM] >>
  mp_tac (Q.INST
    [`src`|->`bn254_pairing_anti_source`,`Q`|->`bn254_twist_embedding Q`,
     `r`|->`FST (bn254$poly12_miller_iter (tx,ty) (tx,ty) bn254$poly12_one
       (xt,yt) bn254$ate_loop_count 63)`,
     `f`|->`SND (bn254$poly12_miller_iter (tx,ty) (tx,ty) bn254$poly12_one
       (xt,yt) bn254$ate_loop_count 63)`,
     `q1`|->`(bn254$poly12_frobenius_p1 tx,bn254$poly12_frobenius_p1 ty)`,
     `q2`|->`(bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p1 tx),
       bn254$poly12_sub bn254$poly12_zero
         (bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p1 ty)))`,
     `r1`|->`bn254$poly12_point_add
       (FST (bn254$poly12_miller_iter (tx,ty) (tx,ty) bn254$poly12_one
         (xt,yt) bn254$ate_loop_count 63))
       (bn254$poly12_frobenius_p1 tx,bn254$poly12_frobenius_p1 ty)`]
    bn254_pairing_miller_corrections_optimal) >>
  ASM_REWRITE_TAC[]
QED

(* Public wire refinement closes the finite-loop argument with the
   executable infinity branches, then identifies the fixed pairing model. *)
Theorem bn254_pairing_final_rep_initial:
  bn254_pairing_final_rep bn254$poly12_one bn254_fp12.prod.id
Proof
  `bn254_pairing_final bn254_fp12.prod.id=bn254_fp12.prod.id` by
    simp[bn254_pairing_final_quotient,field_one_exp,bn254_pairing_helper_field] >>
  metis_tac[bn254_pairing_final_rep_exact,fp12_bn254_identities]
QED
Theorem bn254_pairing_miller_loop_refines:
  bn254$validAffine (px,py) /\ bn254$validAffineF2 (qx,qy) /\
  bn254_g2_wire_point (qx,qy) IN bn254_g2_subgroup.carrier ==>
  ?a. bn254_pairing_final_rep (bn254$miller_loop qx qy (px,py)) a /\
    bn254_geometric_optimal_ate
      (bn254_twist_embedding (bn254_g2_wire_point (qx,qy)))
      (bn254_pairing_base_embedding (bn254_wire_point (px,py)))=SOME a
Proof
  strip_tac >>
  Cases_on `(px,py)=(0,0)` >-
   (qexists_tac `bn254_fp12.prod.id` >>
    fs[bn254Theory.miller_loop_def,bn254_wire_point_def,
      bn254_pairing_base_embedding_infinity,bn254_pairing_final_rep_initial,
      bn254_geometric_optimal_ate_infinity]) >>
  Cases_on `(qx,qy)=(bn254$f2zero,bn254$f2zero)` >-
   (`bn254_twist_embedding (bn254_g2_wire_point (qx,qy))=ECInfinity` by
      metis_tac[bn254_pairing_twist_wire_infinity_iff] >>
    qexists_tac `bn254_fp12.prod.id` >>
    fs[bn254Theory.miller_loop_def,bn254_pairing_final_rep_initial,
      bn254_geometric_optimal_ate_infinity]) >>
  `bn254_wire_point (px,py) IN bn254_g1_group.carrier` by
    metis_tac[bn254_valid_affine,bn254_params] >>
  `bn254_wire_point (px,py)<>ECInfinity /\
   bn254_g2_wire_point (qx,qy)<>ECInfinity` by
    metis_tac[bn254_pairing_base_wire_infinity_iff,
      bn254_pairing_base_infinity_iff,bn254_pairing_twist_wire_infinity_iff,
      bn254_pairing_twist_infinity_iff] >>
  `bn254_pairing_finite_rep
     (bn254$poly12_embed_fq px,bn254$poly12_embed_fq py)
     (bn254_pairing_base_embedding (bn254_wire_point (px,py))) /\
   bn254_pairing_finite_rep
     (bn254$poly12_twist_x qx,bn254$poly12_twist_y qy)
     (bn254_twist_embedding (bn254_g2_wire_point (qx,qy)))` by
    metis_tac[bn254_pairing_base_input_finite,bn254_pairing_twist_input_finite] >>
  `~(qx=bn254$f2zero /\ qy=bn254$f2zero) /\ ~(px=0 /\ py=0)` by fs[] >>
  mp_tac (Q.INST
    [`P`|->`bn254_wire_point (px,py)`,
     `Q`|->`bn254_g2_wire_point (qx,qy)`,
     `xt`|->`bn254$poly12_embed_fq px`,`yt`|->`bn254$poly12_embed_fq py`,
     `tx`|->`bn254$poly12_twist_x qx`,`ty`|->`bn254$poly12_twist_y qy`]
    bn254_pairing_miller_finite_caller) >>
  ASM_SIMP_TAC (srw_ss()) [bn254Theory.miller_loop_def,
    bn254Theory.log_ate_loop_count_def,LET_THM]
QED

Theorem bn254_pairing_miller_math_pair:
  bn254$validAffine (px,py) /\ bn254$validAffineF2 (qx,qy) /\
  bn254_g2_wire_point (qx,qy) IN bn254_g2_subgroup.carrier ==>
  bn254_pairing_final_rep (bn254$miller_loop qx qy (px,py))
    (bn254_math_pair (bn254_g2_wire_point (qx,qy))
      (bn254_wire_point (px,py)))
Proof
  strip_tac >>
  `bn254_wire_point (px,py) IN bn254_g1_group.carrier` by
    metis_tac[bn254_valid_affine,bn254_params] >>
  mp_tac bn254_pairing_miller_loop_refines >> ASM_REWRITE_TAC[] >>
  disch_then (qx_choose_then `a` strip_assume_tac) >>
  `bn254_geometric_optimal_ate
     (bn254_twist_embedding (bn254_g2_wire_point (qx,qy)))
     (bn254_pairing_base_embedding (bn254_wire_point (px,py)))=
     SOME (bn254_math_pair (bn254_g2_wire_point (qx,qy))
       (bn254_wire_point (px,py)))` by
    metis_tac[bn254_math_pair_geometric] >>
  metis_tac[optionTheory.SOME_11]
QED

Theorem bn254_pairing_rep:
  bn254$validAffine (px,py) /\ bn254$validAffineF2 (qx,qy) /\
  bn254_g2_wire_point (qx,qy) IN bn254_g2_subgroup.carrier ==>
  fp12_rep bn254_p (bn254$pairing qx qy (px,py))
    (bn254_math_pair (bn254_g2_wire_point (qx,qy))
      (bn254_wire_point (px,py)))
Proof
  strip_tac >>
  `bn254_pairing_final_rep (bn254$miller_loop qx qy (px,py))
    (bn254_math_pair (bn254_g2_wire_point (qx,qy))
      (bn254_wire_point (px,py)))` by
    metis_tac[bn254_pairing_miller_math_pair] >>
  fs[bn254_pairing_final_rep_def,bn254Theory.pairing_def] >>
  metis_tac[bn254_final_exponentiation_correct]
QED

Theorem bn254_pairing_is_one:
  bn254$validAffine (px,py) /\ bn254$validAffineF2 (qx,qy) /\
  bn254_g2_wire_point (qx,qy) IN bn254_g2_subgroup.carrier ==>
  (bn254$pairing qx qy (px,py) = bn254$poly12_one <=>
   bn254_math_pair (bn254_g2_wire_point (qx,qy))
     (bn254_wire_point (px,py)) = bn254_fp12.prod.id)
Proof
  metis_tac[bn254_pairing_rep,fp12_bn254_identities,
            fp12_rep_unique,fp12_rep_tuple_unique]
QED
