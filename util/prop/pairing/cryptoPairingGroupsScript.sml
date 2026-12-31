(* Independent roots-of-unity target groups and final-power mathematics.
   pairing_target_element characterizes nonzero n-th roots;
   bn254_pairing_target_order and bls12381_pairing_target_order give the
   named target orders. The final_batch_target theorems require every input
   to be a nonzero field element; zero is not a target-group element. *)

Theory cryptoPairingGroups
Ancestors
  pairingDegree12Fields namedPrimes ffSplit ffAdvanced fieldOrder
  polyRoot field ring group monoid arithmetic divides pred_set list
Libs
  certificateComputeLib

(* Independent finite-field mathematics.  These definitions do not refer to
   Miller loops or executable pairings.  Nonzero hypotheses are essential for
   every assertion that final exponentiation lands in the target group.
   Source-curve subgroups and rational-function/divisor machinery are separate. *)
Theorem frobenius_power_homo:
  !r n. Ring r /\ prime (char r) ==>
    RingHomo (\x. r.prod.exp x ((char r) ** n)) r r
Proof
  rw[RingHomo_def, groupTheory.GroupHomo_def, monoidTheory.MonoidHomo_def,
     ring_carriers, ring_exp_element, ring_one_exp,
     ring_mult_exp, ring_freshman_all]
QED

Definition pairing_target_def:
  pairing_target (r:'a ring) n =
    roots_of_unity (r.prod excluding r.sum.id) n
End

Definition pairing_final_exponent_def:
  pairing_final_exponent (r:'a ring) n x =
    r.prod.exp x ((CARD r.carrier - 1) DIV n)
End

Theorem pairing_target_element:
  Field (r:'a ring) ==>
  (x IN (pairing_target r n).carrier <=>
   x IN r.carrier /\ x <> r.sum.id /\ r.prod.exp x n = r.prod.id)
Proof
  simp[pairing_target_def, roots_of_unity_element,
       field_nonzero_mult_property, field_nonzero_eq, CONJ_ASSOC]
QED

Theorem pairing_target_subgroup:
  Field (r:'a ring) ==>
  pairing_target r n <= (r.prod excluding r.sum.id)
Proof
  simp[pairing_target_def, group_uroots_subgroup,
       field_nonzero_mult_is_abelian_group]
QED

Theorem pairing_target_abelian:
  Field (r:'a ring) ==> AbelianGroup (pairing_target r n)
Proof
  metis_tac[pairing_target_subgroup, field_subgroup_abelian_group]
QED

Theorem pairing_final_exponent_target:
  FiniteField (r:'a ring) /\ 0 < n /\
  n divides (CARD r.carrier - 1) /\
  x IN r.carrier /\ x <> r.sum.id ==>
  pairing_final_exponent r n x IN (pairing_target r n).carrier
Proof
  rpt strip_tac >>
  `Field r` by metis_tac[finite_field_is_field] >>
  `x IN ring_nonzero r` by simp[field_nonzero_eq] >>
  simp[pairing_target_element, pairing_final_exponent_def,
       GSYM field_nonzero_eq, field_exp_nonzero] >>
  conj_tac >- metis_tac[field_exp_nonzero, field_nonzero_eq] >>
  `((CARD r.carrier - 1) DIV n) * n = CARD r.carrier - 1` by
    metis_tac[DIVIDES_EQN] >>
  `CARD (ring_nonzero r) = CARD r.carrier - 1` by
    metis_tac[finite_field_nonzero_carrier_card] >>
  metis_tac[field_exp_mult, finite_field_Fermat]
QED

(* Algebraic homomorphism identities do not assert target membership at zero. *)
Theorem pairing_final_exponent_mult:
  Field (r:'a ring) /\ x IN r.carrier /\ y IN r.carrier ==>
  pairing_final_exponent r n (r.prod.op x y) =
  r.prod.op (pairing_final_exponent r n x) (pairing_final_exponent r n y)
Proof
  simp[pairing_final_exponent_def, field_mult_exp]
QED

Theorem pairing_final_exponent_inverse:
  Field (r:'a ring) /\ x IN r.carrier /\ x <> r.sum.id ==>
  pairing_final_exponent r n (Inv r x) =
  Inv r (pairing_final_exponent r n x)
Proof
  simp[pairing_final_exponent_def, field_inv_exp, GSYM field_nonzero_eq]
QED

Theorem bn254_scalar_pos:
  0 < bn254_n
Proof
  REWRITE_TAC[bn254_n_def] >> CONV_TAC numLib.REDUCE_CONV
QED

Theorem bls12381_scalar_pos:
  0 < bls12381_n
Proof
  REWRITE_TAC[bls12381_n_def] >> CONV_TAC numLib.REDUCE_CONV
QED

Theorem pairing_target_card:
  FiniteField (r:'a ring) /\ 0 < n /\
  n divides (CARD r.carrier - 1) ==>
  CARD (pairing_target r n).carrier = n
Proof
  rpt strip_tac >>
  `Field r` by metis_tac[finite_field_is_field] >>
  `n divides CARD (ring_nonzero r)` by
    metis_tac[finite_field_nonzero_carrier_card] >>
  `poly_splits r (Unity r n)` by
    metis_tac[poly_unity_splitting_condition] >>
  asm_simp_tac std_ss[pairing_target_def, field_uroots_are_roots] >>
  metis_tac[splitting_field_uroots_card]
QED

Theorem pairing_target_cyclic:
  FiniteField (r:'a ring) ==> cyclic (pairing_target r n)
Proof
  simp[pairing_target_def, cyclic_uroots_cyclic,
       finite_field_mult_group_cyclic]
QED

Theorem pairing_target_primitive:
  FiniteField (r:'a ring) /\ 0 < n /\
  n divides (CARD r.carrier - 1) ==>
  ?x. x IN (pairing_target r n).carrier /\
      order (r.prod excluding r.sum.id) x = n
Proof
  rpt strip_tac >>
  `Field r` by metis_tac[finite_field_is_field] >>
  `FiniteGroup (r.prod excluding r.sum.id)` by
    metis_tac[finite_field_mult_finite_group] >>
  `FINITE (r.prod excluding r.sum.id).carrier` by
    metis_tac[FiniteGroup_def] >>
  `cyclic (r.prod excluding r.sum.id)` by
    metis_tac[finite_field_mult_group_cyclic] >>
  metis_tac[cyclic_uroots_has_primitive, pairing_target_def,
            pairing_target_card]
QED

Theorem pairing_field_product_nonzero:
  !xs. Field (r:'a ring) /\ EVERY (\x. x IN ring_nonzero r) xs ==>
       FOLDR r.prod.op r.prod.id xs IN ring_nonzero r
Proof
  Induct >>
  simp[EVERY_DEF, FOLDR, field_mult_nonzero, field_one_nonzero]
QED

Theorem pairing_field_product_carrier:
  !xs. Field (r:'a ring) /\ EVERY (\x. x IN r.carrier) xs ==>
       FOLDR r.prod.op r.prod.id xs IN r.carrier
Proof
  Induct >>
  simp[EVERY_DEF, FOLDR, field_mult_element, field_one_element]
QED

Theorem pairing_final_exponent_division:
  Field (r:'a ring) /\ x IN r.carrier /\
  y IN r.carrier /\ y <> r.sum.id ==>
  pairing_final_exponent r n (r.prod.op x (Inv r y)) =
  r.prod.op (pairing_final_exponent r n x)
            (Inv r (pairing_final_exponent r n y))
Proof
  rpt strip_tac >>
  `Inv r y IN r.carrier` by
    metis_tac[field_inv_element, field_nonzero_eq] >>
  metis_tac[pairing_final_exponent_mult, pairing_final_exponent_inverse]
QED

Theorem pairing_final_exponent_batch:
  !xs. Field (r:'a ring) /\ EVERY (\x. x IN r.carrier) xs ==>
  pairing_final_exponent r n (FOLDR r.prod.op r.prod.id xs) =
  FOLDR r.prod.op r.prod.id (MAP (pairing_final_exponent r n) xs)
Proof
  Induct >> rpt strip_tac
  >- simp[pairing_final_exponent_def, FOLDR, MAP, field_one_exp] >>
  fs[EVERY_DEF] >>
  `FOLDR r.prod.op r.prod.id xs IN r.carrier` by
    metis_tac[pairing_field_product_carrier] >>
  simp[FOLDR, MAP, pairing_final_exponent_mult]
QED

Theorem pairing_final_exponent_batch_target:
  FiniteField (r:'a ring) /\ 0 < n /\
  n divides (CARD r.carrier - 1) /\
  EVERY (\x. x IN r.carrier /\ x <> r.sum.id) xs ==>
  pairing_final_exponent r n (FOLDR r.prod.op r.prod.id xs) IN
    (pairing_target r n).carrier
Proof
  rpt strip_tac >>
  `Field r` by metis_tac[finite_field_is_field] >>
  `EVERY (\x. x IN ring_nonzero r) xs` by fs[field_nonzero_eq] >>
  `FOLDR r.prod.op r.prod.id xs IN ring_nonzero r` by
    metis_tac[pairing_field_product_nonzero] >>
  metis_tac[pairing_final_exponent_target, field_nonzero_eq]
QED

Theorem bn254_target_divides:
  bn254_n divides (bn254_p ** 12 - 1)
Proof
  REWRITE_TAC[
    MATCH_MP (Q.SPEC `bn254_n` DIVIDES_MOD_0) bn254_scalar_pos] >>
  REWRITE_TAC[bn254_n_def, bn254_p_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >>
  SIMP_TAC std_ss []
QED

Theorem bls12381_target_divides:
  bls12381_n divides (bls12381_p ** 12 - 1)
Proof
  REWRITE_TAC[
    MATCH_MP (Q.SPEC `bls12381_n` DIVIDES_MOD_0) bls12381_scalar_pos] >>
  REWRITE_TAC[bls12381_n_def, bls12381_p_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >>
  SIMP_TAC std_ss []
QED

Theorem pairing_target_finite_group:
  FiniteField (r:'a ring) ==> FiniteGroup (pairing_target r n)
Proof
  metis_tac[pairing_target_subgroup, field_subgroup_finite_group,
            finite_field_is_field]
QED

Definition bn254_pairing_target_def:
  bn254_pairing_target = pairing_target bn254_fp12 bn254_n
End

Definition bls12381_pairing_target_def:
  bls12381_pairing_target = pairing_target bls12381_fp12 bls12381_n
End

Definition bn254_pairing_final_def:
  bn254_pairing_final = pairing_final_exponent bn254_fp12 bn254_n
End

Definition bls12381_pairing_final_def:
  bls12381_pairing_final = pairing_final_exponent bls12381_fp12 bls12381_n
End

Theorem bn254_pairing_final_quotient:
  bn254_pairing_final x =
  bn254_fp12.prod.exp x ((bn254_p ** 12 - 1) DIV bn254_n)
Proof
  simp[bn254_pairing_final_def, pairing_final_exponent_def, bn254_fp12_card]
QED

Theorem bls12381_pairing_final_quotient:
  bls12381_pairing_final x =
  bls12381_fp12.prod.exp x ((bls12381_p ** 12 - 1) DIV bls12381_n)
Proof
  simp[bls12381_pairing_final_def, pairing_final_exponent_def,
       bls12381_fp12_card]
QED

Theorem bn254_pairing_target_card:
  CARD bn254_pairing_target.carrier = bn254_n
Proof
  REWRITE_TAC[bn254_pairing_target_def] >>
  irule pairing_target_card >>
  simp[bn254_fp12_finite_field, bn254_fp12_card,
       bn254_target_divides, bn254_scalar_pos]
QED

Theorem bls12381_pairing_target_card:
  CARD bls12381_pairing_target.carrier = bls12381_n
Proof
  REWRITE_TAC[bls12381_pairing_target_def] >>
  irule pairing_target_card >>
  simp[bls12381_fp12_finite_field, bls12381_fp12_card,
       bls12381_target_divides, bls12381_scalar_pos]
QED

Theorem bn254_pairing_target_primitive:
  ?x. x IN bn254_pairing_target.carrier /\
      order (bn254_fp12.prod excluding bn254_fp12.sum.id) x = bn254_n
Proof
  REWRITE_TAC[bn254_pairing_target_def] >>
  irule pairing_target_primitive >>
  simp[bn254_fp12_finite_field, bn254_fp12_card,
       bn254_target_divides, bn254_scalar_pos]
QED

Theorem bls12381_pairing_target_primitive:
  ?x. x IN bls12381_pairing_target.carrier /\
      order (bls12381_fp12.prod excluding bls12381_fp12.sum.id) x =
      bls12381_n
Proof
  REWRITE_TAC[bls12381_pairing_target_def] >>
  irule pairing_target_primitive >>
  simp[bls12381_fp12_finite_field, bls12381_fp12_card,
       bls12381_target_divides, bls12381_scalar_pos]
QED

Theorem bn254_pairing_target_group:
  FiniteGroup bn254_pairing_target /\
  AbelianGroup bn254_pairing_target /\ cyclic bn254_pairing_target /\
  bn254_pairing_target <=
    (bn254_fp12.prod excluding bn254_fp12.sum.id)
Proof
  simp[bn254_pairing_target_def, pairing_target_finite_group,
       pairing_target_abelian, pairing_target_cyclic,
       pairing_target_subgroup, bn254_fp12_finite_field,
       finite_field_is_field]
QED

Theorem bls12381_pairing_target_group:
  FiniteGroup bls12381_pairing_target /\
  AbelianGroup bls12381_pairing_target /\ cyclic bls12381_pairing_target /\
  bls12381_pairing_target <=
    (bls12381_fp12.prod excluding bls12381_fp12.sum.id)
Proof
  simp[bls12381_pairing_target_def, pairing_target_finite_group,
       pairing_target_abelian, pairing_target_cyclic,
       pairing_target_subgroup, bls12381_fp12_finite_field,
       finite_field_is_field]
QED

Theorem bn254_pairing_final_target:
  x IN bn254_fp12.carrier /\ x <> bn254_fp12.sum.id ==>
  bn254_pairing_final x IN bn254_pairing_target.carrier
Proof
  REWRITE_TAC[bn254_pairing_final_def, bn254_pairing_target_def] >>
  strip_tac >> irule pairing_final_exponent_target >>
  simp[bn254_fp12_finite_field, bn254_fp12_card,
       bn254_target_divides, bn254_scalar_pos]
QED

Theorem bls12381_pairing_final_target:
  x IN bls12381_fp12.carrier /\ x <> bls12381_fp12.sum.id ==>
  bls12381_pairing_final x IN bls12381_pairing_target.carrier
Proof
  REWRITE_TAC[bls12381_pairing_final_def, bls12381_pairing_target_def] >>
  strip_tac >> irule pairing_final_exponent_target >>
  simp[bls12381_fp12_finite_field, bls12381_fp12_card,
       bls12381_target_divides, bls12381_scalar_pos]
QED

(* The degree is exactly twelve, not merely a divisor of twelve: no positive
   smaller extension degree can contain a primitive scalar-order root. *)
Theorem bn254_embedding_degree_small:
  !k. k < 12 ==>
      (bn254_n divides (bn254_p ** k - 1) <=> k = 0)
Proof
  REWRITE_TAC[
    MATCH_MP (Q.SPEC `bn254_n` DIVIDES_MOD_0) bn254_scalar_pos] >>
  REWRITE_TAC[bn254_n_def, bn254_p_def] >>
  CONV_TAC (REPEATC (numLib.BOUNDED_FORALL_CONV
    (certificateComputeLib.NAT_CONV THENC SIMP_CONV std_ss []))) >>
  simp[]
QED

Theorem bls12381_embedding_degree_small:
  !k. k < 12 ==>
      (bls12381_n divides (bls12381_p ** k - 1) <=> k = 0)
Proof
  REWRITE_TAC[
    MATCH_MP (Q.SPEC `bls12381_n` DIVIDES_MOD_0) bls12381_scalar_pos] >>
  REWRITE_TAC[bls12381_n_def, bls12381_p_def] >>
  CONV_TAC (REPEATC (numLib.BOUNDED_FORALL_CONV
    (certificateComputeLib.NAT_CONV THENC SIMP_CONV std_ss []))) >>
  simp[]
QED

(* These numerals are exactly the literals in bn254$final_exp_exp and
   bls12381$final_exp.  This is arithmetic equality only; identifying the
   executable power loops with these field powers requires a refinement. *)
Theorem bn254_final_exponent_literal:
  (bn254_p ** 12 - 1) DIV bn254_n =
  552484233613224096312617126783173147097382103762957654188882734314196910839907541213974502761540629817009608548654680343627701153829446747810907373256841551006201639677726139946029199968412598804882391702273019083653272047566316584365559776493027495458238373902875937659943504873220554161550525926302303331747463515644711876653177129578303191095900909191624817826566688241804408081892785725967931714097716709526092261278071952560171111444072049229123565057483750161460024353346284167282452756217662335528813519139808291170539072125381230815729071544861602750936964829313608137325426383735122175229541155376346436093930287402089517426973178917569713384748081827255472576937471496195752727188261435633271238710131736096299798168852925540549342330775279877006784354801422249722573783561685179618816480037695005515426162362431072245638324744480
Proof
  REWRITE_TAC[bn254_p_def, bn254_n_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >>
  SIMP_TAC std_ss []
QED

Theorem bls12381_final_exponent_literal:
  (bls12381_p ** 12 - 1) DIV bls12381_n =
  322277361516934140462891564586510139908379969514828494218366688025288661041104682794998680497580008899973249814104447692778988208376779573819485263026159588510513834876303014016798809919343532899164848730280942609956670917565618115867287399623286813270357901731510188149934363360381614501334086825442271920079363289954510565375378443704372994881406797882676971082200626541916413184642520269678897559532260949334760604962086348898118982248842634379637598665468817769075878555493752214492790122785850202957575200176084204422751485957336465472324810982833638490904279282696134323072515220044451592646885410572234451732790590013479358343841220074174848221722017083597872017638514103174122784843925578370430843522959600095676285723737049438346544753168912974976791528535276317256904336520179281145394686565050419250614107803233314658825463117900250701199181529205942363159325765991819433914303908860460720581408201373164047773794825411011922305820065611121544561808414055302212057471395719432072209245600258134364584636810093520285711072578721435517884103526483832733289802426157301542744476740008494780363354305116978805620671467071400711358839553375340724899735460480144599782014906586543813292157922220645089192130209334926661588737007768565838519456601560804957985667880395221049249803753582637708560
Proof
  REWRITE_TAC[bls12381_p_def, bls12381_n_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >>
  SIMP_TAC std_ss []
QED

Theorem bn254_pairing_final_mult:
  x IN bn254_fp12.carrier /\ y IN bn254_fp12.carrier ==>
  bn254_pairing_final (bn254_fp12.prod.op x y) =
  bn254_fp12.prod.op (bn254_pairing_final x) (bn254_pairing_final y)
Proof
  simp[bn254_pairing_final_def, pairing_final_exponent_mult,
       finite_field_is_field, bn254_fp12_finite_field]
QED

Theorem bls12381_pairing_final_mult:
  x IN bls12381_fp12.carrier /\ y IN bls12381_fp12.carrier ==>
  bls12381_pairing_final (bls12381_fp12.prod.op x y) =
  bls12381_fp12.prod.op (bls12381_pairing_final x) (bls12381_pairing_final y)
Proof
  simp[bls12381_pairing_final_def, pairing_final_exponent_mult,
       finite_field_is_field, bls12381_fp12_finite_field]
QED

Theorem bn254_pairing_final_inverse:
  x IN bn254_fp12.carrier /\ x <> bn254_fp12.sum.id ==>
  bn254_pairing_final (Inv bn254_fp12 x) =
  Inv bn254_fp12 (bn254_pairing_final x)
Proof
  simp[bn254_pairing_final_def, pairing_final_exponent_inverse,
       finite_field_is_field, bn254_fp12_finite_field]
QED

Theorem bls12381_pairing_final_inverse:
  x IN bls12381_fp12.carrier /\ x <> bls12381_fp12.sum.id ==>
  bls12381_pairing_final (Inv bls12381_fp12 x) =
  Inv bls12381_fp12 (bls12381_pairing_final x)
Proof
  simp[bls12381_pairing_final_def, pairing_final_exponent_inverse,
       finite_field_is_field, bls12381_fp12_finite_field]
QED

Theorem bn254_pairing_final_batch:
  EVERY (\x. x IN bn254_fp12.carrier) xs ==>
  bn254_pairing_final
    (FOLDR bn254_fp12.prod.op bn254_fp12.prod.id xs) =
  FOLDR bn254_fp12.prod.op bn254_fp12.prod.id
    (MAP bn254_pairing_final xs)
Proof
  simp[bn254_pairing_final_def, pairing_final_exponent_batch,
       finite_field_is_field, bn254_fp12_finite_field]
QED

Theorem bls12381_pairing_final_batch:
  EVERY (\x. x IN bls12381_fp12.carrier) xs ==>
  bls12381_pairing_final
    (FOLDR bls12381_fp12.prod.op bls12381_fp12.prod.id xs) =
  FOLDR bls12381_fp12.prod.op bls12381_fp12.prod.id
    (MAP bls12381_pairing_final xs)
Proof
  simp[bls12381_pairing_final_def, pairing_final_exponent_batch,
       finite_field_is_field, bls12381_fp12_finite_field]
QED

Theorem pairing_embedding_degree_from_small:
  0 < p /\ 1 < n /\ 0 < d /\ n divides (p ** d - 1) /\
  (!k. k < d ==> (n divides (p ** k - 1) <=> k = 0)) ==>
  order (ZN n).prod p = d
Proof
  rpt strip_tac >>
  `0 < p ** d` by simp[EXP_POS] >>
  `?q. p ** d - 1 = q * n` by metis_tac[divides_def] >>
  `p ** d = q * n + 1` by decide_tac >>
  `p ** d MOD n = 1` by metis_tac[MOD_UNIQUE] >>
  `order (ZN n).prod p <> 0` by
    metis_tac[ZN_order_nonzero_iff] >>
  `order (ZN n).prod p divides d` by
    metis_tac[ZN_order_divides_exp] >>
  `order (ZN n).prod p <= d` by metis_tac[DIVIDES_LE] >>
  `n divides (p ** order (ZN n).prod p - 1)` by
    metis_tac[ZN_order_divisibility, LESS_TRANS, DECIDE ``0 < 1:num``] >>
  Cases_on `order (ZN n).prod p < d` >> metis_tac[LESS_OR_EQ]
QED

Theorem bn254_embedding_degree:
  order (ZN bn254_n).prod bn254_p = 12
Proof
  irule pairing_embedding_degree_from_small >>
  simp[bn254_target_divides, bn254_embedding_degree_small] >>
  metis_tac[PRIME_POS, ONE_LT_PRIME, bn254_p_prime, bn254_n_prime]
QED

Theorem bls12381_embedding_degree:
  order (ZN bls12381_n).prod bls12381_p = 12
Proof
  irule pairing_embedding_degree_from_small >>
  simp[bls12381_target_divides, bls12381_embedding_degree_small] >>
  metis_tac[PRIME_POS, ONE_LT_PRIME, bls12381_p_prime, bls12381_n_prime]
QED

(* Reduction annihilates scalar-order powers, and turns a quotient equation
   into equality of the two reduced values. *)
Theorem pairing_final_exponent_nth_power:
  FiniteField (r:'a ring) /\ 0 < n /\
  n divides (CARD r.carrier - 1) /\
  x IN r.carrier /\ x <> r.sum.id ==>
  pairing_final_exponent r n (r.prod.exp x n) = r.prod.id
Proof
  rpt strip_tac >>
  `Field r` by metis_tac[finite_field_is_field] >>
  `pairing_final_exponent r n x IN (pairing_target r n).carrier` by
    metis_tac[pairing_final_exponent_target] >>
  `r.prod.exp (pairing_final_exponent r n x) n = r.prod.id` by
    metis_tac[pairing_target_element] >>
  fs[pairing_final_exponent_def] >>
  metis_tac[field_exp_mult_comm]
QED

Theorem pairing_final_exponent_division_eq_one:
  Field (r:'a ring) /\
  x IN r.carrier /\ x <> r.sum.id /\
  y IN r.carrier /\ y <> r.sum.id ==>
  (pairing_final_exponent r n (r.prod.op x (Inv r y)) = r.prod.id <=>
   pairing_final_exponent r n x = pairing_final_exponent r n y)
Proof
  rpt strip_tac >>
  `x IN ring_nonzero r /\ y IN ring_nonzero r` by
    simp[field_nonzero_eq] >>
  `pairing_final_exponent r n x IN ring_nonzero r /\
   pairing_final_exponent r n y IN ring_nonzero r` by
    metis_tac[pairing_final_exponent_def, field_exp_nonzero] >>
  simp[pairing_final_exponent_division, field_mult_rinv_eq_one]
QED

Theorem pairing_target_prime_order:
  Field (r:'a ring) /\ prime n /\
  x IN (pairing_target r n).carrier /\ x <> r.prod.id ==>
  order (r.prod excluding r.sum.id) x = n
Proof
  rpt strip_tac >>
  `x IN ring_nonzero r /\ r.prod.exp x n = r.prod.id` by
    metis_tac[pairing_target_element, field_nonzero_eq] >>
  `order (r.prod excluding r.sum.id) x divides n` by
    metis_tac[field_order_divides_exp] >>
  metis_tac[prime_def, field_order_eq_1, field_nonzero_element]
QED

Theorem bn254_pairing_target_order:
  x IN bn254_pairing_target.carrier /\ x <> bn254_fp12.prod.id ==>
  order (bn254_fp12.prod excluding bn254_fp12.sum.id) x = bn254_n
Proof
  REWRITE_TAC[bn254_pairing_target_def] >>
  strip_tac >> irule pairing_target_prime_order >>
  simp[bn254_n_prime, bn254_fp12_finite_field, finite_field_is_field]
QED

Theorem bls12381_pairing_target_order:
  x IN bls12381_pairing_target.carrier /\ x <> bls12381_fp12.prod.id ==>
  order (bls12381_fp12.prod excluding bls12381_fp12.sum.id) x = bls12381_n
Proof
  REWRITE_TAC[bls12381_pairing_target_def] >>
  strip_tac >> irule pairing_target_prime_order >>
  simp[bls12381_n_prime, bls12381_fp12_finite_field, finite_field_is_field]
QED

Theorem bn254_pairing_final_batch_target:
  EVERY (\x. x IN bn254_fp12.carrier /\ x <> bn254_fp12.sum.id) xs ==>
  bn254_pairing_final
    (FOLDR bn254_fp12.prod.op bn254_fp12.prod.id xs) IN
    bn254_pairing_target.carrier
Proof
  REWRITE_TAC[bn254_pairing_final_def, bn254_pairing_target_def] >>
  strip_tac >> irule pairing_final_exponent_batch_target >>
  simp[bn254_fp12_finite_field, bn254_fp12_card,
       bn254_target_divides, bn254_scalar_pos]
QED

Theorem bls12381_pairing_final_batch_target:
  EVERY (\x. x IN bls12381_fp12.carrier /\ x <> bls12381_fp12.sum.id) xs ==>
  bls12381_pairing_final
    (FOLDR bls12381_fp12.prod.op bls12381_fp12.prod.id xs) IN
    bls12381_pairing_target.carrier
Proof
  REWRITE_TAC[bls12381_pairing_final_def, bls12381_pairing_target_def] >>
  strip_tac >> irule pairing_final_exponent_batch_target >>
  simp[bls12381_fp12_finite_field, bls12381_fp12_card,
       bls12381_target_divides, bls12381_scalar_pos]
QED
