(* Derivation of abstract cocycle lifts from regular geometric factors.
   pairing_geometric_cocycle_exists requires a source-group homomorphism
   to a short-Weierstrass curve and regularity at an affine evaluation point,
   not injectivity. pairing_geometric_frobenius_laws derives symmetry,
   cocycle and Frobenius compatibility from the geometric interface;
   bn254_geometric_optimal_word_normalization retains its correction word. *)

Theory cryptoPairingLiftModel
Ancestors
  cryptoPairingModel cryptoPairingCocycle
  cryptoPairingMiller cryptoPairingLifts cryptoPairingOpposite
  cryptoPairingNaturality shortWeierstrass shortWeierstrassGroup
  bls12381PairingEndomorphism bn254PairingEndomorphism ellipticMorphisms
  pairingTwistInstances pairingDegree12Fields
  field ring group monoid pred_set arithmetic

(* This interface contains only source geometry and primitive leaf semantics.
   In particular neither a cocycle law nor a Miller/word identity is assumed.
   The source group is retained: E need not be an injective embedding. *)
Definition pairing_geometric_cocycle_def:
  pairing_geometric_cocycle (r:'a ring) a b (g:'b group) h E x y c <=>
    ShortWeierstrassCurve r a b /\ AbelianGroup g /\
    h = r.prod excluding r.sum.id /\
    GroupHomo E g (sw_group r a b) /\
    sw_on_curve r a b (ECAffine x y) /\
    (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
      pairing_fraction_regular r
        (pairing_factor r a b (E P) (E Q) x y) /\
      pairing_fraction_value r
        (pairing_factor r a b (E P) (E Q) x y) = SOME (c P Q))
End

Theorem pairing_geometric_embedding:
  pairing_geometric_cocycle r a b g h E x y c ==>
  Field r /\ Group g /\ Group (sw_group r a b) /\ AbelianGroup h /\
  E g.id = ECInfinity /\
  (!P. P IN g.carrier ==> sw_on_curve r a b (E P)) /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
    E (g.op P Q) = sw_add r a b (E P) (E Q))
Proof
  strip_tac >>
  `ShortWeierstrassCurve r a b /\ AbelianGroup g /\
   h = r.prod excluding r.sum.id /\ GroupHomo E g (sw_group r a b)`
    by fs[pairing_geometric_cocycle_def] >>
  `Field r /\ Group g /\ Group (sw_group r a b)`
    by metis_tac[ShortWeierstrassCurve_def,AbelianGroup_def,
                short_weierstrass_group] >>
  `AbelianGroup h` by metis_tac[field_nonzero_mult_is_abelian_group] >>
  `E g.id = (sw_group r a b).id` by metis_tac[group_homo_id] >>
  simp[] >> conj_tac >- (
    rpt strip_tac >>
    `E P IN (sw_group r a b).carrier` by metis_tac[group_homo_element] >>
    fs[sw_group_carrier,sw_points_def]) >> fs[GroupHomo_def]
QED

Theorem pairing_geometric_leaf:
  pairing_geometric_cocycle r a b g h E x y c /\
  P IN g.carrier /\ Q IN g.carrier ==>
  pairing_fraction_regular r (pairing_factor r a b (E P) (E Q) x y) /\
  pairing_fraction_value r (pairing_factor r a b (E P) (E Q) x y) =
    SOME (c P Q) /\ c P Q IN h.carrier
Proof
  strip_tac >> `Field r` by metis_tac[pairing_geometric_embedding] >>
  `pairing_fraction_regular r (pairing_factor r a b (E P) (E Q) x y) /\
   pairing_fraction_value r (pairing_factor r a b (E P) (E Q) x y) =
     SOME (c P Q) /\ h = r.prod excluding r.sum.id`
    by fs[pairing_geometric_cocycle_def] >>
  `c P Q IN ring_nonzero r`
    by metis_tac[pairing_fraction_regular_some_nonzero] >>
  fs[excluding_def,ring_nonzero_def]
QED

Theorem pairing_geometric_normalized:
  pairing_geometric_cocycle r a b g h E x y c /\ P IN g.carrier ==>
  c g.id P = h.id /\ c P g.id = h.id
Proof
  strip_tac >> `Field r /\ Group g /\ E g.id = ECInfinity`
    by metis_tac[pairing_geometric_embedding] >>
  `g.id IN g.carrier` by metis_tac[group_id_element] >>
  `pairing_fraction_value r
      (pairing_factor r a b (E g.id) (E P) x y) = SOME (c g.id P) /\
   pairing_fraction_value r
      (pairing_factor r a b (E P) (E g.id) x y) = SOME (c P g.id)`
    by metis_tac[pairing_geometric_leaf] >>
  `c g.id P = r.prod.id /\ c P g.id = r.prod.id`
    by metis_tac[pairing_factor_infinity,pairing_fraction_unit_value,
                 optionTheory.SOME_11] >>
  fs[pairing_geometric_cocycle_def,group_excluding_property]
QED

Theorem pairing_geometric_symmetric:
  pairing_geometric_cocycle r a b g h E x y c /\
  P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P
Proof
  strip_tac >> imp_res_tac pairing_geometric_embedding >>
  `ShortWeierstrassCurve r a b /\ sw_on_curve r a b (ECAffine x y)`
    by fs[pairing_geometric_cocycle_def] >>
  `x IN r.carrier /\ y IN r.carrier` by metis_tac[sw_on_curve_ECAffine] >>
  `pairing_factor r a b (E P) (E Q) x y =
   pairing_factor r a b (E Q) (E P) x y`
    by metis_tac[pairing_factor_symmetry] >>
  metis_tac[pairing_geometric_leaf,optionTheory.SOME_11]
QED

Theorem pairing_geometric_cocycle_law:
  pairing_geometric_cocycle r a b g h E x y c /\
  P IN g.carrier /\ Q IN g.carrier /\ U IN g.carrier ==>
  h.op (c P Q) (c (g.op P Q) U) =
  h.op (c Q U) (c P (g.op Q U))
Proof
  strip_tac >> imp_res_tac pairing_geometric_embedding >>
  `g.op P Q IN g.carrier /\ g.op Q U IN g.carrier`
    by metis_tac[group_op_element] >>
  `h = r.prod excluding r.sum.id` by fs[pairing_geometric_cocycle_def] >>
  simp[group_excluding_op] >> irule pairing_factor_cocycle_regular_values >>
  qexistsl_tac [`E P`,`E Q`,`E U`,`a`,`b`,`x`,`y`] >>
  `pairing_fraction_regular r (pairing_factor r a b (E P) (E Q) x y) /\
   pairing_fraction_value r (pairing_factor r a b (E P) (E Q) x y) =
     SOME (c P Q)` by metis_tac[pairing_geometric_leaf] >>
  `pairing_fraction_regular r (pairing_factor r a b (E Q) (E U) x y) /\
   pairing_fraction_value r (pairing_factor r a b (E Q) (E U) x y) =
     SOME (c Q U)` by metis_tac[pairing_geometric_leaf] >>
  `pairing_fraction_regular r
      (pairing_factor r a b (E (g.op P Q)) (E U) x y) /\
   pairing_fraction_value r
      (pairing_factor r a b (E (g.op P Q)) (E U) x y) =
     SOME (c (g.op P Q) U)` by metis_tac[pairing_geometric_leaf] >>
  `pairing_fraction_regular r
      (pairing_factor r a b (E P) (E (g.op Q U)) x y) /\
   pairing_fraction_value r
      (pairing_factor r a b (E P) (E (g.op Q U)) x y) =
     SOME (c P (g.op Q U))` by metis_tac[pairing_geometric_leaf] >>
  fs[pairing_geometric_cocycle_def] >>
  qpat_x_assum `E (g.op P Q) = _`
    (fn th => rewrite_tac [GSYM th]) >>
  qpat_x_assum `E (g.op Q U) = _`
    (fn th => rewrite_tac [GSYM th]) >> asm_rewrite_tac[]
QED

Theorem pairing_geometric_cocycle:
  pairing_geometric_cocycle r a b g h E x y c ==> pairing_cocycle g h c
Proof
  strip_tac >>
  `Group g /\ AbelianGroup h` by metis_tac[pairing_geometric_embedding] >>
  `!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q IN h.carrier`
    by metis_tac[pairing_geometric_leaf] >>
  `!P. P IN g.carrier ==> c g.id P = h.id /\ c P g.id = h.id`
    by metis_tac[pairing_geometric_normalized] >>
  `!P Q U. P IN g.carrier /\ Q IN g.carrier /\ U IN g.carrier ==>
     h.op (c P Q) (c (g.op P Q) U) = h.op (c Q U) (c P (g.op Q U))`
    by metis_tac[pairing_geometric_cocycle_law] >>
  simp[pairing_cocycle_def]
QED

Theorem pairing_geometric_embedding_exp:
  pairing_geometric_cocycle r a b g h E x y c /\ Q IN g.carrier ==>
  E (g.exp Q n) = (sw_group r a b).exp (E Q) n
Proof
  strip_tac >>
  `Group g /\ Group (sw_group r a b) /\ GroupHomo E g (sw_group r a b)`
    by metis_tac[pairing_geometric_embedding,pairing_geometric_cocycle_def] >>
  metis_tac[group_homo_exp]
QED

Theorem pairing_geometric_miller_regular:
  !n. pairing_geometric_cocycle r a b g h E x y c /\ Q IN g.carrier ==>
  pairing_miller_regular r a b (E Q) n x y
Proof
  Induct >> simp[pairing_miller_regular_def] >> rpt strip_tac >>
  `Group g` by metis_tac[pairing_geometric_embedding] >>
  `g.exp Q n IN g.carrier /\
   E (g.exp Q n) = (sw_group r a b).exp (E Q) n`
    by metis_tac[pairing_geometric_embedding_exp,group_exp_element] >>
  metis_tac[pairing_geometric_leaf]
QED

Theorem pairing_extension_first_lift:
  Group h /\ FST z IN h.carrier ==>
  FST ((pairing_extension g h c).op z (pairing_lift h Q)) =
    h.op (FST z) (c (SND z) Q)
Proof
  simp[pairing_extension_def,pairing_lift_def,group_rid]
QED

(* The recursion here is Model's mathematical scalar recursion.  Its scalar
   point is transported by the genuine homomorphism, not by an index/log map. *)
Theorem pairing_geometric_lift_power:
  !n. pairing_geometric_cocycle r a b g h E x y c /\ Q IN g.carrier ==>
  pairing_fraction_value r (pairing_miller_fraction r a b (E Q) n x y) =
    SOME (FST ((pairing_extension g h c).exp (pairing_lift h Q) n))
Proof
  Induct >- (
    rpt strip_tac >>
    `Field r /\ h = r.prod excluding r.sum.id`
      by metis_tac[pairing_geometric_embedding,pairing_geometric_cocycle_def] >>
    simp[pairing_miller_fraction_def,group_exp_0,pairing_extension_def,
         group_excluding_property,pairing_fraction_unit_value]) >>
  rpt strip_tac >>
  `pairing_cocycle g h c /\ Field r /\ Group g /\ Group h /\
   Group (pairing_extension g h c)`
    by metis_tac[pairing_geometric_cocycle,pairing_geometric_embedding,
                 pairing_extension_group,AbelianGroup_def] >>
  `pairing_lift h Q IN (pairing_extension g h c).carrier`
    by metis_tac[pairing_lift_carrier] >>
  `g.exp Q n IN g.carrier` by metis_tac[group_exp_element] >>
  `SND ((pairing_extension g h c).exp (pairing_lift h Q) n) = g.exp Q n`
    by metis_tac[pairing_projection_exp,pairing_lift_def,pairTheory.SND] >>
  `h = r.prod excluding r.sum.id` by fs[pairing_geometric_cocycle_def] >>
  `E (g.exp Q n) = (sw_group r a b).exp (E Q) n`
    by metis_tac[pairing_geometric_embedding_exp] >>
  `pairing_fraction_regular r
      (pairing_factor r a b (E (g.exp Q n)) (E Q) x y) /\
   pairing_fraction_value r
      (pairing_factor r a b (E (g.exp Q n)) (E Q) x y) =
     SOME (c (g.exp Q n) Q)` by metis_tac[pairing_geometric_leaf] >>
  `pairing_fraction_value r
      (pairing_miller_fraction r a b (E Q) (SUC n) x y) =
   SOME (r.prod.op
     (FST ((pairing_extension g h c).exp (pairing_lift h Q) n))
     (c (g.exp Q n) Q))`
    by (irule pairing_miller_fraction_step_value >>
        metis_tac[pairing_geometric_miller_regular,
                  pairing_miller_fraction_regular]) >>
  `FST ((pairing_extension g h c).exp (pairing_lift h Q) n) IN h.carrier`
    by metis_tac[group_exp_element,pairing_extension_first_carrier] >>
  `h.carrier = ring_nonzero r` by metis_tac[field_nonzero_mult_property] >>
  `FST ((pairing_extension g h c).exp (pairing_lift h Q) n) IN r.carrier`
    by metis_tac[field_nonzero_element] >>
  asm_simp_tac std_ss [group_exp_suc,pairing_extension_first_lift] >>
  fs[group_excluding_op] >>
  metis_tac[pairing_extension_first_lift,group_excluding_op]
QED

Theorem pairing_geometric_embedding_inv:
  pairing_geometric_cocycle r a b g h E x y c /\ Q IN g.carrier ==>
  E (g.inv Q) = sw_neg r (E Q)
Proof
  strip_tac >>
  `Group g /\ Group (sw_group r a b) /\ GroupHomo E g (sw_group r a b) /\
   ShortWeierstrassCurve r a b`
    by metis_tac[pairing_geometric_embedding,pairing_geometric_cocycle_def] >>
  `E Q IN (sw_group r a b).carrier` by metis_tac[group_homo_element] >>
  `E (g.inv Q) = (sw_group r a b).inv (E Q)`
    by metis_tac[group_homo_inv] >>
  fs[sw_group_inv]
QED

Theorem pairing_geometric_vertical:
  pairing_geometric_cocycle r a b g h E x y c /\ Q IN g.carrier ==>
  c Q (g.inv Q) = pairing_vertical r (E Q) x /\
  pairing_vertical r (E Q) x IN h.carrier
Proof
  strip_tac >>
  `Field r /\ Group g /\ sw_on_curve r a b (E Q) /\
   ShortWeierstrassCurve r a b`
    by metis_tac[pairing_geometric_embedding,pairing_geometric_cocycle_def] >>
  `g.inv Q IN g.carrier /\ E (g.inv Q) = sw_neg r (E Q)`
    by metis_tac[group_inv_element,pairing_geometric_embedding_inv] >>
  `pairing_fraction_value r
     (pairing_factor r a b (E Q) (E (g.inv Q)) x y) =
     SOME (c Q (g.inv Q)) /\ c Q (g.inv Q) IN h.carrier`
    by metis_tac[pairing_geometric_leaf] >>
  `x IN r.carrier`
    by metis_tac[pairing_geometric_cocycle_def,sw_on_curve_ECAffine] >>
  `pairing_vertical r (E Q) x IN r.carrier`
    by metis_tac[pairing_vertical_carrier] >>
  `pairing_factor r a b (E Q) (E (g.inv Q)) x y =
     (pairing_vertical r (E Q) x,r.prod.id)`
    by metis_tac[pairing_factor_opposite_self] >>
  `pairing_fraction_value r (pairing_vertical r (E Q) x,r.prod.id) =
     SOME (pairing_vertical r (E Q) x)`
    by simp[pairing_fraction_value_def,field_one_ne_zero,field_inv_one,
            field_mult_rone] >>
  metis_tac[optionTheory.SOME_11]
QED

Theorem pairing_geometric_closed_factor:
  pairing_geometric_cocycle r a b g h E x y c /\
  P IN g.carrier /\ Q IN g.carrier /\ g.op P Q = g.id ==>
  c P Q = pairing_vertical r (E Q) x
Proof
  strip_tac >> `Group g` by metis_tac[pairing_geometric_embedding] >>
  `P = g.inv Q` by metis_tac[group_linv_unique] >>
  metis_tac[pairing_geometric_symmetric,pairing_geometric_vertical]
QED

Theorem pairing_frobenius_lift:
  !psi:'b -> 'b. Group h ==>
  pairing_frobenius h psi p (pairing_lift h Q) = pairing_lift h (psi Q)
Proof
  simp[pairing_frobenius_def,pairing_lift_def,group_id_exp]
QED

Theorem pairing_geometric_inverse_lift:
  pairing_geometric_cocycle r a b g h E x y c /\ Q IN g.carrier ==>
  (pairing_extension g h c).inv (pairing_lift h Q) =
    (h.inv (pairing_vertical r (E Q) x),g.inv Q)
Proof
  strip_tac >>
  `pairing_cocycle g h c /\ Group g /\ Group h /\
   Group (pairing_extension g h c)`
    by metis_tac[pairing_geometric_cocycle,pairing_geometric_embedding,
                 AbelianGroup_def,pairing_extension_group] >>
  `pairing_vertical r (E Q) x IN h.carrier /\
   c Q (g.inv Q) = pairing_vertical r (E Q) x`
    by metis_tac[pairing_geometric_vertical] >>
  `pairing_lift h Q IN (pairing_extension g h c).carrier /\
   (h.inv (pairing_vertical r (E Q) x),g.inv Q) IN
     (pairing_extension g h c).carrier`
    by (simp[pairing_extension_def,pairing_lift_def,IN_CROSS] >>
        metis_tac[group_id_element,group_inv_element]) >>
  `(pairing_extension g h c).op (pairing_lift h Q)
     (h.inv (pairing_vertical r (E Q) x),g.inv Q) =
     (pairing_extension g h c).id`
    by simp[pairing_extension_def,pairing_lift_def,group_lid,
            group_inv_element,group_linv,group_rinv] >>
  metis_tac[group_rinv_unique]
QED

Theorem pairing_geometric_positive_word:
  !psi:'b -> 'b.
  pairing_geometric_cocycle r a b (g:'b group) h E x y c /\
  GroupHomo psi g g /\ Q IN g.carrier /\
  g.op (g.exp Q N) (psi Q) = g.id /\
  pairing_fraction_value r (pairing_miller_fraction r a b (E Q) N x y) =
    SOME u ==>
  FST (pairing_positive_word (pairing_extension g h c)
    (pairing_frobenius h psi p) N (pairing_lift h Q)) =
    h.op u (pairing_vertical r (E (psi Q)) x)
Proof
  gen_tac >> strip_tac >>
  `pairing_cocycle g h c /\ Group g /\ Group h /\
   Group (pairing_extension g h c)`
    by metis_tac[pairing_geometric_cocycle,pairing_geometric_embedding,
                 AbelianGroup_def,pairing_extension_group] >>
  `g.exp Q N IN g.carrier /\ psi Q IN g.carrier`
    by metis_tac[group_exp_element,group_homo_element] >>
  `pairing_lift h Q IN (pairing_extension g h c).carrier`
    by metis_tac[pairing_lift_carrier] >>
  `FST ((pairing_extension g h c).exp (pairing_lift h Q) N) = u`
    by metis_tac[pairing_geometric_lift_power,optionTheory.SOME_11] >>
  `SND ((pairing_extension g h c).exp (pairing_lift h Q) N) = g.exp Q N`
    by metis_tac[pairing_projection_exp,pairing_lift_def,pairTheory.SND] >>
  `u IN h.carrier`
    by metis_tac[group_exp_element,pairing_extension_first_carrier] >>
  `c (g.exp Q N) (psi Q) = pairing_vertical r (E (psi Q)) x`
    by metis_tac[pairing_geometric_closed_factor] >>
  simp[pairing_positive_word_def,pairing_frobenius_lift] >>
  metis_tac[pairing_extension_first_lift]
QED

Theorem pairing_extension_first_op:
  FST ((pairing_extension g h c).op z w) =
    h.op (h.op (FST z) (FST w)) (c (SND z) (SND w))
Proof
  simp[pairing_extension_def]
QED

Theorem pairing_lift_coordinates:
  FST (pairing_lift h Q) = h.id /\ SND (pairing_lift h Q) = Q
Proof
  simp[pairing_lift_def]
QED

Theorem pairing_abelian_move_middle:
  AbelianGroup h /\ a IN h.carrier /\ i IN h.carrier /\
  b IN h.carrier /\ d IN h.carrier ==>
  h.op (h.op (h.op a i) b) d = h.op (h.op (h.op a b) d) i
Proof
  strip_tac >> `Group h` by fs[AbelianGroup_def] >>
  `h.op (h.op a i) b = h.op (h.op a b) i`
    by metis_tac[pairing_abelian_swap] >>
  asm_rewrite_tac[] >> irule pairing_abelian_swap >> simp[group_op_element]
QED

(* The inverse lift contributes the inverse of the actual opposite factor.
   The closing chord contributes the final vertical, even at source infinity. *)
Theorem pairing_geometric_optimal_word_coordinates:
  !psi:'b -> 'b.
  pairing_geometric_cocycle r a b (g:'b group) h E x y c /\
  GroupHomo psi g g /\ Q IN g.carrier /\
  q0 = g.exp Q N /\ q1 = psi Q /\ q2 = psi (psi Q) /\
  q3 = psi (psi (psi Q)) /\
  g.op (g.op (g.op q0 q1) (g.inv q2)) q3 = g.id /\
  pairing_fraction_value r (pairing_miller_fraction r a b (E Q) N x y) =
    SOME u ==>
  FST (pairing_optimal_word (pairing_extension g h c)
    (pairing_frobenius h psi p) N (pairing_lift h Q)) =
  h.op (h.op (h.op (h.op u (c q0 q1))
    (c (g.op q0 q1) (g.inv q2))) (pairing_vertical r (E q3) x))
    (h.inv (pairing_vertical r (E q2) x))
Proof
  gen_tac >> strip_tac >>
  `pairing_cocycle g h c /\ Group g /\ Group h /\ AbelianGroup h /\
   Group (pairing_extension g h c)`
    by metis_tac[pairing_geometric_cocycle,pairing_geometric_embedding,
                 AbelianGroup_def,pairing_extension_group] >>
  `q0 IN g.carrier /\ q1 IN g.carrier /\ q2 IN g.carrier /\
   q3 IN g.carrier /\ g.inv q2 IN g.carrier /\
   g.op q0 q1 IN g.carrier /\ g.op (g.op q0 q1) (g.inv q2) IN g.carrier`
    by metis_tac[group_exp_element,group_homo_element,
                 group_inv_element,group_op_element] >>
  `pairing_lift h Q IN (pairing_extension g h c).carrier`
    by metis_tac[pairing_lift_carrier] >>
  `FST ((pairing_extension g h c).exp (pairing_lift h Q) N) = u /\
   SND ((pairing_extension g h c).exp (pairing_lift h Q) N) = q0`
    by metis_tac[pairing_geometric_lift_power,optionTheory.SOME_11,
                 pairing_projection_exp,pairing_lift_def,pairTheory.SND] >>
  `u IN h.carrier /\ c q0 q1 IN h.carrier /\
   c (g.op q0 q1) (g.inv q2) IN h.carrier /\
   pairing_vertical r (E q2) x IN h.carrier /\
   pairing_vertical r (E q3) x IN h.carrier`
    by metis_tac[group_exp_element,pairing_extension_first_carrier,
                 pairing_geometric_leaf,pairing_geometric_vertical] >>
  `(pairing_extension g h c).inv (pairing_lift h q2) =
     (h.inv (pairing_vertical r (E q2) x),g.inv q2)`
    by metis_tac[pairing_geometric_inverse_lift] >>
  `c (g.op (g.op q0 q1) (g.inv q2)) q3 = pairing_vertical r (E q3) x`
    by metis_tac[pairing_geometric_closed_factor] >>
  asm_simp_tac std_ss [pairing_optimal_word_def,pairing_frobenius_lift] >>
  qpat_x_assum `q3 = _` (fn th => rewrite_tac[GSYM th]) >>
  qpat_x_assum `q2 = _` (fn th => rewrite_tac[GSYM th]) >>
  qpat_x_assum `q1 = _` (fn th => rewrite_tac[GSYM th]) >>
  asm_simp_tac std_ss
    [pairing_extension_first_op,pairing_projection_op,pairing_lift_coordinates,
     pairTheory.FST,pairTheory.SND,group_rid,group_op_element,
     group_inv_element] >>
  qpat_x_assum `q0 = _` (fn th => rewrite_tac[GSYM th]) >>
  asm_simp_tac std_ss [group_rid,group_op_element,group_inv_element] >>
  irule pairing_abelian_move_middle >>
  simp[group_op_element,group_inv_element]
QED

Theorem pairing_geometric_two_leaves:
  pairing_geometric_cocycle r a b g h E x y c /\
  P IN g.carrier /\ Q IN g.carrier /\ U IN g.carrier /\ V IN g.carrier /\
  pairing_fraction_regular r f /\ pairing_fraction_value r f = SOME u ==>
  pairing_fraction_regular r (pairing_fraction_mul r
    (pairing_fraction_mul r f (pairing_factor r a b (E P) (E Q) x y))
    (pairing_factor r a b (E U) (E V) x y)) /\
  pairing_fraction_value r (pairing_fraction_mul r
    (pairing_fraction_mul r f (pairing_factor r a b (E P) (E Q) x y))
    (pairing_factor r a b (E U) (E V) x y)) =
    SOME (h.op (h.op u (c P Q)) (c U V))
Proof
  strip_tac >> `Field r /\ h.op = r.prod.op`
    by metis_tac[pairing_geometric_embedding,pairing_geometric_cocycle_def,
                 group_excluding_op] >>
  `pairing_fraction_regular r (pairing_factor r a b (E P) (E Q) x y) /\
   pairing_fraction_value r (pairing_factor r a b (E P) (E Q) x y) =
     SOME (c P Q) /\
   pairing_fraction_regular r (pairing_factor r a b (E U) (E V) x y) /\
   pairing_fraction_value r (pairing_factor r a b (E U) (E V) x y) =
     SOME (c U V)` by metis_tac[pairing_geometric_leaf] >>
  `pairing_fraction_regular r
     (pairing_fraction_mul r f (pairing_factor r a b (E P) (E Q) x y)) /\
   pairing_fraction_value r
     (pairing_fraction_mul r f (pairing_factor r a b (E P) (E Q) x y)) =
     SOME (r.prod.op u (c P Q))`
    by metis_tac[pairing_fraction_regular_mul,pairing_fraction_mul_value] >>
  conj_tac >- metis_tac[pairing_fraction_regular_mul] >>
  metis_tac[pairing_fraction_mul_value]
QED

Theorem pairing_geometric_optimal_word:
  !psi:'b -> 'b.
  pairing_geometric_cocycle r a b (g:'b group) h E x y c /\
  GroupHomo psi g g /\ Q IN g.carrier /\
  q0 = g.exp Q N /\ q1 = psi Q /\ q2 = psi (psi Q) /\
  q3 = psi (psi (psi Q)) /\
  g.op (g.op (g.op q0 q1) (g.inv q2)) q3 = g.id /\
  pairing_fraction_value r (pairing_fraction_mul r
    (pairing_fraction_mul r (pairing_miller_fraction r a b (E Q) N x y)
      (pairing_factor r a b (E q0) (E q1) x y))
    (pairing_factor r a b (E (g.op q0 q1)) (E (g.inv q2)) x y)) = SOME z ==>
  FST (pairing_optimal_word (pairing_extension g h c)
    (pairing_frobenius h psi p) N (pairing_lift h Q)) =
  h.op (h.op z (pairing_vertical r (E q3) x))
    (h.inv (pairing_vertical r (E q2) x))
Proof
  gen_tac >> strip_tac >>
  `Field r /\ Group g` by metis_tac[pairing_geometric_embedding] >>
  `q0 IN g.carrier /\ q1 IN g.carrier /\ q2 IN g.carrier /\
   q3 IN g.carrier /\ g.inv q2 IN g.carrier /\ g.op q0 q1 IN g.carrier`
    by metis_tac[group_exp_element,group_homo_element,
                 group_inv_element,group_op_element] >>
  `pairing_fraction_regular r
     (pairing_miller_fraction r a b (E Q) N x y)`
    by metis_tac[pairing_geometric_miller_regular,
                 pairing_miller_fraction_regular] >>
  `?u. pairing_fraction_value r
     (pairing_miller_fraction r a b (E Q) N x y) = SOME u`
    by metis_tac[pairing_fraction_regular_value] >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST
    [`P` |-> `(q0:'b)`, `Q` |-> `(q1:'b)`,
     `U` |-> `(g:'b group).op q0 q1`, `V` |-> `(g:'b group).inv q2`,
     `f` |-> `pairing_miller_fraction (r:'a ring) a b
                ((E:'b -> 'a sw_point) Q) N x y`]
    pairing_geometric_two_leaves) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `z = h.op (h.op u (c q0 q1)) (c (g.op q0 q1) (g.inv q2))`
    by metis_tac[optionTheory.SOME_11] >>
  metis_tac[pairing_geometric_optimal_word_coordinates]
QED

Theorem pairing_point_power_comp:
  Field (r:'a ring) /\ sw_on_curve r a b P ==>
  sw_map_point (\z. r.prod.exp z (arithmetic$* m n)) P =
  sw_map_point (\z. r.prod.exp z n)
    (sw_map_point (\z. r.prod.exp z m) P)
Proof
  Cases_on `P` >> simp[sw_map_point_def,sw_on_curve_def] >>
  metis_tac[field_exp_mult]
QED

(* No identity for a whole Frobenius word is a premise. *)
Theorem pairing_geometric_covariance_iterates:
  !psi:'b -> 'b.
  pairing_geometric_cocycle r a b (g:'b group) h E x y c /\
  GroupHomo psi g g /\
  (!Q. Q IN g.carrier ==>
    E (psi Q) = sw_map_point (\z. r.prod.exp z p) (E Q)) ==>
  !n Q. Q IN g.carrier ==>
  E (FUNPOW psi n Q) =
    sw_map_point (\z. r.prod.exp z (arithmetic$EXP p n)) (E Q)
Proof
  gen_tac >> strip_tac >>
  `Field r` by metis_tac[pairing_geometric_embedding] >>
  `!n Q. Q IN g.carrier ==> FUNPOW psi n Q IN g.carrier`
    by (Induct >> simp[FUNPOW_SUC] >> metis_tac[group_homo_element]) >>
  Induct >- (
    rpt strip_tac >>
    `sw_on_curve r a b (E Q)` by metis_tac[pairing_geometric_embedding] >>
    Cases_on `E Q` >> fs[sw_map_point_def,sw_on_curve_def,field_exp_1]) >>
  rpt strip_tac >>
  `E (psi (FUNPOW psi n Q)) =
     sw_map_point (\z. r.prod.exp z p) (E (FUNPOW psi n Q))`
    by metis_tac[] >>
  `sw_on_curve r a b (E Q)` by metis_tac[pairing_geometric_embedding] >>
  simp[FUNPOW_SUC,EXP] >> metis_tac[pairing_point_power_comp,MULT_COMM]
QED

Theorem pairing_geometric_frobenius_cocycle:
  !psi:'b -> 'b.
  pairing_geometric_cocycle (r:'a ring) a b (g:'b group) h E x y c /\
  GroupHomo psi g g /\ FieldHomo (\z. r.prod.exp z p) r r /\
  r.prod.exp a p = a /\ r.prod.exp b p = b /\
  r.prod.exp x p = x /\ r.prod.exp y p = y /\
  (!Q. Q IN g.carrier ==>
    E (psi Q) = sw_map_point (\z. r.prod.exp z p) (E Q)) ==>
  !P Q. P IN g.carrier /\ Q IN g.carrier ==>
    c (psi P) (psi Q) = h.exp (c P Q) p
Proof
  gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `Field r /\ ShortWeierstrassCurve r a b /\
   sw_on_curve r a b (ECAffine x y) /\ h = r.prod excluding r.sum.id`
    by metis_tac[pairing_geometric_embedding,pairing_geometric_cocycle_def] >>
  `E P IN sw_points r a b /\ E Q IN sw_points r a b /\
   x IN r.carrier /\ y IN r.carrier`
    by (fs[sw_points_member] >>
        metis_tac[pairing_geometric_embedding,sw_on_curve_ECAffine]) >>
  `psi P IN g.carrier /\ psi Q IN g.carrier`
    by metis_tac[group_homo_element] >>
  `pairing_fraction_regular r (pairing_factor r a b (E P) (E Q) x y) /\
   pairing_fraction_value r (pairing_factor r a b (E P) (E Q) x y) =
     SOME (c P Q) /\
   pairing_fraction_value r
     (pairing_factor r a b (E (psi P)) (E (psi Q)) x y) =
     SOME (c (psi P) (psi Q))` by metis_tac[pairing_geometric_leaf] >>
  mp_tac (BETA_RULE (Q.INST
    [`f` |-> `\u. (r:'a ring).prod.exp u p`,
     `EP` |-> `(E:'b -> 'a sw_point) P`,
     `EQ` |-> `(E:'b -> 'a sw_point) Q`,
     `z` |-> `(c:'b -> 'b -> 'a) P Q`]
    (Q.INST [`P` |-> `EP`, `Q` |-> `EQ`]
      pairing_field_endo_factor_value))) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  metis_tac[optionTheory.SOME_11,group_excluding_exp]
QED

Theorem pairing_miller_fraction_infinity:
  !n. Field (r:'a ring) ==>
  pairing_miller_fraction r a b ECInfinity n x y = (r.prod.id,r.prod.id)
Proof
  Induct >> simp[pairing_miller_fraction_def,pairing_factor_infinity,
    pairing_fraction_mul_def,field_mult_lone,field_one_element]
QED

Theorem pairing_geometric_miller_affine:
  Field (r:'a ring) ==>
  pairing_geometric_miller r a b n Q (ECAffine x y) =
    pairing_miller_fraction r a b Q n x y
Proof
  strip_tac >> simp[pairing_geometric_miller_def] >>
  metis_tac[pairing_miller_fraction_infinity]
QED

(* The original named H2 record is the extension's source.  This is the
   positive |x| convention, not a silently substituted signed-x Ate value. *)
Theorem bls12381_geometric_positive_word_normalization:
  pairing_geometric_cocycle bls12381_fp12 bls12381_fp12.sum.id
    (bls12381_fp12.sum.exp bls12381_fp12.prod.id 4)
    bls12381_g2_subgroup h bls12381_twist_embedding x y c /\
  Q IN bls12381_g2_subgroup.carrier /\
  pairing_fraction_value bls12381_fp12
    (bls12381_geometric_positive_miller (bls12381_twist_embedding Q)
      (ECAffine x y)) = SOME u ==>
  FST (pairing_positive_word (pairing_extension bls12381_g2_subgroup h c)
    (pairing_frobenius h bls12381_pairing_psi bls12381_p)
    15132376222941642752 (pairing_lift h Q)) =
  bls12381_fp12.prod.op u
    (pairing_vertical bls12381_fp12
      (bls12381_twist_embedding (bls12381_pairing_psi Q)) x)
Proof
  strip_tac >>
  `Field bls12381_fp12 /\ h.op = bls12381_fp12.prod.op`
    by metis_tac[pairing_geometric_embedding,pairing_geometric_cocycle_def,
                 group_excluding_op] >>
  `bls12381_g2_subgroup.op
     (bls12381_g2_subgroup.exp Q 15132376222941642752)
     (bls12381_pairing_psi Q) = bls12381_g2_subgroup.id`
    by metis_tac[bls12381_pairing_psi_subgroup_relation,
                 bls12381_pairing_absx_def] >>
  `pairing_fraction_value bls12381_fp12
     (pairing_miller_fraction bls12381_fp12 bls12381_fp12.sum.id
       (bls12381_fp12.sum.exp bls12381_fp12.prod.id 4)
       (bls12381_twist_embedding Q) 15132376222941642752 x y) = SOME u`
    by metis_tac[bls12381_geometric_positive_miller_def,
                 pairing_geometric_miller_affine] >>
  metis_tac[pairing_geometric_positive_word,
            bls12381_pairing_psi_subgroup_homo]
QED

Theorem bn254_geometric_covariance_iterates:
  pairing_geometric_cocycle bn254_fp12 bn254_fp12.sum.id
    (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
    bn254_g2_subgroup h bn254_twist_embedding x y c ==>
  !k Q. Q IN bn254_g2_subgroup.carrier ==>
  bn254_twist_embedding (FUNPOW bn254_twist_psi k Q) =
    sw_map_point (\z. bn254_fp12.prod.exp z (arithmetic$EXP bn254_p k))
      (bn254_twist_embedding Q)
Proof
  strip_tac >>
  match_mp_tac (Q.INST
    [`r` |-> `bn254_fp12`, `g` |-> `bn254_g2_subgroup`,
     `E` |-> `bn254_twist_embedding`, `p` |-> `bn254_p`,
     `a` |-> `bn254_fp12.sum.id`,
     `b` |-> `bn254_fp12.sum.exp bn254_fp12.prod.id 3`]
    (INST_TYPE [alpha |-> ``:num list``]
      (Q.ISPEC `bn254_twist_psi` pairing_geometric_covariance_iterates))) >>
  asm_rewrite_tac[bn254_twist_psi_subgroup_homo] >>
  metis_tac[bn254_twist_psi_covariance,bn254_pairing_subgroup_domain]
QED

Theorem bn254_geometric_optimal_fraction_source:
  pairing_geometric_cocycle bn254_fp12 bn254_fp12.sum.id
    (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
    bn254_g2_subgroup h bn254_twist_embedding x y c /\
  Q IN bn254_g2_subgroup.carrier ==>
  bn254_geometric_optimal_miller (bn254_twist_embedding Q) (ECAffine x y) =
  pairing_fraction_mul bn254_fp12
    (pairing_fraction_mul bn254_fp12
      (pairing_miller_fraction bn254_fp12 bn254_fp12.sum.id
        (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
        (bn254_twist_embedding Q) 29793968203157093288 x y)
      (pairing_factor bn254_fp12 bn254_fp12.sum.id
        (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
        (bn254_twist_embedding
          (bn254_g2_subgroup.exp Q 29793968203157093288))
        (bn254_twist_embedding (bn254_twist_psi Q)) x y))
    (pairing_factor bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
      (bn254_twist_embedding (bn254_g2_subgroup.op
        (bn254_g2_subgroup.exp Q 29793968203157093288) (bn254_twist_psi Q)))
      (bn254_twist_embedding
        (bn254_g2_subgroup.inv (bn254_twist_psi (bn254_twist_psi Q)))) x y)
Proof
  strip_tac >>
  qabbrev_tac `r = bn254_fp12` >> qabbrev_tac `a = r.sum.id` >>
  qabbrev_tac `b = r.sum.exp r.prod.id 3` >>
  qabbrev_tac `g = bn254_g2_subgroup` >>
  qabbrev_tac `E = bn254_twist_embedding` >>
  qabbrev_tac `psi = bn254_twist_psi` >>
  `pairing_geometric_cocycle r a b g h E x y c /\ Q IN g.carrier`
    by fs[Abbr `r`,Abbr `a`,Abbr `b`,Abbr `g`,Abbr `E`] >>
  `Field r /\ Group g /\ Group (sw_group r a b)`
    by metis_tac[pairing_geometric_embedding] >>
  `GroupHomo psi g g`
    by simp[Abbr `psi`,Abbr `g`,bn254_twist_psi_subgroup_homo] >>
  `g.exp Q 29793968203157093288 IN g.carrier /\
   psi Q IN g.carrier /\ psi (psi Q) IN g.carrier`
    by metis_tac[group_exp_element,group_homo_element] >>
  `E (g.exp Q 29793968203157093288) =
     (sw_group r a b).exp (E Q) 29793968203157093288`
    by metis_tac[pairing_geometric_embedding_exp] >>
  `E (g.op (g.exp Q 29793968203157093288) (psi Q)) =
     sw_add r a b (E (g.exp Q 29793968203157093288)) (E (psi Q))`
    by metis_tac[pairing_geometric_embedding] >>
  `E (g.inv (psi (psi Q))) = sw_neg r (E (psi (psi Q)))`
    by metis_tac[pairing_geometric_embedding_inv] >>
  `E (psi Q) = sw_map_point (\z. r.prod.exp z bn254_p) (E Q)`
    by (fs[Abbr `E`,Abbr `psi`,Abbr `g`,Abbr `r`] >>
        metis_tac[bn254_twist_psi_covariance,bn254_pairing_subgroup_domain]) >>
  `E (psi (psi Q)) =
     sw_map_point (\z. r.prod.exp z (arithmetic$EXP bn254_p 2)) (E Q)`
    by (fs[Abbr `E`,Abbr `psi`,Abbr `g`,Abbr `r`,Abbr `a`,Abbr `b`] >>
        metis_tac[bn254_geometric_covariance_iterates,FUNPOW_2]) >>
  Cases_on `E Q = ECInfinity` >- (
    `E (g.exp Q 29793968203157093288) = ECInfinity /\
     E (psi Q) = ECInfinity /\ E (psi (psi Q)) = ECInfinity`
      by (fs[sw_map_point_def] >> metis_tac[group_id_exp,sw_group_id]) >>
    `E (g.inv (psi (psi Q))) = ECInfinity` by simp[sw_neg_def] >>
    simp[bn254_geometric_optimal_miller_def,pairing_miller_fraction_infinity,
         pairing_factor_infinity,pairing_fraction_mul_def,field_mult_lone,
         field_one_element,Abbr `r`]) >>
  fs[Abbr `r`,Abbr `a`,Abbr `b`] >>
  simp[bn254_geometric_optimal_miller_def,LET_THM]
QED

Theorem pairing_funpow_three:
  FUNPOW f 3 x = f (f (f x))
Proof
  once_rewrite_tac[numLib.num_CONV ``3n``] >>
  rewrite_tac[FUNPOW_SUC,FUNPOW_2]
QED

Theorem bn254_geometric_optimal_word_normalization:
  pairing_geometric_cocycle bn254_fp12 bn254_fp12.sum.id
    (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
    bn254_g2_subgroup h bn254_twist_embedding x y c /\
  Q IN bn254_g2_subgroup.carrier /\
  pairing_fraction_value bn254_fp12
    (bn254_geometric_optimal_miller (bn254_twist_embedding Q)
      (ECAffine x y)) = SOME z ==>
  FST (pairing_optimal_word (pairing_extension bn254_g2_subgroup h c)
    (pairing_frobenius h bn254_twist_psi bn254_p)
    29793968203157093288 (pairing_lift h Q)) =
  bn254_fp12.prod.op
    (bn254_fp12.prod.op z (pairing_vertical bn254_fp12
      (bn254_twist_embedding
        (bn254_twist_psi (bn254_twist_psi (bn254_twist_psi Q)))) x))
    (Inv bn254_fp12 (pairing_vertical bn254_fp12
      (bn254_twist_embedding (bn254_twist_psi (bn254_twist_psi Q))) x))
Proof
  strip_tac >>
  `bn254_g2_subgroup.id = ECInfinity`
    by simp[bn254_g2_subgroup_def,Generated_def,bn254_g2_group_def] >>
  `bn254_g2_subgroup.op
     (bn254_g2_subgroup.op
       (bn254_g2_subgroup.op
         (bn254_g2_subgroup.exp Q 29793968203157093288) (bn254_twist_psi Q))
       (bn254_g2_subgroup.inv (bn254_twist_psi (bn254_twist_psi Q))))
     (bn254_twist_psi (bn254_twist_psi (bn254_twist_psi Q))) =
     bn254_g2_subgroup.id`
    by (mp_tac (Q.SPEC `Q` bn254_twist_h_psi) >>
        simp[FUNPOW_2,pairing_funpow_three]) >>
  mp_tac (Q.INST
    [`r` |-> `bn254_fp12`, `a` |-> `bn254_fp12.sum.id`,
     `b` |-> `bn254_fp12.sum.exp bn254_fp12.prod.id 3`,
     `g` |-> `bn254_g2_subgroup`, `E` |-> `bn254_twist_embedding`,
     `N` |-> `29793968203157093288`, `p` |-> `bn254_p`,
     `q0` |-> `bn254_g2_subgroup.exp Q 29793968203157093288`,
     `q1` |-> `bn254_twist_psi Q`,
     `q2` |-> `bn254_twist_psi (bn254_twist_psi Q)`,
     `q3` |-> `bn254_twist_psi (bn254_twist_psi (bn254_twist_psi Q))`]
    (INST_TYPE [alpha |-> ``:num list``]
      (Q.ISPEC `bn254_twist_psi` pairing_geometric_optimal_word))) >>
  impl_tac >- (
    asm_rewrite_tac[bn254_twist_psi_subgroup_homo] >>
    metis_tac[bn254_geometric_optimal_fraction_source]) >>
  strip_tac >>
  `Field bn254_fp12 /\
   h = bn254_fp12.prod excluding bn254_fp12.sum.id /\
   Group bn254_g2_subgroup`
    by metis_tac[pairing_geometric_embedding,pairing_geometric_cocycle_def] >>
  `bn254_twist_psi (bn254_twist_psi Q) IN bn254_g2_subgroup.carrier`
    by metis_tac[bn254_twist_psi_subgroup_homo,group_homo_element] >>
  `pairing_vertical bn254_fp12
     (bn254_twist_embedding (bn254_twist_psi (bn254_twist_psi Q))) x IN
     h.carrier` by metis_tac[pairing_geometric_vertical] >>
  `pairing_vertical bn254_fp12
     (bn254_twist_embedding (bn254_twist_psi (bn254_twist_psi Q))) x IN
     ring_nonzero bn254_fp12` by metis_tac[field_nonzero_mult_property] >>
  `h.inv (pairing_vertical bn254_fp12
     (bn254_twist_embedding (bn254_twist_psi (bn254_twist_psi Q))) x) =
   Inv bn254_fp12 (pairing_vertical bn254_fp12
     (bn254_twist_embedding (bn254_twist_psi (bn254_twist_psi Q))) x)`
    by metis_tac[field_mult_inv] >>
  metis_tac[group_excluding_op]
QED

(* A cocycle value function exists from the actual regular leaf fractions;
   its SOME semantics is not an additional mathematical pairing-law premise. *)
Theorem pairing_geometric_cocycle_exists:
  ShortWeierstrassCurve (r:'a ring) a b /\ AbelianGroup (g:'b group) /\
  h = r.prod excluding r.sum.id /\ GroupHomo E g (sw_group r a b) /\
  sw_on_curve r a b (ECAffine x y) /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
    pairing_fraction_regular r (pairing_factor r a b (E P) (E Q) x y)) ==>
  ?c. pairing_geometric_cocycle r a b g h E x y c
Proof
  strip_tac >> `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  qexists_tac `\P Q. THE
    (pairing_fraction_value r (pairing_factor r a b (E P) (E Q) x y))` >>
  simp[pairing_geometric_cocycle_def] >> rpt strip_tac >>
  `pairing_fraction_regular r (pairing_factor r a b (E P) (E Q) x y)`
    by metis_tac[] >>
  `?z. pairing_fraction_value r (pairing_factor r a b (E P) (E Q) x y) =
     SOME z` by metis_tac[pairing_fraction_regular_value] >>
  pop_assum strip_assume_tac >> simp[]
QED

(* Still entirely primitive data: source/field homomorphisms, actual
   coordinate covariance and fixed coefficients/evaluation coordinates. *)
Definition pairing_geometric_frobenius_def:
  pairing_geometric_frobenius (r:'a ring) a b (g:'b group) h E x y c
    (psi:'b -> 'b) p <=>
  pairing_geometric_cocycle r a b g h E x y c /\
  GroupHomo psi g g /\ FieldHomo (\z. r.prod.exp z p) r r /\
  r.prod.exp a p = a /\ r.prod.exp b p = b /\
  r.prod.exp x p = x /\ r.prod.exp y p = y /\
  (!Q. Q IN g.carrier ==>
    E (psi Q) = sw_map_point (\z. r.prod.exp z p) (E Q))
End

Theorem pairing_geometric_frobenius_laws:
  pairing_geometric_frobenius r a b g h E x y c psi p ==>
  pairing_cocycle g h c /\ AbelianGroup g /\ GroupHomo psi g g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P) /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
    c (psi P) (psi Q) = h.exp (c P Q) p)
Proof
  strip_tac >>
  `pairing_geometric_cocycle r a b g h E x y c /\ GroupHomo psi g g`
    by fs[pairing_geometric_frobenius_def] >>
  `pairing_cocycle g h c /\ AbelianGroup g`
    by metis_tac[pairing_geometric_cocycle,pairing_geometric_cocycle_def] >>
  `!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P`
    by metis_tac[pairing_geometric_symmetric] >>
  `FieldHomo (\z. r.prod.exp z p) r r /\
   r.prod.exp a p = a /\ r.prod.exp b p = b /\
   r.prod.exp x p = x /\ r.prod.exp y p = y /\
   (!Q. Q IN g.carrier ==>
      E (psi Q) = sw_map_point (\z. r.prod.exp z p) (E Q))`
    by fs[pairing_geometric_frobenius_def] >>
  metis_tac[pairing_geometric_frobenius_cocycle]
QED
