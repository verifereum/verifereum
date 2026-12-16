(* Generic finite-group torsion criteria used by curve subgroup checks.
   crypto_abelian_subgroup_normal establishes normality in abelian groups.
   crypto_coprime_index_torsion_subset proves that an n-torsion group member
   lies in a subgroup of cardinality n when the ambient finite abelian group
   has cardinality c*n, n is positive and gcd(n,c)=1. The conclusion depends
   on the full-group cardinality and coprime index, not generator order alone. *)

Theory cryptoSubgroup
Ancestors
  group monoid arithmetic pred_set gcd divides

Theorem crypto_group_exp_two:
  Group g /\ P IN g.carrier ==> g.exp P 2 = g.op P P
Proof
  strip_tac >>
  `(2:num) = 1 + 1` by decide_tac >>
  metis_tac[group_exp_add, group_exp_1]
QED

Theorem crypto_group_binary_exp:
  Group g /\ P IN g.carrier ==>
  g.exp P n =
    if ODD n then g.op P (g.exp (g.op P P) (n DIV 2))
    else g.exp (g.op P P) (n DIV 2)
Proof
  strip_tac >>
  `g.exp (g.op P P) (n DIV 2) = g.exp P (2 * (n DIV 2))`
    by metis_tac[crypto_group_exp_two, group_exp_mult] >>
  `n = (if ODD n then 1 else 0) + 2 * (n DIV 2)` by
    (mp_tac (Q.SPEC `n` (MATCH_MP (Q.SPEC `2` DIVISION)
       (DECIDE ``(0:num) < 2``))) >>
     Cases_on `ODD n` >> simp[MOD_2, EVEN_ODD] >> decide_tac) >>
  qpat_x_assum `n = _` (fn th =>
    CONV_TAC (LAND_CONV (RAND_CONV (K th)))) >>
  Cases_on `ODD n` >>
  asm_simp_tac std_ss [ADD_CLAUSES] >>
  asm_simp_tac std_ss [group_exp_add, group_exp_1]
QED

Theorem crypto_group_accumulator_step:
  Group g /\ A IN g.carrier /\ P IN g.carrier ==>
  g.op (if ODD n then g.op A P else A)
    (g.exp (g.op P P) (n DIV 2)) = g.op A (g.exp P n)
Proof
  strip_tac >>
  `g.op P P IN g.carrier` by metis_tac[group_op_element] >>
  `g.exp (g.op P P) (n DIV 2) IN g.carrier`
    by metis_tac[group_exp_element] >>
  `g.exp P n =
    if ODD n then g.op P (g.exp (g.op P P) (n DIV 2))
    else g.exp (g.op P P) (n DIV 2)` by
    (irule crypto_group_binary_exp >> asm_rewrite_tac[]) >>
  qpat_x_assum `g.exp P n = _` (fn th => once_rewrite_tac[th]) >>
  Cases_on `ODD n` >> fs[] >>
  metis_tac[group_assoc]
QED

(* A prime-order generated subgroup is identified using the cardinality of
   the full curve and its coprime index, not generator order alone. *)
Theorem crypto_normal_torsion_subset:
  !(g:'a group) h n.
  FiniteGroup g /\ normal_subgroup h g /\
  coprime n (CARD (quotient_group g h).carrier) ==>
  !x. x IN g.carrier /\ g.exp x n = g.id ==> x IN h.carrier
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `Subgroup h g /\ Group g /\ Group (quotient_group g h)` by
    metis_tac[normal_subgroup_groups, quotient_group_group] >>
  `FINITE (quotient_group g h).carrier` by
   (fs[FiniteGroup_def, quotient_group_def] >>
    metis_tac[coset_partition_eq_coset_image, IMAGE_FINITE]) >>
  `left_coset g h.carrier x IN (quotient_group g h).carrier` by
   (fs[quotient_group_def, coset_partition_eq_coset_image] >>
    metis_tac[IN_IMAGE]) >>
  `(quotient_group g h).exp (left_coset g h.carrier x) n =
   (quotient_group g h).id` by
    metis_tac[normal_subgroup_coset_homo, group_homo_exp, group_homo_id] >>
  `order (quotient_group g h) (left_coset g h.carrier x) divides n` by
    metis_tac[group_order_divides_exp] >>
  `order (quotient_group g h) (left_coset g h.carrier x) divides
   CARD (quotient_group g h).carrier` by
    metis_tac[group_order_divides, FiniteGroup_def] >>
  `order (quotient_group g h) (left_coset g h.carrier x) = 1` by
   (fs[] >> metis_tac[GCD_IS_GREATEST_COMMON_DIVISOR, DIVIDES_ONE]) >>
  `left_coset g h.carrier x = (quotient_group g h).id` by
    metis_tac[group_order_eq_1] >>
  `x IN left_coset g h.carrier x` by
    metis_tac[subgroup_coset_nonempty, left_coset_def] >>
  `(quotient_group g h).id = h.carrier` by simp[quotient_group_def] >>
  metis_tac[]
QED

Theorem crypto_abelian_subgroup_normal:
  !(g:'a group) h.
  AbelianGroup g /\ Subgroup h g ==> normal_subgroup h g
Proof
  rw[normal_subgroup_alt, coset_def, right_coset_def, EXTENSION] >>
  metis_tac[AbelianGroup_def, Subgroup_def, SUBSET_DEF]
QED

Theorem crypto_coprime_index_torsion_subset:
  !(g:'a group) h n c.
  FiniteAbelianGroup g /\ Subgroup h g /\
  CARD h.carrier = n /\ CARD g.carrier = c*n /\
  0 < n /\ coprime n c ==>
  !x. x IN g.carrier /\ g.exp x n = g.id ==> x IN h.carrier
Proof
  rpt gen_tac >> strip_tac >>
  `FiniteGroup g /\ AbelianGroup g /\ FINITE g.carrier` by
    metis_tac[FiniteAbelianGroup_def, AbelianGroup_def, FiniteGroup_def] >>
  `normal_subgroup h g` by
    metis_tac[crypto_abelian_subgroup_normal] >>
  `CARD (quotient_group g h).carrier = c` by
   (simp[quotient_group_def, coset_partition_card] >>
    metis_tac[MULT_DIV, MULT_COMM]) >>
  metis_tac[crypto_normal_torsion_subset]
QED
