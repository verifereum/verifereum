(* Scalar-field actions on cyclic groups used by KZG.
   kzg_GF_scalar_homo gives additive homomorphisms when n>1 and x^n=1;
   kzg_GF_generated_bij gives a bijection onto the generated subgroup when
   x has positive order n. kzg_bls_g1_scalar_homo and
   kzg_bls_g2_scalar_homo, together with the scalar_bij theorems, specialize
   these facts to the named BLS12-381 prime-order subgroups. Target scalar
   homomorphism/period results require target carrier membership. No
   computable discrete-log, setup secrecy or binding assertion is made. *)

Theory kzgScalarActions
Ancestors
  kzgPolynomialCorrectness cryptoPairingGroups bls12381G1Instance
  pairingTwistInstances shortWeierstrassGroup fieldInstances namedPrimes
  group monoid field ring arithmetic divides pred_set

(* Pure scalar-action mathematics for KZG.  The source maps below use the
   upstream curve groups, generators and generated subgroups, not production
   arithmetic.  The target map is valid for every target element, including
   the identity, and needs no pairing assumption.

   kzg_bls_bilinear is a named, explicit prerequisite, not a theorem about the
   geometric or executable BLS pairing.  The bridge at the end discharges
   scalar actions only; independent pairing bilinearity/normalization and the
   actual setup's subgroup membership remain separate obligations. *)

Theorem kzg_group_exp_period:
  Group (g:'a group) /\ x IN g.carrier /\ 0 < n /\
  g.exp x n = g.id ==> !k. g.exp x (k MOD n) = g.exp x k
Proof
  strip_tac >> gen_tac >>
  `k = (k DIV n) * n + k MOD n` by metis_tac[DIVISION] >>
  `g.exp x k = g.op (g.exp x ((k DIV n) * n)) (g.exp x (k MOD n))`
    by metis_tac[group_exp_add] >>
  `g.exp x ((k DIV n) * n) = g.id`
    by metis_tac[group_exp_mult, group_id_exp, MULT_COMM] >>
  metis_tac[group_lid, group_exp_element]
QED

Theorem kzg_GF_scalar_homo:
  1 < n /\ Group (g:'a group) /\ x IN g.carrier /\
  g.exp x n = g.id ==>
  GroupHomo (\a. g.exp x a) (GF n).sum g
Proof
  strip_tac >> `0 < n` by decide_tac >>
  REWRITE_TAC[GroupHomo_def] >> BETA_TAC >> conj_tac
  >- simp[group_exp_element] >>
  map_every qx_gen_tac [`a`, `b`] >> strip_tac >>
  REWRITE_TAC[GF_add] >>
  `g.exp x ((a + b) MOD n) = g.exp x (a + b)`
    by metis_tac[kzg_group_exp_period] >>
  asm_simp_tac std_ss[group_exp_add]
QED

Theorem kzg_GF_generated_homo:
  1 < n /\ Group (g:'a group) /\ x IN g.carrier /\
  g.exp x n = g.id ==>
  GroupHomo (\a. g.exp x a) (GF n).sum (Generated g x)
Proof
  strip_tac >>
  `GroupHomo (\a. g.exp x a) (GF n).sum g`
    by metis_tac[kzg_GF_scalar_homo] >>
  fs[GroupHomo_def, Generated_def] >> metis_tac[]
QED

Theorem kzg_GF_generated_bij:
  Group (g:'a group) /\ x IN g.carrier /\ order g x = n /\ 0 < n ==>
  BIJ (\a. g.exp x a) (GF n).carrier (Generated g x).carrier
Proof
  strip_tac >>
  `(GF n).carrier = count n` by simp[EXTENSION, GF_eval] >>
  asm_rewrite_tac[] >> metis_tac[group_order_to_generated_bij]
QED

Definition kzg_bls_g1_scalar_def:
  kzg_bls_g1_scalar a =
    bls12381_g1_group.exp bls12381_g1_generator a
End

Definition kzg_bls_g2_scalar_def:
  kzg_bls_g2_scalar a =
    bls12381_g2_group.exp bls12381_g2_generator a
End

Definition kzg_bls_target_scalar_def:
  kzg_bls_target_scalar e0 a = bls12381_pairing_target.exp e0 a
End

Theorem kzg_bls_scalar_field:
  Field (GF bls12381_n) /\ 1 < bls12381_n
Proof
  simp[GF_field, bls12381_n_prime, ONE_LT_PRIME]
QED

Theorem kzg_bls_source_groups:
  Group bls12381_g1_group /\ Group bls12381_g2_group /\
  Group bls12381_g1_subgroup /\ Group bls12381_g2_subgroup
Proof
  metis_tac[bls12381_g1_subgroup_is_subgroup,
            bls12381_g2_subgroup_is_subgroup, Subgroup_def]
QED

Theorem kzg_bls_ambient_generators_member:
  bls12381_g1_generator IN bls12381_g1_group.carrier /\
  bls12381_g2_generator IN bls12381_g2_group.carrier
Proof
  simp[bls12381_g1_group_def, bls12381_g2_group_def, sw_group_carrier,
       bls12381_g1_generator_member, bls12381_g2_generator_member]
QED

Theorem kzg_bls_generators_member:
  bls12381_g1_generator IN bls12381_g1_subgroup.carrier /\
  bls12381_g2_generator IN bls12381_g2_subgroup.carrier
Proof
  REWRITE_TAC[bls12381_g1_subgroup_def, bls12381_g2_subgroup_def] >>
  metis_tac[generated_gen_element, kzg_bls_source_groups,
            kzg_bls_ambient_generators_member]
QED

Theorem kzg_bls_g1_scalar_homo:
  GroupHomo kzg_bls_g1_scalar (GF bls12381_n).sum bls12381_g1_subgroup
Proof
  `kzg_bls_g1_scalar =
     (\a. bls12381_g1_group.exp bls12381_g1_generator a)`
    by simp[FUN_EQ_THM, kzg_bls_g1_scalar_def] >>
  pop_assum SUBST1_TAC >> REWRITE_TAC[bls12381_g1_subgroup_def] >>
  irule kzg_GF_generated_homo >>
  simp[kzg_bls_source_groups, kzg_bls_scalar_field,
       bls12381_g1_generator_annihilated, bls12381_g1_group_def,
       sw_group_carrier, sw_group_id, bls12381_g1_generator_member]
QED

Theorem kzg_bls_g2_scalar_homo:
  GroupHomo kzg_bls_g2_scalar (GF bls12381_n).sum bls12381_g2_subgroup
Proof
  `kzg_bls_g2_scalar =
     (\a. bls12381_g2_group.exp bls12381_g2_generator a)`
    by simp[FUN_EQ_THM, kzg_bls_g2_scalar_def] >>
  pop_assum SUBST1_TAC >> REWRITE_TAC[bls12381_g2_subgroup_def] >>
  irule kzg_GF_generated_homo >>
  simp[kzg_bls_source_groups, kzg_bls_scalar_field,
       bls12381_g2_generator_annihilated, bls12381_g2_group_def,
       sw_group_carrier, sw_group_id, bls12381_g2_generator_member]
QED

Theorem kzg_bls_g1_scalar_bij:
  BIJ kzg_bls_g1_scalar (GF bls12381_n).carrier
    bls12381_g1_subgroup.carrier
Proof
  `kzg_bls_g1_scalar =
     (\a. bls12381_g1_group.exp bls12381_g1_generator a)`
    by simp[FUN_EQ_THM, kzg_bls_g1_scalar_def] >>
  pop_assum SUBST1_TAC >> REWRITE_TAC[bls12381_g1_subgroup_def] >>
  irule kzg_GF_generated_bij >>
  simp[kzg_bls_source_groups, bls12381_scalar_pos,
       bls12381_g1_generator_order, bls12381_g1_group_def,
       sw_group_carrier, bls12381_g1_generator_member]
QED

Theorem kzg_bls_g2_scalar_bij:
  BIJ kzg_bls_g2_scalar (GF bls12381_n).carrier
    bls12381_g2_subgroup.carrier
Proof
  `kzg_bls_g2_scalar =
     (\a. bls12381_g2_group.exp bls12381_g2_generator a)`
    by simp[FUN_EQ_THM, kzg_bls_g2_scalar_def] >>
  pop_assum SUBST1_TAC >> REWRITE_TAC[bls12381_g2_subgroup_def] >>
  irule kzg_GF_generated_bij >>
  simp[kzg_bls_source_groups, bls12381_scalar_pos,
       bls12381_g2_generator_order, bls12381_g2_group_def,
       sw_group_carrier, bls12381_g2_generator_member]
QED

Theorem kzg_bls_g1_scalar_subgroup_exp:
  kzg_bls_g1_scalar a =
    bls12381_g1_subgroup.exp bls12381_g1_generator a
Proof
  REWRITE_TAC[kzg_bls_g1_scalar_def] >>
  metis_tac[subgroup_exp, bls12381_g1_subgroup_is_subgroup,
            kzg_bls_generators_member]
QED

Theorem kzg_bls_g2_scalar_subgroup_exp:
  kzg_bls_g2_scalar a =
    bls12381_g2_subgroup.exp bls12381_g2_generator a
Proof
  REWRITE_TAC[kzg_bls_g2_scalar_def] >>
  metis_tac[subgroup_exp, bls12381_g2_subgroup_is_subgroup,
            kzg_bls_generators_member]
QED

Theorem kzg_bls_scalar_generators:
  kzg_bls_g1_scalar (GF bls12381_n).prod.id = bls12381_g1_generator /\
  kzg_bls_g2_scalar (GF bls12381_n).prod.id = bls12381_g2_generator
Proof
  simp[GF_eval, kzg_bls_g1_scalar_def, kzg_bls_g2_scalar_def,
       group_exp_1, kzg_bls_source_groups,
       kzg_bls_ambient_generators_member]
QED

Theorem kzg_bls_target_scalar_homo:
  e0 IN bls12381_pairing_target.carrier ==>
  GroupHomo (kzg_bls_target_scalar e0) (GF bls12381_n).sum
    bls12381_pairing_target
Proof
  strip_tac >>
  `kzg_bls_target_scalar e0 = (\a. bls12381_pairing_target.exp e0 a)`
    by simp[FUN_EQ_THM, kzg_bls_target_scalar_def] >>
  pop_assum SUBST1_TAC >> irule kzg_GF_scalar_homo >>
  simp[kzg_bls_scalar_field] >>
  metis_tac[bls12381_pairing_target_group, FiniteGroup_def,
            finite_group_Fermat, bls12381_pairing_target_card]
QED

Theorem kzg_bls_target_scalar_period:
  e0 IN bls12381_pairing_target.carrier ==>
  !n. kzg_bls_target_scalar e0 (n MOD bls12381_n) =
      kzg_bls_target_scalar e0 n
Proof
  strip_tac >> REWRITE_TAC[kzg_bls_target_scalar_def] >>
  irule kzg_group_exp_period >>
  metis_tac[bls12381_pairing_target_group, FiniteGroup_def,
            finite_group_Fermat, bls12381_pairing_target_card,
            bls12381_scalar_pos]
QED

(* Existence and uniqueness of the canonical scalar coordinate do not supply
   a discrete-log algorithm or any secrecy/honest-generation guarantee. *)
Theorem kzg_bls_setup_scalar_exists:
  setup IN bls12381_g2_subgroup.carrier ==>
  ?tau. tau < bls12381_n /\ setup = kzg_bls_g2_scalar tau
Proof
  metis_tac[kzg_bls_g2_scalar_bij, BIJ_DEF, SURJ_DEF, GF_eval]
QED

Theorem kzg_bls_setup_scalar_unique:
  tau < bls12381_n /\ tau' < bls12381_n /\
  kzg_bls_g2_scalar tau = kzg_bls_g2_scalar tau' ==> tau = tau'
Proof
  metis_tac[kzg_bls_g2_scalar_bij, BIJ_DEF, INJ_DEF, GF_eval]
QED

Theorem kzg_bls_setup_scalar:
  setup IN bls12381_g2_subgroup.carrier ==>
  ?!tau. tau < bls12381_n /\ setup = kzg_bls_g2_scalar tau
Proof
  strip_tac >> REWRITE_TAC[boolTheory.EXISTS_UNIQUE_DEF] >> BETA_TAC >>
  conj_tac
  >- metis_tac[kzg_bls_setup_scalar_exists] >>
  metis_tac[kzg_bls_setup_scalar_unique]
QED

Theorem kzg_bilinear_powers:
  Group (g1:'a group) /\ Group (g2:'b group) /\ Group (gt:'c group) /\
  p IN g1.carrier /\ q IN g2.carrier /\ GroupHomo (pairing q) g1 gt /\
  (!u. u IN g1.carrier ==> GroupHomo (\v. pairing v u) g2 gt) /\
  pairing q p = e0 ==>
  !a b. pairing (g2.exp q b) (g1.exp p a) = gt.exp e0 (a * b)
Proof
  strip_tac >> rpt gen_tac >>
  `g1.exp p a IN g1.carrier` by simp[group_exp_element] >>
  `pairing q (g1.exp p a) = gt.exp e0 a` by metis_tac[group_homo_exp] >>
  `pairing (g2.exp q b) (g1.exp p a) =
     gt.exp (pairing q (g1.exp p a)) b`
    by (mp_tac (Q.ISPECL
          [`g2:'b group`, `gt:'c group`,
           `\v:'b. pairing v ((g1:'a group).exp p a)`] group_homo_exp) >>
        asm_simp_tac std_ss[] >> metis_tac[]) >>
  `e0 IN gt.carrier`
    by (qpat_x_assum `GroupHomo (pairing q) g1 gt` mp_tac >>
        REWRITE_TAC[GroupHomo_def] >> metis_tac[]) >>
  asm_simp_tac std_ss[group_exp_mult]
QED

(* Standard bilinearity into the real named target group.  This predicate is
   intentionally not asserted for any particular pairing implementation or
   geometric pairing model here. *)
Definition kzg_bls_bilinear_def:
  kzg_bls_bilinear pairing <=>
  (!q. q IN bls12381_g2_subgroup.carrier ==>
    GroupHomo (pairing q) bls12381_g1_subgroup bls12381_pairing_target) /\
  (!p. p IN bls12381_g1_subgroup.carrier ==>
    GroupHomo (\q. pairing q p) bls12381_g2_subgroup
      bls12381_pairing_target)
End

Theorem kzg_bls_scalar_bilinearity:
  kzg_bls_bilinear pairing /\ e0 IN bls12381_pairing_target.carrier /\
  pairing bls12381_g2_generator bls12381_g1_generator = e0 ==>
  !a b. pairing (kzg_bls_g2_scalar b) (kzg_bls_g1_scalar a) =
        kzg_bls_target_scalar e0 ((GF bls12381_n).prod.op a b)
Proof
  strip_tac >>
  `!a b. pairing
     (bls12381_g2_subgroup.exp bls12381_g2_generator b)
     (bls12381_g1_subgroup.exp bls12381_g1_generator a) =
     bls12381_pairing_target.exp e0 (a * b)`
    by (irule kzg_bilinear_powers >>
        asm_simp_tac std_ss
          [kzg_bls_source_groups, kzg_bls_generators_member] >>
        fs[kzg_bls_bilinear_def] >>
        metis_tac[bls12381_pairing_target_group, FiniteGroup_def,
                  kzg_bls_generators_member]) >>
  REWRITE_TAC[kzg_bls_g1_scalar_subgroup_exp,
              kzg_bls_g2_scalar_subgroup_exp, GF_eval] >>
  metis_tac[kzg_bls_target_scalar_def, kzg_bls_target_scalar_period]
QED

(* All scalar-action premises of the honest polynomial theorem are now real
   named BLS instances.  What remains conditional is the pairing law itself,
   not the requested honest KZG conclusion. *)
Theorem kzg_bls_scalar_pairing:
  kzg_bls_bilinear pairing /\ e0 IN bls12381_pairing_target.carrier /\
  pairing bls12381_g2_generator bls12381_g1_generator = e0 ==>
  kzg_scalar_pairing (GF bls12381_n)
    bls12381_g1_subgroup bls12381_g2_subgroup bls12381_pairing_target
    kzg_bls_g1_scalar kzg_bls_g2_scalar (kzg_bls_target_scalar e0) pairing
Proof
  strip_tac >> REWRITE_TAC[kzg_scalar_pairing_def] >>
  asm_simp_tac std_ss
    [kzg_bls_scalar_field, kzg_bls_source_groups,
     kzg_bls_g1_scalar_homo, kzg_bls_g2_scalar_homo,
     kzg_bls_target_scalar_homo, kzg_bls_scalar_bilinearity] >>
  metis_tac[bls12381_pairing_target_group, FiniteGroup_def]
QED
