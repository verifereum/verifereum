(* Generic prime-order bilinear-pairing argument, not a curve instance.
   pairing_prime_witness_kernel and pairing_prime_nondegenerate turn one
   nonidentity value into trivial kernels and separation in both sources,
   assuming finite prime-order source groups, a target group and bilinearity. *)

Theory cryptoPairingNondegeneracy
Ancestors
  group pred_set arithmetic divides prime

(* Conditional group algebra only: an independently specified pairing must
   still satisfy universal bilinearity and supply an actual nonidentity value.
   No finiteness, commutativity, or cardinality assumption on the target is
   needed.  The two source prime cardinalities need not even be equal. *)
Definition pairing_bilinear_def:
  pairing_bilinear (g2:'a group) (g1:'b group) (h:'c group) e <=>
    (!b. b IN g1.carrier ==> GroupHomo (\a. e a b) g2 h) /\
    (!a. a IN g2.carrier ==> GroupHomo (e a) g1 h)
End

Theorem pairing_bilinear_iff:
  pairing_bilinear (g2:'a group) (g1:'b group) (h:'c group) e <=>
    (!a b. a IN g2.carrier /\ b IN g1.carrier ==>
      e a b IN h.carrier) /\
    (!a a' b.
      a IN g2.carrier /\ a' IN g2.carrier /\ b IN g1.carrier ==>
      e (g2.op a a') b = h.op (e a b) (e a' b)) /\
    (!a b b'.
      a IN g2.carrier /\ b IN g1.carrier /\ b' IN g1.carrier ==>
      e a (g1.op b b') = h.op (e a b) (e a b'))
Proof
  simp[pairing_bilinear_def, GroupHomo_def] >> metis_tac[]
QED

(* Lagrange forces the kernel to have cardinality one or the entire prime
   source cardinality.  The actual witness excludes the latter case. *)
Theorem prime_source_homo_kernel:
  Group (g:'a group) /\ FINITE g.carrier /\ prime (CARD g.carrier) /\
  Group (h:'b group) /\ GroupHomo f g h /\
  a IN g.carrier /\ f a <> h.id ==>
  !x. x IN g.carrier ==> (f x = h.id <=> x = g.id)
Proof
  rpt strip_tac >>
  `kernel_group f g h <= g` by metis_tac[kernel_group_subgroup] >>
  `kernel f g h SUBSET g.carrier` by simp[SUBSET_DEF] >>
  `FINITE (kernel f g h)` by metis_tac[SUBSET_FINITE] >>
  `CARD (kernel f g h) divides CARD g.carrier` by
    (mp_tac (Q.SPECL [`g`, `kernel_group f g h`] Lagrange_thm) >>
     simp[kernel_group_def]) >>
  `CARD (kernel f g h) = 1 \/
   CARD (kernel f g h) = CARD g.carrier` by metis_tac[prime_def] >>
  `CARD (kernel f g h) = 1` by
    (spose_not_then assume_tac >>
     `kernel f g h = g.carrier` by metis_tac[SUBSET_EQ_CARD] >>
     metis_tac[kernel_property]) >>
  `g.id IN kernel f g h` by
    metis_tac[kernel_property, group_id_element, group_homo_id] >>
  `kernel f g h = {g.id}` by
    metis_tac[SING_IFF_CARD1, SING_DEF, IN_SING] >>
  metis_tac[kernel_property, IN_SING]
QED

Theorem prime_source_homo_injective:
  Group (g:'a group) /\ FINITE g.carrier /\ prime (CARD g.carrier) /\
  Group (h:'b group) /\ GroupHomo f g h /\
  a IN g.carrier /\ f a <> h.id ==>
  INJ f g.carrier h.carrier
Proof
  strip_tac >>
  `!x. x IN g.carrier ==> (f x = h.id <=> x = g.id)` by
    metis_tac[prime_source_homo_kernel] >>
  simp_tac std_ss [INJ_DEF] >> conj_tac >-
    metis_tac[group_homo_element] >>
  map_every qx_gen_tac [`x`, `y`] >> rpt strip_tac >>
  `g.inv x IN g.carrier` by metis_tac[group_inv_element] >>
  `g.op (g.inv x) y IN g.carrier` by metis_tac[group_op_element] >>
  `f (g.op (g.inv x) y) = h.op (f (g.inv x)) (f y)` by
    metis_tac[GroupHomo_def] >>
  `f (g.inv x) = h.inv (f x)` by metis_tac[group_homo_inv] >>
  `f x IN h.carrier` by metis_tac[group_homo_element] >>
  `f (g.op (g.inv x) y) = h.id` by metis_tac[group_linv] >>
  `g.op (g.inv x) y = g.id` by metis_tac[] >>
  metis_tac[group_op_linv_eq_id]
QED

Theorem pairing_bilinear_scalar:
  Group (g2:'a group) /\ Group (g1:'b group) /\ Group (h:'c group) /\
  pairing_bilinear g2 g1 h e /\ a IN g2.carrier /\ b IN g1.carrier ==>
  (!k. e (g2.exp a k) b = h.exp (e a b) k) /\
  (!k. e a (g1.exp b k) = h.exp (e a b) k)
Proof
  rw[pairing_bilinear_def] >-
    (mp_tac (Q.ISPECL [`g2:'a group`, `h:'c group`,
                       `\a:'a. e a (b:'b)`] group_homo_exp) >> simp[]) >>
  metis_tac[group_homo_exp]
QED

Theorem pairing_bilinear_source_exponent:
  Group (g2:'a group) /\ FINITE g2.carrier /\
  Group (g1:'b group) /\ Group (h:'c group) /\
  pairing_bilinear g2 g1 h e /\ a IN g2.carrier /\ b IN g1.carrier ==>
  h.exp (e a b) (CARD g2.carrier) = h.id
Proof
  strip_tac >>
  `g2.exp a (CARD g2.carrier) = g2.id` by
    metis_tac[finite_group_Fermat, FiniteGroup_def] >>
  `GroupHomo (\x. e x b) g2 h` by fs[pairing_bilinear_def] >>
  `e g2.id b = h.id` by
    (mp_tac (Q.ISPECL [`\x:'a. e x (b:'b)`, `g2:'a group`,
                       `h:'c group`] group_homo_id) >> simp[]) >>
  metis_tac[pairing_bilinear_scalar]
QED

Theorem pairing_prime_witness_injective:
  Group (g2:'a group) /\ FINITE g2.carrier /\ prime (CARD g2.carrier) /\
  Group (g1:'b group) /\ FINITE g1.carrier /\ prime (CARD g1.carrier) /\
  Group (h:'c group) /\ pairing_bilinear g2 g1 h e /\
  a IN g2.carrier /\ b IN g1.carrier /\ e a b <> h.id ==>
  INJ (\x. e x b) g2.carrier h.carrier /\
  INJ (e a) g1.carrier h.carrier
Proof
  rw[pairing_bilinear_def] >>
  irule prime_source_homo_injective >> simp[] >> metis_tac[]
QED

Theorem pairing_prime_witness_kernel:
  Group (g2:'a group) /\ FINITE g2.carrier /\ prime (CARD g2.carrier) /\
  Group (g1:'b group) /\ FINITE g1.carrier /\ prime (CARD g1.carrier) /\
  Group (h:'c group) /\ pairing_bilinear g2 g1 h e /\
  a IN g2.carrier /\ b IN g1.carrier /\ e a b <> h.id ==>
  (!x. x IN g2.carrier ==> (e x b = h.id <=> x = g2.id)) /\
  (!y. y IN g1.carrier ==> (e a y = h.id <=> y = g1.id))
Proof
  rw[pairing_bilinear_def] >-
    (mp_tac (Q.ISPECL [`g2:'a group`, `h:'c group`,
                       `\x:'a. e x (b:'b)`, `a:'a`]
      (Q.GENL [`g`, `h`, `f`, `a`] prime_source_homo_kernel)) >> simp[]) >>
  metis_tac[prime_source_homo_kernel]
QED

Theorem pairing_prime_nondegenerate:
  Group (g2:'a group) /\ FINITE g2.carrier /\ prime (CARD g2.carrier) /\
  Group (g1:'b group) /\ FINITE g1.carrier /\ prime (CARD g1.carrier) /\
  Group (h:'c group) /\ pairing_bilinear g2 g1 h e /\
  a IN g2.carrier /\ b IN g1.carrier /\ e a b <> h.id ==>
  (a <> g2.id /\ b <> g1.id) /\
  (!x. x IN g2.carrier /\ x <> g2.id ==> e x b <> h.id) /\
  (!y. y IN g1.carrier /\ y <> g1.id ==> e a y <> h.id) /\
  (!x. x IN g2.carrier /\ x <> g2.id ==>
    ?y. y IN g1.carrier /\ e x y <> h.id) /\
  (!y. y IN g1.carrier /\ y <> g1.id ==>
    ?x. x IN g2.carrier /\ e x y <> h.id)
Proof
  metis_tac[pairing_prime_witness_kernel]
QED
