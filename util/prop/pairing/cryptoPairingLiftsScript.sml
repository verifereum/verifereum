(* Generic central-extension machinery for cocycles and lifted Miller words.
   pairing_reduced_positive_additive and pairing_reduced_optimal_additive
   prove additivity under symmetric cocycle/Frobenius hypotheses, target
   torsion and scalar congruences, and closure of the lifted words in the
   kernel. These conditional results do not by themselves establish concrete
   curve bilinearity or nondegeneracy. *)

Theory cryptoPairingLifts
Ancestors
  monoid group arithmetic pred_set

(* These statements quantify a source endomorphism, not Euler's totient. *)
val _ = Parse.hide "phi";

(* Native groups, with the target coordinate written multiplicatively.  The
   cocycle law below is primitive; no extension-group law is a premise. *)
Definition pairing_cocycle_def:
  pairing_cocycle (g:'a group) (h:'b group) c <=>
    Group g /\ AbelianGroup h /\
    (!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q IN h.carrier) /\
    (!P. P IN g.carrier ==> c g.id P = h.id /\ c P g.id = h.id) /\
    (!P Q R. P IN g.carrier /\ Q IN g.carrier /\ R IN g.carrier ==>
      h.op (c P Q) (c (g.op P Q) R) =
      h.op (c Q R) (c P (g.op Q R)))
End

Definition pairing_extension_def:
  pairing_extension (g:'a group) (h:'b group) c =
    <| carrier := h.carrier CROSS g.carrier;
       id := (h.id,g.id);
       op := \x y.
         (h.op (h.op (FST x) (FST y)) (c (SND x) (SND y)),
          g.op (SND x) (SND y)) |>
End

Definition pairing_kernel_def:
  pairing_kernel (g:'a group) (z:'b) = (z,g.id)
End

Definition pairing_lift_def:
  pairing_lift (h:'b group) (P:'a) = (h.id,P)
End

Theorem pairing_group_comm:
  AbelianGroup h /\ x IN h.carrier /\ y IN h.carrier ==>
  h.op x y = h.op y x
Proof
  simp[AbelianGroup_def]
QED

Theorem pairing_abelian_shuffle:
  AbelianGroup h /\ a IN h.carrier /\ b IN h.carrier /\
  c IN h.carrier /\ d IN h.carrier ==>
  h.op (h.op a b) (h.op c d) = h.op (h.op a c) (h.op b d)
Proof
  strip_tac >> `Group h` by fs[AbelianGroup_def] >>
  `h.op b c = h.op c b` by metis_tac[pairing_group_comm] >>
  asm_simp_tac std_ss [group_assoc,group_op_element] >>
  AP_TERM_TAC >> asm_simp_tac std_ss [GSYM group_assoc] >>
  asm_rewrite_tac []
QED

Theorem pairing_abelian_swap:
  AbelianGroup h /\ a IN h.carrier /\ b IN h.carrier /\
  d IN h.carrier ==>
  h.op (h.op a b) d = h.op (h.op a d) b
Proof
  strip_tac >> `Group h` by fs[AbelianGroup_def] >>
  `h.op b d = h.op d b` by metis_tac[pairing_group_comm] >>
  asm_simp_tac std_ss [group_assoc] >> asm_rewrite_tac []
QED

Theorem pairing_cocycle_carrier:
  pairing_cocycle g h c /\ P IN g.carrier /\ Q IN g.carrier ==>
  c P Q IN h.carrier
Proof
  simp[pairing_cocycle_def]
QED

Theorem pairing_cocycle_normalized:
  pairing_cocycle g h c /\ P IN g.carrier ==>
  c g.id P = h.id /\ c P g.id = h.id
Proof
  simp[pairing_cocycle_def]
QED

Theorem pairing_cocycle_law:
  pairing_cocycle g h c /\ P IN g.carrier /\ Q IN g.carrier /\
  R IN g.carrier ==>
  h.op (c P Q) (c (g.op P Q) R) = h.op (c Q R) (c P (g.op Q R))
Proof
  simp[pairing_cocycle_def]
QED

Theorem pairing_extension_assoc_coordinate:
  pairing_cocycle g h c /\ P IN g.carrier /\ Q IN g.carrier /\
  R IN g.carrier /\ a IN h.carrier /\ b IN h.carrier /\
  d IN h.carrier ==>
  h.op (h.op (h.op (h.op a b) (c P Q)) d) (c (g.op P Q) R) =
  h.op (h.op a (h.op (h.op b d) (c Q R))) (c P (g.op Q R))
Proof
  strip_tac >>
  `Group g /\ AbelianGroup h /\ Group h`
    by fs[pairing_cocycle_def,AbelianGroup_def] >>
  `c P Q IN h.carrier /\ c (g.op P Q) R IN h.carrier /\
   c Q R IN h.carrier /\ c P (g.op Q R) IN h.carrier`
    by metis_tac[pairing_cocycle_carrier,group_op_element] >>
  `h.op (h.op (h.op a b) (c P Q)) d =
   h.op (h.op (h.op a b) d) (c P Q)`
    by (irule pairing_abelian_swap >> simp[group_op_element]) >>
  qpat_x_assum `h.op (h.op (h.op a b) (c P Q)) d = _`
    (fn th => ONCE_REWRITE_TAC [th]) >>
  asm_simp_tac std_ss [group_assoc,group_op_element] >>
  `h.op (c P Q) (c (g.op P Q) R) = h.op (c Q R) (c P (g.op Q R))`
    by metis_tac[pairing_cocycle_law] >>
  asm_rewrite_tac []
QED

Theorem pairing_extension_monoid:
  pairing_cocycle g h c ==> Monoid (pairing_extension g h c)
Proof
  strip_tac >>
  `Group g /\ AbelianGroup h /\ Group h`
    by fs[pairing_cocycle_def,AbelianGroup_def] >>
  rw[Monoid_def,pairing_extension_def,IN_CROSS] >| [
    metis_tac[group_op_element,pairing_cocycle_carrier],
    simp[group_op_element],
    irule pairing_extension_assoc_coordinate >> simp[],
    simp[group_assoc],
    simp[group_id_element],
    simp[group_id_element],
    `c g.id (SND x) = h.id`
      by metis_tac[pairing_cocycle_normalized] >>
    simp[group_lid,group_rid,pairTheory.PAIR],
    `c (SND x) g.id = h.id`
      by metis_tac[pairing_cocycle_normalized] >>
    simp[group_lid,group_rid,pairTheory.PAIR]
  ]
QED

Theorem pairing_extension_group:
  pairing_cocycle g h c ==> Group (pairing_extension g h c)
Proof
  strip_tac >>
  `Group g /\ Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  rw[group_def_by_inverse,pairing_extension_monoid] >>
  Cases_on `x` >> fs[pairing_extension_def,IN_CROSS] >>
  qexists_tac `(h.inv (h.op q (c (g.inv r) r)),g.inv r)` >>
  `c (g.inv r) r IN h.carrier`
    by metis_tac[pairing_cocycle_carrier,group_inv_element] >>
  simp[group_inv_element,group_op_element,group_linv] >>
  simp[group_assoc,group_inv_element,group_op_element,group_linv]
QED

Theorem pairing_extension_abelian:
  pairing_cocycle g h c /\ AbelianGroup g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P) ==>
  AbelianGroup (pairing_extension g h c)
Proof
  strip_tac >> rw[AbelianGroup_def,pairing_extension_group] >>
  fs[pairing_extension_def,IN_CROSS] >>
  `AbelianGroup h` by fs[pairing_cocycle_def] >>
  metis_tac[pairing_group_comm]
QED

Theorem pairing_kernel_homo:
  pairing_cocycle g h c ==>
  GroupHomo (pairing_kernel g) h (pairing_extension g h c)
Proof
  strip_tac >>
  `Group g /\ Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  `c g.id g.id = h.id`
    by metis_tac[pairing_cocycle_normalized,group_id_element] >>
  rw[GroupHomo_def,pairing_kernel_def,pairing_extension_def,IN_CROSS] >>
  simp[group_id_element,group_op_element,group_id_id,group_rid]
QED

Theorem pairing_projection_homo:
  GroupHomo SND (pairing_extension g h c) g
Proof
  simp[GroupHomo_def,pairing_extension_def,IN_CROSS]
QED

Theorem pairing_lift_carrier:
  pairing_cocycle g h c /\ P IN g.carrier ==>
  pairing_lift h P IN (pairing_extension g h c).carrier
Proof
  rw[pairing_extension_def,pairing_lift_def,IN_CROSS] >>
  metis_tac[pairing_cocycle_def,AbelianGroup_def,group_id_element]
QED

Theorem pairing_lift_defect:
  pairing_cocycle g h c /\ P IN g.carrier /\ Q IN g.carrier ==>
  (pairing_extension g h c).op (pairing_lift h P) (pairing_lift h Q) =
  (pairing_extension g h c).op (pairing_kernel g (c P Q))
    (pairing_lift h (g.op P Q))
Proof
  strip_tac >>
  `Group g /\ Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  `c g.id (g.op P Q) = h.id /\ c P Q IN h.carrier`
    by metis_tac[pairing_cocycle_normalized,pairing_cocycle_carrier,
                 group_op_element] >>
  simp[pairing_extension_def,pairing_lift_def,pairing_kernel_def,
       group_lid,group_rid,group_id_id,group_op_element]
QED

Theorem pairing_kernel_carrier:
  pairing_cocycle g h c /\ z IN h.carrier ==>
  pairing_kernel g z IN (pairing_extension g h c).carrier
Proof
  strip_tac >> `Group g` by fs[pairing_cocycle_def] >>
  simp[pairing_kernel_def,pairing_extension_def,IN_CROSS,group_id_element]
QED

Theorem pairing_kernel_injective:
  pairing_kernel g z = pairing_kernel g w <=> z = w
Proof
  simp[pairing_kernel_def]
QED

Theorem pairing_kernel_central:
  pairing_cocycle g h c /\ z IN h.carrier /\
  x IN (pairing_extension g h c).carrier ==>
  (pairing_extension g h c).op (pairing_kernel g z) x =
  (pairing_extension g h c).op x (pairing_kernel g z)
Proof
  strip_tac >>
  `Group g /\ Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  `FST x IN h.carrier /\ SND x IN g.carrier`
    by fs[pairing_extension_def,IN_CROSS] >>
  `c g.id (SND x) = h.id /\ c (SND x) g.id = h.id`
    by metis_tac[pairing_cocycle_normalized] >>
  `h.op z (FST x) = h.op (FST x) z`
    by metis_tac[pairing_group_comm,pairing_cocycle_def] >>
  simp[pairing_extension_def,pairing_kernel_def,group_lid,group_rid,
       group_op_element]
QED

Theorem pairing_kernel_characterization:
  pairing_cocycle g h c ==>
  (x IN (pairing_extension g h c).carrier /\ SND x = g.id <=>
   ?z. z IN h.carrier /\ x = pairing_kernel g z)
Proof
  strip_tac >> `Group g` by fs[pairing_cocycle_def] >>
  Cases_on `x` >>
  simp[pairing_extension_def,pairing_kernel_def,IN_CROSS] >>
  metis_tac[group_id_element]
QED

Theorem pairing_lift_defect_inverse:
  pairing_cocycle g h c /\ P IN g.carrier /\ Q IN g.carrier ==>
  pairing_lift h (g.op P Q) =
  (pairing_extension g h c).op
    ((pairing_extension g h c).inv (pairing_kernel g (c P Q)))
    ((pairing_extension g h c).op (pairing_lift h P) (pairing_lift h Q))
Proof
  strip_tac >>
  `Group (pairing_extension g h c)`
    by metis_tac[pairing_extension_group] >>
  `pairing_kernel g (c P Q) IN (pairing_extension g h c).carrier /\
   pairing_lift h (g.op P Q) IN (pairing_extension g h c).carrier /\
   pairing_lift h P IN (pairing_extension g h c).carrier /\
   pairing_lift h Q IN (pairing_extension g h c).carrier`
    by metis_tac[pairing_kernel_carrier,pairing_cocycle_carrier,
                 pairing_lift_carrier,group_op_element,pairing_cocycle_def] >>
  `(pairing_extension g h c).op (pairing_lift h P) (pairing_lift h Q)
     IN (pairing_extension g h c).carrier`
    by metis_tac[group_op_element] >>
  metis_tac[group_rsolve,pairing_lift_defect]
QED

Theorem pairing_homo_op:
  GroupHomo R h k /\ a IN h.carrier /\ b IN h.carrier ==>
  R (h.op a b) = k.op (R a) (R b)
Proof
  simp[GroupHomo_def]
QED

Theorem pairing_kernel_op:
  pairing_cocycle g h c /\ z IN h.carrier /\ w IN h.carrier ==>
  (pairing_extension g h c).op (pairing_kernel g z) (pairing_kernel g w) =
  pairing_kernel g (h.op z w)
Proof
  metis_tac[pairing_kernel_homo,GroupHomo_def]
QED

Theorem pairing_kernel_exp:
  pairing_cocycle g h c /\ z IN h.carrier ==>
  (pairing_extension g h c).exp (pairing_kernel g z) N =
  pairing_kernel g (h.exp z N)
Proof
  strip_tac >> `Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  metis_tac[group_homo_exp,pairing_kernel_homo,pairing_extension_group]
QED

Theorem pairing_kernel_inv:
  pairing_cocycle g h c /\ z IN h.carrier ==>
  (pairing_extension g h c).inv (pairing_kernel g z) =
  pairing_kernel g (h.inv z)
Proof
  strip_tac >> `Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  metis_tac[group_homo_inv,pairing_kernel_homo,pairing_extension_group]
QED

Theorem pairing_projection_op:
  SND ((pairing_extension g h c).op x y) = g.op (SND x) (SND y)
Proof
  simp[pairing_extension_def]
QED

Theorem pairing_projection_exp:
  pairing_cocycle g h c /\ x IN (pairing_extension g h c).carrier ==>
  SND ((pairing_extension g h c).exp x N) = g.exp (SND x) N
Proof
  strip_tac >> `Group g` by fs[pairing_cocycle_def] >>
  metis_tac[group_homo_exp,pairing_projection_homo,pairing_extension_group]
QED

Theorem pairing_projection_inv:
  pairing_cocycle g h c /\ x IN (pairing_extension g h c).carrier ==>
  SND ((pairing_extension g h c).inv x) = g.inv (SND x)
Proof
  strip_tac >> `Group g` by fs[pairing_cocycle_def] >>
  metis_tac[group_homo_inv,pairing_projection_homo,pairing_extension_group]
QED

Theorem pairing_power_homo:
  AbelianGroup h ==> GroupHomo (\z. h.exp z n) h h
Proof
  strip_tac >> `Group h` by fs[AbelianGroup_def] >>
  rw[GroupHomo_def] >> irule group_comm_op_exp >> simp[] >>
  metis_tac[pairing_group_comm]
QED

Theorem pairing_product_homo:
  AbelianGroup h /\ GroupHomo f g h /\ GroupHomo j g h ==>
  GroupHomo (\x. h.op (f x) (j x)) g h
Proof
  strip_tac >> `Group h` by fs[AbelianGroup_def] >>
  fs[GroupHomo_def] >> rw[GroupHomo_def] >>
  irule pairing_abelian_shuffle >> simp[]
QED

Theorem pairing_inverse_homo:
  AbelianGroup h /\ GroupHomo f g h ==>
  GroupHomo (\x. h.inv (f x)) g h
Proof
  strip_tac >> `Group h` by fs[AbelianGroup_def] >>
  fs[GroupHomo_def] >> rw[GroupHomo_def] >> simp[group_inv_op] >>
  metis_tac[pairing_group_comm,group_inv_element]
QED

Theorem pairing_compose_homo:
  GroupHomo f g h /\ GroupHomo j h k ==>
  GroupHomo (\x. j (f x)) g k
Proof
  simp[GroupHomo_def]
QED

Definition pairing_frobenius_def:
  pairing_frobenius (h:'b group) phi p (x:'b # 'a) =
    (h.exp (FST x) p,phi (SND x))
End

Theorem pairing_frobenius_homo:
  pairing_cocycle g h c /\ GroupHomo phi g g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
    c (phi P) (phi Q) = h.exp (c P Q) p) ==>
  GroupHomo (pairing_frobenius h phi p)
    (pairing_extension g h c) (pairing_extension g h c)
Proof
  strip_tac >>
  `Group g /\ AbelianGroup h /\ Group h`
    by fs[pairing_cocycle_def,AbelianGroup_def] >>
  `GroupHomo (\z. h.exp z p) h h` by metis_tac[pairing_power_homo] >>
  fs[GroupHomo_def] >>
  rw[GroupHomo_def,pairing_frobenius_def,pairing_extension_def,IN_CROSS] >>
  `c (SND x) (SND y) IN h.carrier`
    by metis_tac[pairing_cocycle_carrier] >>
  simp[group_op_element]
QED

Theorem pairing_frobenius_kernel:
  Group g /\ GroupHomo phi g g ==>
  pairing_frobenius h phi p (pairing_kernel g z) =
  pairing_kernel g (h.exp z p)
Proof
  strip_tac >> `phi g.id = g.id` by metis_tac[group_homo_id] >>
  simp[pairing_frobenius_def,pairing_kernel_def]
QED

(* The signs and order here are intentional: positive N+X and
   optimal N+X-X^2+X^3. *)
Definition pairing_positive_word_def:
  pairing_positive_word (e:'a group) Phi N z =
    e.op (e.exp z N) (Phi z)
End

Definition pairing_optimal_word_def:
  pairing_optimal_word (e:'a group) Phi N z =
    e.op (e.op (e.op (e.exp z N) (Phi z)) (e.inv (Phi (Phi z))))
      (Phi (Phi (Phi z)))
End

Theorem pairing_positive_word_function[local]:
  pairing_positive_word e Phi N = (\z. e.op (e.exp z N) (Phi z))
Proof
  simp[FUN_EQ_THM,pairing_positive_word_def]
QED

Theorem pairing_optimal_word_function[local]:
  pairing_optimal_word e Phi N =
    (\z. e.op (e.op (e.op (e.exp z N) (Phi z)) (e.inv (Phi (Phi z))))
           (Phi (Phi (Phi z))))
Proof
  simp[FUN_EQ_THM,pairing_optimal_word_def]
QED

Theorem pairing_positive_word_homo:
  AbelianGroup e /\ GroupHomo Phi e e ==>
  GroupHomo (pairing_positive_word e Phi N) e e
Proof
  strip_tac >> rewrite_tac[pairing_positive_word_function] >>
  HO_MATCH_MP_TAC pairing_product_homo >> simp[pairing_power_homo]
QED

Theorem pairing_optimal_word_homo:
  AbelianGroup e /\ GroupHomo Phi e e ==>
  GroupHomo (pairing_optimal_word e Phi N) e e
Proof
  strip_tac >>
  `GroupHomo (\x. Phi (Phi x)) e e`
    by metis_tac[pairing_compose_homo] >>
  `GroupHomo (\x. Phi (Phi (Phi x))) e e`
    by metis_tac[pairing_compose_homo] >>
  rewrite_tac[pairing_optimal_word_function] >>
  HO_MATCH_MP_TAC pairing_product_homo >> simp[] >>
  HO_MATCH_MP_TAC pairing_product_homo >> simp[pairing_inverse_homo] >>
  HO_MATCH_MP_TAC pairing_product_homo >> simp[pairing_power_homo]
QED

Theorem pairing_native_words_homo:
  pairing_cocycle g h c /\ AbelianGroup g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P) /\
  GroupHomo phi g g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
    c (phi P) (phi Q) = h.exp (c P Q) p) ==>
  GroupHomo
    (pairing_positive_word (pairing_extension g h c)
      (pairing_frobenius h phi p) N)
    (pairing_extension g h c) (pairing_extension g h c) /\
  GroupHomo
    (pairing_optimal_word (pairing_extension g h c)
      (pairing_frobenius h phi p) N)
    (pairing_extension g h c) (pairing_extension g h c)
Proof
  strip_tac >>
  `AbelianGroup (pairing_extension g h c)`
    by metis_tac[pairing_extension_abelian] >>
  `GroupHomo (pairing_frobenius h phi p)
     (pairing_extension g h c) (pairing_extension g h c)`
    by metis_tac[pairing_frobenius_homo] >>
  simp[pairing_positive_word_homo,pairing_optimal_word_homo]
QED

Theorem pairing_positive_word_kernel:
  pairing_cocycle g h c /\ GroupHomo phi g g /\ z IN h.carrier ==>
  pairing_positive_word (pairing_extension g h c)
    (pairing_frobenius h phi p) N (pairing_kernel g z) =
  pairing_kernel g (h.op (h.exp z N) (h.exp z p))
Proof
  strip_tac >>
  `Group g /\ Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  simp[pairing_positive_word_def,pairing_kernel_exp,
       pairing_frobenius_kernel,pairing_kernel_op,group_exp_element]
QED

Theorem pairing_exp_twice:
  Group h /\ z IN h.carrier ==>
  h.exp (h.exp z p) p = h.exp z (p ** 2)
Proof
  metis_tac[group_exp_mult,EXP_2]
QED

Theorem pairing_exp_cube:
  Group h /\ z IN h.carrier ==>
  h.exp (h.exp z (p ** 2)) p = h.exp z (p ** 3)
Proof
  strip_tac >> asm_simp_tac std_ss [GSYM group_exp_mult] >>
  AP_TERM_TAC >> simp[EXP,MULT_ASSOC]
QED

Theorem pairing_optimal_word_kernel:
  pairing_cocycle g h c /\ GroupHomo phi g g /\ z IN h.carrier ==>
  pairing_optimal_word (pairing_extension g h c)
    (pairing_frobenius h phi p) N (pairing_kernel g z) =
  pairing_kernel g
    (h.op (h.op (h.op (h.exp z N) (h.exp z p))
                    (h.inv (h.exp z (p ** 2))))
          (h.exp z (p ** 3)))
Proof
  strip_tac >>
  `Group g /\ Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  simp[pairing_optimal_word_def,pairing_kernel_exp,
       pairing_frobenius_kernel,pairing_kernel_inv,pairing_kernel_op,
       group_exp_element,group_inv_element,group_op_element,
       pairing_exp_twice,pairing_exp_cube]
QED

Theorem pairing_positive_word_source:
  pairing_cocycle g h c /\ x IN (pairing_extension g h c).carrier ==>
  SND (pairing_positive_word (pairing_extension g h c)
    (pairing_frobenius h phi p) N x) =
  g.op (g.exp (SND x) N) (phi (SND x))
Proof
  simp[pairing_positive_word_def,pairing_projection_op,
       pairing_projection_exp,pairing_frobenius_def]
QED

Theorem pairing_optimal_word_source:
  pairing_cocycle g h c /\ GroupHomo phi g g /\
  x IN (pairing_extension g h c).carrier ==>
  SND (pairing_optimal_word (pairing_extension g h c)
    (pairing_frobenius h phi p) N x) =
  g.op
    (g.op (g.op (g.exp (SND x) N) (phi (SND x)))
      (g.inv (phi (phi (SND x)))))
    (phi (phi (phi (SND x))))
Proof
  strip_tac >> `Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  `pairing_frobenius h phi p (pairing_frobenius h phi p x)
     IN (pairing_extension g h c).carrier`
    by (fs[pairing_extension_def,pairing_frobenius_def,IN_CROSS,
           GroupHomo_def] >> simp[group_exp_element]) >>
  `SND ((pairing_extension g h c).inv
      (pairing_frobenius h phi p (pairing_frobenius h phi p x))) =
   g.inv (SND (pairing_frobenius h phi p
      (pairing_frobenius h phi p x)))`
    by metis_tac[pairing_projection_inv] >>
  simp[pairing_optimal_word_def,pairing_projection_op,
       pairing_projection_exp] >>
  asm_rewrite_tac [] >> simp[pairing_frobenius_def]
QED

(* The period is the supplied target exponent, not the (possibly unknown)
   order of an ambient finite group. *)
Theorem pairing_power_period:
  Group k /\ x IN k.carrier /\ 0 < n /\ k.exp x n = k.id ==>
  k.exp x m = k.exp x (m MOD n)
Proof
  strip_tac >>
  `m = n * (m DIV n) + m MOD n` by metis_tac[DIVISION,MULT_COMM] >>
  irule EQ_TRANS >>
  qexists_tac `k.exp x (n * (m DIV n) + m MOD n)` >>
  conj_tac >- metis_tac[] >>
  simp[group_exp_add,group_exp_mult,group_id_exp,group_lid,
       group_exp_element]
QED

Theorem pairing_power_congruent:
  Group k /\ x IN k.carrier /\ 0 < n /\ k.exp x n = k.id /\
  a MOD n = b MOD n ==>
  k.exp x a = k.exp x b
Proof
  metis_tac[pairing_power_period]
QED

Theorem pairing_power_divides:
  Group k /\ x IN k.carrier /\ k.exp x n = k.id /\ n divides m ==>
  k.exp x m = k.id
Proof
  rw[dividesTheory.divides_def] >> simp[group_exp_mult,group_id_exp]
QED

Theorem pairing_reduced_positive_power:
  Group h /\ Group k /\ GroupHomo R h k /\ z IN h.carrier /\
  (!x. x IN k.carrier ==> k.exp x n = k.id) /\ n divides (N + p) ==>
  R (h.op (h.exp z N) (h.exp z p)) = k.id
Proof
  strip_tac >> `R z IN k.carrier` by metis_tac[group_homo_element] >>
  `h.op (h.exp z N) (h.exp z p) = h.exp z (N + p)`
    by simp[group_exp_add] >>
  asm_rewrite_tac [] >>
  `R (h.exp z (N + p)) = k.exp (R z) (N + p)`
    by metis_tac[group_homo_exp] >>
  asm_rewrite_tac [] >> metis_tac[pairing_power_divides]
QED

Theorem pairing_reduced_optimal_power:
  AbelianGroup h /\ Group k /\ GroupHomo R h k /\ z IN h.carrier /\
  0 < n /\ (!x. x IN k.carrier ==> k.exp x n = k.id) /\
  (N + p + p ** 3) MOD n = (p ** 2) MOD n ==>
  R (h.op (h.op (h.op (h.exp z N) (h.exp z p))
                   (h.inv (h.exp z (p ** 2))))
          (h.exp z (p ** 3))) = k.id
Proof
  strip_tac >> `Group h` by fs[AbelianGroup_def] >>
  `R z IN k.carrier` by metis_tac[group_homo_element] >>
  `h.op (h.op (h.op (h.exp z N) (h.exp z p))
                 (h.inv (h.exp z (p ** 2)))) (h.exp z (p ** 3)) =
   h.op (h.op (h.op (h.exp z N) (h.exp z p)) (h.exp z (p ** 3)))
        (h.inv (h.exp z (p ** 2)))`
    by (irule pairing_abelian_swap >>
        simp[group_exp_element,group_inv_element,group_op_element]) >>
  qpat_x_assum `h.op (h.op (h.op (h.exp z N) _) _) _ = _`
    (fn th => ONCE_REWRITE_TAC [th]) >>
  `h.op (h.op (h.exp z N) (h.exp z p)) (h.exp z (p ** 3)) =
   h.exp z (N + p + p ** 3)` by simp[group_exp_add] >>
  asm_rewrite_tac [] >>
  `!m. R (h.exp z m) = k.exp (R z) m`
    by metis_tac[group_homo_exp] >>
  `R (h.inv (h.exp z (p ** 2))) = k.inv (k.exp (R z) (p ** 2))`
    by metis_tac[group_homo_inv,group_exp_element] >>
  `R (h.op (h.exp z (N + p + p ** 3)) (h.inv (h.exp z (p ** 2)))) =
   k.op (R (h.exp z (N + p + p ** 3))) (R (h.inv (h.exp z (p ** 2))))`
    by metis_tac[pairing_homo_op,group_exp_element,group_inv_element] >>
  asm_rewrite_tac [] >>
  `k.exp (R z) (N + p + p ** 3) = k.exp (R z) (p ** 2)`
    by metis_tac[pairing_power_congruent] >>
  simp[group_rinv,group_exp_element]
QED

Theorem pairing_positive_word_annihilated:
  pairing_cocycle g h c /\ GroupHomo phi g g /\
  Group k /\ GroupHomo R h k /\ z IN h.carrier /\ 0 < n /\
  (!x. x IN k.carrier ==> k.exp x n = k.id) /\ n divides (N + p) ==>
  R (FST (pairing_positive_word (pairing_extension g h c)
    (pairing_frobenius h phi p) N (pairing_kernel g z))) = k.id
Proof
  strip_tac >> `Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  simp[pairing_positive_word_kernel,pairing_kernel_def] >>
  metis_tac[pairing_reduced_positive_power]
QED

Theorem pairing_optimal_word_annihilated:
  pairing_cocycle g h c /\ GroupHomo phi g g /\
  Group k /\ GroupHomo R h k /\ z IN h.carrier /\ 0 < n /\
  (!x. x IN k.carrier ==> k.exp x n = k.id) /\
  (N + p + p ** 3) MOD n = (p ** 2) MOD n ==>
  R (FST (pairing_optimal_word (pairing_extension g h c)
    (pairing_frobenius h phi p) N (pairing_kernel g z))) = k.id
Proof
  strip_tac >> `AbelianGroup h` by fs[pairing_cocycle_def] >>
  simp[pairing_optimal_word_kernel,pairing_kernel_def] >>
  metis_tac[pairing_reduced_optimal_power]
QED

Theorem pairing_first_kernel_left:
  pairing_cocycle g h c /\
  x IN (pairing_extension g h c).carrier /\
  y IN (pairing_extension g h c).carrier /\ SND x = g.id ==>
  FST ((pairing_extension g h c).op x y) = h.op (FST x) (FST y)
Proof
  strip_tac >> `Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  `SND y IN g.carrier /\ FST x IN h.carrier /\ FST y IN h.carrier`
    by fs[pairing_extension_def,IN_CROSS] >>
  `c g.id (SND y) = h.id` by metis_tac[pairing_cocycle_normalized] >>
  simp[pairing_extension_def,group_rid,group_op_element]
QED

Theorem pairing_extension_first_carrier:
  x IN (pairing_extension g h c).carrier ==> FST x IN h.carrier
Proof
  simp[pairing_extension_def,IN_CROSS]
QED

(* An intermediate algebraic lemma.  The two concrete theorems below discharge
   both the word-homomorphism and kernel-annihilation premises, using only
   primitive cocycle/naturality laws and the displayed numeric hypotheses. *)
Theorem pairing_reduced_lift_additive:
  pairing_cocycle g h c /\
  GroupHomo w (pairing_extension g h c) (pairing_extension g h c) /\
  Group k /\ GroupHomo R h k /\
  (!z. z IN h.carrier ==>
    SND (w (pairing_kernel g z)) = g.id /\
    R (FST (w (pairing_kernel g z))) = k.id) /\
  P IN g.carrier /\ Q IN g.carrier /\
  SND (w (pairing_lift h P)) = g.id /\
  SND (w (pairing_lift h Q)) = g.id ==>
  R (FST (w (pairing_lift h (g.op P Q)))) =
  k.op (R (FST (w (pairing_lift h P))))
       (R (FST (w (pairing_lift h Q))))
Proof
  strip_tac >>
  `Group g /\ Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  `pairing_lift h P IN (pairing_extension g h c).carrier /\
   pairing_lift h Q IN (pairing_extension g h c).carrier /\
   pairing_lift h (g.op P Q) IN (pairing_extension g h c).carrier /\
   pairing_kernel g (c P Q) IN (pairing_extension g h c).carrier`
    by metis_tac[pairing_lift_carrier,pairing_kernel_carrier,
                 pairing_cocycle_carrier,group_op_element] >>
  `w (pairing_lift h P) IN (pairing_extension g h c).carrier /\
   w (pairing_lift h Q) IN (pairing_extension g h c).carrier /\
   w (pairing_lift h (g.op P Q)) IN (pairing_extension g h c).carrier /\
   w (pairing_kernel g (c P Q)) IN (pairing_extension g h c).carrier`
    by metis_tac[group_homo_element] >>
  `SND (w (pairing_kernel g (c P Q))) = g.id /\
   R (FST (w (pairing_kernel g (c P Q)))) = k.id`
    by metis_tac[pairing_cocycle_carrier] >>
  `(pairing_extension g h c).op
     (w (pairing_lift h P)) (w (pairing_lift h Q)) =
   (pairing_extension g h c).op
     (w (pairing_kernel g (c P Q))) (w (pairing_lift h (g.op P Q)))`
    by metis_tac[pairing_lift_defect,pairing_homo_op] >>
  `h.op (FST (w (pairing_lift h P))) (FST (w (pairing_lift h Q))) =
   h.op (FST (w (pairing_kernel g (c P Q))))
        (FST (w (pairing_lift h (g.op P Q))))`
    by metis_tac[pairing_first_kernel_left] >>
  `FST (w (pairing_lift h P)) IN h.carrier /\
   FST (w (pairing_lift h Q)) IN h.carrier /\
   FST (w (pairing_kernel g (c P Q))) IN h.carrier /\
   FST (w (pairing_lift h (g.op P Q))) IN h.carrier`
    by metis_tac[pairing_extension_first_carrier] >>
  `k.op (R (FST (w (pairing_lift h P))))
        (R (FST (w (pairing_lift h Q)))) =
   k.op (R (FST (w (pairing_kernel g (c P Q)))))
        (R (FST (w (pairing_lift h (g.op P Q)))))`
    by metis_tac[pairing_homo_op] >>
  `R (FST (w (pairing_lift h (g.op P Q)))) IN k.carrier`
    by metis_tac[group_homo_element] >>
  fs[group_lid]
QED

Definition pairing_reduced_positive_def:
  pairing_reduced_positive g h c phi p N R P =
    R (FST (pairing_positive_word (pairing_extension g h c)
      (pairing_frobenius h phi p) N (pairing_lift h P)))
End

Definition pairing_reduced_optimal_def:
  pairing_reduced_optimal g h c phi p N R P =
    R (FST (pairing_optimal_word (pairing_extension g h c)
      (pairing_frobenius h phi p) N (pairing_lift h P)))
End

Theorem pairing_reduced_positive_additive:
  pairing_cocycle g h c /\ AbelianGroup g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P) /\
  GroupHomo phi g g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
    c (phi P) (phi Q) = h.exp (c P Q) p) /\
  Group k /\ GroupHomo R h k /\ 0 < n /\
  (!x. x IN k.carrier ==> k.exp x n = k.id) /\ n divides (N + p) /\
  P IN g.carrier /\ Q IN g.carrier /\
  SND (pairing_positive_word (pairing_extension g h c)
    (pairing_frobenius h phi p) N (pairing_lift h P)) = g.id /\
  SND (pairing_positive_word (pairing_extension g h c)
    (pairing_frobenius h phi p) N (pairing_lift h Q)) = g.id ==>
  pairing_reduced_positive g h c phi p N R (g.op P Q) =
  k.op (pairing_reduced_positive g h c phi p N R P)
       (pairing_reduced_positive g h c phi p N R Q)
Proof
  strip_tac >> rewrite_tac[pairing_reduced_positive_def] >>
  irule pairing_reduced_lift_additive >> simp[] >>
  conj_tac >- (
    gen_tac >> strip_tac >> conj_tac
    >- simp[pairing_positive_word_kernel,pairing_kernel_def] >>
    metis_tac[pairing_positive_word_annihilated]) >>
  qexists_tac `c` >> simp[] >> metis_tac[pairing_native_words_homo]
QED

Theorem pairing_reduced_optimal_additive:
  pairing_cocycle g h c /\ AbelianGroup g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P) /\
  GroupHomo phi g g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
    c (phi P) (phi Q) = h.exp (c P Q) p) /\
  Group k /\ GroupHomo R h k /\ 0 < n /\
  (!x. x IN k.carrier ==> k.exp x n = k.id) /\
  (N + p + p ** 3) MOD n = (p ** 2) MOD n /\
  P IN g.carrier /\ Q IN g.carrier /\
  SND (pairing_optimal_word (pairing_extension g h c)
    (pairing_frobenius h phi p) N (pairing_lift h P)) = g.id /\
  SND (pairing_optimal_word (pairing_extension g h c)
    (pairing_frobenius h phi p) N (pairing_lift h Q)) = g.id ==>
  pairing_reduced_optimal g h c phi p N R (g.op P Q) =
  k.op (pairing_reduced_optimal g h c phi p N R P)
       (pairing_reduced_optimal g h c phi p N R Q)
Proof
  strip_tac >> rewrite_tac[pairing_reduced_optimal_def] >>
  irule pairing_reduced_lift_additive >> simp[] >>
  conj_tac >- (
    gen_tac >> strip_tac >> conj_tac
    >- simp[pairing_optimal_word_kernel,pairing_kernel_def] >>
    metis_tac[pairing_optimal_word_annihilated]) >>
  qexists_tac `c` >> simp[] >> metis_tac[pairing_native_words_homo]
QED

Theorem pairing_lift_identity:
  pairing_lift h g.id = (pairing_extension g h c).id
Proof
  simp[pairing_lift_def,pairing_extension_def]
QED

Theorem pairing_reduced_lift_identity:
  pairing_cocycle g h c /\
  GroupHomo w (pairing_extension g h c) (pairing_extension g h c) /\
  Group k /\ GroupHomo R h k ==>
  R (FST (w (pairing_lift h g.id))) = k.id
Proof
  strip_tac >>
  `Group (pairing_extension g h c) /\ Group h`
    by metis_tac[pairing_extension_group,pairing_cocycle_def,
                 AbelianGroup_def] >>
  `w (pairing_lift h g.id) = (pairing_extension g h c).id`
    by metis_tac[group_homo_id,pairing_lift_identity] >>
  asm_rewrite_tac [] >> simp[pairing_extension_def] >>
  metis_tac[group_homo_id]
QED

Theorem pairing_reduced_positive_identity:
  pairing_cocycle g h c /\ AbelianGroup g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P) /\
  GroupHomo phi g g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
    c (phi P) (phi Q) = h.exp (c P Q) p) /\
  Group k /\ GroupHomo R h k ==>
  pairing_reduced_positive g h c phi p N R g.id = k.id
Proof
  strip_tac >> rewrite_tac[pairing_reduced_positive_def] >>
  irule pairing_reduced_lift_identity >> simp[] >>
  qexists_tac `c` >> simp[] >> metis_tac[pairing_native_words_homo]
QED

Theorem pairing_reduced_optimal_identity:
  pairing_cocycle g h c /\ AbelianGroup g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P) /\
  GroupHomo phi g g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
    c (phi P) (phi Q) = h.exp (c P Q) p) /\
  Group k /\ GroupHomo R h k ==>
  pairing_reduced_optimal g h c phi p N R g.id = k.id
Proof
  strip_tac >> rewrite_tac[pairing_reduced_optimal_def] >>
  irule pairing_reduced_lift_identity >> simp[] >>
  qexists_tac `c` >> simp[] >> metis_tac[pairing_native_words_homo]
QED
