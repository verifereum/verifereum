(* Signed BLS12-381 Miller normalization distinct from the positive-|x|
   executable loop. bls12381_signed_miller_lift realizes the signed fraction
   as the inverse lifted power on the named prime subgroups;
   bls12381_geometric_signed_word identifies the negative Frobenius word
   with the inverse positive word and proves its source coordinate closes. *)

Theory cryptoPairingSignedMiller
Ancestors
  cryptoPairingFirstSource cryptoPairingLiftModel cryptoPairingFunctions
  cryptoPairingLifts cryptoPairingModel cryptoPairingGroups
  cryptoPairingNaturality bls12381PairingEndomorphism
  bls12381G1Instance pairingTwistInstances pairingTwistMorphisms
  pairingDegree12Fields namedPrimes integer
  shortWeierstrass shortWeierstrassGroup field ring group monoid
  arithmetic pred_set

(* Swapping a genuine fraction, rather than inverting an already reduced
   pairing, retains the opposite-point vertical required by negative powers. *)
Definition pairing_fraction_reciprocal_def:
  pairing_fraction_reciprocal f = (SND f,FST f)
End

Definition pairing_negative_miller_fraction_def:
  pairing_negative_miller_fraction (r:'a ring) a b Q n x y =
    pairing_fraction_reciprocal (pairing_fraction_mul r
      (pairing_miller_fraction r a b Q n x y)
      (pairing_vertical r ((sw_group r a b).exp Q n) x,r.prod.id))
End

Theorem pairing_fraction_reciprocal_regular:
  pairing_fraction_regular r f ==>
  pairing_fraction_regular r (pairing_fraction_reciprocal f)
Proof
  simp[pairing_fraction_regular_def,pairing_fraction_reciprocal_def]
QED

Theorem pairing_fraction_reciprocal_projection:
  Field (r:'a ring) /\ pairing_fraction_regular r f ==>
  pairing_fraction_projection r (pairing_fraction_reciprocal f) =
    Inv r (pairing_fraction_projection r f)
Proof
  PairCases_on `f` >> simp[pairing_fraction_regular_def] >> strip_tac >>
  `f0 IN r.carrier /\ f1 IN r.carrier /\
   Inv r f0 IN r.carrier /\ Inv r f1 IN r.carrier`
    by metis_tac[field_nonzero_element,field_inv_nonzero] >>
  simp[pairing_fraction_projection_def,pairing_fraction_reciprocal_def,
       field_inv_mult,field_inv_inv,field_mult_comm,field_inv_nonzero]
QED

Theorem pairing_fraction_projection_mul:
  Field (r:'a ring) /\ pairing_fraction_regular r f /\
  pairing_fraction_regular r k ==>
  pairing_fraction_projection r (pairing_fraction_mul r f k) =
    r.prod.op (pairing_fraction_projection r f)
      (pairing_fraction_projection r k)
Proof
  strip_tac >>
  `SND f <> r.sum.id /\ SND k <> r.sum.id /\
   SND (pairing_fraction_mul r f k) <> r.sum.id`
    by metis_tac[pairing_fraction_regular_mul,
                 pairing_fraction_regular_def,field_nonzero_eq] >>
  metis_tac[pairing_fraction_projection_some,pairing_fraction_mul_value,
            optionTheory.SOME_11]
QED

(* This inverse is derived from the genuine extension group law and the
   actual opposite factor.  Its second coordinate is the negative point. *)
Theorem pairing_geometric_inverse_coordinates:
  pairing_geometric_cocycle r a b g h E x y c /\
  z IN (pairing_extension g h c).carrier ==>
  (pairing_extension g h c).inv z =
    (h.inv (h.op (FST z) (pairing_vertical r (E (SND z)) x)),
     g.inv (SND z))
Proof
  strip_tac >>
  `pairing_cocycle g h c /\ Group g /\ Group h /\ AbelianGroup h /\
   Group (pairing_extension g h c)`
    by metis_tac[pairing_geometric_cocycle,pairing_geometric_embedding,
                 AbelianGroup_def,pairing_extension_group] >>
  `FST z IN h.carrier /\ SND z IN g.carrier`
    by fs[pairing_extension_def,IN_CROSS] >>
  `pairing_vertical r (E (SND z)) x IN h.carrier /\
   c (SND z) (g.inv (SND z)) = pairing_vertical r (E (SND z)) x`
    by metis_tac[pairing_geometric_vertical] >>
  qabbrev_tac `v = pairing_vertical r (E (SND z)) x` >>
  `h.op (FST z) v IN h.carrier` by simp[group_op_element] >>
  `h.inv (h.op (FST z) v) IN h.carrier` by simp[group_inv_element] >>
  `h.op (h.op (FST z) (h.inv (h.op (FST z) v))) v = h.id` by
    (`h.op (h.op (FST z) (h.inv (h.op (FST z) v))) v =
      h.op (h.op (FST z) v) (h.inv (h.op (FST z) v))`
      by (irule pairing_abelian_swap >> simp[]) >> simp[group_rinv]) >>
  `(h.inv (h.op (FST z) v),g.inv (SND z)) IN
     (pairing_extension g h c).carrier`
    by simp[pairing_extension_def,IN_CROSS,group_inv_element] >>
  `(pairing_extension g h c).op z
     (h.inv (h.op (FST z) v),g.inv (SND z)) =
     (pairing_extension g h c).id`
    by simp[pairing_extension_def,group_rinv] >>
  metis_tac[group_rinv_unique]
QED

Theorem pairing_negative_miller_projection:
  Field (r:'a ring) /\
  pairing_fraction_regular r (pairing_miller_fraction r a b Q n x y) /\
  pairing_vertical r ((sw_group r a b).exp Q n) x IN ring_nonzero r ==>
  pairing_fraction_regular r
    (pairing_negative_miller_fraction r a b Q n x y) /\
  pairing_fraction_projection r
    (pairing_negative_miller_fraction r a b Q n x y) =
  Inv r (r.prod.op
    (pairing_fraction_projection r (pairing_miller_fraction r a b Q n x y))
    (pairing_vertical r ((sw_group r a b).exp Q n) x))
Proof
  strip_tac >>
  `pairing_fraction_regular r
     (pairing_vertical r ((sw_group r a b).exp Q n) x,r.prod.id)`
    by simp[pairing_fraction_regular_def,field_one_nonzero] >>
  `pairing_fraction_regular r (pairing_fraction_mul r
     (pairing_miller_fraction r a b Q n x y)
     (pairing_vertical r ((sw_group r a b).exp Q n) x,r.prod.id))`
    by metis_tac[pairing_fraction_regular_mul] >>
  `pairing_fraction_projection r
     (pairing_vertical r ((sw_group r a b).exp Q n) x,r.prod.id) =
     pairing_vertical r ((sw_group r a b).exp Q n) x`
    by simp[pairing_fraction_projection_def,field_inv_one,
            field_mult_rone,field_nonzero_element] >>
  simp[pairing_negative_miller_fraction_def,
       pairing_fraction_reciprocal_regular,
       pairing_fraction_reciprocal_projection,pairing_fraction_projection_mul]
QED

Theorem pairing_negative_miller_lift:
  pairing_geometric_cocycle r a b g h E x y c /\ Q IN g.carrier ==>
  pairing_fraction_regular r
    (pairing_negative_miller_fraction r a b (E Q) n x y) /\
  pairing_fraction_value r
    (pairing_negative_miller_fraction r a b (E Q) n x y) =
    SOME (FST ((pairing_extension g h c).inv
      ((pairing_extension g h c).exp (pairing_lift h Q) n))) /\
  SND ((pairing_extension g h c).inv
    ((pairing_extension g h c).exp (pairing_lift h Q) n)) =
    g.inv (g.exp Q n)
Proof
  strip_tac >>
  `Field r /\ Group g /\ Group h /\ pairing_cocycle g h c /\
   Group (pairing_extension g h c) /\ h = r.prod excluding r.sum.id`
    by metis_tac[pairing_geometric_embedding,pairing_geometric_cocycle,
                 pairing_geometric_cocycle_def,pairing_extension_group,
                 AbelianGroup_def] >>
  qabbrev_tac `z = (pairing_extension g h c).exp (pairing_lift h Q) n` >>
  qabbrev_tac `f = pairing_miller_fraction r a b (E Q) n x y` >>
  qabbrev_tac `v = pairing_vertical r (E (g.exp Q n)) x` >>
  `pairing_lift h Q IN (pairing_extension g h c).carrier`
    by metis_tac[pairing_lift_carrier] >>
  `g.exp Q n IN g.carrier /\ z IN (pairing_extension g h c).carrier`
    by metis_tac[group_exp_element] >>
  `E (g.exp Q n) = (sw_group r a b).exp (E Q) n`
    by metis_tac[pairing_geometric_embedding_exp] >>
  `v IN h.carrier` by metis_tac[pairing_geometric_vertical] >>
  `v IN ring_nonzero r` by metis_tac[field_nonzero_mult_property] >>
  `pairing_fraction_regular r f`
    by metis_tac[pairing_geometric_miller_regular,
                 pairing_miller_fraction_regular] >>
  `pairing_fraction_projection r f = FST z` by
    (`SND f <> r.sum.id`
      by metis_tac[pairing_fraction_regular_def,field_nonzero_eq] >>
     metis_tac[pairing_geometric_lift_power,pairing_fraction_projection_some,
               optionTheory.SOME_11]) >>
  `SND z = g.exp Q n`
    by metis_tac[pairing_projection_exp,pairing_lift_coordinates] >>
  `FST z IN h.carrier` by metis_tac[pairing_extension_first_carrier] >>
  `h.op (FST z) v IN ring_nonzero r`
    by metis_tac[group_op_element,field_nonzero_mult_property] >>
  `h.inv (h.op (FST z) v) = Inv r (h.op (FST z) v)`
    by metis_tac[field_mult_inv] >>
  `pairing_fraction_regular r
     (pairing_negative_miller_fraction r a b (E Q) n x y) /\
   pairing_fraction_projection r
     (pairing_negative_miller_fraction r a b (E Q) n x y) =
     Inv r (r.prod.op (FST z) v)`
    by metis_tac[pairing_negative_miller_projection] >>
  `(pairing_extension g h c).inv z =
     (h.inv (h.op (FST z) (pairing_vertical r (E (SND z)) x)),
      g.inv (SND z))`
    by metis_tac[pairing_geometric_inverse_coordinates] >>
  asm_rewrite_tac[] >> simp[] >>
  `SND (pairing_negative_miller_fraction r a b (E Q) n x y) <> r.sum.id`
    by metis_tac[pairing_fraction_regular_def,field_nonzero_eq] >>
  `pairing_fraction_value r
     (pairing_negative_miller_fraction r a b (E Q) n x y) =
     SOME (pairing_fraction_projection r
       (pairing_negative_miller_fraction r a b (E Q) n x y))`
    by metis_tac[pairing_fraction_projection_some] >>
  fs[Abbr `v`,group_excluding_op,field_mult_inv] >>
  irule EQ_SYM >> irule field_mult_inv >> asm_rewrite_tac[] >>
  metis_tac[group_excluding_op]
QED

(* The same final exponent is applied to the negative geometric function.
   The vertical is eliminated only under a proved nonzero/unit condition. *)
Theorem pairing_negative_miller_reduction:
  Field (r:'a ring) /\
  pairing_fraction_regular r (pairing_miller_fraction r a b Q n x y) /\
  pairing_vertical r ((sw_group r a b).exp Q n) x IN ring_nonzero r /\
  pairing_final_exponent r k
    (pairing_vertical r ((sw_group r a b).exp Q n) x) = r.prod.id ==>
  pairing_final_exponent r k (pairing_fraction_projection r
    (pairing_negative_miller_fraction r a b Q n x y)) =
  Inv r (pairing_final_exponent r k (pairing_fraction_projection r
    (pairing_miller_fraction r a b Q n x y)))
Proof
  strip_tac >>
  `pairing_fraction_projection r
     (pairing_miller_fraction r a b Q n x y) IN ring_nonzero r`
    by metis_tac[pairing_fraction_projection_nonzero] >>
  `r.prod.op (pairing_fraction_projection r
     (pairing_miller_fraction r a b Q n x y))
     (pairing_vertical r ((sw_group r a b).exp Q n) x) IN ring_nonzero r`
    by metis_tac[field_mult_nonzero] >>
  `pairing_fraction_projection r
     (pairing_negative_miller_fraction r a b Q n x y) =
     Inv r (r.prod.op (pairing_fraction_projection r
       (pairing_miller_fraction r a b Q n x y))
       (pairing_vertical r ((sw_group r a b).exp Q n) x))`
    by metis_tac[pairing_negative_miller_projection] >>
  `pairing_final_exponent r k (pairing_fraction_projection r
     (pairing_miller_fraction r a b Q n x y)) IN r.carrier`
    by (simp[pairing_final_exponent_def] >>
        metis_tac[field_exp_element,field_nonzero_element]) >>
  full_simp_tac std_ss[field_nonzero_eq] >>
  asm_simp_tac std_ss
    [pairing_final_exponent_inverse,pairing_final_exponent_mult,
     field_mult_rone]
QED

Definition pairing_negative_word_def:
  pairing_negative_word (e:'a group) Phi N z =
    e.op (e.inv (e.exp z N)) (e.inv (Phi z))
End

Theorem pairing_negative_word_inverse:
  AbelianGroup e /\ z IN e.carrier /\ theta z IN e.carrier ==>
  pairing_negative_word e theta N z =
    e.inv (pairing_positive_word e theta N z)
Proof
  strip_tac >> `Group e` by fs[AbelianGroup_def] >>
  `e.exp z N IN e.carrier` by simp[group_exp_element] >>
  simp[pairing_negative_word_def,pairing_positive_word_def,group_inv_op] >>
  metis_tac[pairing_group_comm,group_inv_element]
QED

Theorem pairing_geometric_negative_word_inverse:
  !psi:'b -> 'b.
  pairing_geometric_cocycle r a b (g:'b group) h E x y c /\
  GroupHomo psi g g /\ Q IN g.carrier ==>
  pairing_negative_word (pairing_extension g h c)
    (pairing_frobenius h psi p) N (pairing_lift h Q) =
  (pairing_extension g h c).inv
    (pairing_positive_word (pairing_extension g h c)
      (pairing_frobenius h psi p) N (pairing_lift h Q))
Proof
  gen_tac >> strip_tac >>
  `pairing_cocycle g h c /\ AbelianGroup g /\ Group g /\ Group h`
    by metis_tac[pairing_geometric_cocycle,pairing_geometric_cocycle_def,
                 pairing_geometric_embedding,AbelianGroup_def] >>
  `AbelianGroup (pairing_extension g h c)`
    by metis_tac[pairing_extension_abelian,pairing_geometric_symmetric] >>
  `psi Q IN g.carrier` by metis_tac[group_homo_element] >>
  `pairing_lift h Q IN (pairing_extension g h c).carrier /\
   pairing_lift h (psi Q) IN (pairing_extension g h c).carrier`
    by metis_tac[pairing_lift_carrier] >>
  simp[pairing_negative_word_inverse,pairing_frobenius_lift]
QED

(* Evaluation at infinity is the pairing convention, not a rational-function
   evaluation at a pole.  A source at infinity is the canonical unit. *)
Definition pairing_geometric_negative_miller_def:
  (pairing_geometric_negative_miller (r:'a ring) a b n Q ECInfinity =
     (r.prod.id,r.prod.id)) /\
  (pairing_geometric_negative_miller r a b n Q (ECAffine x y) =
     if Q=ECInfinity then (r.prod.id,r.prod.id)
     else pairing_negative_miller_fraction r a b Q n x y)
End

Definition bls12381_geometric_signed_miller_def:
  bls12381_geometric_signed_miller Q P =
    pairing_geometric_negative_miller bls12381_fp12 [] ([4]:num list)
      15132376222941642752 Q P
End

(* Signed x=-15132376222941642752.  This is deliberately not defined as the
   inverse of math_pair: the inverse relationship is proved below. *)
Definition bls12381_signed_ate_def:
  bls12381_signed_ate Q P =
    bls12381_pairing_final (pairing_fraction_projection bls12381_fp12
      (bls12381_geometric_signed_miller (bls12381_twist_embedding Q)
        (bls12381_pairing_base_embedding P)))
End

Theorem bls12381_signed_ate_infinity:
  bls12381_signed_ate Q ECInfinity = bls12381_fp12.prod.id /\
  bls12381_signed_ate ECInfinity P = bls12381_fp12.prod.id
Proof
  `Field bls12381_fp12`
    by metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  Cases_on `bls12381_pairing_base_embedding P` >>
  simp[bls12381_signed_ate_def,bls12381_pairing_base_embedding_infinity,
       bls12381_pairing_twist_embedding_infinity,
       bls12381_geometric_signed_miller_def,
       pairing_geometric_negative_miller_def,pairing_fraction_projection_def,
       field_inv_one,field_mult_lone,field_one_element,
       bls12381_pairing_final_def,pairing_final_exponent_def,field_one_exp]
QED

Theorem pairing_negative_miller_infinity:
  ShortWeierstrassCurve (r:'a ring) a b ==>
  pairing_negative_miller_fraction r a b ECInfinity n x y =
    (r.prod.id,r.prod.id)
Proof
  strip_tac >>
  `Field r /\ Group (sw_group r a b)`
    by metis_tac[ShortWeierstrassCurve_def,short_weierstrass_group] >>
  `(sw_group r a b).id = ECInfinity` by simp[sw_group_id] >>
  `(sw_group r a b).exp ECInfinity n = ECInfinity`
    by metis_tac[group_id_exp] >>
  simp[pairing_negative_miller_fraction_def,
       pairing_miller_fraction_infinity,pairing_vertical_def,
       pairing_fraction_mul_def,pairing_fraction_reciprocal_def,
       field_mult_lone,field_one_element]
QED

Theorem pairing_geometric_negative_miller_affine:
  ShortWeierstrassCurve (r:'a ring) a b ==>
  pairing_geometric_negative_miller r a b n Q (ECAffine x y) =
    pairing_negative_miller_fraction r a b Q n x y
Proof
  simp[pairing_geometric_negative_miller_def] >>
  metis_tac[pairing_negative_miller_infinity]
QED

(* Source closure is used inside the original H2 record.  The vertical's
   nonzero value and Fp6-fixed-unit reduction are geometric consequences,
   not extra public admissibility or eigenvalue premises. *)
Theorem bls12381_signed_affine_normalization:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier /\
  bls12381_pairing_base_embedding P = ECAffine x y ==>
  pairing_fraction_regular bls12381_fp12
    (bls12381_geometric_signed_miller (bls12381_twist_embedding Q)
      (ECAffine x y)) /\
  bls12381_signed_ate Q P = Inv bls12381_fp12 (bls12381_math_pair Q P)
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `P`, `x` |-> `x`, `y` |-> `y`]
    bls12381_first_source_cocycle) >>
  asm_rewrite_tac[] >>
  disch_then (qx_choose_then `c`
    (assume_tac o CONJUNCT1 o
      REWRITE_RULE[pairing_geometric_frobenius_def])) >>
  `Field bls12381_fp12 /\ Group bls12381_g2_subgroup`
    by metis_tac[pairing_geometric_embedding] >>
  `bls12381_g2_subgroup.exp Q 15132376222941642752 IN
     bls12381_g2_subgroup.carrier` by simp[group_exp_element] >>
  `bls12381_twist_embedding
     (bls12381_g2_subgroup.exp Q 15132376222941642752) =
     (sw_group bls12381_fp12 [] ([4]:num list)).exp
       (bls12381_twist_embedding Q) 15132376222941642752`
    by metis_tac[pairing_geometric_embedding_exp] >>
  `pairing_vertical bls12381_fp12 (bls12381_twist_embedding
     (bls12381_g2_subgroup.exp Q 15132376222941642752)) x IN
       ring_nonzero bls12381_fp12 /\
   bls12381_pairing_final (pairing_vertical bls12381_fp12
     (bls12381_twist_embedding
       (bls12381_g2_subgroup.exp Q 15132376222941642752)) x) =
       bls12381_fp12.prod.id`
    by metis_tac[bls12381_first_source_vertical] >>
  `pairing_fraction_regular bls12381_fp12
     (pairing_miller_fraction bls12381_fp12 [] ([4]:num list)
       (bls12381_twist_embedding Q) 15132376222941642752 x y)`
    by metis_tac[pairing_geometric_miller_regular,
                 pairing_miller_fraction_regular] >>
  `pairing_fraction_regular bls12381_fp12
     (pairing_negative_miller_fraction bls12381_fp12 [] ([4]:num list)
       (bls12381_twist_embedding Q) 15132376222941642752 x y)`
    by metis_tac[pairing_negative_miller_projection] >>
  `bls12381_pairing_final (pairing_fraction_projection bls12381_fp12
     (pairing_negative_miller_fraction bls12381_fp12 [] ([4]:num list)
       (bls12381_twist_embedding Q) 15132376222941642752 x y)) =
     Inv bls12381_fp12 (bls12381_pairing_final
       (pairing_fraction_projection bls12381_fp12
         (pairing_miller_fraction bls12381_fp12 [] ([4]:num list)
           (bls12381_twist_embedding Q) 15132376222941642752 x y)))`
    by metis_tac[pairing_negative_miller_reduction,
                 bls12381_pairing_final_def] >>
  asm_simp_tac std_ss
    [bls12381_geometric_signed_miller_def,
     pairing_geometric_negative_miller_affine,bls12381_fp12_curve,
     bls12381_signed_ate_def,bls12381_math_pair_def,
     bls12381_geometric_positive_miller_def,pairing_geometric_miller_affine,
     bls12381_first_source_constants]
QED

Theorem bls12381_signed_ate_reciprocal:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_signed_ate Q P = Inv bls12381_fp12 (bls12381_math_pair Q P)
Proof
  strip_tac >>
  `Field bls12381_fp12`
    by metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  Cases_on `bls12381_pairing_base_embedding P` >-
    simp[bls12381_signed_ate_def,bls12381_math_pair_def,
         bls12381_geometric_signed_miller_def,
         pairing_geometric_negative_miller_def,
         bls12381_geometric_positive_miller_def,
         pairing_geometric_miller_infinity,pairing_fraction_projection_def,
         field_inv_one,field_mult_lone,field_one_element,
         bls12381_pairing_final_def,pairing_final_exponent_def,
         field_one_exp] >>
  metis_tac[bls12381_signed_affine_normalization]
QED

Theorem bls12381_signed_miller_regular:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  pairing_fraction_regular bls12381_fp12
    (bls12381_geometric_signed_miller (bls12381_twist_embedding Q)
      (bls12381_pairing_base_embedding P))
Proof
  strip_tac >>
  `Field bls12381_fp12`
    by metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  Cases_on `bls12381_pairing_base_embedding P` >-
    simp[bls12381_geometric_signed_miller_def,
         pairing_geometric_negative_miller_def,pairing_fraction_regular_def,
         field_one_nonzero] >>
  metis_tac[bls12381_signed_affine_normalization]
QED

Theorem bls12381_signed_miller_value:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  pairing_fraction_value bls12381_fp12
    (bls12381_geometric_signed_miller (bls12381_twist_embedding Q)
      (bls12381_pairing_base_embedding P)) =
    SOME (pairing_fraction_projection bls12381_fp12
      (bls12381_geometric_signed_miller (bls12381_twist_embedding Q)
        (bls12381_pairing_base_embedding P))) /\
  pairing_fraction_projection bls12381_fp12
    (bls12381_geometric_signed_miller (bls12381_twist_embedding Q)
      (bls12381_pairing_base_embedding P)) IN ring_nonzero bls12381_fp12
Proof
  strip_tac >>
  `Field bls12381_fp12`
    by metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  metis_tac[bls12381_signed_miller_regular,pairing_fraction_regular_def,
            field_nonzero_eq,pairing_fraction_projection_some,
            pairing_fraction_projection_nonzero]
QED

Theorem bls12381_signed_ate_target:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_signed_ate Q P IN bls12381_pairing_target.carrier
Proof
  strip_tac >>
  `Field bls12381_fp12`
    by metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  metis_tac[bls12381_signed_miller_value,bls12381_signed_ate_def,
            bls12381_pairing_final_target,field_nonzero_eq]
QED

Theorem bls12381_signed_ate_nonzero:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_signed_ate Q P IN ring_nonzero bls12381_fp12
Proof
  strip_tac >>
  `Field bls12381_fp12`
    by metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  metis_tac[bls12381_signed_ate_reciprocal,bls12381_math_pair_nonzero,
            field_inv_nonzero]
QED

Theorem bls12381_signed_ate_cancellation:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_fp12.prod.op (bls12381_signed_ate Q P)
    (bls12381_math_pair Q P) = bls12381_fp12.prod.id /\
  bls12381_fp12.prod.op (bls12381_math_pair Q P)
    (bls12381_signed_ate Q P) = bls12381_fp12.prod.id
Proof
  strip_tac >>
  `Field bls12381_fp12`
    by metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  `bls12381_math_pair Q P IN ring_nonzero bls12381_fp12`
    by metis_tac[bls12381_math_pair_nonzero] >>
  simp[bls12381_signed_ate_reciprocal,field_mult_linv,field_mult_rinv]
QED

(* The actual negative geometric fraction is the inverse nth lift power,
   with source [-N]Q.  The primitive cocycle witness is obtained from the
   original source memberships, not assumed by this named theorem. *)
Theorem bls12381_signed_miller_lift:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier /\
  bls12381_pairing_base_embedding P = ECAffine x y ==>
  ?c. pairing_geometric_cocycle bls12381_fp12 [] ([4]:num list)
    bls12381_g2_subgroup
    (bls12381_fp12.prod excluding bls12381_fp12.sum.id)
    bls12381_twist_embedding x y c /\
  pairing_fraction_value bls12381_fp12
    (bls12381_geometric_signed_miller (bls12381_twist_embedding Q)
      (ECAffine x y)) =
    SOME (FST ((pairing_extension bls12381_g2_subgroup
      (bls12381_fp12.prod excluding bls12381_fp12.sum.id) c).inv
        ((pairing_extension bls12381_g2_subgroup
          (bls12381_fp12.prod excluding bls12381_fp12.sum.id) c).exp
            (pairing_lift
              (bls12381_fp12.prod excluding bls12381_fp12.sum.id) Q)
            15132376222941642752))) /\
  SND ((pairing_extension bls12381_g2_subgroup
    (bls12381_fp12.prod excluding bls12381_fp12.sum.id) c).inv
      ((pairing_extension bls12381_g2_subgroup
        (bls12381_fp12.prod excluding bls12381_fp12.sum.id) c).exp
          (pairing_lift
            (bls12381_fp12.prod excluding bls12381_fp12.sum.id) Q)
          15132376222941642752)) =
    bls12381_g2_subgroup.inv
      (bls12381_g2_subgroup.exp Q 15132376222941642752)
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `P`, `x` |-> `x`, `y` |-> `y`]
    bls12381_first_source_cocycle) >>
  asm_rewrite_tac[] >>
  disch_then (qx_choose_then `c`
    (assume_tac o CONJUNCT1 o
      REWRITE_RULE[pairing_geometric_frobenius_def])) >>
  qexists_tac `c` >>
  asm_simp_tac std_ss
    [bls12381_geometric_signed_miller_def,
     pairing_geometric_negative_miller_affine,bls12381_fp12_curve] >>
  metis_tac[pairing_negative_miller_lift]
QED

(* The signed closed word is [-N]-Phi, not the positive Model word.
   The opposite-factor inverse is already accounted for by the lift law. *)
Theorem bls12381_geometric_signed_word:
  pairing_geometric_cocycle bls12381_fp12 [] ([4]:num list)
    bls12381_g2_subgroup h bls12381_twist_embedding x y c /\
  Q IN bls12381_g2_subgroup.carrier ==>
  pairing_negative_word (pairing_extension bls12381_g2_subgroup h c)
    (pairing_frobenius h bls12381_pairing_psi bls12381_p)
    15132376222941642752 (pairing_lift h Q) =
  (pairing_extension bls12381_g2_subgroup h c).inv
    (pairing_positive_word (pairing_extension bls12381_g2_subgroup h c)
      (pairing_frobenius h bls12381_pairing_psi bls12381_p)
      15132376222941642752 (pairing_lift h Q)) /\
  SND (pairing_negative_word (pairing_extension bls12381_g2_subgroup h c)
    (pairing_frobenius h bls12381_pairing_psi bls12381_p)
    15132376222941642752 (pairing_lift h Q)) = bls12381_g2_subgroup.id
Proof
  strip_tac >>
  `pairing_cocycle bls12381_g2_subgroup h c /\
   Group bls12381_g2_subgroup /\ Group h /\
   Group (pairing_extension bls12381_g2_subgroup h c)`
    by metis_tac[pairing_geometric_cocycle,pairing_geometric_embedding,
                 pairing_extension_group,AbelianGroup_def] >>
  `pairing_negative_word (pairing_extension bls12381_g2_subgroup h c)
     (pairing_frobenius h bls12381_pairing_psi bls12381_p)
     15132376222941642752 (pairing_lift h Q) =
   (pairing_extension bls12381_g2_subgroup h c).inv
     (pairing_positive_word (pairing_extension bls12381_g2_subgroup h c)
       (pairing_frobenius h bls12381_pairing_psi bls12381_p)
       15132376222941642752 (pairing_lift h Q))`
    by metis_tac[pairing_geometric_negative_word_inverse,
                 bls12381_pairing_psi_subgroup_homo] >>
  `pairing_lift h Q IN
     (pairing_extension bls12381_g2_subgroup h c).carrier /\
   pairing_lift h (bls12381_pairing_psi Q) IN
     (pairing_extension bls12381_g2_subgroup h c).carrier`
    by metis_tac[pairing_lift_carrier,
                 bls12381_pairing_psi_subgroup_closed] >>
  `pairing_positive_word (pairing_extension bls12381_g2_subgroup h c)
     (pairing_frobenius h bls12381_pairing_psi bls12381_p)
     15132376222941642752 (pairing_lift h Q) IN
       (pairing_extension bls12381_g2_subgroup h c).carrier`
    by simp[pairing_positive_word_def,pairing_frobenius_lift,
            group_op_element,group_exp_element] >>
  `SND (pairing_positive_word (pairing_extension bls12381_g2_subgroup h c)
     (pairing_frobenius h bls12381_pairing_psi bls12381_p)
     15132376222941642752 (pairing_lift h Q)) = bls12381_g2_subgroup.id`
    by metis_tac[pairing_positive_word_source,pairing_lift_coordinates,
                 bls12381_pairing_psi_subgroup_relation,
                 bls12381_pairing_absx_def] >>
  asm_rewrite_tac[] >> metis_tac[pairing_projection_inv,group_inv_id]
QED
