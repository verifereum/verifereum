(* Normalized r-Miller values and Tate-style comparison via cocycle lifts.
   bls12381_normalized_r_miller_target and bn254_normalized_r_miller_target
   establish target membership on the named source groups.
   bls12381_geometric_positive_tate_comparison and
   bn254_geometric_optimal_tate_comparison give explicit target-power
   relations for defined geometric ate values. The generic lift arguments
   require cocycle/Frobenius, torsion and period hypotheses; no classical
   Tate quotient well-definedness or auxiliary-divisor independence is proved. *)

Theory cryptoPairingTate
Ancestors
  bls12381SourceGroups
  cryptoPairingModel cryptoPairingGroups cryptoPairingFunctions
  bn254PairingFunctions cryptoPairingLiftModel cryptoPairingLifts
  cryptoExtensionEmbedding
  cryptoPairingFirstSource bn254PairingFirstSource cryptoPairingSignedMiller
  bls12381PairingEndomorphism bn254PairingEndomorphism
  pairingDegree12Fields pairingTwistInstances namedPrimes
  shortWeierstrass shortWeierstrassGroup field ring group monoid
  arithmetic divides pred_set
Libs
  Grobner

(* Match proof quotations to the bound Frobenius map, not the polynomial
   ancestor's constant of the same printed name. *)
val _ = Parse.hide "Phi";

(* These are actual monic-y canonical r-Miller evaluations, reduced by the
   SAME final exponent as the named Ate models.  Infinity is the existing
   input convention, not evaluation of a rational function at its pole.
   These charts do not assert independence of an auxiliary divisor or a
   descent to the full classical Tate quotient. *)
Definition bls12381_normalized_r_miller_def:
  bls12381_normalized_r_miller Q P =
    bls12381_pairing_final
      (pairing_fraction_projection bls12381_fp12
        (pairing_geometric_miller bls12381_fp12 bls12381_fp12.sum.id
          (bls12381_fp12.sum.exp bls12381_fp12.prod.id 4) bls12381_n
          (bls12381_twist_embedding Q) (bls12381_pairing_base_embedding P)))
End

Definition bn254_normalized_r_miller_def:
  bn254_normalized_r_miller Q P =
    bn254_pairing_final
      (pairing_fraction_projection bn254_fp12
        (pairing_geometric_miller bn254_fp12 bn254_fp12.sum.id
          (bn254_fp12.sum.exp bn254_fp12.prod.id 3) bn254_n
          (bn254_twist_embedding Q) (bn254_pairing_base_embedding P)))
End

Theorem pairing_tate_exp_op:
  AbelianGroup (e:'a group) /\ a IN e.carrier /\ b IN e.carrier ==>
  e.exp (e.op a b) n = e.op (e.exp a n) (e.exp b n)
Proof
  strip_tac >> irule group_comm_op_exp >> fs[AbelianGroup_def]
QED

(* SUC k avoids the ambiguous natural exponent k-1 at k=0.  Phi is bound
   explicitly: some polynomial ancestors also export a constant Phi. *)
Theorem pairing_tate_frobenius_iterate:
  !Phi:'a -> 'a.
  AbelianGroup (e:'a group) /\ GroupHomo Phi e e /\
  l IN e.carrier /\ eps IN e.carrier /\
  Phi l = e.op eps (e.exp l p) /\ Phi eps = e.exp eps p ==>
  !k. FUNPOW Phi (SUC k) l =
    e.op (e.exp eps (SUC k * p ** k)) (e.exp l (p ** SUC k))
Proof
  gen_tac >> strip_tac >> `Group e` by fs[AbelianGroup_def] >>
  Induct >- simp[FUNPOW_SUC,group_exp_1,EXP] >>
  `e.exp eps (SUC k * p ** k) IN e.carrier /\
   e.exp l (p ** SUC k) IN e.carrier`
    by metis_tac[group_exp_element] >>
  `Phi (e.op (e.exp eps (SUC k * p ** k))
      (e.exp l (p ** SUC k))) =
   e.op (e.exp (Phi eps) (SUC k * p ** k))
      (e.exp (Phi l) (p ** SUC k))`
    by metis_tac[GroupHomo_def,group_homo_exp] >>
  asm_simp_tac std_ss [FUNPOW_SUC] >> asm_rewrite_tac[] >>
  `e.exp (e.op eps (e.exp l p)) (p ** SUC k) =
   e.op (e.exp eps (p ** SUC k)) (e.exp (e.exp l p) (p ** SUC k))`
    by metis_tac[pairing_tate_exp_op,group_exp_element] >>
  asm_rewrite_tac[] >>
  asm_simp_tac std_ss [GSYM group_exp_mult,group_exp_element,
                       GSYM group_assoc,GSYM group_exp_add] >>
  `p * (SUC k * p ** k) + p ** SUC k = SUC (SUC k) * p ** SUC k`
    by (rewrite_tac[EXP] >> CONV_TAC (EQT_INTRO o Grobner.NUM_RING)) >>
  asm_rewrite_tac[EXP]
QED

Theorem pairing_tate_geometric_lift:
  pairing_geometric_cocycle r a b g h E x y c /\ Q IN g.carrier ==>
  pairing_fraction_regular r
    (pairing_geometric_miller r a b n (E Q) (ECAffine x y)) /\
  pairing_fraction_value r
    (pairing_geometric_miller r a b n (E Q) (ECAffine x y)) =
    SOME (FST ((pairing_extension g h c).exp (pairing_lift h Q) n)) /\
  pairing_fraction_projection r
    (pairing_geometric_miller r a b n (E Q) (ECAffine x y)) =
    FST ((pairing_extension g h c).exp (pairing_lift h Q) n)
Proof
  strip_tac >> `Field r` by metis_tac[pairing_geometric_embedding] >>
  `pairing_fraction_regular r
    (pairing_geometric_miller r a b n (E Q) (ECAffine x y))`
    by metis_tac[pairing_geometric_miller_affine,
                pairing_geometric_miller_regular,
                pairing_miller_fraction_regular] >>
  `pairing_fraction_value r
    (pairing_geometric_miller r a b n (E Q) (ECAffine x y)) =
    SOME (FST ((pairing_extension g h c).exp (pairing_lift h Q) n))`
    by metis_tac[pairing_geometric_miller_affine,
                pairing_geometric_lift_power] >>
  `SND (pairing_geometric_miller r a b n (E Q) (ECAffine x y)) <>
   r.sum.id`
    by metis_tac[pairing_fraction_regular_def,field_nonzero_eq] >>
  metis_tac[pairing_fraction_projection_some,optionTheory.SOME_11]
QED

Theorem pairing_tate_regular_projection:
  Field r /\ pairing_fraction_regular r f ==>
  SND f <> r.sum.id /\
  pairing_fraction_value r f = SOME (pairing_fraction_projection r f) /\
  pairing_fraction_projection r f IN ring_nonzero r
Proof
  metis_tac[pairing_fraction_regular_def,field_nonzero_eq,
            pairing_fraction_projection_some,
            pairing_fraction_projection_nonzero]
QED

(* All scalars, not merely a bounded Miller execution or nonidentity inputs. *)
Theorem bls12381_r_miller_regular:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  pairing_fraction_regular bls12381_fp12
    (pairing_geometric_miller bls12381_fp12 bls12381_fp12.sum.id
      (bls12381_fp12.sum.exp bls12381_fp12.prod.id 4) n
      (bls12381_twist_embedding Q) (bls12381_pairing_base_embedding P))
Proof
  strip_tac >> `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  `Q IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_subgroup_is_subgroup,subgroup_element] >>
  Cases_on `bls12381_pairing_base_embedding P`
  >- simp[pairing_geometric_miller_infinity,pairing_fraction_regular_def,
          field_one_nonzero] >>
  rename1 `bls12381_pairing_base_embedding P = ECAffine x y` >>
  asm_simp_tac std_ss
    [pairing_geometric_miller_affine,bls12381_first_source_constants] >>
  metis_tac[bls12381_native_miller_regular,pairing_miller_fraction_regular]
QED

Theorem bn254_r_miller_regular:
  Q IN bn254_g2_subgroup.carrier /\ P IN bn254_g1_group.carrier ==>
  pairing_fraction_regular bn254_fp12
    (pairing_geometric_miller bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) n
      (bn254_twist_embedding Q) (bn254_pairing_base_embedding P))
Proof
  strip_tac >> `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field,finite_field_is_field] >>
  `Q IN bn254_g2_group.carrier` by
    metis_tac[bn254_g2_subgroup_is_subgroup,subgroup_element] >>
  Cases_on `bn254_pairing_base_embedding P`
  >- simp[pairing_geometric_miller_infinity,pairing_fraction_regular_def,
          field_one_nonzero] >>
  rename1 `bn254_pairing_base_embedding P = ECAffine x y` >>
  asm_simp_tac std_ss
    [pairing_geometric_miller_affine,bn254_first_source_constants] >>
  metis_tac[bn254_native_miller_regular,pairing_miller_fraction_regular]
QED

Theorem bls12381_normalized_r_miller_target:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_normalized_r_miller Q P IN bls12381_pairing_target.carrier /\
  bls12381_normalized_r_miller Q P IN ring_nonzero bls12381_fp12
Proof
  strip_tac >> `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  `pairing_fraction_projection bls12381_fp12
    (pairing_geometric_miller bls12381_fp12 bls12381_fp12.sum.id
      (bls12381_fp12.sum.exp bls12381_fp12.prod.id 4) bls12381_n
      (bls12381_twist_embedding Q) (bls12381_pairing_base_embedding P))
    IN ring_nonzero bls12381_fp12`
    by metis_tac[bls12381_r_miller_regular,
                pairing_tate_regular_projection] >>
  `bls12381_normalized_r_miller Q P IN bls12381_pairing_target.carrier`
    by (rewrite_tac[bls12381_normalized_r_miller_def] >>
        metis_tac[bls12381_pairing_final_target,field_nonzero_eq]) >>
  metis_tac[bls12381_pairing_target_def,pairing_target_element,
            field_nonzero_eq]
QED

Theorem bn254_normalized_r_miller_target:
  Q IN bn254_g2_subgroup.carrier /\ P IN bn254_g1_group.carrier ==>
  bn254_normalized_r_miller Q P IN bn254_pairing_target.carrier /\
  bn254_normalized_r_miller Q P IN ring_nonzero bn254_fp12
Proof
  strip_tac >> `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field,finite_field_is_field] >>
  `pairing_fraction_projection bn254_fp12
    (pairing_geometric_miller bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) bn254_n
      (bn254_twist_embedding Q) (bn254_pairing_base_embedding P))
    IN ring_nonzero bn254_fp12`
    by metis_tac[bn254_r_miller_regular,pairing_tate_regular_projection] >>
  `bn254_normalized_r_miller Q P IN bn254_pairing_target.carrier`
    by (rewrite_tac[bn254_normalized_r_miller_def] >>
        metis_tac[bn254_pairing_final_target,field_nonzero_eq]) >>
  metis_tac[bn254_pairing_target_def,pairing_target_element,
            field_nonzero_eq]
QED

Theorem bls12381_normalized_r_miller_some:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  OPTION_MAP bls12381_pairing_final
    (pairing_fraction_value bls12381_fp12
      (pairing_geometric_miller bls12381_fp12 bls12381_fp12.sum.id
        (bls12381_fp12.sum.exp bls12381_fp12.prod.id 4) bls12381_n
        (bls12381_twist_embedding Q) (bls12381_pairing_base_embedding P))) =
    SOME (bls12381_normalized_r_miller Q P)
Proof
  strip_tac >> `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  `pairing_fraction_regular bls12381_fp12
    (pairing_geometric_miller bls12381_fp12 bls12381_fp12.sum.id
      (bls12381_fp12.sum.exp bls12381_fp12.prod.id 4) bls12381_n
      (bls12381_twist_embedding Q) (bls12381_pairing_base_embedding P))`
    by metis_tac[bls12381_r_miller_regular] >>
  simp[bls12381_normalized_r_miller_def,pairing_tate_regular_projection]
QED

Theorem bn254_normalized_r_miller_some:
  Q IN bn254_g2_subgroup.carrier /\ P IN bn254_g1_group.carrier ==>
  OPTION_MAP bn254_pairing_final
    (pairing_fraction_value bn254_fp12
      (pairing_geometric_miller bn254_fp12 bn254_fp12.sum.id
        (bn254_fp12.sum.exp bn254_fp12.prod.id 3) bn254_n
        (bn254_twist_embedding Q) (bn254_pairing_base_embedding P))) =
    SOME (bn254_normalized_r_miller Q P)
Proof
  strip_tac >> `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field,finite_field_is_field] >>
  `pairing_fraction_regular bn254_fp12
    (pairing_geometric_miller bn254_fp12 bn254_fp12.sum.id
      (bn254_fp12.sum.exp bn254_fp12.prod.id 3) bn254_n
      (bn254_twist_embedding Q) (bn254_pairing_base_embedding P))`
    by metis_tac[bn254_r_miller_regular] >>
  simp[bn254_normalized_r_miller_def,pairing_tate_regular_projection]
QED

Theorem bls12381_normalized_r_miller_infinity:
  bls12381_normalized_r_miller Q ECInfinity = bls12381_fp12.prod.id /\
  bls12381_normalized_r_miller ECInfinity P = bls12381_fp12.prod.id
Proof
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  simp[bls12381_normalized_r_miller_def,
       bls12381_pairing_base_embedding_infinity,
       bls12381_pairing_twist_embedding_infinity,
       pairing_geometric_miller_infinity,pairing_fraction_projection_def,
       field_inv_one,field_mult_lone,field_one_element,
       bls12381_pairing_final_quotient,field_one_exp]
QED

Theorem bn254_normalized_r_miller_infinity:
  bn254_normalized_r_miller Q ECInfinity = bn254_fp12.prod.id /\
  bn254_normalized_r_miller ECInfinity P = bn254_fp12.prod.id
Proof
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field,finite_field_is_field] >>
  simp[bn254_normalized_r_miller_def,
       bn254_pairing_base_embedding_infinity,
       (CONJUNCT1 fp12_bn254_twist_infinity),
       pairing_geometric_miller_infinity,pairing_fraction_projection_def,
       field_inv_one,field_mult_lone,field_one_element,
       bn254_pairing_final_quotient,field_one_exp]
QED

Theorem bls12381_normalized_r_miller_lift:
  pairing_geometric_cocycle bls12381_fp12 [] [4n] bls12381_g2_subgroup h
    bls12381_twist_embedding x y c /\
  Q IN bls12381_g2_subgroup.carrier /\
  bls12381_pairing_base_embedding P = ECAffine x y ==>
  bls12381_normalized_r_miller Q P = bls12381_pairing_final
    (FST ((pairing_extension bls12381_g2_subgroup h c).exp
      (pairing_lift h Q) bls12381_n))
Proof
  strip_tac >> rewrite_tac[bls12381_normalized_r_miller_def] >>
  `pairing_geometric_cocycle bls12381_fp12 bls12381_fp12.sum.id
    (bls12381_fp12.sum.exp bls12381_fp12.prod.id 4)
    bls12381_g2_subgroup h bls12381_twist_embedding x y c`
    by fs[bls12381_first_source_constants] >>
  metis_tac[pairing_tate_geometric_lift]
QED

Theorem bn254_normalized_r_miller_lift:
  pairing_geometric_cocycle bn254_fp12 [] [3n] bn254_g2_subgroup h
    bn254_twist_embedding x y c /\
  Q IN bn254_g2_subgroup.carrier /\
  bn254_pairing_base_embedding P = ECAffine x y ==>
  bn254_normalized_r_miller Q P = bn254_pairing_final
    (FST ((pairing_extension bn254_g2_subgroup h c).exp
      (pairing_lift h Q) bn254_n))
Proof
  strip_tac >> rewrite_tac[bn254_normalized_r_miller_def] >>
  `pairing_geometric_cocycle bn254_fp12 bn254_fp12.sum.id
    (bn254_fp12.sum.exp bn254_fp12.prod.id 3)
    bn254_g2_subgroup h bn254_twist_embedding x y c`
    by fs[bn254_first_source_constants] >>
  metis_tac[pairing_tate_geometric_lift]
QED

Theorem pairing_tate_lift_closed:
  pairing_cocycle g h c /\ Q IN g.carrier /\ g.exp Q n = g.id ==>
  (pairing_extension g h c).exp (pairing_lift h Q) n =
    pairing_kernel g
      (FST ((pairing_extension g h c).exp (pairing_lift h Q) n)) /\
  FST ((pairing_extension g h c).exp (pairing_lift h Q) n) IN h.carrier
Proof
  strip_tac >>
  `Group (pairing_extension g h c) /\
   pairing_lift h Q IN (pairing_extension g h c).carrier`
    by metis_tac[pairing_extension_group,pairing_lift_carrier] >>
  `SND ((pairing_extension g h c).exp (pairing_lift h Q) n) = g.id`
    by metis_tac[pairing_projection_exp,pairing_lift_def,pairTheory.SND] >>
  `FST ((pairing_extension g h c).exp (pairing_lift h Q) n) IN h.carrier`
    by metis_tac[group_exp_element,pairing_extension_first_carrier] >>
  fs[pairing_kernel_def] >> metis_tac[pairTheory.PAIR]
QED

Theorem pairing_tate_reconstruct[local]:
  Group (e:'a group) /\ a IN e.carrier /\ b IN e.carrier ==>
  e.op (e.op a (e.inv b)) b = a
Proof
  simp[group_assoc,group_linv,group_rid]
QED

(* eps is not an arbitrary normalization: it is the actual Frobenius defect
   of the canonical lift.  Its projection vanishes by the source p-eigenlaw.
   The p-power law for eps follows from that kernel membership. *)
Theorem pairing_tate_actual_defect:
  !psi:'a -> 'a.
  pairing_cocycle (g:'a group) (h:'b group) c /\ GroupHomo psi g g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
    c (psi P) (psi Q) = h.exp (c P Q) p) /\
  Q IN g.carrier /\ psi Q = g.exp Q p /\
  e = pairing_extension g h c /\ l = pairing_lift h Q /\
  eps = e.op (pairing_frobenius h psi p l) (e.inv (e.exp l p)) ==>
  Group e /\ l IN e.carrier /\ eps IN e.carrier /\ SND eps = g.id /\
  pairing_frobenius h psi p eps = e.exp eps p /\
  pairing_frobenius h psi p l = e.op eps (e.exp l p)
Proof
  gen_tac >> strip_tac >>
  `Group g /\ Group h /\ Group e`
    by metis_tac[pairing_cocycle_def,AbelianGroup_def,
                pairing_extension_group] >>
  `GroupHomo (pairing_frobenius h psi p) e e`
    by metis_tac[pairing_frobenius_homo] >>
  `l IN e.carrier` by metis_tac[pairing_lift_carrier] >>
  `pairing_frobenius h psi p l IN e.carrier /\ e.exp l p IN e.carrier`
    by metis_tac[group_homo_element,group_exp_element] >>
  `eps IN e.carrier` by metis_tac[group_inv_element,group_op_element] >>
  `SND (pairing_frobenius h psi p l) = psi Q /\
   SND (e.exp l p) = g.exp Q p`
    by metis_tac[pairing_frobenius_lift,pairing_lift_def,
                pairing_projection_exp,pairTheory.SND] >>
  `SND eps = g.id`
    by metis_tac[pairing_projection_op,pairing_projection_inv,
                group_rinv,group_exp_element] >>
  `pairing_frobenius h psi p l = e.op eps (e.exp l p)`
    by metis_tac[pairing_tate_reconstruct] >>
  `?z. z IN h.carrier /\ eps = pairing_kernel g z`
    by metis_tac[pairing_kernel_characterization] >>
  pop_assum strip_assume_tac >>
  metis_tac[pairing_frobenius_kernel,pairing_kernel_exp]
QED

Theorem pairing_tate_frobenius_coordinates:
  !psi:'a -> 'a.
  Group (h:'b group) /\ FST z IN h.carrier ==>
  !n. FUNPOW (pairing_frobenius h psi p) n z =
    (h.exp (FST z) (p ** n),FUNPOW psi n (SND z))
Proof
  gen_tac >> strip_tac >> Induct >- simp[group_exp_1,pairTheory.PAIR] >>
  asm_simp_tac std_ss
    [FUNPOW_SUC,pairing_frobenius_def,pairTheory.FST,pairTheory.SND,
     GSYM group_exp_mult,EXP,MULT_COMM]
QED

Theorem pairing_tate_source_iterate:
  !psi:'a -> 'a.
  Group (g:'a group) /\ GroupHomo psi g g /\ Q IN g.carrier /\
  psi Q = g.exp Q p ==>
  !n. FUNPOW psi n Q = g.exp Q (p ** n)
Proof
  gen_tac >> strip_tac >> Induct >- simp[group_exp_1] >>
  `psi (g.exp Q (p ** n)) = g.exp (psi Q) (p ** n)`
    by metis_tac[group_homo_exp] >>
  asm_simp_tac std_ss [FUNPOW_SUC,GSYM group_exp_mult,EXP]
QED

(* For the canonical lift its first coordinate is one throughout the
   Frobenius orbit.  Thus source torsion alone gives the required period;
   no finite-field identity for arbitrary extension elements is assumed. *)
Theorem pairing_tate_source_period:
  !psi:'a -> 'a.
  pairing_cocycle (g:'a group) (h:'b group) c /\ GroupHomo psi g g /\
  Q IN g.carrier /\ psi Q = g.exp Q p /\ g.exp Q r = g.id /\
  p ** m = 1 + r * E ==>
  FUNPOW (pairing_frobenius h psi p) m (pairing_lift h Q) = pairing_lift h Q
Proof
  gen_tac >> strip_tac >>
  `Group g /\ Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  `FUNPOW psi m Q = g.exp Q (p ** m)`
    by metis_tac[pairing_tate_source_iterate] >>
  `g.exp Q (p ** m) = Q` by
    (asm_rewrite_tac[] >> asm_simp_tac std_ss
      [group_exp_add,group_exp_mult,group_exp_1,group_id_exp,group_rid]) >>
  `FST (pairing_lift h Q) IN h.carrier`
    by simp[pairing_lift_def,group_id_element] >>
  `FUNPOW (pairing_frobenius h psi p) m (pairing_lift h Q) =
   (h.exp h.id (p ** m),FUNPOW psi m Q)`
    by metis_tac[pairing_tate_frobenius_coordinates,
                pairing_lift_def,pairTheory.FST,pairTheory.SND] >>
  simp[pairing_lift_def,group_id_exp]
QED

Theorem pairing_tate_period_relation:
  !Phi:'a -> 'a.
  AbelianGroup (e:'a group) /\ GroupHomo Phi e e /\
  l IN e.carrier /\ eps IN e.carrier /\
  Phi l = e.op eps (e.exp l p) /\ Phi eps = e.exp eps p /\
  FUNPOW Phi (SUC j) l = l /\ p ** SUC j = 1 + r * E ==>
  e.op (e.exp eps (SUC j * p ** j)) (e.exp (e.exp l r) E) = e.id
Proof
  gen_tac >> strip_tac >> `Group e` by fs[AbelianGroup_def] >>
  `l = e.op (e.exp eps (SUC j * p ** j)) (e.exp l (p ** SUC j))`
    by metis_tac[pairing_tate_frobenius_iterate] >>
  `e.exp l (p ** SUC j) = e.op l (e.exp (e.exp l r) E)`
    by metis_tac[group_exp_add,group_exp_mult,group_exp_1] >>
  `e.exp eps (SUC j * p ** j) IN e.carrier /\
   e.exp (e.exp l r) E IN e.carrier` by metis_tac[group_exp_element] >>
  `l = e.op l
    (e.op (e.exp eps (SUC j * p ** j)) (e.exp (e.exp l r) E))`
    by metis_tac[group_assoc,AbelianGroup_def] >>
  `e.op (e.exp eps (SUC j * p ** j)) (e.exp (e.exp l r) E) IN e.carrier`
    by metis_tac[group_op_element] >>
  qpat_x_assum `l = e.op l _` (mp_tac o SYM) >>
  `e.op l e.id = l` by metis_tac[group_rid] >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV (GSYM th))))) >>
  asm_simp_tac std_ss [group_lcancel,group_id_element]
QED

Theorem pairing_tate_positive_word:
  !Phi:'a -> 'a.
  AbelianGroup (e:'a group) /\ l IN e.carrier /\ eps IN e.carrier /\
  Phi l = e.op eps (e.exp l p) /\ N + p = r * k ==>
  pairing_positive_word e Phi N l = e.op eps (e.exp (e.exp l r) k)
Proof
  gen_tac >> strip_tac >> `Group e` by fs[AbelianGroup_def] >>
  `e.exp l N IN e.carrier /\ e.exp l p IN e.carrier`
    by metis_tac[group_exp_element] >>
  `e.op (e.exp l N) (e.op eps (e.exp l p)) =
   e.op eps (e.op (e.exp l N) (e.exp l p))`
    by metis_tac[group_assoc,AbelianGroup_def] >>
  asm_simp_tac std_ss
    [pairing_positive_word_def,GSYM group_exp_add,GSYM group_exp_mult]
QED

(* This is derived from the Frobenius defect and its period, not from an
   assumed pairing comparison or either source bilinearity law. *)
Theorem pairing_tate_positive_comparison:
  !Phi:'a -> 'a.
  AbelianGroup (e:'a group) /\ GroupHomo Phi e e /\
  l IN e.carrier /\ eps IN e.carrier /\
  Phi l = e.op eps (e.exp l p) /\ Phi eps = e.exp eps p /\
  FUNPOW Phi (SUC j) l = l /\ p ** SUC j = 1 + r * E /\
  N + p = r * k ==>
  e.op (e.exp (pairing_positive_word e Phi N l) (SUC j * p ** j))
    (e.exp (e.exp l r) E) =
  e.exp (e.exp l r) ((SUC j * p ** j) * k)
Proof
  gen_tac >> strip_tac >> `Group e` by fs[AbelianGroup_def] >>
  `e.op (e.exp eps (SUC j * p ** j)) (e.exp (e.exp l r) E) = e.id`
    by metis_tac[pairing_tate_period_relation] >>
  `pairing_positive_word e Phi N l = e.op eps (e.exp (e.exp l r) k)`
    by metis_tac[pairing_tate_positive_word] >>
  `e.exp l r IN e.carrier` by metis_tac[group_exp_element] >>
  `e.exp (pairing_positive_word e Phi N l) (SUC j * p ** j) =
   e.op (e.exp eps (SUC j * p ** j))
     (e.exp (e.exp l r) (k * (SUC j * p ** j)))`
    by metis_tac[pairing_tate_exp_op,group_exp_element,group_exp_mult] >>
  `e.exp eps (SUC j * p ** j) IN e.carrier /\
   e.exp (e.exp l r) (k * (SUC j * p ** j)) IN e.carrier /\
   e.exp (e.exp l r) E IN e.carrier` by metis_tac[group_exp_element] >>
  `e.op
    (e.op (e.exp eps (SUC j * p ** j))
      (e.exp (e.exp l r) (k * (SUC j * p ** j))))
    (e.exp (e.exp l r) E) =
   e.op
    (e.op (e.exp eps (SUC j * p ** j)) (e.exp (e.exp l r) E))
    (e.exp (e.exp l r) (k * (SUC j * p ** j)))`
    by metis_tac[pairing_abelian_swap] >>
  asm_simp_tac std_ss [group_lid,MULT_COMM]
QED

Theorem pairing_tate_geometric_positive_comparison:
  !psi:'b -> 'b.
  pairing_geometric_frobenius (r:'a ring) a b (g:'b group) h
    emb x y c psi p /\
  Q IN g.carrier /\ psi Q = g.exp Q p /\ g.exp Q n = g.id /\
  p ** SUC j = 1 + n * E /\ N + p = n * k ==>
  (pairing_extension g h c).op
    ((pairing_extension g h c).exp
      (pairing_positive_word (pairing_extension g h c)
        (pairing_frobenius h psi p) N (pairing_lift h Q))
      (SUC j * p ** j))
    ((pairing_extension g h c).exp
      ((pairing_extension g h c).exp (pairing_lift h Q) n) E) =
  (pairing_extension g h c).exp
    ((pairing_extension g h c).exp (pairing_lift h Q) n)
    ((SUC j * p ** j) * k)
Proof
  gen_tac >> strip_tac >>
  `pairing_cocycle g h c /\ AbelianGroup g /\ GroupHomo psi g g /\
   (!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P) /\
   (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
     c (psi P) (psi Q) = h.exp (c P Q) p)`
    by metis_tac[pairing_geometric_frobenius_laws] >>
  qabbrev_tac `e = pairing_extension g h c` >>
  qabbrev_tac `l = pairing_lift h Q` >>
  qabbrev_tac
    `eps = e.op (pairing_frobenius h psi p l) (e.inv (e.exp l p))` >>
  `AbelianGroup e /\ GroupHomo (pairing_frobenius h psi p) e e`
    by metis_tac[pairing_extension_abelian,pairing_frobenius_homo] >>
  `l IN e.carrier /\ eps IN e.carrier /\
   pairing_frobenius h psi p eps = e.exp eps p /\
   pairing_frobenius h psi p l = e.op eps (e.exp l p)`
    by metis_tac[pairing_tate_actual_defect] >>
  `FUNPOW (pairing_frobenius h psi p) (SUC j) l = l`
    by metis_tac[pairing_tate_source_period] >>
  metis_tac[pairing_tate_positive_comparison]
QED

Theorem pairing_tate_first_exp:
  pairing_cocycle g h c /\
  z IN (pairing_extension g h c).carrier /\ SND z = g.id ==>
  FST ((pairing_extension g h c).exp z n) = h.exp (FST z) n
Proof
  strip_tac >>
  `FST z IN h.carrier` by metis_tac[pairing_extension_first_carrier] >>
  `z = pairing_kernel g (FST z)` by
    (rewrite_tac[pairing_kernel_def] >> metis_tac[pairTheory.PAIR]) >>
  metis_tac[pairing_kernel_exp,pairing_kernel_def,pairTheory.FST]
QED

Theorem pairing_tate_geometric_positive_reduced:
  !psi:'b -> 'b. !red:'a -> 'd.
  pairing_geometric_frobenius (r:'a ring) a b (g:'b group) h
    emb x y c psi p /\
  Q IN g.carrier /\ psi Q = g.exp Q p /\ g.exp Q n = g.id /\
  p ** SUC j = 1 + n * E /\ N + p = n * k /\
  Group (target:'d group) /\ GroupHomo red h target ==>
  target.op
    (target.exp (pairing_reduced_positive g h c psi p N red Q)
      (SUC j * p ** j))
    (target.exp
      (red (FST ((pairing_extension g h c).exp (pairing_lift h Q) n))) E) =
  target.exp
    (red (FST ((pairing_extension g h c).exp (pairing_lift h Q) n)))
    ((SUC j * p ** j) * k)
Proof
  rpt gen_tac >> strip_tac >>
  `pairing_cocycle g h c /\ AbelianGroup g /\ GroupHomo psi g g /\
   (!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P) /\
   (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
     c (psi P) (psi Q) = h.exp (c P Q) p)`
    by metis_tac[pairing_geometric_frobenius_laws] >>
  `Group g /\ Group h` by fs[pairing_cocycle_def,AbelianGroup_def] >>
  qabbrev_tac `e = pairing_extension g h c` >>
  qabbrev_tac `l = pairing_lift h Q` >>
  qabbrev_tac
    `w = pairing_positive_word e (pairing_frobenius h psi p) N l` >>
  qabbrev_tac `tau = e.exp l n` >>
  `Group e /\ l IN e.carrier /\
   GroupHomo (pairing_positive_word e (pairing_frobenius h psi p) N) e e`
    by metis_tac[pairing_extension_group,pairing_lift_carrier,
                pairing_native_words_homo] >>
  `w IN e.carrier /\ tau IN e.carrier`
    by metis_tac[group_homo_element,group_exp_element] >>
  `SND tau = g.id`
    by metis_tac[pairing_projection_exp,pairing_lift_def,pairTheory.SND] >>
  `g.op (g.exp Q N) (psi Q) = g.id`
    by metis_tac[group_exp_add,group_exp_mult,group_id_exp] >>
  `SND w = g.id`
    by metis_tac[pairing_positive_word_source,pairing_lift_def,
                pairTheory.SND] >>
  `e.op (e.exp w (SUC j * p ** j)) (e.exp tau E) =
   e.exp tau ((SUC j * p ** j) * k)`
    by metis_tac[pairing_tate_geometric_positive_comparison] >>
  `FST w IN h.carrier /\ FST tau IN h.carrier`
    by metis_tac[pairing_extension_first_carrier] >>
  `SND (e.exp w (SUC j * p ** j)) = g.id`
    by metis_tac[pairing_projection_exp,group_id_exp] >>
  `e.exp w (SUC j * p ** j) IN e.carrier /\ e.exp tau E IN e.carrier`
    by metis_tac[group_exp_element] >>
  `FST (e.op (e.exp w (SUC j * p ** j)) (e.exp tau E)) =
   h.op (FST (e.exp w (SUC j * p ** j))) (FST (e.exp tau E))`
    by (qunabbrev_tac `e` >> irule pairing_first_kernel_left >>
        asm_rewrite_tac[]) >>
  `FST (e.exp w (SUC j * p ** j)) = h.exp (FST w) (SUC j * p ** j)`
    by (qunabbrev_tac `e` >> irule pairing_tate_first_exp >>
        asm_rewrite_tac[]) >>
  `FST (e.exp tau E) = h.exp (FST tau) E`
    by (qunabbrev_tac `e` >> irule pairing_tate_first_exp >>
        asm_rewrite_tac[]) >>
  `FST (e.exp tau ((SUC j * p ** j) * k)) =
   h.exp (FST tau) ((SUC j * p ** j) * k)`
    by (qunabbrev_tac `e` >> irule pairing_tate_first_exp >>
        asm_rewrite_tac[]) >>
  `h.op (h.exp (FST w) (SUC j * p ** j)) (h.exp (FST tau) E) =
   h.exp (FST tau) ((SUC j * p ** j) * k)` by metis_tac[] >>
  `red (h.exp (FST w) (SUC j * p ** j)) =
   target.exp (red (FST w)) (SUC j * p ** j)`
    by metis_tac[group_homo_exp] >>
  `red (h.exp (FST tau) E) = target.exp (red (FST tau)) E /\
   red (h.exp (FST tau) ((SUC j * p ** j) * k)) =
     target.exp (red (FST tau)) ((SUC j * p ** j) * k)`
    by metis_tac[group_homo_exp] >>
  `h.exp (FST w) (SUC j * p ** j) IN h.carrier /\
   h.exp (FST tau) E IN h.carrier` by metis_tac[group_exp_element] >>
  `red (h.op (h.exp (FST w) (SUC j * p ** j)) (h.exp (FST tau) E)) =
   target.op (red (h.exp (FST w) (SUC j * p ** j)))
     (red (h.exp (FST tau) E))` by metis_tac[GroupHomo_def] >>
  fs[pairing_reduced_positive_def,Abbr `w`,Abbr `tau`,Abbr `e`,Abbr `l`] >>
  `k * SUC j * p ** j = SUC j * p ** j * k`
    by CONV_TAC (EQT_INTRO o Grobner.NUM_RING) >>
  metis_tac[]
QED

Theorem bls12381_tate_source_order:
  Q IN bls12381_g2_subgroup.carrier ==>
  bls12381_g2_subgroup.exp Q bls12381_n = bls12381_g2_subgroup.id
Proof
  strip_tac >> `FiniteGroup bls12381_g2_group` by
    metis_tac[bls12381_g2_finite_group,FiniteAbelianGroup_def,
              FiniteGroup_def,AbelianGroup_def] >>
  `FiniteGroup bls12381_g2_subgroup` by
    metis_tac[finite_subgroup_finite_group,
              bls12381_g2_subgroup_is_subgroup] >>
  metis_tac[finite_group_Fermat,bls12381_g2_subgroup_card]
QED

Theorem bn254_tate_source_order:
  Q IN bn254_g2_subgroup.carrier ==>
  bn254_g2_subgroup.exp Q bn254_n = bn254_g2_subgroup.id
Proof
  strip_tac >> `FiniteGroup bn254_g2_group` by
    metis_tac[bn254_g2_finite_group,FiniteAbelianGroup_def,
              FiniteGroup_def,AbelianGroup_def] >>
  `FiniteGroup bn254_g2_subgroup` by
    metis_tac[finite_subgroup_finite_group,bn254_g2_subgroup_is_subgroup] >>
  metis_tac[finite_group_Fermat,bn254_g2_subgroup_card]
QED

Theorem bls12381_tate_parameters:
  bls12381_p ** 12 =
    1 + bls12381_n * ((bls12381_p ** 12 - 1) DIV bls12381_n) /\
  15132376222941642752 + bls12381_p =
    bls12381_n * ((15132376222941642752 + bls12381_p) DIV bls12381_n)
Proof
  `bls12381_n * ((bls12381_p ** 12 - 1) DIV bls12381_n) =
   bls12381_p ** 12 - 1`
    by metis_tac[DIVIDES_DIV,bls12381_scalar_pos,
                bls12381_target_divides] >>
  `0 < bls12381_p ** 12` by (irule EXP_POS >> simp[bls12381_p_def]) >>
  conj_tac >- decide_tac >>
  metis_tac[DIVIDES_DIV,bls12381_scalar_pos,bls12381_first_source_divides]
QED

Theorem pairing_tate_eigen_from_closed:
  Group (g:'a group) /\ Q IN g.carrier /\ psiQ IN g.carrier /\
  g.exp Q n = g.id /\ N + p = n * k /\
  g.op (g.exp Q N) psiQ = g.id ==>
  psiQ = g.exp Q p
Proof
  strip_tac >>
  `g.exp Q N IN g.carrier /\ g.exp Q p IN g.carrier`
    by metis_tac[group_exp_element] >>
  `g.op (g.exp Q N) (g.exp Q p) = g.id` by
    (asm_simp_tac std_ss [GSYM group_exp_add] >>
     asm_simp_tac std_ss [group_exp_mult,group_id_exp]) >>
  metis_tac[group_lcancel]
QED

Theorem bls12381_tate_source_eigen:
  Q IN bls12381_g2_subgroup.carrier ==>
  bls12381_pairing_psi Q = bls12381_g2_subgroup.exp Q bls12381_p
Proof
  strip_tac >>
  irule (Q.INST
    [`N` |-> `15132376222941642752`,
     `k` |-> `(15132376222941642752 + bls12381_p) DIV bls12381_n`,
     `n` |-> `bls12381_n`] pairing_tate_eigen_from_closed) >>
  metis_tac[bls12381_pairing_g2_subgroup_group,
            bls12381_pairing_psi_subgroup_closed,bls12381_tate_source_order,
            bls12381_tate_parameters,bls12381_first_source_closed]
QED

Theorem bls12381_positive_tate_comparison_affine:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier /\
  bls12381_pairing_base_embedding P = ECAffine x y ==>
  bls12381_pairing_target.op
    (bls12381_pairing_target.exp (bls12381_math_pair Q P)
      (12 * bls12381_p ** 11))
    (bls12381_pairing_target.exp (bls12381_normalized_r_miller Q P)
      ((bls12381_p ** 12 - 1) DIV bls12381_n)) =
  bls12381_pairing_target.exp (bls12381_normalized_r_miller Q P)
    ((12 * bls12381_p ** 11) *
      ((15132376222941642752 + bls12381_p) DIV bls12381_n))
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `P`, `x` |-> `x`, `y` |-> `y`]
    bls12381_first_source_cocycle) >>
  asm_rewrite_tac[] >>
  disch_then (qx_choose_then `c` assume_tac) >>
  `pairing_geometric_cocycle bls12381_fp12 [] [4n] bls12381_g2_subgroup
    (bls12381_fp12.prod excluding bls12381_fp12.sum.id)
    bls12381_twist_embedding x y c`
    by fs[pairing_geometric_frobenius_def] >>
  `Group bls12381_pairing_target`
    by metis_tac[bls12381_pairing_target_group,FiniteGroup_def] >>
  mp_tac (Q.INST
    [`r` |-> `bls12381_fp12`, `a` |-> `[]:num list`, `b` |-> `[4n]`,
     `g` |-> `bls12381_g2_subgroup`,
     `h` |-> `bls12381_fp12.prod excluding bls12381_fp12.sum.id`,
     `emb` |-> `bls12381_twist_embedding`, `p` |-> `bls12381_p`,
     `n` |-> `bls12381_n`, `N` |-> `15132376222941642752`, `j` |-> `11n`,
     `E` |-> `(bls12381_p ** 12 - 1) DIV bls12381_n`,
     `k` |-> `(15132376222941642752 + bls12381_p) DIV bls12381_n`,
     `target` |-> `bls12381_pairing_target`]
    (Q.ISPECL [`bls12381_pairing_psi`,`bls12381_pairing_final`]
      pairing_tate_geometric_positive_reduced)) >>
  impl_tac >- simp[bls12381_tate_source_eigen,bls12381_tate_source_order,
                   bls12381_tate_parameters,bls12381_pairing_final_homo] >>
  simp[] >> strip_tac >>
  metis_tac[bls12381_first_source_reduced,bls12381_normalized_r_miller_lift]
QED

Theorem pairing_tate_target_id:
  Field r ==> (pairing_target r n).id = r.prod.id
Proof
  metis_tac[pairing_target_subgroup,subgroup_id,group_excluding_property]
QED

Theorem bls12381_tate_infinity_chart:
  bls12381_pairing_base_embedding P = ECInfinity ==>
  bls12381_math_pair Q P = bls12381_pairing_target.id /\
  bls12381_normalized_r_miller Q P = bls12381_pairing_target.id
Proof
  strip_tac >> `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  `bls12381_pairing_target.id = bls12381_fp12.prod.id`
    by metis_tac[pairing_tate_target_id,bls12381_pairing_target_def] >>
  simp[bls12381_math_pair_def,bls12381_normalized_r_miller_def,
       bls12381_geometric_positive_miller_def,
       pairing_geometric_miller_infinity,pairing_fraction_projection_def,
       field_inv_one,field_mult_lone,field_one_element,
       bls12381_pairing_final_quotient,field_one_exp]
QED

Theorem bls12381_positive_tate_comparison:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_pairing_target.op
    (bls12381_pairing_target.exp (bls12381_math_pair Q P)
      (12 * bls12381_p ** 11))
    (bls12381_pairing_target.exp (bls12381_normalized_r_miller Q P)
      ((bls12381_p ** 12 - 1) DIV bls12381_n)) =
  bls12381_pairing_target.exp (bls12381_normalized_r_miller Q P)
    ((12 * bls12381_p ** 11) *
      ((15132376222941642752 + bls12381_p) DIV bls12381_n))
Proof
  strip_tac >> `Group bls12381_pairing_target` by
    metis_tac[bls12381_pairing_target_group,FiniteGroup_def] >>
  Cases_on `bls12381_pairing_base_embedding P`
  >- simp[bls12381_tate_infinity_chart,group_id_exp,group_id_id] >>
  metis_tac[bls12381_positive_tate_comparison_affine]
QED

Theorem pairing_tate_inverse_comparison:
  Group (g:'a group) /\ x IN g.carrier /\ t IN g.carrier /\
  g.op (g.exp x d) (g.exp t f) = g.exp t k ==>
  g.op (g.exp (g.inv x) d) (g.exp t k) = g.exp t f
Proof
  strip_tac >>
  `g.exp x d IN g.carrier /\ g.exp t f IN g.carrier /\
   g.exp t k IN g.carrier` by metis_tac[group_exp_element] >>
  `g.exp (g.inv x) d = g.inv (g.exp x d)` by metis_tac[group_inv_exp] >>
  metis_tac[group_rsolve]
QED

Theorem bls12381_tate_signed_inverse:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_signed_ate Q P =
  bls12381_pairing_target.inv (bls12381_math_pair Q P)
Proof
  strip_tac >> `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  `Group bls12381_pairing_target /\
   bls12381_pairing_target.op = bls12381_fp12.prod.op`
    by metis_tac[bls12381_pairing_target_group,FiniteGroup_def,
                subgroup_op,group_excluding_op] >>
  `bls12381_pairing_target.id = bls12381_fp12.prod.id`
    by metis_tac[pairing_tate_target_id,bls12381_pairing_target_def] >>
  metis_tac[bls12381_signed_ate_target,bls12381_math_pair_target,
            bls12381_signed_ate_cancellation,group_linv_unique]
QED

Theorem bls12381_signed_tate_comparison:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_pairing_target.op
    (bls12381_pairing_target.exp (bls12381_signed_ate Q P)
      (12 * bls12381_p ** 11))
    (bls12381_pairing_target.exp (bls12381_normalized_r_miller Q P)
      ((12 * bls12381_p ** 11) *
        ((15132376222941642752 + bls12381_p) DIV bls12381_n))) =
  bls12381_pairing_target.exp (bls12381_normalized_r_miller Q P)
    ((bls12381_p ** 12 - 1) DIV bls12381_n)
Proof
  strip_tac >> `Group bls12381_pairing_target` by
    metis_tac[bls12381_pairing_target_group,FiniteGroup_def] >>
  metis_tac[pairing_tate_inverse_comparison,
            bls12381_positive_tate_comparison,bls12381_tate_signed_inverse,
            bls12381_math_pair_target,bls12381_normalized_r_miller_target]
QED

Theorem pairing_tate_cancel_middle:
  AbelianGroup (e:'a group) /\ a IN e.carrier /\
  b IN e.carrier /\ c IN e.carrier ==>
  e.op (e.op (e.op a (e.inv b)) c) b = e.op a c
Proof
  strip_tac >> `Group e` by fs[AbelianGroup_def] >>
  `e.inv b IN e.carrier /\ e.op a (e.inv b) IN e.carrier`
    by metis_tac[group_inv_element,group_op_element] >>
  `e.op (e.op (e.op a (e.inv b)) c) b =
   e.op (e.op (e.op a (e.inv b)) b) c`
    by metis_tac[pairing_abelian_swap] >>
  metis_tac[pairing_tate_reconstruct]
QED

Theorem pairing_tate_optimal_balance:
  !Phi:'a -> 'a.
  AbelianGroup (e:'a group) /\ GroupHomo Phi e e /\ l IN e.carrier ==>
  e.op (pairing_optimal_word e Phi N l) (Phi (Phi l)) =
  e.op (e.op (e.exp l N) (Phi l)) (Phi (Phi (Phi l)))
Proof
  gen_tac >> strip_tac >> `Group e` by fs[AbelianGroup_def] >>
  `e.exp l N IN e.carrier /\ Phi l IN e.carrier /\
   Phi (Phi l) IN e.carrier /\ Phi (Phi (Phi l)) IN e.carrier`
    by metis_tac[group_exp_element,group_homo_element] >>
  `e.op (e.exp l N) (Phi l) IN e.carrier`
    by metis_tac[group_op_element] >>
  simp[pairing_optimal_word_def,pairing_tate_cancel_middle]
QED

Theorem pairing_tate_two_base_product:
  AbelianGroup (e:'a group) /\ u IN e.carrier /\ v IN e.carrier ==>
  e.op (e.op (e.exp u a) (e.exp v b))
    (e.op (e.exp u c) (e.exp v d)) =
  e.op (e.exp u (a+c)) (e.exp v (b+d))
Proof
  strip_tac >> `Group e` by fs[AbelianGroup_def] >>
  `e.exp u a IN e.carrier /\ e.exp v b IN e.carrier /\
   e.exp u c IN e.carrier /\ e.exp v d IN e.carrier`
    by metis_tac[group_exp_element] >>
  `e.op (e.op (e.exp u a) (e.exp v b))
      (e.op (e.exp u c) (e.exp v d)) =
   e.op (e.op (e.exp u a) (e.exp u c))
      (e.op (e.exp v b) (e.exp v d))`
    by metis_tac[pairing_abelian_shuffle] >>
  asm_simp_tac std_ss [GSYM group_exp_add]
QED

Theorem pairing_tate_positive_expansion:
  !Phi:'a -> 'a.
  AbelianGroup (e:'a group) /\ l IN e.carrier /\ eps IN e.carrier /\
  Phi l = e.op eps (e.exp l p) ==>
  e.op (e.exp l N) (Phi l) = e.op eps (e.exp l (N+p))
Proof
  gen_tac >> strip_tac >> `Group e` by fs[AbelianGroup_def] >>
  `e.exp l N IN e.carrier /\ e.exp l p IN e.carrier`
    by metis_tac[group_exp_element] >>
  `e.op (e.exp l N) (e.op eps (e.exp l p)) =
   e.op eps (e.op (e.exp l N) (e.exp l p))`
    by metis_tac[group_assoc,AbelianGroup_def] >>
  asm_simp_tac std_ss [GSYM group_exp_add]
QED

Theorem pairing_tate_two_base_one:
  AbelianGroup (e:'a group) /\ u IN e.carrier /\ v IN e.carrier ==>
  e.op (e.op u (e.exp v b)) (e.op (e.exp u c) (e.exp v d)) =
  e.op (e.exp u (1+c)) (e.exp v (b+d))
Proof
  strip_tac >> `Group e` by fs[AbelianGroup_def] >>
  mp_tac (Q.INST [`a` |-> `1n`] pairing_tate_two_base_product) >>
  simp[group_exp_1]
QED

(* v is the nonnegative derivative 1-2p+3p^2.  Both signed polynomial
   equalities are written in cleared natural form, including their signs. *)
Theorem pairing_tate_optimal_word:
  !Phi:'a -> 'a.
  AbelianGroup (e:'a group) /\ GroupHomo Phi e e /\
  l IN e.carrier /\ eps IN e.carrier /\
  Phi l = e.op eps (e.exp l p) /\ Phi eps = e.exp eps p /\
  1 + 3 * p ** 2 = 2 * p + v /\
  N + p + p ** 3 = p ** 2 + r * k ==>
  pairing_optimal_word e Phi N l =
  e.op (e.exp eps v) (e.exp (e.exp l r) k)
Proof
  gen_tac >> strip_tac >> `Group e` by fs[AbelianGroup_def] >>
  `!i. FUNPOW Phi (SUC i) l =
    e.op (e.exp eps (SUC i * p ** i)) (e.exp l (p ** SUC i))`
    by metis_tac[pairing_tate_frobenius_iterate] >>
  `Phi (Phi l) = e.op (e.exp eps (2 * p)) (e.exp l (p ** 2))` by
    (qpat_assum `!i. FUNPOW _ _ _ = _` (mp_tac o Q.SPEC `1n`) >>
     PURE_REWRITE_TAC [DECIDE ``SUC 1 = 2``,EXP_1,FUNPOW_2] >>
     DISCH_THEN ACCEPT_TAC) >>
  `Phi (Phi (Phi l)) =
   e.op (e.exp eps (3 * p ** 2)) (e.exp l (p ** 3))` by
    (qpat_assum `!i. FUNPOW _ _ _ = _` (mp_tac o Q.SPEC `2n`) >>
     PURE_REWRITE_TAC [DECIDE ``SUC 2 = 3``,pairing_funpow_three] >>
     DISCH_THEN ACCEPT_TAC) >>
  `e.op (e.exp l N) (Phi l) = e.op eps (e.exp l (N+p))`
    by metis_tac[pairing_tate_positive_expansion] >>
  `e.op (e.op (e.exp l N) (Phi l)) (Phi (Phi (Phi l))) =
   e.op (e.exp eps (1 + 3 * p ** 2)) (e.exp l (N+p+p ** 3))`
    by metis_tac[pairing_tate_two_base_one] >>
  `e.exp (e.exp l r) k = e.exp l (r * k)`
    by metis_tac[group_exp_mult] >>
  `v + 2 * p = 1 + 3 * p ** 2 /\
   r * k + p ** 2 = N + p + p ** 3` by decide_tac >>
  `e.op (e.op (e.exp eps v) (e.exp (e.exp l r) k)) (Phi (Phi l)) =
   e.op (e.exp eps (1 + 3 * p ** 2)) (e.exp l (N + p + p ** 3))`
    by metis_tac[pairing_tate_two_base_product] >>
  `e.op (pairing_optimal_word e Phi N l) (Phi (Phi l)) =
   e.op (e.op (e.exp l N) (Phi l)) (Phi (Phi (Phi l)))`
    by metis_tac[pairing_tate_optimal_balance] >>
  `Phi (Phi l) IN e.carrier /\
   pairing_optimal_word e Phi N l IN e.carrier /\
   e.op (e.exp eps v) (e.exp (e.exp l r) k) IN e.carrier`
    by metis_tac[group_homo_element,pairing_optimal_word_homo,
                group_exp_element,group_op_element] >>
  metis_tac[group_rcancel]
QED

Theorem pairing_tate_weighted_comparison:
  AbelianGroup (e:'a group) /\ eps IN e.carrier /\ tau IN e.carrier /\
  e.op (e.exp eps d) (e.exp tau f) = e.id ==>
  e.op (e.exp (e.op (e.exp eps v) (e.exp tau k)) d)
    (e.exp tau (f * v)) = e.exp tau (d * k)
Proof
  strip_tac >> `Group e` by fs[AbelianGroup_def] >>
  `e.exp eps d IN e.carrier /\ e.exp tau f IN e.carrier /\
   e.exp eps v IN e.carrier /\ e.exp tau k IN e.carrier`
    by metis_tac[group_exp_element] >>
  `e.op (e.exp (e.exp eps d) v) (e.exp (e.exp tau f) v) = e.id`
    by metis_tac[pairing_tate_exp_op,group_id_exp] >>
  `e.exp (e.exp eps d) v = e.exp eps (v * d) /\
   e.exp (e.exp tau f) v = e.exp tau (f * v)`
    by metis_tac[group_exp_mult,group_exp_mult_comm] >>
  `e.op (e.exp eps (v * d)) (e.exp tau (f * v)) = e.id`
    by metis_tac[] >>
  `e.exp (e.op (e.exp eps v) (e.exp tau k)) d =
   e.op (e.exp eps (v * d)) (e.exp tau (k * d))`
    by metis_tac[pairing_tate_exp_op,group_exp_mult] >>
  `e.exp eps (v * d) IN e.carrier /\ e.exp tau (k * d) IN e.carrier /\
   e.exp tau (f * v) IN e.carrier` by metis_tac[group_exp_element] >>
  `e.op (e.op (e.exp eps (v * d)) (e.exp tau (k * d)))
      (e.exp tau (f * v)) =
   e.op (e.op (e.exp eps (v * d)) (e.exp tau (f * v)))
      (e.exp tau (k * d))` by metis_tac[pairing_abelian_swap] >>
  asm_simp_tac std_ss [group_lid,MULT_COMM] >>
  `d * v = v * d /\ d * k = k * d` by simp[MULT_COMM] >>
  metis_tac[group_lid]
QED

Theorem pairing_tate_geometric_optimal_comparison:
  !psi:'b -> 'b.
  pairing_geometric_frobenius (r:'a ring) a b (g:'b group) h
    emb x y c psi p /\
  Q IN g.carrier /\ psi Q = g.exp Q p /\ g.exp Q n = g.id /\
  p ** SUC j = 1 + n * E /\ 1 + 3 * p ** 2 = 2 * p + v /\
  N + p + p ** 3 = p ** 2 + n * k /\
  e = pairing_extension g h c /\ l = pairing_lift h Q /\
  w = pairing_optimal_word e (pairing_frobenius h psi p) N l /\
  tau = e.exp l n ==>
  w IN e.carrier /\ tau IN e.carrier /\ SND w = g.id /\ SND tau = g.id /\
  e.op (e.exp w (SUC j * p ** j)) (e.exp tau (E * v)) =
  e.exp tau ((SUC j * p ** j) * k)
Proof
  gen_tac >> strip_tac >>
  `pairing_cocycle g h c /\ AbelianGroup g /\ GroupHomo psi g g /\
   (!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P) /\
   (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
     c (psi P) (psi Q) = h.exp (c P Q) p)`
    by metis_tac[pairing_geometric_frobenius_laws] >>
  `Group g` by metis_tac[pairing_cocycle_def] >>
  `Group e` by metis_tac[pairing_extension_group] >>
  `AbelianGroup e` by metis_tac[pairing_extension_abelian] >>
  `GroupHomo (pairing_frobenius h psi p) e e`
    by metis_tac[pairing_frobenius_homo] >>
  qabbrev_tac
    `eps = e.op (pairing_frobenius h psi p l) (e.inv (e.exp l p))` >>
  `l IN e.carrier /\ eps IN e.carrier /\ SND eps = g.id /\
   pairing_frobenius h psi p eps = e.exp eps p /\
   pairing_frobenius h psi p l = e.op eps (e.exp l p)`
    by metis_tac[pairing_tate_actual_defect] >>
  `tau IN e.carrier` by metis_tac[group_exp_element] >>
  `SND l = Q` by simp[pairing_lift_def] >>
  `SND tau = g.id` by metis_tac[pairing_projection_exp] >>
  `w = e.op (e.exp eps v) (e.exp tau k)`
    by metis_tac[pairing_tate_optimal_word] >>
  `e.exp eps v IN e.carrier /\ e.exp tau k IN e.carrier`
    by metis_tac[group_exp_element] >>
  `w IN e.carrier` by metis_tac[group_op_element] >>
  `SND (e.exp eps v) = g.id /\ SND (e.exp tau k) = g.id`
    by metis_tac[pairing_projection_exp,group_id_exp] >>
  `SND w = g.id` by metis_tac[pairing_projection_op,group_id_id] >>
  `FUNPOW (pairing_frobenius h psi p) (SUC j) l = l`
    by metis_tac[pairing_tate_source_period] >>
  `e.op (e.exp eps (SUC j * p ** j)) (e.exp tau E) = e.id`
    by metis_tac[pairing_tate_period_relation] >>
  metis_tac[pairing_tate_weighted_comparison]
QED

Theorem pairing_tate_reduced_kernel_power:
  pairing_cocycle g h c /\
  z IN (pairing_extension g h c).carrier /\ SND z = g.id /\
  Group target /\ GroupHomo red h target ==>
  red (FST ((pairing_extension g h c).exp z d)) =
  target.exp (red (FST z)) d
Proof
  strip_tac >>
  `Group h /\ FST z IN h.carrier`
    by metis_tac[pairing_cocycle_def,AbelianGroup_def,
                pairing_extension_first_carrier] >>
  `FST ((pairing_extension g h c).exp z d) = h.exp (FST z) d`
    by metis_tac[pairing_tate_first_exp] >>
  metis_tac[group_homo_exp]
QED

Theorem pairing_tate_reduced_kernel_product:
  pairing_cocycle g h c /\
  z IN (pairing_extension g h c).carrier /\
  w IN (pairing_extension g h c).carrier /\ SND z = g.id /\
  GroupHomo red h target ==>
  red (FST ((pairing_extension g h c).op z w)) =
  target.op (red (FST z)) (red (FST w))
Proof
  strip_tac >>
  `FST z IN h.carrier /\ FST w IN h.carrier`
    by metis_tac[pairing_extension_first_carrier] >>
  `FST ((pairing_extension g h c).op z w) = h.op (FST z) (FST w)`
    by metis_tac[pairing_first_kernel_left] >>
  metis_tac[GroupHomo_def]
QED

Theorem pairing_tate_geometric_optimal_reduced:
  !psi:'b -> 'b. !red:'a -> 'd.
  pairing_geometric_frobenius (r:'a ring) a b (g:'b group) h
    emb x y c psi p /\
  Q IN g.carrier /\ psi Q = g.exp Q p /\ g.exp Q n = g.id /\
  p ** SUC j = 1 + n * E /\ 1 + 3 * p ** 2 = 2 * p + v /\
  N + p + p ** 3 = p ** 2 + n * k /\
  e = pairing_extension g h c /\ l = pairing_lift h Q /\
  w = pairing_optimal_word e (pairing_frobenius h psi p) N l /\
  tau = e.exp l n /\ Group (target:'d group) /\ GroupHomo red h target ==>
  target.op (target.exp (red (FST w)) (SUC j * p ** j))
    (target.exp (red (FST tau)) (E * v)) =
  target.exp (red (FST tau)) ((SUC j * p ** j) * k)
Proof
  rpt gen_tac >> strip_tac >>
  `pairing_cocycle g h c`
    by metis_tac[pairing_geometric_frobenius_laws] >>
  `Group g /\ Group e`
    by metis_tac[pairing_cocycle_def,pairing_extension_group] >>
  `w IN e.carrier /\ tau IN e.carrier /\
   SND w = g.id /\ SND tau = g.id /\
   e.op (e.exp w (SUC j * p ** j)) (e.exp tau (E * v)) =
     e.exp tau ((SUC j * p ** j) * k)`
    by metis_tac[pairing_tate_geometric_optimal_comparison] >>
  `e.exp w (SUC j * p ** j) IN e.carrier /\
   e.exp tau (E * v) IN e.carrier /\
   SND (e.exp w (SUC j * p ** j)) = g.id`
    by metis_tac[group_exp_element,pairing_projection_exp,group_id_exp] >>
  `red (FST (e.exp w (SUC j * p ** j))) =
   target.exp (red (FST w)) (SUC j * p ** j)` by
    (qpat_assum `e = pairing_extension g h c`
       (fn th => PURE_REWRITE_TAC [th]) >>
     irule pairing_tate_reduced_kernel_power >> fs[] >> metis_tac[]) >>
  `red (FST (e.exp tau (E * v))) =
   target.exp (red (FST tau)) (E * v)` by
    (qpat_assum `e = pairing_extension g h c`
       (fn th => PURE_REWRITE_TAC [th]) >>
     irule pairing_tate_reduced_kernel_power >> fs[] >> metis_tac[]) >>
  `red (FST (e.exp tau ((SUC j * p ** j) * k))) =
   target.exp (red (FST tau)) ((SUC j * p ** j) * k)` by
    (qpat_assum `e = pairing_extension g h c`
       (fn th => PURE_REWRITE_TAC [th]) >>
     irule pairing_tate_reduced_kernel_power >> fs[] >> metis_tac[]) >>
  `red (FST (e.op (e.exp w (SUC j * p ** j)) (e.exp tau (E * v)))) =
   target.op (red (FST (e.exp w (SUC j * p ** j))))
     (red (FST (e.exp tau (E * v))))` by
    (qpat_assum `e = pairing_extension g h c`
       (fn th => PURE_REWRITE_TAC [th]) >>
     irule pairing_tate_reduced_kernel_product >> fs[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem bn254_tate_parameters:
  bn254_p ** 12 =
    1 + bn254_n * ((bn254_p ** 12 - 1) DIV bn254_n) /\
  1 + 3 * bn254_p ** 2 =
    2 * bn254_p + (1 + 3 * bn254_p ** 2 - 2 * bn254_p) /\
  29793968203157093288 + bn254_p + bn254_p ** 3 =
    bn254_p ** 2 + bn254_n *
      ((29793968203157093288 + bn254_p + bn254_p ** 3 -
        bn254_p ** 2) DIV bn254_n)
Proof
  `1 <= bn254_p` by simp[bn254_p_def] >>
  `bn254_p <= bn254_p ** 2` by
    (mp_tac (Q.SPECL [`bn254_p`,`1n`,`bn254_p`] LE_MULT_LCANCEL) >>
     asm_simp_tac std_ss [EXP_2,MULT_RIGHT_1]) >>
  `bn254_p ** 2 <= bn254_p * bn254_p ** 2` by
    (mp_tac (Q.SPECL [`1n`,`bn254_p ** 2`,`bn254_p`] LE_MULT_RCANCEL) >>
     asm_simp_tac std_ss [MULT_LEFT_1] >> decide_tac) >>
  `bn254_p ** 3 = bn254_p * bn254_p ** 2` by simp[EXP] >>
  `bn254_n * ((bn254_p ** 12 - 1) DIV bn254_n) = bn254_p ** 12 - 1`
    by metis_tac[DIVIDES_DIV,bn254_scalar_pos,bn254_target_divides] >>
  `0 < bn254_p ** 12` by (irule EXP_POS >> decide_tac) >>
  `bn254_n *
     ((29793968203157093288 + bn254_p + bn254_p ** 3 -
       bn254_p ** 2) DIV bn254_n) =
   29793968203157093288 + bn254_p + bn254_p ** 3 - bn254_p ** 2`
    by metis_tac[DIVIDES_DIV,bn254_scalar_pos,bn254_pairing_h_divisible] >>
  decide_tac
QED

Theorem bn254_optimal_tate_comparison_affine:
  Q IN bn254_g2_subgroup.carrier /\ P IN bn254_g1_group.carrier /\
  bn254_pairing_base_embedding P = ECAffine x y ==>
  bn254_pairing_target.op
    (bn254_pairing_target.exp (bn254_math_pair Q P) (12 * bn254_p ** 11))
    (bn254_pairing_target.exp (bn254_normalized_r_miller Q P)
      (((bn254_p ** 12 - 1) DIV bn254_n) *
        (1 + 3 * bn254_p ** 2 - 2 * bn254_p))) =
  bn254_pairing_target.exp (bn254_normalized_r_miller Q P)
    ((12 * bn254_p ** 11) *
      ((29793968203157093288 + bn254_p + bn254_p ** 3 -
        bn254_p ** 2) DIV bn254_n))
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `P`, `x` |-> `x`, `y` |-> `y`]
    bn254_first_source_geometric) >>
  asm_rewrite_tac[] >>
  disch_then (qx_choose_then `c` assume_tac) >>
  `pairing_geometric_cocycle bn254_fp12 [] [3n] bn254_g2_subgroup
    (bn254_fp12.prod excluding bn254_fp12.sum.id)
    bn254_twist_embedding x y c`
    by fs[pairing_geometric_frobenius_def] >>
  `Group bn254_pairing_target`
    by metis_tac[bn254_pairing_target_group,FiniteGroup_def] >>
  qabbrev_tac
    `e = pairing_extension bn254_g2_subgroup
      (bn254_fp12.prod excluding bn254_fp12.sum.id) c` >>
  qabbrev_tac
    `l = pairing_lift (bn254_fp12.prod excluding bn254_fp12.sum.id) Q` >>
  qabbrev_tac
    `w = pairing_optimal_word e
      (pairing_frobenius (bn254_fp12.prod excluding bn254_fp12.sum.id)
        bn254_twist_psi bn254_p) 29793968203157093288 l` >>
  qabbrev_tac `tau = e.exp l bn254_n` >>
  `bn254_math_pair Q P = bn254_pairing_final (FST w)` by
    (fs[Abbr `w`,Abbr `e`,Abbr `l`,GSYM pairing_reduced_optimal_def] >>
     metis_tac[bn254_first_source_reduced]) >>
  `bn254_normalized_r_miller Q P = bn254_pairing_final (FST tau)` by
    (fs[Abbr `tau`,Abbr `e`,Abbr `l`] >>
     metis_tac[bn254_normalized_r_miller_lift]) >>
  mp_tac (Q.INST
    [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`, `b` |-> `[3n]`,
     `g` |-> `bn254_g2_subgroup`,
     `h` |-> `bn254_fp12.prod excluding bn254_fp12.sum.id`,
     `emb` |-> `bn254_twist_embedding`, `p` |-> `bn254_p`,
     `n` |-> `bn254_n`, `N` |-> `29793968203157093288`, `j` |-> `11n`,
     `E` |-> `(bn254_p ** 12 - 1) DIV bn254_n`,
     `v` |-> `1 + 3 * bn254_p ** 2 - 2 * bn254_p`,
     `k` |-> `(29793968203157093288 + bn254_p + bn254_p ** 3 -
               bn254_p ** 2) DIV bn254_n`,
     `target` |-> `bn254_pairing_target`]
    (Q.ISPECL [`bn254_twist_psi`,`bn254_pairing_final`]
      pairing_tate_geometric_optimal_reduced)) >>
  impl_tac >- simp[Abbr `e`,Abbr `l`,Abbr `w`,Abbr `tau`,
                   bn254_twist_psi_subgroup_scalar,bn254_tate_source_order,
                   bn254_tate_parameters,bn254_first_source_final_homo] >>
  simp[]
QED

Theorem bn254_tate_infinity_chart:
  bn254_pairing_base_embedding P = ECInfinity ==>
  bn254_math_pair Q P = bn254_pairing_target.id /\
  bn254_normalized_r_miller Q P = bn254_pairing_target.id
Proof
  strip_tac >> `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field,finite_field_is_field] >>
  `bn254_pairing_target.id = bn254_fp12.prod.id`
    by metis_tac[pairing_tate_target_id,bn254_pairing_target_def] >>
  simp[bn254_math_pair_def,bn254_normalized_r_miller_def,
       bn254_geometric_optimal_miller_infinity,
       pairing_geometric_miller_infinity,pairing_fraction_projection_def,
       field_inv_one,field_mult_lone,field_one_element,
       bn254_pairing_final_quotient,field_one_exp]
QED

Theorem bn254_optimal_tate_comparison:
  Q IN bn254_g2_subgroup.carrier /\ P IN bn254_g1_group.carrier ==>
  bn254_pairing_target.op
    (bn254_pairing_target.exp (bn254_math_pair Q P) (12 * bn254_p ** 11))
    (bn254_pairing_target.exp (bn254_normalized_r_miller Q P)
      (((bn254_p ** 12 - 1) DIV bn254_n) *
        (1 + 3 * bn254_p ** 2 - 2 * bn254_p))) =
  bn254_pairing_target.exp (bn254_normalized_r_miller Q P)
    ((12 * bn254_p ** 11) *
      ((29793968203157093288 + bn254_p + bn254_p ** 3 -
        bn254_p ** 2) DIV bn254_n))
Proof
  strip_tac >> `Group bn254_pairing_target` by
    metis_tac[bn254_pairing_target_group,FiniteGroup_def] >>
  Cases_on `bn254_pairing_base_embedding P`
  >- simp[bn254_tate_infinity_chart,group_id_exp,group_id_id] >>
  metis_tac[bn254_optimal_tate_comparison_affine]
QED

(* These named witnesses discharge the geometric-cocycle premise of the
   lift identification from the ORIGINAL source memberships.  The infinity
   chart is covered separately above, without a fictitious affine value. *)
Theorem bls12381_r_miller_extension_chart:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier /\
  bls12381_pairing_base_embedding P = ECAffine x y ==>
  ?c. pairing_geometric_cocycle bls12381_fp12 [] [4n] bls12381_g2_subgroup
      (bls12381_fp12.prod excluding bls12381_fp12.sum.id)
      bls12381_twist_embedding x y c /\
    bls12381_normalized_r_miller Q P = bls12381_pairing_final
      (FST ((pairing_extension bls12381_g2_subgroup
        (bls12381_fp12.prod excluding bls12381_fp12.sum.id) c).exp
        (pairing_lift (bls12381_fp12.prod excluding bls12381_fp12.sum.id) Q)
        bls12381_n)) /\
    (pairing_extension bls12381_g2_subgroup
      (bls12381_fp12.prod excluding bls12381_fp12.sum.id) c).exp
      (pairing_lift (bls12381_fp12.prod excluding bls12381_fp12.sum.id) Q)
      bls12381_n =
    pairing_kernel bls12381_g2_subgroup
      (FST ((pairing_extension bls12381_g2_subgroup
        (bls12381_fp12.prod excluding bls12381_fp12.sum.id) c).exp
        (pairing_lift (bls12381_fp12.prod excluding bls12381_fp12.sum.id) Q)
        bls12381_n))
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `P`, `x` |-> `x`, `y` |-> `y`]
    bls12381_first_source_cocycle) >>
  asm_rewrite_tac[] >>
  disch_then (qx_choose_then `c` assume_tac) >> qexists_tac `c` >>
  `pairing_geometric_cocycle bls12381_fp12 [] [4n] bls12381_g2_subgroup
    (bls12381_fp12.prod excluding bls12381_fp12.sum.id)
    bls12381_twist_embedding x y c`
    by fs[pairing_geometric_frobenius_def] >>
  metis_tac[bls12381_normalized_r_miller_lift,pairing_tate_lift_closed,
            bls12381_tate_source_order,pairing_geometric_cocycle]
QED

Theorem bn254_r_miller_extension_chart:
  Q IN bn254_g2_subgroup.carrier /\ P IN bn254_g1_group.carrier /\
  bn254_pairing_base_embedding P = ECAffine x y ==>
  ?c. pairing_geometric_cocycle bn254_fp12 [] [3n] bn254_g2_subgroup
      (bn254_fp12.prod excluding bn254_fp12.sum.id)
      bn254_twist_embedding x y c /\
    bn254_normalized_r_miller Q P = bn254_pairing_final
      (FST ((pairing_extension bn254_g2_subgroup
        (bn254_fp12.prod excluding bn254_fp12.sum.id) c).exp
        (pairing_lift (bn254_fp12.prod excluding bn254_fp12.sum.id) Q)
        bn254_n)) /\
    (pairing_extension bn254_g2_subgroup
      (bn254_fp12.prod excluding bn254_fp12.sum.id) c).exp
      (pairing_lift (bn254_fp12.prod excluding bn254_fp12.sum.id) Q) bn254_n =
    pairing_kernel bn254_g2_subgroup
      (FST ((pairing_extension bn254_g2_subgroup
        (bn254_fp12.prod excluding bn254_fp12.sum.id) c).exp
        (pairing_lift (bn254_fp12.prod excluding bn254_fp12.sum.id) Q)
        bn254_n))
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `P`, `x` |-> `x`, `y` |-> `y`]
    bn254_first_source_geometric) >>
  asm_rewrite_tac[] >>
  disch_then (qx_choose_then `c` assume_tac) >> qexists_tac `c` >>
  `pairing_geometric_cocycle bn254_fp12 [] [3n] bn254_g2_subgroup
    (bn254_fp12.prod excluding bn254_fp12.sum.id)
    bn254_twist_embedding x y c`
    by fs[pairing_geometric_frobenius_def] >>
  metis_tac[bn254_normalized_r_miller_lift,pairing_tate_lift_closed,
            bn254_tate_source_order,pairing_geometric_cocycle]
QED

(* The total mathematical functions above are already identified with
   Model's geometric option-valued Ate functions on all admissible inputs.
   These corollaries expose the comparison directly for their SOME values. *)
Theorem bls12381_geometric_positive_tate_comparison:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier /\
  bls12381_geometric_positive_ate (bls12381_twist_embedding Q)
    (bls12381_pairing_base_embedding P) = SOME z ==>
  bls12381_pairing_target.op
    (bls12381_pairing_target.exp z (12 * bls12381_p ** 11))
    (bls12381_pairing_target.exp (bls12381_normalized_r_miller Q P)
      ((bls12381_p ** 12 - 1) DIV bls12381_n)) =
  bls12381_pairing_target.exp (bls12381_normalized_r_miller Q P)
    ((12 * bls12381_p ** 11) *
      ((15132376222941642752 + bls12381_p) DIV bls12381_n))
Proof
  metis_tac[bls12381_math_pair_geometric,optionTheory.SOME_11,
            bls12381_positive_tate_comparison]
QED

Theorem bn254_geometric_optimal_tate_comparison:
  Q IN bn254_g2_subgroup.carrier /\ P IN bn254_g1_group.carrier /\
  bn254_geometric_optimal_ate (bn254_twist_embedding Q)
    (bn254_pairing_base_embedding P) = SOME z ==>
  bn254_pairing_target.op
    (bn254_pairing_target.exp z (12 * bn254_p ** 11))
    (bn254_pairing_target.exp (bn254_normalized_r_miller Q P)
      (((bn254_p ** 12 - 1) DIV bn254_n) *
        (1 + 3 * bn254_p ** 2 - 2 * bn254_p))) =
  bn254_pairing_target.exp (bn254_normalized_r_miller Q P)
    ((12 * bn254_p ** 11) *
      ((29793968203157093288 + bn254_p + bn254_p ** 3 -
        bn254_p ** 2) DIV bn254_n))
Proof
  metis_tac[bn254_math_pair_geometric,optionTheory.SOME_11,
            bn254_optimal_tate_comparison]
QED

(* Scope: these are fixed-normalization comparisons for the actual canonical
   r-Miller charts on the named H2/H1 groups.  Descent to the full classical
   reduced Tate quotient still requires principal-divisor/auxiliary-divisor
   independence and its compatibility with this chart.  Neither source-two
   bilinearity nor a nondegeneracy assertion is inferred here. *)
