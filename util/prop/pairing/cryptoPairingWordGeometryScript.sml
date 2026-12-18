(* Field evaluation of finite numerator/denominator descriptor words.
   pairing_word_signed_ratio_reciprocity gives signed ratio reciprocity
   under cross-regularity; pairing_word_source_addition_cleared combines
   finite divisor boundaries with reciprocity into a cleared source-addition
   law. Definedness and nonzero hypotheses remain explicit; this is not
   unrestricted rational-function or classical divisor theory. *)

Theory cryptoPairingWordGeometry
Ancestors
  cryptoPairingModel cryptoPairingReciprocity cryptoPairingWords
  cryptoPairingDivisorEvaluation cryptoPairingCocycle
  shortWeierstrass field ring group ringLib integer arithmetic list rich_list
Libs
  ringLib

val _ = Parse.hide "X";

(* Affine values are products of the actual primitive descriptor values.
   Infinity is assigned the normalized leading-coefficient convention 1.
   It is NOT rational-function evaluation at an infinity pole.  Primitive
   local-normalization certificates belong to Geometry, which may import
   this theory: there is deliberately no dependency in the other direction. *)
Definition pairing_word_native_def:
  (pairing_word_native (r:'a ring) ds ECInfinity = r.prod.id) /\
  (pairing_word_native r ds (ECAffine x y) =
    pairing_word_value (toRing r) ds (x,y))
End

Definition pairing_word_fraction_def:
  (pairing_word_fraction (r:'a ring) fn fd ECInfinity =
    (r.prod.id,r.prod.id)) /\
  (pairing_word_fraction r fn fd (ECAffine x y) =
    (pairing_word_value (toRing r) fn (x,y),
     pairing_word_value (toRing r) fd (x,y)))
End

(* The total quotient is used only with explicit definedness/regularity
   hypotheses below.  The option-valued interface retains denominator zero. *)
Definition pairing_word_ratio_def:
  pairing_word_ratio (r:'a ring) fn fd P =
    r.prod.op (FST (pairing_word_fraction r fn fd P))
      (Inv r (SND (pairing_word_fraction r fn fd P)))
End

Definition pairing_word_evaluate_def:
  pairing_word_evaluate (r:'a ring) fn fd P =
    pairing_fraction_value r (pairing_word_fraction r fn fd P)
End

Definition pairing_word_points_def:
  pairing_word_points (r:'a ring) ds =
    MAP (\(x,y). ECAffine x y) (pairing_word_roots (toRing r) ds)
End

Definition pairing_word_divisor_def:
  pairing_word_divisor (r:'a ring) fn fd X =
    pairing_point_divisor (pairing_word_points r fn) X -
    pairing_point_divisor (pairing_word_points r fd) X
End

Definition pairing_word_point_product_def:
  pairing_word_point_product (r:'a ring) fn fd Ps =
    pairing_ring_product (toRing r)
      (MAP (pairing_word_ratio r fn fd) Ps)
End

Definition pairing_word_native_product_def:
  pairing_word_native_product (r:'a ring) ds Ps =
    pairing_ring_product (toRing r) (MAP (pairing_word_native r ds) Ps)
End

Definition pairing_word_defined_def:
  pairing_word_defined (r:'a ring) fn fd P <=>
    pairing_word_native r fn P IN r.carrier /\
    pairing_word_native r fd P IN ring_nonzero r
End

(* This is a leaf-by-leaf domain condition, not an assumed pairing law.
   Repeated descriptors and repeated finite roots are never removed. *)
Definition pairing_word_leaf_nonzero_def:
  (pairing_word_leaf_nonzero (r:'a ring) ds ECInfinity <=> T) /\
  (pairing_word_leaf_nonzero r ds (ECAffine x y) <=>
    EVERY (\d. pairing_intersection_value (toRing r) d (x,y)
                IN ring_nonzero r) ds)
End

Theorem pairing_word_fraction_native:
  pairing_word_fraction r fn fd P =
    (pairing_word_native r fn P,pairing_word_native r fd P)
Proof
  Cases_on `P` >>
  simp[pairing_word_fraction_def,pairing_word_native_def]
QED

Theorem pairing_word_ratio_native:
  pairing_word_ratio (r:'a ring) fn fd =
    (\P. r.prod.op (pairing_word_native r fn P)
           (Inv r (pairing_word_native r fd P)))
Proof
  simp[FUN_EQ_THM,pairing_word_ratio_def,pairing_word_fraction_native]
QED

Theorem pairing_word_evaluate_undefined:
  pairing_word_evaluate r fn fd P = NONE <=>
    pairing_word_native r fd P = r.sum.id
Proof
  simp[pairing_word_evaluate_def,pairing_word_fraction_native,
       pairing_fraction_undefined]
QED

Theorem pairing_word_infinity:
  Field (r:'a ring) ==>
  pairing_fraction_regular r (pairing_word_fraction r fn fd ECInfinity) /\
  pairing_word_ratio r fn fd ECInfinity = r.prod.id /\
  pairing_word_evaluate r fn fd ECInfinity = SOME r.prod.id
Proof
  simp[pairing_word_fraction_def,pairing_word_ratio_def,
       pairing_word_evaluate_def,pairing_fraction_regular_def,
       field_one_nonzero,field_inv_one,field_mult_lone,field_one_element,
       pairing_fraction_unit_value]
QED

Theorem pairing_word_unit:
  Field (r:'a ring) ==>
  pairing_word_fraction r [] [] P = (r.prod.id,r.prod.id) /\
  pairing_word_ratio r [] [] P = r.prod.id /\
  pairing_word_evaluate r [] [] P = SOME r.prod.id
Proof
  Cases_on `P` >>
  simp[pairing_word_fraction_def,pairing_word_ratio_def,
       pairing_word_evaluate_def,pairing_word_value_def,
       pairing_ring_product_def,toRing_operations,field_is_ring,
       field_inv_one,field_mult_lone,field_one_element,
       pairing_fraction_unit_value]
QED

Theorem pairing_word_regular_value:
  Field (r:'a ring) /\
  pairing_fraction_regular r (pairing_word_fraction r fn fd P) ==>
  pairing_word_ratio r fn fd P IN ring_nonzero r /\
  pairing_word_evaluate r fn fd P = SOME (pairing_word_ratio r fn fd P)
Proof
  Cases_on `pairing_word_fraction r fn fd P` >>
  simp[pairing_word_ratio_def,pairing_word_evaluate_def,
       pairing_fraction_regular_def,pairing_fraction_value_def] >>
  metis_tac[field_nonzero_eq,field_inv_nonzero,field_mult_nonzero]
QED

Theorem pairing_word_defined_value:
  Field (r:'a ring) /\ pairing_word_defined r fn fd P ==>
  pairing_word_ratio r fn fd P IN r.carrier /\
  pairing_word_evaluate r fn fd P = SOME (pairing_word_ratio r fn fd P)
Proof
  simp[pairing_word_defined_def,pairing_word_ratio_def,
       pairing_word_fraction_native,pairing_word_evaluate_def,
       pairing_fraction_value_def] >>
  metis_tac[field_inv_element,field_mult_element,field_nonzero_eq]
QED

Theorem pairing_word_regular_defined:
  Field (r:'a ring) /\
  pairing_fraction_regular r (pairing_word_fraction r fn fd P) ==>
  pairing_word_defined r fn fd P
Proof
  simp[pairing_word_defined_def,pairing_word_fraction_native,
       pairing_fraction_regular_def] >>
  metis_tac[field_nonzero_element]
QED

Theorem pairing_word_regular_every_defined:
  Field (r:'a ring) /\
  EVERY (\P. pairing_fraction_regular r (pairing_word_fraction r fn fd P))
    Ps ==>
  EVERY (pairing_word_defined r fn fd) Ps
Proof
  simp[EVERY_MEM] >> metis_tac[pairing_word_regular_defined]
QED

Theorem pairing_word_native_carrier:
  Field (r:'a ring) /\ pairing_word_valid (toRing r) a b ds /\
  sw_on_curve r a b P ==>
  pairing_word_native r ds P IN r.carrier
Proof
  Cases_on `P` >- simp[pairing_word_native_def,field_one_element] >>
  rename1 `ECAffine x y` >>
  rpt strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  `x IN ring_carrier (toRing r) /\ y IN ring_carrier (toRing r)` by
    fs[sw_on_curve_def,toRing_operations] >>
  simp[pairing_word_native_def] >>
  asm_simp_tac bool_ss [GSYM toRing_operations] >>
  metis_tac[pairing_word_value_carrier]
QED

Theorem pairing_native_product_nonzero:
  !xs. Field (r:'a ring) /\ EVERY (\x. x IN ring_nonzero r) xs ==>
  pairing_ring_product (toRing r) xs IN ring_nonzero r
Proof
  Induct >> rpt strip_tac >>
  `Ring r` by metis_tac[field_is_ring] >>
  fs[EVERY_DEF] >>
  asm_simp_tac bool_ss
    [pairing_ring_product_def,toRing_operations,field_one_nonzero] >>
  metis_tac[field_mult_nonzero]
QED

Theorem pairing_word_leaf_nonzero_native:
  Field (r:'a ring) /\ pairing_word_leaf_nonzero r ds P ==>
  pairing_word_native r ds P IN ring_nonzero r
Proof
  Cases_on `P` >>
  simp[pairing_word_leaf_nonzero_def,pairing_word_native_def,
       field_one_nonzero] >>
  rpt strip_tac >> rewrite_tac[pairing_word_value_def] >>
  irule pairing_native_product_nonzero >> simp[EVERY_MAP]
QED

Theorem pairing_word_leaf_regular:
  Field (r:'a ring) /\ pairing_word_leaf_nonzero r fn P /\
  pairing_word_leaf_nonzero r fd P ==>
  pairing_fraction_regular r (pairing_word_fraction r fn fd P)
Proof
  simp[pairing_word_fraction_native,pairing_fraction_regular_def] >>
  metis_tac[pairing_word_leaf_nonzero_native]
QED

Theorem pairing_native_product_ratio:
  !Ps. Field (r:'a ring) /\
  EVERY (\P. f P IN ring_nonzero r /\ g P IN ring_nonzero r) Ps ==>
  pairing_ring_product (toRing r)
    (MAP (\P. r.prod.op (f P) (Inv r (g P))) Ps) =
  r.prod.op (pairing_ring_product (toRing r) (MAP f Ps))
    (Inv r (pairing_ring_product (toRing r) (MAP g Ps)))
Proof
  Induct >-
    simp[pairing_ring_product_def,toRing_operations,field_is_ring,
         field_inv_one,field_mult_lone,field_one_element] >>
  rpt strip_tac >> fs[EVERY_DEF] >>
  `Ring r` by metis_tac[field_is_ring] >>
  `pairing_ring_product (toRing r) (MAP g Ps) IN ring_nonzero r` by
    (irule pairing_native_product_nonzero >>
     simp[EVERY_MAP,EVERY_MEM] >> fs[EVERY_MEM]) >>
  `pairing_ring_product (toRing r) (MAP f Ps) IN ring_nonzero r` by
    (irule pairing_native_product_nonzero >>
     simp[EVERY_MAP,EVERY_MEM] >> fs[EVERY_MEM]) >>
  asm_simp_tac bool_ss
    [MAP,pairing_ring_product_def,toRing_operations,field_inv_mult] >>
  `f h IN r.carrier /\ g h IN r.carrier /\
   Inv r (g h) IN r.carrier /\
   pairing_ring_product (toRing r) (MAP f Ps) IN r.carrier /\
   Inv r (pairing_ring_product (toRing r) (MAP g Ps)) IN r.carrier` by
    metis_tac[field_nonzero_element,field_inv_element] >>
  asm_simp_tac bool_ss
    [field_mult_assoc,field_mult_assoc_comm,field_mult_element]
QED

Theorem pairing_word_native_cross:
  Field (r:'a ring) /\ a IN r.carrier /\ b IN r.carrier /\
  pairing_word_valid (toRing r) a b fs /\
  pairing_word_valid (toRing r) a b gs ==>
  pairing_ring_product (toRing r)
    (MAP (pairing_word_native r fs) (pairing_word_points r gs)) =
  pairing_word_cross (toRing r) fs gs
Proof
  rpt strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  simp[pairing_word_points_def,MAP_MAP_o,combinTheory.o_DEF,
       pairTheory.LAMBDA_PROD,pairing_word_native_def] >>
  simp[GSYM pairTheory.LAMBDA_PROD] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> sym_tac >>
  irule pairing_word_cross_evaluation >>
  map_every qexists_tac [`a`,`b`] >> simp[toRing_operations]
QED

Theorem pairing_word_point_product_lists:
  Field (r:'a ring) ==>
  pairing_word_point_product r fn fd [] = r.prod.id /\
  pairing_word_point_product r fn fd (P::Ps) =
    r.prod.op (pairing_word_ratio r fn fd P)
      (pairing_word_point_product r fn fd Ps)
Proof
  simp[pairing_word_point_product_def,pairing_ring_product_def,
       toRing_operations,field_is_ring]
QED

Theorem pairing_word_point_product_carrier:
  Field (r:'a ring) /\ EVERY (pairing_word_defined r fn fd) Ps ==>
  pairing_word_point_product r fn fd Ps IN r.carrier
Proof
  rpt strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  rewrite_tac[pairing_word_point_product_def] >>
  asm_simp_tac bool_ss [GSYM toRing_operations] >>
  irule pairing_ring_product_map_carrier >>
  fs[EVERY_MEM,toRing_operations] >>
  metis_tac[pairing_word_defined_value]
QED

Theorem pairing_word_native_regular_product:
  Field (r:'a ring) /\
  EVERY (\P. pairing_fraction_regular r (pairing_word_fraction r fn fd P))
    Ps ==>
  pairing_word_native_product r fn Ps IN ring_nonzero r /\
  pairing_word_native_product r fd Ps IN ring_nonzero r /\
  pairing_word_point_product r fn fd Ps IN ring_nonzero r
Proof
  rpt strip_tac >>
  fs[pairing_word_native_product_def,pairing_word_point_product_def] >>
  irule pairing_native_product_nonzero >> simp[EVERY_MAP,EVERY_MEM] >>
  fs[EVERY_MEM,pairing_word_fraction_native,pairing_fraction_regular_def,
     pairing_word_ratio_native] >>
  rpt strip_tac >> metis_tac[field_inv_nonzero,field_mult_nonzero]
QED

Theorem pairing_word_point_product_ratio:
  Field (r:'a ring) /\
  EVERY (\P. pairing_fraction_regular r (pairing_word_fraction r fn fd P))
    Ps ==>
  pairing_word_point_product r fn fd Ps =
  r.prod.op
    (pairing_ring_product (toRing r) (MAP (pairing_word_native r fn) Ps))
    (Inv r
      (pairing_ring_product (toRing r) (MAP (pairing_word_native r fd) Ps)))
Proof
  rpt strip_tac >>
  rewrite_tac[pairing_word_point_product_def,pairing_word_ratio_native] >>
  irule pairing_native_product_ratio >>
  fs[pairing_fraction_regular_def,pairing_word_fraction_native]
QED

(* This coefficient bridge is finite multiset algebra.  It neither assumes
   nor concludes that a zero divisor makes a function constant.  Numerator
   values may be zero: definedness requires only a nonzero denominator. *)
Theorem pairing_word_divisor_evaluation:
  Field (r:'a ring) /\
  EVERY (pairing_word_defined r gn gd)
    (pairing_word_points r fn ++ pairing_word_points r fd ++ rn ++ rd) /\
  (!X. X <> ECInfinity ==>
    pairing_word_divisor r fn fd X =
    pairing_point_divisor rn X - pairing_point_divisor rd X) ==>
  r.prod.op
    (pairing_word_point_product r gn gd (pairing_word_points r fn))
    (pairing_word_point_product r gn gd rd) =
  r.prod.op (pairing_word_point_product r gn gd rn)
    (pairing_word_point_product r gn gd (pairing_word_points r fd))
Proof
  rpt strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  rewrite_tac[pairing_word_point_product_def] >>
  asm_simp_tac bool_ss [GSYM toRing_operations] >>
  irule pairing_point_divisor_off_origin_product >> conj_tac
  >- (qexists_tac `ECInfinity` >>
      simp[pairing_word_infinity,toRing_operations] >>
      fs[pairing_word_divisor_def]) >>
  fs[EVERY_MEM,toRing_operations] >>
  metis_tac[pairing_word_defined_value]
QED

Theorem pairing_word_boundary_evaluation:
  Field (r:'a ring) /\
  EVERY (pairing_word_defined r fn fd)
    (pairing_word_points r gn ++ pairing_word_points r gd ++ [P1;P2;Psum]) /\
  (!X. X <> ECInfinity ==>
    pairing_word_divisor r gn gd X =
    pairing_delta P1 X + pairing_delta P2 X - pairing_delta Psum X) ==>
  r.prod.op
    (pairing_word_point_product r fn fd (pairing_word_points r gn))
    (pairing_word_ratio r fn fd Psum) =
  r.prod.op
    (r.prod.op (pairing_word_ratio r fn fd P1)
               (pairing_word_ratio r fn fd P2))
    (pairing_word_point_product r fn fd (pairing_word_points r gd))
Proof
  rpt strip_tac >>
  `pairing_word_ratio r fn fd P1 IN r.carrier /\
   pairing_word_ratio r fn fd P2 IN r.carrier /\
   pairing_word_ratio r fn fd Psum IN r.carrier` by
    (fs[EVERY_APPEND,EVERY_DEF] >>
     metis_tac[pairing_word_defined_value]) >>
  `r.prod.op
     (pairing_word_point_product r fn fd (pairing_word_points r gn))
     (pairing_word_point_product r fn fd [Psum]) =
   r.prod.op (pairing_word_point_product r fn fd [P1;P2])
     (pairing_word_point_product r fn fd (pairing_word_points r gd))` by
    (irule pairing_word_divisor_evaluation >>
     simp[pairing_point_divisor_def] >> fs[EVERY_APPEND,EVERY_DEF]) >>
  pop_assum mp_tac >>
  asm_simp_tac bool_ss
    [pairing_word_point_product_lists,field_mult_rone,field_mult_assoc]
QED

Theorem pairing_word_power_divisor_evaluation:
  Field (r:'a ring) /\ pairing_word_defined r gn gd P /\
  EVERY (pairing_word_defined r gn gd)
    (pairing_word_points r fn ++ pairing_word_points r fd) /\
  (!X. X <> ECInfinity ==>
    pairing_word_divisor r fn fd X = (&n) * pairing_delta P X) ==>
  pairing_word_point_product r gn gd (pairing_word_points r fn) =
  r.prod.op (r.prod.exp (pairing_word_ratio r gn gd P) n)
    (pairing_word_point_product r gn gd (pairing_word_points r fd))
Proof
  rpt strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  rewrite_tac[pairing_word_point_product_def] >>
  asm_simp_tac bool_ss [GSYM toRing_operations] >>
  irule pairing_point_divisor_power_product >> conj_tac
  >- (qexists_tac `ECInfinity` >>
      simp[pairing_word_infinity,toRing_operations] >>
      fs[pairing_word_divisor_def]) >>
  asm_simp_tac bool_ss [toRing_operations] >>
  fs[EVERY_MEM] >> metis_tac[pairing_word_defined_value]
QED

Theorem pairing_word_point_product_replicate:
  Field (r:'a ring) ==>
  pairing_word_point_product r fn fd (REPLICATE n P) =
  r.prod.exp (pairing_word_ratio r fn fd P) n
Proof
  rpt strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  simp[pairing_word_point_product_def,pairing_ring_product_replicate,
       toRing_operations]
QED

Theorem pairing_word_point_product_append:
  Field (r:'a ring) /\ EVERY (pairing_word_defined r fn fd) (Ps ++ Qs) ==>
  pairing_word_point_product r fn fd (Ps ++ Qs) =
  r.prod.op (pairing_word_point_product r fn fd Ps)
            (pairing_word_point_product r fn fd Qs)
Proof
  rpt strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  simp[pairing_word_point_product_def,MAP_APPEND] >>
  asm_simp_tac bool_ss [GSYM toRing_operations] >>
  irule pairing_ring_product_append >>
  fs[EVERY_MAP,EVERY_MEM,toRing_operations] >>
  metis_tac[pairing_word_defined_value,MEM_APPEND]
QED

(* The natural weight and the two correction lists are deliberately
   separate.  This supports h(p)-corrections without integer powers or
   discrete-log choices: negative coefficients stay in the opposite list. *)
Theorem pairing_word_weighted_divisor_evaluation:
  Field (r:'a ring) /\ pairing_word_defined r gn gd Q /\
  EVERY (pairing_word_defined r gn gd)
    (pairing_word_points r fn ++ pairing_word_points r fd ++ sn ++ sd) /\
  (!X. X <> ECInfinity ==>
    pairing_word_divisor r fn fd X =
    (&n) * pairing_delta Q X + pairing_point_divisor sn X -
      pairing_point_divisor sd X) ==>
  r.prod.op
    (pairing_word_point_product r gn gd (pairing_word_points r fn))
    (pairing_word_point_product r gn gd sd) =
  r.prod.op
    (r.prod.op (r.prod.exp (pairing_word_ratio r gn gd Q) n)
               (pairing_word_point_product r gn gd sn))
    (pairing_word_point_product r gn gd (pairing_word_points r fd))
Proof
  rpt strip_tac >>
  `EVERY (pairing_word_defined r gn gd) (REPLICATE n Q ++ sn)` by
    fs[EVERY_APPEND,EVERY_REPLICATE] >>
  `r.prod.op
     (pairing_word_point_product r gn gd (pairing_word_points r fn))
     (pairing_word_point_product r gn gd sd) =
   r.prod.op
     (pairing_word_point_product r gn gd (REPLICATE n Q ++ sn))
     (pairing_word_point_product r gn gd (pairing_word_points r fd))` by
    (irule pairing_word_divisor_evaluation >>
     simp[pairing_point_divisor_append,pairing_point_divisor_replicate] >>
     fs[EVERY_APPEND,EVERY_REPLICATE]) >>
  pop_assum mp_tac >>
  asm_simp_tac bool_ss
    [pairing_word_point_product_append,pairing_word_point_product_replicate]
QED

(* The cross matrix below consists of native products of actual evaluated
   word numerators and denominators over the opposite finite root lists.
   No division is used in the cleared reciprocity theorem. *)
Definition pairing_word_reciprocity_fraction_def:
  pairing_word_reciprocity_fraction (r:'a ring) fn fd gn gd =
    (r.prod.op
       (pairing_word_native_product r fn (pairing_word_points r gn))
       (pairing_word_native_product r fd (pairing_word_points r gd)),
     r.prod.op
       (pairing_word_native_product r fn (pairing_word_points r gd))
       (pairing_word_native_product r fd (pairing_word_points r gn)))
End

Theorem pairing_word_reciprocity_fraction_cross:
  Field (r:'a ring) /\ a IN r.carrier /\ b IN r.carrier /\
  pairing_word_valid (toRing r) a b fn /\
  pairing_word_valid (toRing r) a b fd /\
  pairing_word_valid (toRing r) a b gn /\
  pairing_word_valid (toRing r) a b gd ==>
  pairing_word_reciprocity_fraction r fn fd gn gd =
    (pairing_signed_word_numerator (toRing r) fn fd gn gd,
     pairing_signed_word_denominator (toRing r) fn fd gn gd)
Proof
  rpt strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  simp[pairing_word_reciprocity_fraction_def,pairing_word_native_product_def,
       pairing_signed_word_numerator_def,pairing_signed_word_denominator_def,
       toRing_operations] >>
  metis_tac[pairing_word_native_cross]
QED

(* Explicit term substitution avoids confusing the old Ring r with the
   native ring r while instantiating the conversion theorem. *)
val native_signed_word_carrier =
  INST [mk_var("r",``:'a Ring``) |-> ``toRing (r:'a ring)``]
    pairing_signed_word_carrier;

Theorem pairing_word_reciprocity_fraction_carrier:
  Field (r:'a ring) /\ a IN r.carrier /\ b IN r.carrier /\
  pairing_word_valid (toRing r) a b fn /\
  pairing_word_valid (toRing r) a b fd /\
  pairing_word_valid (toRing r) a b gn /\
  pairing_word_valid (toRing r) a b gd ==>
  FST (pairing_word_reciprocity_fraction r fn fd gn gd) IN r.carrier /\
  SND (pairing_word_reciprocity_fraction r fn fd gn gd) IN r.carrier
Proof
  rpt strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  `pairing_word_reciprocity_fraction r fn fd gn gd =
    (pairing_signed_word_numerator (toRing r) fn fd gn gd,
     pairing_signed_word_denominator (toRing r) fn fd gn gd)` by
    metis_tac[pairing_word_reciprocity_fraction_cross] >>
  fs[] >> mp_tac native_signed_word_carrier >>
  asm_simp_tac bool_ss [EVERY_DEF,toRing_operations]
QED

Theorem pairing_word_evaluated_cleared_reciprocity:
  Field (r:'a ring) /\ a IN r.carrier /\ b IN r.carrier /\
  pairing_word_valid (toRing r) a b fn /\
  pairing_word_valid (toRing r) a b fd /\
  pairing_word_valid (toRing r) a b gn /\
  pairing_word_valid (toRing r) a b gd ==>
  r.prod.op (FST (pairing_word_reciprocity_fraction r fn fd gn gd))
            (SND (pairing_word_reciprocity_fraction r gn gd fn fd)) =
  pairing_sign (toRing r)
    (pairing_signed_word_odd fn fd /\ pairing_signed_word_odd gn gd)
    (r.prod.op (FST (pairing_word_reciprocity_fraction r gn gd fn fd))
               (SND (pairing_word_reciprocity_fraction r fn fd gn gd)))
Proof
  rpt strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  `pairing_word_reciprocity_fraction r fn fd gn gd =
    (pairing_signed_word_numerator (toRing r) fn fd gn gd,
     pairing_signed_word_denominator (toRing r) fn fd gn gd)` by
    metis_tac[pairing_word_reciprocity_fraction_cross] >>
  `pairing_word_reciprocity_fraction r gn gd fn fd =
    (pairing_signed_word_numerator (toRing r) gn gd fn fd,
     pairing_signed_word_denominator (toRing r) gn gd fn fd)` by
    metis_tac[pairing_word_reciprocity_fraction_cross] >>
  asm_simp_tac bool_ss
    [pairTheory.FST,pairTheory.SND,GSYM toRing_operations] >>
  irule pairing_signed_word_cleared_reciprocity >>
  map_every qexists_tac [`a`,`b`] >> simp[toRing_operations]
QED

Theorem pairing_sign_unit_mul:
  x IN ring_carrier r ==>
  pairing_sign (r:'a Ring) b x =
    ring_mul r (pairing_sign r b (ring_1 r)) x
Proof
  Cases_on `b` >> simp[pairing_sign_def] >> ringLib.RING_TAC
QED

Theorem pairing_sign_carrier:
  x IN ring_carrier r ==>
  pairing_sign (r:'a Ring) b x IN ring_carrier r
Proof
  Cases_on `b` >> simp[pairing_sign_def,RING_NEG]
QED

Theorem pairing_fraction_scaled_reciprocity:
  Field (r:'a ring) /\ FST f IN r.carrier /\ FST h IN r.carrier /\
  SND f IN ring_nonzero r /\ SND h IN ring_nonzero r /\ s IN r.carrier /\
  r.prod.op (FST f) (SND h) =
    r.prod.op s (r.prod.op (FST h) (SND f)) ==>
  r.prod.op (FST f) (Inv r (SND f)) =
    r.prod.op s (r.prod.op (FST h) (Inv r (SND h)))
Proof
  PairCases_on `f` >> PairCases_on `h` >> simp[] >> strip_tac >>
  `f1 IN r.carrier /\ h1 IN r.carrier /\
   f1 <> r.sum.id /\ h1 <> r.sum.id` by
    metis_tac[field_nonzero_eq] >>
  `pairing_fraction_value r (f0,f1) =
   pairing_fraction_value r (r.prod.op s h0,h1)` by
    (irule pairing_fraction_cross_value >>
     asm_simp_tac bool_ss
       [pairTheory.FST,pairTheory.SND,field_mult_element,field_mult_assoc]) >>
  `Inv r h1 IN r.carrier` by metis_tac[field_inv_element] >>
  qpat_x_assum `pairing_fraction_value r (f0,f1) = _` mp_tac >>
  asm_simp_tac bool_ss
    [pairing_fraction_value_def,optionTheory.SOME_11,field_mult_assoc]
QED

Theorem pairing_fraction_signed_reciprocity:
  Field (r:'a ring) /\ FST f IN r.carrier /\ FST h IN r.carrier /\
  SND f IN ring_nonzero r /\ SND h IN ring_nonzero r /\
  r.prod.op (FST f) (SND h) =
    pairing_sign (toRing r) sgn (r.prod.op (FST h) (SND f)) ==>
  r.prod.op (FST f) (Inv r (SND f)) =
    pairing_sign (toRing r) sgn
      (r.prod.op (FST h) (Inv r (SND h)))
Proof
  rpt strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  `SND f IN r.carrier` by metis_tac[field_nonzero_element] >>
  `r.prod.op (FST h) (SND f) IN ring_carrier (toRing r) /\
   r.prod.op (FST h) (Inv r (SND h)) IN ring_carrier (toRing r)` by
    (asm_simp_tac bool_ss [toRing_operations] >>
     metis_tac[field_mult_element,field_inv_element]) >>
  `pairing_sign (toRing r) sgn (ring_1 (toRing r)) IN r.carrier` by
    metis_tac[pairing_sign_carrier,RING_1,toRing_operations] >>
  asm_simp_tac bool_ss [pairing_sign_unit_mul,toRing_operations] >>
  irule pairing_fraction_scaled_reciprocity >>
  asm_simp_tac bool_ss [] >>
  qpat_x_assum `r.prod.op (FST f) (SND h) = _` mp_tac >>
  asm_simp_tac bool_ss [pairing_sign_unit_mul,toRing_operations] >>
  metis_tac[toRing_operations]
QED

(* Exactly the two aggregate denominator products need cancellation here.
   The two aggregate numerators are allowed to vanish.  Expanding the
   fraction definition identifies every cancelled cross-leaf factor. *)
Theorem pairing_word_evaluated_ratio_reciprocity:
  Field (r:'a ring) /\ a IN r.carrier /\ b IN r.carrier /\
  pairing_word_valid (toRing r) a b fn /\
  pairing_word_valid (toRing r) a b fd /\
  pairing_word_valid (toRing r) a b gn /\
  pairing_word_valid (toRing r) a b gd /\
  SND (pairing_word_reciprocity_fraction r fn fd gn gd) IN ring_nonzero r /\
  SND (pairing_word_reciprocity_fraction r gn gd fn fd) IN ring_nonzero r ==>
  r.prod.op (FST (pairing_word_reciprocity_fraction r fn fd gn gd))
    (Inv r (SND (pairing_word_reciprocity_fraction r fn fd gn gd))) =
  pairing_sign (toRing r)
    (pairing_signed_word_odd fn fd /\ pairing_signed_word_odd gn gd)
    (r.prod.op (FST (pairing_word_reciprocity_fraction r gn gd fn fd))
      (Inv r (SND (pairing_word_reciprocity_fraction r gn gd fn fd))))
Proof
  rpt strip_tac >> irule pairing_fraction_signed_reciprocity >>
  metis_tac[pairing_word_reciprocity_fraction_carrier,
            pairing_word_evaluated_cleared_reciprocity]
QED

Definition pairing_word_signed_ratio_def:
  pairing_word_signed_ratio (r:'a ring) fn fd gn gd =
    r.prod.op
      (pairing_word_point_product r fn fd (pairing_word_points r gn))
      (Inv r
        (pairing_word_point_product r fn fd (pairing_word_points r gd)))
End

Theorem pairing_native_ratio_quotient:
  Field (r:'a ring) /\ x IN ring_nonzero r /\ y IN ring_nonzero r /\
  z IN ring_nonzero r /\ w IN ring_nonzero r ==>
  r.prod.op (r.prod.op x (Inv r y))
    (Inv r (r.prod.op z (Inv r w))) =
  r.prod.op (r.prod.op x w) (Inv r (r.prod.op z y))
Proof
  rpt strip_tac >>
  `x IN r.carrier /\ y IN r.carrier /\ z IN r.carrier /\
   w IN r.carrier /\ Inv r y IN r.carrier /\
   Inv r z IN r.carrier /\ Inv r w IN ring_nonzero r` by
    metis_tac[field_nonzero_element,field_inv_element,field_inv_nonzero] >>
  `Inv r w IN r.carrier` by metis_tac[field_inv_element] >>
  asm_simp_tac bool_ss
    [field_inv_mult,field_inv_inv,field_mult_assoc,field_mult_assoc_comm,
     field_mult_comm,field_mult_element]
QED

Theorem pairing_word_signed_ratio_fraction:
  Field (r:'a ring) /\
  EVERY (\P. pairing_fraction_regular r (pairing_word_fraction r fn fd P))
    (pairing_word_points r gn ++ pairing_word_points r gd) ==>
  pairing_word_signed_ratio r fn fd gn gd =
    r.prod.op (FST (pairing_word_reciprocity_fraction r fn fd gn gd))
      (Inv r (SND (pairing_word_reciprocity_fraction r fn fd gn gd)))
Proof
  rpt strip_tac >> fs[EVERY_APPEND] >>
  `pairing_word_point_product r fn fd (pairing_word_points r gn) =
    r.prod.op
      (pairing_word_native_product r fn (pairing_word_points r gn))
      (Inv r
        (pairing_word_native_product r fd (pairing_word_points r gn)))` by
    metis_tac[pairing_word_point_product_ratio,
              pairing_word_native_product_def] >>
  `pairing_word_point_product r fn fd (pairing_word_points r gd) =
    r.prod.op
      (pairing_word_native_product r fn (pairing_word_points r gd))
      (Inv r
        (pairing_word_native_product r fd (pairing_word_points r gd)))` by
    metis_tac[pairing_word_point_product_ratio,
              pairing_word_native_product_def] >>
  asm_simp_tac bool_ss
    [pairing_word_signed_ratio_def,pairing_word_reciprocity_fraction_def,
     pairTheory.FST,pairTheory.SND] >>
  irule pairing_native_ratio_quotient >>
  metis_tac[pairing_word_native_regular_product]
QED

Theorem pairing_word_reciprocity_fraction_regular:
  Field (r:'a ring) /\
  EVERY (\P. pairing_fraction_regular r (pairing_word_fraction r fn fd P))
    (pairing_word_points r gn ++ pairing_word_points r gd) ==>
  pairing_fraction_regular r
    (pairing_word_reciprocity_fraction r fn fd gn gd)
Proof
  rpt strip_tac >> fs[EVERY_APPEND] >>
  simp[pairing_word_reciprocity_fraction_def,pairing_fraction_regular_def] >>
  metis_tac[pairing_word_native_regular_product,field_mult_nonzero]
QED

Theorem pairing_word_signed_ratio_nonzero:
  Field (r:'a ring) /\
  EVERY (\P. pairing_fraction_regular r (pairing_word_fraction r fn fd P))
    (pairing_word_points r gn ++ pairing_word_points r gd) ==>
  pairing_word_signed_ratio r fn fd gn gd IN ring_nonzero r
Proof
  rpt strip_tac >> fs[EVERY_APPEND] >>
  simp[pairing_word_signed_ratio_def] >>
  metis_tac[pairing_word_native_regular_product,field_mult_nonzero,
            field_inv_nonzero]
QED

Definition pairing_word_cross_regular_def:
  pairing_word_cross_regular (r:'a ring) fn fd gn gd <=>
    EVERY (\P. pairing_fraction_regular r (pairing_word_fraction r fn fd P))
      (pairing_word_points r gn ++ pairing_word_points r gd) /\
    EVERY (\P. pairing_fraction_regular r (pairing_word_fraction r gn gd P))
      (pairing_word_points r fn ++ pairing_word_points r fd)
End

Theorem pairing_word_signed_ratio_reciprocity:
  Field (r:'a ring) /\ a IN r.carrier /\ b IN r.carrier /\
  pairing_word_valid (toRing r) a b fn /\
  pairing_word_valid (toRing r) a b fd /\
  pairing_word_valid (toRing r) a b gn /\
  pairing_word_valid (toRing r) a b gd /\
  pairing_word_cross_regular r fn fd gn gd ==>
  pairing_word_signed_ratio r fn fd gn gd =
    pairing_sign (toRing r)
      (pairing_signed_word_odd fn fd /\ pairing_signed_word_odd gn gd)
      (pairing_word_signed_ratio r gn gd fn fd)
Proof
  rpt strip_tac >> fs[pairing_word_cross_regular_def] >>
  `pairing_fraction_regular r
     (pairing_word_reciprocity_fraction r fn fd gn gd) /\
   pairing_fraction_regular r
     (pairing_word_reciprocity_fraction r gn gd fn fd)` by
    metis_tac[pairing_word_reciprocity_fraction_regular,EVERY_APPEND] >>
  `SND (pairing_word_reciprocity_fraction r fn fd gn gd) IN ring_nonzero r /\
   SND (pairing_word_reciprocity_fraction r gn gd fn fd) IN ring_nonzero r` by
    metis_tac[pairing_fraction_regular_def] >>
  metis_tac[pairing_word_signed_ratio_fraction,
            pairing_word_evaluated_ratio_reciprocity,EVERY_APPEND]
QED

(* Passing from cleared coefficient evaluation to a quotient cancels ONLY
   the two displayed denominator products.  Positive-side values may be 0. *)
Theorem pairing_word_divisor_ratio_evaluation:
  Field (r:'a ring) /\
  EVERY (pairing_word_defined r gn gd)
    (pairing_word_points r fn ++ pairing_word_points r fd ++ rn ++ rd) /\
  pairing_word_point_product r gn gd (pairing_word_points r fd)
    IN ring_nonzero r /\
  pairing_word_point_product r gn gd rd IN ring_nonzero r /\
  (!X. X <> ECInfinity ==>
    pairing_word_divisor r fn fd X =
    pairing_point_divisor rn X - pairing_point_divisor rd X) ==>
  pairing_word_signed_ratio r gn gd fn fd =
    r.prod.op (pairing_word_point_product r gn gd rn)
      (Inv r (pairing_word_point_product r gn gd rd))
Proof
  rpt strip_tac >>
  `pairing_word_point_product r gn gd (pairing_word_points r fn)
     IN r.carrier /\
   pairing_word_point_product r gn gd rn IN r.carrier` by
    (fs[EVERY_APPEND] >>
     metis_tac[pairing_word_point_product_carrier]) >>
  `pairing_word_point_product r gn gd (pairing_word_points r fd)
     <> r.sum.id /\
   pairing_word_point_product r gn gd rd <> r.sum.id` by
    metis_tac[field_nonzero_eq] >>
  `r.prod.op
     (pairing_word_point_product r gn gd (pairing_word_points r fn))
     (pairing_word_point_product r gn gd rd) =
   r.prod.op (pairing_word_point_product r gn gd rn)
     (pairing_word_point_product r gn gd (pairing_word_points r fd))` by
    metis_tac[pairing_word_divisor_evaluation] >>
  `pairing_fraction_value r
     (pairing_word_point_product r gn gd (pairing_word_points r fn),
      pairing_word_point_product r gn gd (pairing_word_points r fd)) =
   pairing_fraction_value r
     (pairing_word_point_product r gn gd rn,
      pairing_word_point_product r gn gd rd)` by
    (irule pairing_fraction_cross_value >>
     asm_simp_tac bool_ss [pairTheory.FST,pairTheory.SND]) >>
  qpat_x_assum `pairing_fraction_value r _ = _` mp_tac >>
  asm_simp_tac bool_ss
    [pairing_word_signed_ratio_def,pairing_fraction_value_def,
     optionTheory.SOME_11]
QED

Theorem pairing_word_boundary_ratio_evaluation:
  Field (r:'a ring) /\
  EVERY (pairing_word_defined r fn fd)
    (pairing_word_points r gn ++ pairing_word_points r gd ++ [P1;P2;Psum]) /\
  pairing_word_point_product r fn fd (pairing_word_points r gd)
    IN ring_nonzero r /\
  pairing_word_ratio r fn fd Psum IN ring_nonzero r /\
  (!X. X <> ECInfinity ==>
    pairing_word_divisor r gn gd X =
    pairing_delta P1 X + pairing_delta P2 X - pairing_delta Psum X) ==>
  pairing_word_signed_ratio r fn fd gn gd =
    r.prod.op
      (r.prod.op (pairing_word_ratio r fn fd P1)
                 (pairing_word_ratio r fn fd P2))
      (Inv r (pairing_word_ratio r fn fd Psum))
Proof
  rpt strip_tac >>
  `pairing_word_ratio r fn fd P1 IN r.carrier /\
   pairing_word_ratio r fn fd P2 IN r.carrier /\
   pairing_word_ratio r fn fd Psum IN r.carrier` by
    (fs[EVERY_APPEND,EVERY_DEF] >>
     metis_tac[pairing_word_defined_value]) >>
  `pairing_word_signed_ratio r fn fd gn gd =
    r.prod.op (pairing_word_point_product r fn fd [P1;P2])
      (Inv r (pairing_word_point_product r fn fd [Psum]))` by
    (irule pairing_word_divisor_ratio_evaluation >>
     asm_simp_tac bool_ss
       [pairing_word_point_product_lists,field_mult_rone,
        pairing_point_divisor_def] >>
     fs[EVERY_APPEND,EVERY_DEF]) >>
  pop_assum mp_tac >>
  asm_simp_tac bool_ss
    [pairing_word_point_product_lists,field_mult_rone,field_mult_assoc]
QED

Theorem pairing_native_ratio_clear:
  Field (r:'a ring) /\ x IN r.carrier /\ y IN r.carrier /\ s IN r.carrier /\
  v IN ring_nonzero r /\ z IN ring_nonzero r /\
  r.prod.op x (Inv r v) = r.prod.op s (r.prod.op y (Inv r z)) ==>
  r.prod.op x z = r.prod.op s (r.prod.op y v)
Proof
  rpt strip_tac >>
  `v IN r.carrier /\ z IN r.carrier /\ Inv r z IN r.carrier` by
    metis_tac[field_nonzero_element,field_inv_element] >>
  (* Multiply the specified ratio equation, consuming that equation rather
     than relying on the newest assumption being the cleared equality. *)
  qpat_x_assum
    `r.prod.op x (Inv r v) = r.prod.op s (r.prod.op y (Inv r z))`
    (mp_tac o AP_TERM ``\a. (r:'a ring).prod.op a v``) >>
  BETA_TAC >>
  asm_simp_tac bool_ss
    [GSYM field_div_def,field_div_mult_cancel,field_div_lmult,
     field_mult_element] >>
  asm_simp_tac bool_ss [field_div_rmult,field_mult_element] >>
  strip_tac >> asm_rewrite_tac[] >>
  asm_simp_tac bool_ss
    [field_div_def,field_mult_element,field_mult_assoc,
     field_mult_rinv,field_mult_rone]
QED

Theorem pairing_native_signed_ratio_clear:
  Field (r:'a ring) /\ x IN r.carrier /\ y IN r.carrier /\
  v IN ring_nonzero r /\ z IN ring_nonzero r /\
  r.prod.op x (Inv r v) =
    pairing_sign (toRing r) sgn (r.prod.op y (Inv r z)) ==>
  r.prod.op x z = pairing_sign (toRing r) sgn (r.prod.op y v)
Proof
  rpt strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  `v IN r.carrier /\ Inv r z IN r.carrier` by
    metis_tac[field_nonzero_element,field_inv_element] >>
  `r.prod.op y v IN ring_carrier (toRing r) /\
   r.prod.op y (Inv r z) IN ring_carrier (toRing r)` by
    asm_simp_tac bool_ss [toRing_operations,field_mult_element] >>
  `pairing_sign (toRing r) sgn (ring_1 (toRing r)) IN r.carrier` by
    metis_tac[pairing_sign_carrier,RING_1,toRing_operations] >>
  asm_simp_tac bool_ss [pairing_sign_unit_mul,toRing_operations] >>
  irule pairing_native_ratio_clear >>
  asm_simp_tac bool_ss [] >>
  qpat_x_assum `r.prod.op x (Inv r v) = _` mp_tac >>
  asm_simp_tac bool_ss [pairing_sign_unit_mul,toRing_operations] >>
  metis_tac[toRing_operations]
QED

(* The useful second-evaluation-source algebra.  G has the actual factor
   boundary off infinity; F has the specified positive/negative source
   lists.  The conclusion follows from primitive signed reciprocity and
   finite coefficient evaluation, not from an assumed additivity law.

   All cross evaluations are regular in this convenient corollary.  The
   preceding cleared and quotient bridge theorems expose the weaker exact
   denominator conditions separately.  In particular, infinity arguments
   need no exclusion: their normalized value is 1 throughout.

   Family applications must still prove the actual word boundary data,
   cross-leaf nonvanishing, Frobenius covariance and reduction of the
   source correction products.  No family bilinearity or nondegeneracy is
   asserted by this finite algebra alone. *)
Theorem pairing_word_source_addition_cleared:
  Field (r:'a ring) /\ a IN r.carrier /\ b IN r.carrier /\
  pairing_word_valid (toRing r) a b fn /\
  pairing_word_valid (toRing r) a b fd /\
  pairing_word_valid (toRing r) a b gn /\
  pairing_word_valid (toRing r) a b gd /\
  pairing_word_cross_regular r fn fd gn gd /\
  EVERY (\P. pairing_fraction_regular r (pairing_word_fraction r fn fd P))
    [P1;P2;Psum] /\
  EVERY (\P. pairing_fraction_regular r (pairing_word_fraction r gn gd P))
    (rn ++ rd) /\
  (!X. X <> ECInfinity ==>
    pairing_word_divisor r gn gd X =
    pairing_delta P1 X + pairing_delta P2 X - pairing_delta Psum X) /\
  (!X. X <> ECInfinity ==>
    pairing_word_divisor r fn fd X =
    pairing_point_divisor rn X - pairing_point_divisor rd X) ==>
  r.prod.op
    (r.prod.op (pairing_word_ratio r fn fd P1)
               (pairing_word_ratio r fn fd P2))
    (pairing_word_point_product r gn gd rd) =
  pairing_sign (toRing r)
    (pairing_signed_word_odd fn fd /\ pairing_signed_word_odd gn gd)
    (r.prod.op (pairing_word_point_product r gn gd rn)
               (pairing_word_ratio r fn fd Psum))
Proof
  rpt strip_tac >>
  `EVERY (pairing_word_defined r fn fd)
     (pairing_word_points r gn ++ pairing_word_points r gd ++ [P1;P2;Psum])`
    by
    (irule pairing_word_regular_every_defined >> simp[EVERY_APPEND] >>
     fs[pairing_word_cross_regular_def]) >>
  `EVERY (pairing_word_defined r gn gd)
     (pairing_word_points r fn ++ pairing_word_points r fd ++ rn ++ rd)` by
    (irule pairing_word_regular_every_defined >> simp[EVERY_APPEND] >>
     fs[pairing_word_cross_regular_def]) >>
  `pairing_word_ratio r fn fd P1 IN r.carrier /\
   pairing_word_ratio r fn fd P2 IN r.carrier /\
   pairing_word_ratio r fn fd Psum IN ring_nonzero r` by
    (fs[EVERY_DEF] >>
     metis_tac[pairing_word_regular_value,field_nonzero_element]) >>
  `pairing_word_point_product r fn fd (pairing_word_points r gd)
     IN ring_nonzero r /\
   pairing_word_point_product r gn gd (pairing_word_points r fd)
     IN ring_nonzero r /\
   pairing_word_point_product r gn gd rd IN ring_nonzero r` by
    (fs[pairing_word_cross_regular_def,EVERY_APPEND] >>
     metis_tac[pairing_word_native_regular_product]) >>
  `pairing_word_signed_ratio r fn fd gn gd =
    r.prod.op
      (r.prod.op (pairing_word_ratio r fn fd P1)
                 (pairing_word_ratio r fn fd P2))
      (Inv r (pairing_word_ratio r fn fd Psum))` by
    (irule pairing_word_boundary_ratio_evaluation >> asm_rewrite_tac[]) >>
  `pairing_word_signed_ratio r gn gd fn fd =
    r.prod.op (pairing_word_point_product r gn gd rn)
      (Inv r (pairing_word_point_product r gn gd rd))` by
    (irule pairing_word_divisor_ratio_evaluation >> asm_rewrite_tac[]) >>
  `pairing_word_point_product r gn gd rn IN r.carrier` by
    (irule pairing_word_point_product_carrier >> fs[EVERY_APPEND]) >>
  irule pairing_native_signed_ratio_clear >>
  asm_simp_tac bool_ss [field_mult_element] >>
  metis_tac[pairing_word_signed_ratio_reciprocity]
QED
