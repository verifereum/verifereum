(* Transport of geometric factors under field maps and fixed/antifixed
   source separation. pairing_antifixed_source_closed proves closure under
   addition; pairing_antifixed_source_regular gives regularity at a fixed
   affine point whose ordinate is not its negative, assuming a field
   endomorphism fixing the curve coefficients. *)

Theory cryptoPairingNaturality
Ancestors
  cryptoPairingModel ellipticMorphisms shortWeierstrassGroup shortWeierstrass
  fieldMap field ring group monoid arithmetic list pred_set gcd divides

(* Naturality of the independent geometric lines and Miller factors.
   These facts use only native fields, curve points and field homomorphisms;
   no executable field arithmetic or pairing implementation is imported. *)

(* The corresponding guarded helpers in ellipticMorphisms are local.  Keep
   their native proof pattern rather than treating slope transport as an
   assumed pairing law or applying an inverse rule at zero. *)
Theorem pairing_field_homo_operations[local]:
  Field (r:'a ring) /\ Field (s:'b ring) /\ FieldHomo f r s ==>
  (!x y. x IN r.carrier /\ y IN r.carrier ==>
    f (r.sum.op x y) = s.sum.op (f x) (f y)) /\
  (!x y. x IN r.carrier /\ y IN r.carrier ==>
    f (r.prod.op x y) = s.prod.op (f x) (f y)) /\
  (!x. x IN r.carrier ==> f (r.sum.inv x) = s.sum.inv (f x)) /\
  (!x n. x IN r.carrier ==> f (r.prod.exp x n) = s.prod.exp (f x) n) /\
  (!n. f (r.sum.exp r.prod.id n) = s.sum.exp s.prod.id n)
Proof
  strip_tac >>
  map_every (assume_tac o Q.SPECL [`r`, `s`, `f`])
    [field_homo_add, field_homo_mult, field_homo_neg,
     field_homo_exp, field_homo_num] >>
  fs[]
QED

Theorem pairing_field_homo_native_inverse[local]:
  Field (r:'a ring) /\ Field (s:'b ring) /\ FieldHomo f r s /\
  x IN r.carrier /\ x <> r.sum.id ==>
  f (r.prod.inv x) = s.prod.inv (f x)
Proof
  rpt strip_tac >>
  `f x IN s.carrier /\ f x <> s.sum.id` by
    metis_tac[field_homo_element, field_homo_eq_zero] >>
  `x IN ring_nonzero r` by asm_simp_tac bool_ss[field_nonzero_eq] >>
  metis_tac[sw_field_prod_inv_eq, field_homo_inv]
QED

Theorem pairing_field_homo_slope:
  ShortWeierstrassCurve (r:'a ring) a b /\ Field (s:'b ring) /\
  FieldHomo f r s /\
  sw_on_curve r a b (ECAffine x1 y1) /\
  sw_on_curve r a b (ECAffine x2 y2) /\
  ~(x1 = x2 /\ y1 = r.sum.inv y2) ==>
  sw_slope r a x1 y1 x2 y2 IN r.carrier /\
  f (sw_slope r a x1 y1 x2 y2) =
    sw_slope s (f a) (f x1) (f y1) (f x2) (f y2)
Proof
  strip_tac >>
  `Field r /\ a IN r.carrier /\ b IN r.carrier /\
   x1 IN r.carrier /\ y1 IN r.carrier /\
   x2 IN r.carrier /\ y2 IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_def] >>
  `f x1 = f x2 <=> x1 = x2` by
    metis_tac[field_homo_map_inj, INJ_DEF] >>
  Cases_on `x1 = x2` >| [
    `y2 = y1` by
      metis_tac[sw_same_x_on_curve, field_neg_neg, sw_on_curve_def] >>
    gvs[] >>
    `r.prod.op (r.sum.exp r.prod.id 2) y1 IN r.carrier /\
     r.prod.op (r.sum.exp r.prod.id 2) y1 <> r.sum.id` by
      (conj_tac >- metis_tac[field_num_element, field_mult_element] >>
       `r.prod.op (r.sum.exp r.prod.id 2) y1 = r.sum.op y1 y1` by
         rw[field_num_2, field_mult_ladd, field_mult_lone] >>
       metis_tac[field_add_eq_zero]) >>
    `r.sum.op
       (r.prod.op (r.sum.exp r.prod.id 3) (r.prod.exp x1 2)) a
       IN r.carrier` by
      ASM_SIMP_TAC bool_ss [field_add_element, field_mult_element,
                           field_num_element, field_exp_element] >>
    drule_all sw_field_prod_inv >> strip_tac >>
    drule_all pairing_field_homo_native_inverse >> strip_tac >>
    drule_all pairing_field_homo_operations >> strip_tac >>
    ASM_SIMP_TAC bool_ss
      [sw_slope_def, field_mult_element, field_add_element,
       field_num_element, field_exp_element],
    `r.sum.op x2 (r.sum.inv x1) IN r.carrier /\
     r.sum.op x2 (r.sum.inv x1) <> r.sum.id` by
      metis_tac[field_add_element, field_neg_element,
                field_add_eq_zero, field_neg_neg] >>
    drule_all sw_field_prod_inv >> strip_tac >>
    drule_all pairing_field_homo_native_inverse >> strip_tac >>
    drule_all pairing_field_homo_operations >> strip_tac >>
    ASM_SIMP_TAC bool_ss
      [sw_slope_def, field_mult_element, field_add_element,
       field_neg_element]
  ]
QED

Theorem pairing_field_homo_affine_line:
  Field (r:'a ring) /\ Field (s:'b ring) /\ FieldHomo f r s /\
  EVERY (\q. q IN r.carrier) [m;u;v;x;y] ==>
  f (pairing_affine_line r m u v x y) =
    pairing_affine_line s (f m) (f u) (f v) (f x) (f y)
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `r.sum.op x (r.sum.inv u) IN r.carrier /\
   r.sum.op y (r.sum.inv v) IN r.carrier` by
    metis_tac[REWRITE_RULE[field_sub_def] field_sub_element] >>
  `r.prod.op m (r.sum.op x (r.sum.inv u)) IN r.carrier` by
    metis_tac[field_mult_element] >>
  drule_all pairing_field_homo_operations >> strip_tac >>
  ASM_SIMP_TAC bool_ss[pairing_affine_line_def, field_neg_element]
QED

Theorem pairing_field_homo_vertical:
  Field (r:'a ring) /\ Field (s:'b ring) /\ FieldHomo f r s /\
  P IN sw_points r a b /\ x IN r.carrier ==>
  f (pairing_vertical r P x) =
    pairing_vertical s (sw_map_point f P) (f x)
Proof
  strip_tac >> Cases_on `P`
  >- (REWRITE_TAC[pairing_vertical_def, sw_map_point_def] >>
      metis_tac[field_homo_one]) >>
  rename1 `pairing_vertical r (ECAffine u v) x` >>
  `u IN r.carrier /\ v IN r.carrier` by
    metis_tac[sw_points_member, sw_on_curve_def] >>
  drule_all pairing_field_homo_operations >> strip_tac >>
  ASM_SIMP_TAC bool_ss
    [pairing_vertical_def, sw_map_point_def, field_neg_element]
QED

Theorem pairing_field_homo_chord:
  ShortWeierstrassCurve (r:'a ring) a b /\ Field (s:'b ring) /\
  FieldHomo f r s /\ P IN sw_points r a b /\ Q IN sw_points r a b /\
  x IN r.carrier /\ y IN r.carrier ==>
  f (pairing_chord r a P Q x y) =
    pairing_chord s (f a) (sw_map_point f P) (sw_map_point f Q) (f x) (f y)
Proof
  strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  Cases_on `P`
  >- (mp_tac (Q.INST [`P` |-> `Q`] pairing_field_homo_vertical) >>
      asm_simp_tac (srw_ss())[pairing_chord_def, sw_map_point_def]) >>
  rename1 `pairing_chord r a (ECAffine x1 y1) Q x y` >>
  Cases_on `Q`
  >- (mp_tac (Q.INST [`P` |-> `ECAffine x1 y1`]
        pairing_field_homo_vertical) >>
      asm_simp_tac (srw_ss())[pairing_chord_def, sw_map_point_def]) >>
  rename1 `pairing_chord r a (ECAffine x1 y1) (ECAffine x2 y2) x y` >>
  `sw_on_curve r a b (ECAffine x1 y1) /\
   sw_on_curve r a b (ECAffine x2 y2)` by metis_tac[sw_points_member] >>
  `x1 IN r.carrier /\ y1 IN r.carrier /\
   x2 IN r.carrier /\ y2 IN r.carrier` by metis_tac[sw_on_curve_def] >>
  `f x1 = f x2 <=> x1 = x2` by
    metis_tac[field_homo_map_inj, INJ_DEF] >>
  `r.sum.inv y2 IN r.carrier /\
   f (r.sum.inv y2) = s.sum.inv (f y2)` by
    metis_tac[field_neg_element, field_homo_neg] >>
  `f y1 = s.sum.inv (f y2) <=> y1 = r.sum.inv y2` by
    metis_tac[field_homo_map_inj, INJ_DEF] >>
  Cases_on `x1=x2 /\ y1=r.sum.inv y2`
  >- (mp_tac (Q.INST [`P` |-> `ECAffine x1 y1`]
        pairing_field_homo_vertical) >>
      asm_simp_tac (srw_ss())[pairing_chord_def, sw_map_point_def]) >>
  `sw_slope r a x1 y1 x2 y2 IN r.carrier /\
   f (sw_slope r a x1 y1 x2 y2) =
     sw_slope s (f a) (f x1) (f y1) (f x2) (f y2)` by
    metis_tac[pairing_field_homo_slope] >>
  mp_tac (Q.INST
    [`m` |-> `sw_slope r a x1 y1 x2 y2`, `u` |-> `x1`, `v` |-> `y1`]
    pairing_field_homo_affine_line) >>
  asm_simp_tac bool_ss[pairing_chord_def, sw_map_point_def, EVERY_DEF]
QED

Theorem pairing_field_homo_factor:
  ShortWeierstrassCurve (r:'a ring) a b /\ Field (s:'b ring) /\
  FieldHomo f r s /\ P IN sw_points r a b /\ Q IN sw_points r a b /\
  x IN r.carrier /\ y IN r.carrier ==>
  pairing_factor s (f a) (f b) (sw_map_point f P) (sw_map_point f Q)
    (f x) (f y) =
  (f (FST (pairing_factor r a b P Q x y)),
   f (SND (pairing_factor r a b P Q x y)))
Proof
  strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  `sw_add r a b P Q IN sw_points r a b` by metis_tac[sw_add_mem] >>
  `f (pairing_chord r a P Q x y) =
   pairing_chord s (f a) (sw_map_point f P) (sw_map_point f Q) (f x) (f y)` by
    metis_tac[pairing_field_homo_chord] >>
  `f (pairing_vertical r (sw_add r a b P Q) x) =
   pairing_vertical s (sw_map_point f (sw_add r a b P Q)) (f x)` by
    metis_tac[pairing_field_homo_vertical] >>
  `sw_map_point f (sw_add r a b P Q) =
   sw_add s (f a) (f b) (sw_map_point f P) (sw_map_point f Q)` by
    metis_tac[sw_field_homo_add] >>
  `f r.prod.id = s.prod.id` by metis_tac[field_homo_one] >>
  Cases_on `P` >> Cases_on `Q` >>
  asm_simp_tac (srw_ss())[pairing_factor_def, sw_map_point_def]
QED

Theorem pairing_field_homo_curve_endo:
  ShortWeierstrassCurve (r:'a ring) a b /\ FieldHomo f r r /\
  f a = a /\ f b = b ==>
  GroupHomo (sw_map_point f) (sw_group r a b) (sw_group r a b)
Proof
  metis_tac[sw_field_homo_group, ShortWeierstrassCurve_def]
QED

Theorem pairing_ring_frobenius_homo:
  Ring (r:'a ring) /\ prime (char r) ==>
  RingHomo (\x. r.prod.exp x (arithmetic$EXP (char r) k)) r r
Proof
  rw[RingHomo_def, groupTheory.GroupHomo_def, monoidTheory.MonoidHomo_def,
     ring_carriers, ring_exp_element, ring_one_exp,
     ring_mult_exp, ring_freshman_all]
QED

Theorem pairing_field_frobenius_homo:
  FiniteField (r:'a ring) ==>
  FieldHomo (\x. r.prod.exp x (arithmetic$EXP (char r) k)) r r
Proof
  metis_tac[pairing_ring_frobenius_homo, finite_field_is_field,
            field_is_ring, finite_field_char, FieldHomo_def]
QED

Theorem pairing_field_endo_factor:
  ShortWeierstrassCurve (r:'a ring) a b /\ FieldHomo f r r /\
  P IN sw_points r a b /\ Q IN sw_points r a b /\
  x IN r.carrier /\ y IN r.carrier /\
  f a = a /\ f b = b /\ f x = x /\ f y = y ==>
  pairing_factor r a b (sw_map_point f P) (sw_map_point f Q) x y =
  (f (FST (pairing_factor r a b P Q x y)),
   f (SND (pairing_factor r a b P Q x y)))
Proof
  strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  metis_tac[pairing_field_homo_factor]
QED

Theorem pairing_frobenius_factor:
  FiniteField (r:'a ring) /\ ShortWeierstrassCurve r a b /\
  P IN sw_points r a b /\ Q IN sw_points r a b /\
  x IN r.carrier /\ y IN r.carrier /\
  r.prod.exp a (arithmetic$EXP (char r) k) = a /\
  r.prod.exp b (arithmetic$EXP (char r) k) = b /\
  r.prod.exp x (arithmetic$EXP (char r) k) = x /\
  r.prod.exp y (arithmetic$EXP (char r) k) = y ==>
  pairing_factor r a b
    (sw_map_point (\z. r.prod.exp z (arithmetic$EXP (char r) k)) P)
    (sw_map_point (\z. r.prod.exp z (arithmetic$EXP (char r) k)) Q) x y =
  (r.prod.exp (FST (pairing_factor r a b P Q x y))
     (arithmetic$EXP (char r) k),
   r.prod.exp (SND (pairing_factor r a b P Q x y))
     (arithmetic$EXP (char r) k))
Proof
  strip_tac >>
  `FieldHomo (\z. r.prod.exp z (arithmetic$EXP (char r) k)) r r` by
    metis_tac[pairing_field_frobenius_homo] >>
  mp_tac (BETA_RULE (Q.INST
    [`f` |-> `\z. r.prod.exp z (arithmetic$EXP (char r) k)`]
    pairing_field_endo_factor)) >>
  asm_rewrite_tac[]
QED

(* Transport an actual optional fraction value, not just its numerator and
   denominator.  The generic value theorem permits a zero numerator; its
   SOME premise proves that the denominator is nonzero before inversion. *)
Theorem pairing_field_homo_division:
  Field (r:'a ring) /\ Field (s:'b ring) /\ FieldHomo f r s /\
  n IN r.carrier /\ d IN ring_nonzero r ==>
  f (field_div r n d) = field_div s (f n) (f d)
Proof
  strip_tac >>
  `Inv r d IN r.carrier` by metis_tac[field_inv_element] >>
  `f (Inv r d) = Inv s (f d)` by metis_tac[field_homo_inv] >>
  drule_all pairing_field_homo_operations >> strip_tac >>
  ASM_SIMP_TAC bool_ss[field_div_def]
QED

Theorem pairing_field_homo_fraction_value:
  Field (r:'a ring) /\ Field (s:'b ring) /\ FieldHomo f r s /\
  n IN r.carrier /\ d IN r.carrier /\
  pairing_fraction_value r (n,d) = SOME z ==>
  pairing_fraction_value s (f n,f d) = SOME (f z)
Proof
  strip_tac >>
  `d <> r.sum.id` by
    (CCONTR_TAC >> fs[pairing_fraction_value_def]) >>
  `d IN ring_nonzero r` by asm_simp_tac bool_ss[field_nonzero_eq] >>
  `f d IN s.carrier /\ f d <> s.sum.id` by
    metis_tac[field_homo_element, field_homo_eq_zero] >>
  `z = field_div r n d` by
    fs[pairing_fraction_value_def, field_div_def] >>
  `f z = field_div s (f n) (f d)` by
    metis_tac[pairing_field_homo_division] >>
  REWRITE_TAC[pairing_fraction_value_def] >>
  asm_rewrite_tac[GSYM field_div_def]
QED

Theorem pairing_field_homo_fraction_regular:
  Field (r:'a ring) /\ Field (s:'b ring) /\ FieldHomo f r s /\
  pairing_fraction_regular r (n,d) ==>
  pairing_fraction_regular s (f n,f d)
Proof
  simp_tac std_ss[pairing_fraction_regular_def] >> strip_tac >>
  `n IN r.carrier /\ d IN r.carrier /\
   n <> r.sum.id /\ d <> r.sum.id` by metis_tac[field_nonzero_eq] >>
  asm_simp_tac bool_ss[field_nonzero_eq] >>
  metis_tac[field_homo_element, field_homo_eq_zero]
QED

Theorem pairing_field_homo_factor_value:
  ShortWeierstrassCurve (r:'a ring) a b /\ Field (s:'b ring) /\
  FieldHomo f r s /\
  P IN sw_points r a b /\ Q IN sw_points r a b /\
  x IN r.carrier /\ y IN r.carrier /\
  pairing_fraction_regular r (pairing_factor r a b P Q x y) /\
  pairing_fraction_value r (pairing_factor r a b P Q x y) = SOME z ==>
  pairing_fraction_regular s
    (pairing_factor s (f a) (f b) (sw_map_point f P) (sw_map_point f Q)
       (f x) (f y)) /\
  pairing_fraction_value s
    (pairing_factor s (f a) (f b) (sw_map_point f P) (sw_map_point f Q)
       (f x) (f y)) = SOME (f z)
Proof
  strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  `pairing_factor s (f a) (f b) (sw_map_point f P) (sw_map_point f Q)
     (f x) (f y) =
   (f (FST (pairing_factor r a b P Q x y)),
    f (SND (pairing_factor r a b P Q x y)))` by
    metis_tac[pairing_field_homo_factor] >>
  Cases_on `pairing_factor r a b P Q x y` >> fs[] >> conj_tac
  >- metis_tac[pairing_field_homo_fraction_regular] >>
  fs[pairing_fraction_regular_def] >>
  metis_tac[pairing_field_homo_fraction_value, field_nonzero_element]
QED

Theorem pairing_field_endo_factor_value:
  ShortWeierstrassCurve (r:'a ring) a b /\ FieldHomo f r r /\
  P IN sw_points r a b /\ Q IN sw_points r a b /\
  x IN r.carrier /\ y IN r.carrier /\
  f a = a /\ f b = b /\ f x = x /\ f y = y /\
  pairing_fraction_regular r (pairing_factor r a b P Q x y) /\
  pairing_fraction_value r (pairing_factor r a b P Q x y) = SOME z ==>
  pairing_fraction_regular r
    (pairing_factor r a b (sw_map_point f P) (sw_map_point f Q) x y) /\
  pairing_fraction_value r
    (pairing_factor r a b (sw_map_point f P) (sw_map_point f Q) x y) =
    SOME (f z)
Proof
  strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  metis_tac[pairing_field_homo_factor_value]
QED

Theorem pairing_frobenius_factor_value:
  FiniteField (r:'a ring) /\ ShortWeierstrassCurve r a b /\
  P IN sw_points r a b /\ Q IN sw_points r a b /\
  x IN r.carrier /\ y IN r.carrier /\
  r.prod.exp a (arithmetic$EXP (char r) k) = a /\
  r.prod.exp b (arithmetic$EXP (char r) k) = b /\
  r.prod.exp x (arithmetic$EXP (char r) k) = x /\
  r.prod.exp y (arithmetic$EXP (char r) k) = y /\
  pairing_fraction_regular r (pairing_factor r a b P Q x y) /\
  pairing_fraction_value r (pairing_factor r a b P Q x y) = SOME z ==>
  pairing_fraction_regular r
    (pairing_factor r a b
      (sw_map_point (\u. r.prod.exp u (arithmetic$EXP (char r) k)) P)
      (sw_map_point (\u. r.prod.exp u (arithmetic$EXP (char r) k)) Q) x y) /\
  pairing_fraction_value r
    (pairing_factor r a b
      (sw_map_point (\u. r.prod.exp u (arithmetic$EXP (char r) k)) P)
      (sw_map_point (\u. r.prod.exp u (arithmetic$EXP (char r) k)) Q) x y) =
    SOME (r.prod.exp z (arithmetic$EXP (char r) k))
Proof
  strip_tac >>
  `FieldHomo (\u. r.prod.exp u (arithmetic$EXP (char r) k)) r r` by
    metis_tac[pairing_field_frobenius_homo] >>
  mp_tac (BETA_RULE (Q.INST
    [`f` |-> `\u. r.prod.exp u (arithmetic$EXP (char r) k)`]
    pairing_field_endo_factor_value)) >>
  asm_rewrite_tac[]
QED

(* A sixth-iterate involution excludes a zero correction sum without assuming
   an unproved Frobenius eigenvalue on the source subgroup. *)
Theorem pairing_negative_eigen_square:
  Group (g:'a group) /\ GroupHomo f g g /\ x IN g.carrier /\
  f x = g.inv (g.exp x k) ==>
  f (f x) = g.exp x (arithmetic$* k k)
Proof
  strip_tac >>
  `g.exp x k IN g.carrier /\ f x IN g.carrier` by
    metis_tac[group_exp_element, group_homo_element] >>
  `f (f x) = g.inv (g.exp (g.inv (g.exp x k)) k)` by
    metis_tac[group_homo_inv, group_homo_exp] >>
  `g.exp (g.exp x k) k IN g.carrier` by
    metis_tac[group_exp_element] >>
  metis_tac[group_inv_exp, group_inv_inv, group_exp_mult]
QED

Theorem pairing_negative_eigen_sixth:
  Group (g:'a group) /\ GroupHomo f g g /\ x IN g.carrier /\
  f x = g.inv (g.exp x k) ==>
  f (f (f (f (f (f x))))) = g.exp x (arithmetic$EXP k 6)
Proof
  strip_tac >>
  `f (f x) = g.exp x (arithmetic$* k k)` by
    metis_tac[pairing_negative_eigen_square] >>
  `f x IN g.carrier` by metis_tac[group_homo_element] >>
  `!m. f (f (g.exp x m)) =
       g.exp x (arithmetic$* (arithmetic$* k k) m)` by
    metis_tac[group_homo_exp, group_exp_mult] >>
  `f (f (f (f x))) =
     g.exp x (arithmetic$* (arithmetic$* k k) (arithmetic$* k k))` by
    metis_tac[] >>
  `f (f (f (f (f (f x))))) =
     g.exp x (arithmetic$* (arithmetic$* k k)
       (arithmetic$* (arithmetic$* k k) (arithmetic$* k k)))` by
    metis_tac[] >>
  `arithmetic$* (arithmetic$* k k)
     (arithmetic$* (arithmetic$* k k) (arithmetic$* k k)) =
   arithmetic$EXP k 6` by
    simp[arithmeticTheory.EXP, arithmeticTheory.MULT_ASSOC] >>
  metis_tac[]
QED

Theorem pairing_sixth_antifixed_correction_nonzero:
  Group (g:'a group) /\ GroupHomo f g g /\ x IN g.carrier /\
  x <> g.id /\ g.exp x n = g.id /\
  coprime n (arithmetic$+ (arithmetic$EXP k 6) 1) /\
  f (f (f (f (f (f x))))) = g.inv x ==>
  g.op (g.exp x k) (f x) <> g.id
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  `f x IN g.carrier /\ g.exp x k IN g.carrier` by
    metis_tac[group_homo_element, group_exp_element] >>
  `f x = g.inv (g.exp x k)` by
    metis_tac[group_rsolve, group_id_element, group_rid, group_inv_element] >>
  `g.exp x (arithmetic$EXP k 6) = g.inv x` by
    metis_tac[pairing_negative_eigen_sixth] >>
  `g.exp x (arithmetic$+ (arithmetic$EXP k 6) 1) = g.id` by
    metis_tac[group_exp_add, group_exp_1, group_linv] >>
  `order g x divides n /\
   order g x divides (arithmetic$+ (arithmetic$EXP k 6) 1)` by
    metis_tac[group_order_divides_exp] >>
  `order g x = 1` by
    metis_tac[GCD_IS_GREATEST_COMMON_DIVISOR, DIVIDES_ONE] >>
  metis_tac[group_order_eq_1]
QED

(* A fixed evaluation point which is not its own inverse is separated from
   every negated source point.  The source point itself may be 2-torsion. *)
Theorem pairing_negated_scalar:
  Group (g:'a group) /\ GroupHomo f g g /\
  a IN g.carrier /\ f a = g.inv a ==>
  f (g.exp a k) = g.inv (g.exp a k)
Proof
  metis_tac[group_homo_exp, group_inv_exp]
QED

Theorem pairing_negated_fixed_separation:
  Group (g:'a group) /\ GroupHomo f g g /\
  x IN g.carrier /\ y IN g.carrier /\
  f x = g.inv x /\ f y = y /\
  (x <> g.inv x \/ y <> g.inv y) ==>
  y <> x /\ y <> g.inv x
Proof
  rpt strip_tac >>
  `f (g.inv x) = g.inv (f x)` by metis_tac[group_homo_inv] >>
  metis_tac[group_inv_inv]
QED

Theorem pairing_negated_fixed_abscissa_separation:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine sx sy) /\
  sw_on_curve r a b (ECAffine ux uy) /\
  GroupHomo f (sw_group r a b) (sw_group r a b) /\
  f (ECAffine sx sy) = sw_neg r (ECAffine sx sy) /\
  f (ECAffine ux uy) = ECAffine ux uy /\
  (ECAffine sx sy <> sw_neg r (ECAffine sx sy) \/
   ECAffine ux uy <> sw_neg r (ECAffine ux uy)) ==>
  ux <> sx
Proof
  strip_tac >>
  `Group (sw_group r a b)` by metis_tac[short_weierstrass_group] >>
  `ECAffine sx sy IN (sw_group r a b).carrier /\
   ECAffine ux uy IN (sw_group r a b).carrier` by
    ASM_SIMP_TAC bool_ss[sw_group_carrier, sw_points_member] >>
  `(sw_group r a b).inv (ECAffine sx sy) =
     sw_neg r (ECAffine sx sy) /\
   (sw_group r a b).inv (ECAffine ux uy) =
     sw_neg r (ECAffine ux uy)` by
    metis_tac[sw_group_inv, sw_group_carrier] >>
  `ECAffine ux uy <> ECAffine sx sy /\
   ECAffine ux uy <> (sw_group r a b).inv (ECAffine sx sy)` by
    metis_tac[pairing_negated_fixed_separation] >>
  CCONTR_TAC >> `ux = sx` by fs[] >>
  `uy = sy \/ uy = r.sum.inv sy` by metis_tac[sw_same_x_on_curve] >>
  metis_tac[sw_neg_affine]
QED

Theorem pairing_negated_fixed_vertical_regular:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine sx sy) /\
  sw_on_curve r a b (ECAffine ux uy) /\
  GroupHomo f (sw_group r a b) (sw_group r a b) /\
  f (ECAffine sx sy) = sw_neg r (ECAffine sx sy) /\
  f (ECAffine ux uy) = ECAffine ux uy /\
  (ECAffine sx sy <> sw_neg r (ECAffine sx sy) \/
   ECAffine ux uy <> sw_neg r (ECAffine ux uy)) ==>
  pairing_vertical r (ECAffine sx sy) ux IN ring_nonzero r
Proof
  strip_tac >>
  `ux <> sx` by metis_tac[pairing_negated_fixed_abscissa_separation] >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  `ux IN r.carrier /\ sx IN r.carrier` by
    metis_tac[sw_on_curve_ECAffine] >>
  `pairing_vertical r (ECAffine sx sy) ux IN r.carrier` by
    (REWRITE_TAC[pairing_vertical_def] >>
     metis_tac[REWRITE_RULE[field_sub_def] field_sub_element]) >>
  `pairing_vertical r (ECAffine sx sy) ux <> r.sum.id` by
    metis_tac[pairing_vertical_zero] >>
  asm_simp_tac bool_ss[field_nonzero_eq]
QED

Theorem pairing_antifixed_line_nonzero:
  Field (r:'a ring) /\ RingHomo h r r /\
  EVERY (\z. z IN r.carrier) [m;u;v;x;y] /\
  h u = u /\ h v = r.sum.inv v /\ h m = r.sum.inv m /\
  h x = x /\ h y = y /\ y <> r.sum.inv y ==>
  pairing_affine_line r m u v x y <> r.sum.id
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `FieldHomo h r r` by asm_rewrite_tac[FieldHomo_def] >>
  drule_all pairing_field_homo_operations >> strip_tac >>
  `r.sum.op x (r.sum.inv u) IN r.carrier /\
   r.sum.op y (r.sum.inv v) IN r.carrier` by
    metis_tac[REWRITE_RULE[field_sub_def] field_sub_element] >>
  `r.prod.op m (r.sum.op x (r.sum.inv u)) IN r.carrier /\
   r.sum.op v (r.prod.op m (r.sum.op x (r.sum.inv u)))
     IN r.carrier` by metis_tac[field_mult_element, field_add_element] >>
  CCONTR_TAC >>
  `r.sum.op y (r.sum.inv v) =
   r.prod.op m (r.sum.op x (r.sum.inv u))` by
    metis_tac[pairing_affine_line_def,
              REWRITE_RULE[field_sub_def] field_sub_eq_zero] >>
  `y = r.sum.op v (r.prod.op m (r.sum.op x (r.sum.inv u)))` by
    metis_tac[REWRITE_RULE[field_sub_def] field_sub_eq_add] >>
  `h (r.sum.op x (r.sum.inv u)) = r.sum.op x (r.sum.inv u)` by
    ASM_SIMP_TAC bool_ss[field_neg_element] >>
  `h (r.prod.op m (r.sum.op x (r.sum.inv u))) =
   r.sum.inv (r.prod.op m (r.sum.op x (r.sum.inv u)))` by
    ASM_SIMP_TAC bool_ss[field_mult_lneg] >>
  `h (r.sum.op v (r.prod.op m (r.sum.op x (r.sum.inv u)))) =
   r.sum.inv
     (r.sum.op v (r.prod.op m (r.sum.op x (r.sum.inv u))))` by
    ASM_SIMP_TAC bool_ss[field_neg_add] >>
  metis_tac[]
QED

Theorem pairing_native_inverse_neg[local]:
  Field (r:'a ring) /\ d IN ring_nonzero r ==>
  r.prod.inv (r.sum.inv d) = r.sum.inv (r.prod.inv d)
Proof
  strip_tac >>
  `d IN r.carrier /\ d <> r.sum.id` by metis_tac[field_nonzero_eq] >>
  `r.sum.inv d IN r.carrier /\ r.sum.inv d <> r.sum.id` by
    metis_tac[field_neg_element, field_neg_eq_zero] >>
  metis_tac[sw_field_prod_inv_eq, field_inv_neg]
QED

Theorem pairing_antifixed_secant_slope:
  Field (r:'a ring) /\ RingHomo h r r /\
  EVERY (\z. z IN r.carrier) [u;v;s;t] /\ u <> s /\
  h u = u /\ h s = s /\ h v = r.sum.inv v /\ h t = r.sum.inv t ==>
  sw_slope r a u v s t IN r.carrier /\
  h (sw_slope r a u v s t) = r.sum.inv (sw_slope r a u v s t)
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `FieldHomo h r r` by asm_rewrite_tac[FieldHomo_def] >>
  drule_all pairing_field_homo_operations >> strip_tac >>
  `r.sum.op t (r.sum.inv v) IN r.carrier /\
   r.sum.op s (r.sum.inv u) IN r.carrier` by
    metis_tac[REWRITE_RULE[field_sub_def] field_sub_element] >>
  `r.sum.op s (r.sum.inv u) <> r.sum.id` by
    metis_tac[REWRITE_RULE[field_sub_def] field_sub_eq_zero] >>
  `h (r.sum.op t (r.sum.inv v)) =
   r.sum.inv (r.sum.op t (r.sum.inv v))` by
    ASM_SIMP_TAC bool_ss[field_neg_add, field_neg_neg, field_neg_element] >>
  `h (r.sum.op s (r.sum.inv u)) = r.sum.op s (r.sum.inv u)` by
    ASM_SIMP_TAC bool_ss[field_neg_element] >>
  `r.prod.inv (r.sum.op s (r.sum.inv u)) IN r.carrier` by
    metis_tac[sw_field_prod_inv] >>
  `h (r.prod.inv (r.sum.op s (r.sum.inv u))) =
   r.prod.inv (r.sum.op s (r.sum.inv u))` by
    metis_tac[pairing_field_homo_native_inverse] >>
  ASM_SIMP_TAC bool_ss
    [sw_slope_secant, ring_sub_def, field_sub_def,
     field_mult_element, field_mult_lneg]
QED

Theorem pairing_antifixed_tangent_slope:
  Field (r:'a ring) /\ RingHomo h r r /\
  EVERY (\z. z IN r.carrier) [a;u;v] /\ v <> r.sum.inv v /\
  h a = a /\ h u = u /\ h v = r.sum.inv v ==>
  sw_slope r a u v u v IN r.carrier /\
  h (sw_slope r a u v u v) = r.sum.inv (sw_slope r a u v u v)
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `FieldHomo h r r` by asm_rewrite_tac[FieldHomo_def] >>
  drule_all pairing_field_homo_operations >> strip_tac >>
  `r.sum.exp r.prod.id 2 IN r.carrier /\
   r.sum.exp r.prod.id 3 IN r.carrier /\
   r.prod.exp u 2 IN r.carrier` by
    metis_tac[field_num_element, field_exp_element] >>
  `r.prod.op (r.sum.exp r.prod.id 2) v IN r.carrier /\
   r.prod.op (r.sum.exp r.prod.id 3) (r.prod.exp u 2) IN r.carrier /\
   r.sum.op (r.prod.op (r.sum.exp r.prod.id 3) (r.prod.exp u 2)) a
     IN r.carrier` by metis_tac[field_mult_element, field_add_element] >>
  `r.prod.op (r.sum.exp r.prod.id 2) v <> r.sum.id` by
    metis_tac[pairing_tangent_denominator] >>
  `r.prod.op (r.sum.exp r.prod.id 2) v IN ring_nonzero r` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `h (r.sum.op (r.prod.op (r.sum.exp r.prod.id 3) (r.prod.exp u 2)) a) =
   r.sum.op (r.prod.op (r.sum.exp r.prod.id 3) (r.prod.exp u 2)) a` by
    ASM_SIMP_TAC bool_ss[] >>
  `h (r.prod.op (r.sum.exp r.prod.id 2) v) =
   r.sum.inv (r.prod.op (r.sum.exp r.prod.id 2) v)` by
    ASM_SIMP_TAC bool_ss[field_mult_rneg] >>
  `r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) v) IN r.carrier` by
    metis_tac[sw_field_prod_inv] >>
  `h (r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) v)) =
   r.sum.inv (r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) v))` by
    metis_tac[pairing_field_homo_native_inverse, pairing_native_inverse_neg] >>
  ASM_SIMP_TAC bool_ss
    [sw_slope_tangent, field_mult_element, field_mult_rneg]
QED

Theorem pairing_antifixed_vertical_regular:
  ShortWeierstrassCurve (r:'a ring) a b /\ FieldHomo h r r /\
  h a = a /\ h b = b /\ P IN sw_points r a b /\
  sw_on_curve r a b (ECAffine x y) /\
  sw_map_point h P = sw_neg r P /\
  h x = x /\ h y = y /\ y <> r.sum.inv y ==>
  pairing_vertical r P x IN ring_nonzero r
Proof
  strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  `GroupHomo (sw_map_point h) (sw_group r a b) (sw_group r a b)` by
    metis_tac[pairing_field_homo_curve_endo] >>
  `sw_map_point h (ECAffine x y) = ECAffine x y /\
   ECAffine x y <> sw_neg r (ECAffine x y)` by
    ASM_SIMP_TAC (srw_ss())[sw_map_point_def, sw_neg_affine] >>
  Cases_on `P`
  >- asm_simp_tac bool_ss[pairing_vertical_def, field_one_nonzero] >>
  metis_tac[pairing_negated_fixed_vertical_regular, sw_points_member]
QED

(* The vertical, tangent and secant charts are all covered, including infinity
   and source 2-torsion.  No regularity or pairing law is an assumed premise. *)
Theorem pairing_antifixed_chord_regular:
  ShortWeierstrassCurve (r:'a ring) a b /\ FieldHomo h r r /\
  h a = a /\ h b = b /\
  P IN sw_points r a b /\ Q IN sw_points r a b /\
  sw_on_curve r a b (ECAffine x y) /\
  sw_map_point h P = sw_neg r P /\ sw_map_point h Q = sw_neg r Q /\
  h x = x /\ h y = y /\ y <> r.sum.inv y ==>
  pairing_chord r a P Q x y IN ring_nonzero r
Proof
  strip_tac >>
  `Field r /\ RingHomo h r r /\ a IN r.carrier /\
   x IN r.carrier /\ y IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine,
              FieldHomo_def] >>
  Cases_on `P`
  >- (REWRITE_TAC[pairing_chord_def] >>
      metis_tac[pairing_antifixed_vertical_regular]) >>
  Cases_on `Q`
  >- (REWRITE_TAC[pairing_chord_def] >>
      metis_tac[pairing_antifixed_vertical_regular]) >>
  rename1 `pairing_chord r a (ECAffine u v) (ECAffine s t) x y` >>
  `sw_on_curve r a b (ECAffine u v) /\
   sw_on_curve r a b (ECAffine s t)` by metis_tac[sw_points_member] >>
  `u IN r.carrier /\ v IN r.carrier /\
   s IN r.carrier /\ t IN r.carrier` by metis_tac[sw_on_curve_ECAffine] >>
  `h u = u /\ h v = r.sum.inv v /\
   h s = s /\ h t = r.sum.inv t` by fs[sw_map_point_def, sw_neg_affine] >>
  Cases_on `u = s /\ v = r.sum.inv t`
  >- (asm_simp_tac bool_ss[pairing_chord_def] >>
      metis_tac[pairing_antifixed_vertical_regular]) >>
  `sw_slope r a u v s t IN r.carrier /\
   h (sw_slope r a u v s t) = r.sum.inv (sw_slope r a u v s t)` by
    (Cases_on `u = s` >| [
       `t = v` by metis_tac[sw_same_x_on_curve, field_neg_neg] >>
       full_simp_tac bool_ss[] >>
       metis_tac[SIMP_RULE std_ss[EVERY_DEF] pairing_antifixed_tangent_slope],
       metis_tac[SIMP_RULE std_ss[EVERY_DEF] pairing_antifixed_secant_slope]
     ]) >>
  ASM_SIMP_TAC bool_ss[pairing_chord_def, field_nonzero_eq] >> conj_tac
  >- (REWRITE_TAC[pairing_affine_line_def] >>
      `r.sum.inv v IN r.carrier /\ r.sum.inv u IN r.carrier` by
        ASM_SIMP_TAC bool_ss[field_neg_element] >>
      `r.sum.op y (r.sum.inv v) IN r.carrier /\
       r.sum.op x (r.sum.inv u) IN r.carrier` by
        ASM_SIMP_TAC bool_ss[field_add_element] >>
      `r.prod.op (sw_slope r a u v s t) (r.sum.op x (r.sum.inv u))
         IN r.carrier` by ASM_SIMP_TAC bool_ss[field_mult_element] >>
      `r.sum.inv
         (r.prod.op (sw_slope r a u v s t) (r.sum.op x (r.sum.inv u)))
         IN r.carrier` by ASM_SIMP_TAC bool_ss[field_neg_element] >>
      ASM_SIMP_TAC bool_ss[field_add_element]) >>
  mp_tac (Q.INST [`m` |-> `sw_slope r a u v s t`]
    (SIMP_RULE std_ss[EVERY_DEF] pairing_antifixed_line_nonzero)) >>
  asm_rewrite_tac[]
QED

Theorem pairing_negated_product:
  AbelianGroup (g:'a group) /\ GroupHomo f g g /\
  x IN g.carrier /\ y IN g.carrier /\
  f x = g.inv x /\ f y = g.inv y ==>
  g.op x y IN g.carrier /\ f (g.op x y) = g.inv (g.op x y)
Proof
  strip_tac >>
  `Group g` by metis_tac[AbelianGroup_def] >>
  `g.op x y IN g.carrier` by metis_tac[group_op_element] >>
  `g.op (g.inv x) (g.inv y) = g.op (g.inv y) (g.inv x)` by
    metis_tac[AbelianGroup_def, group_inv_element] >>
  fs[GroupHomo_def] >>
  metis_tac[group_inv_op]
QED

Theorem pairing_antifixed_add:
  ShortWeierstrassCurve (r:'a ring) a b /\ FieldHomo h r r /\
  h a = a /\ h b = b /\
  P IN sw_points r a b /\ Q IN sw_points r a b /\
  sw_map_point h P = sw_neg r P /\ sw_map_point h Q = sw_neg r Q ==>
  sw_add r a b P Q IN sw_points r a b /\
  sw_map_point h (sw_add r a b P Q) = sw_neg r (sw_add r a b P Q)
Proof
  strip_tac >>
  `AbelianGroup (sw_group r a b)` by
    metis_tac[short_weierstrass_abelian_group] >>
  `GroupHomo (sw_map_point h) (sw_group r a b) (sw_group r a b)` by
    metis_tac[pairing_field_homo_curve_endo] >>
  `P IN (sw_group r a b).carrier /\ Q IN (sw_group r a b).carrier` by
    ASM_SIMP_TAC bool_ss[sw_group_carrier] >>
  `(sw_group r a b).inv P = sw_neg r P /\
   (sw_group r a b).inv Q = sw_neg r Q` by metis_tac[sw_group_inv] >>
  `(sw_group r a b).op P Q = sw_add r a b P Q` by simp[sw_group_def] >>
  `(sw_group r a b).op P Q IN (sw_group r a b).carrier /\
   sw_map_point h ((sw_group r a b).op P Q) =
     (sw_group r a b).inv ((sw_group r a b).op P Q)` by
    metis_tac[pairing_negated_product] >>
  `sw_add r a b P Q IN sw_points r a b` by metis_tac[sw_group_carrier] >>
  `(sw_group r a b).inv (sw_add r a b P Q) =
   sw_neg r (sw_add r a b P Q)` by metis_tac[sw_group_inv] >>
  metis_tac[]
QED

Theorem pairing_antifixed_factor_regular:
  ShortWeierstrassCurve (r:'a ring) a b /\ FieldHomo h r r /\
  h a = a /\ h b = b /\
  P IN sw_points r a b /\ Q IN sw_points r a b /\
  sw_on_curve r a b (ECAffine x y) /\
  sw_map_point h P = sw_neg r P /\ sw_map_point h Q = sw_neg r Q /\
  h x = x /\ h y = y /\ y <> r.sum.inv y ==>
  pairing_fraction_regular r (pairing_factor r a b P Q x y)
Proof
  strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  `sw_add r a b P Q IN sw_points r a b /\
   sw_map_point h (sw_add r a b P Q) = sw_neg r (sw_add r a b P Q)` by
    metis_tac[pairing_antifixed_add] >>
  `pairing_chord r a P Q x y IN ring_nonzero r` by
    metis_tac[pairing_antifixed_chord_regular] >>
  `pairing_vertical r (sw_add r a b P Q) x IN ring_nonzero r` by
    metis_tac[pairing_antifixed_vertical_regular] >>
  `r.prod.id IN ring_nonzero r` by metis_tac[field_one_nonzero] >>
  Cases_on `P = ECInfinity \/ Q = ECInfinity` >>
  ASM_SIMP_TAC std_ss[pairing_fraction_regular_def, pairing_factor_def]
QED

Theorem pairing_antifixed_vertical_fixed:
  Field (r:'a ring) /\ FieldHomo h r r /\
  P IN sw_points r a b /\ x IN r.carrier /\
  sw_map_point h P = sw_neg r P /\ h x = x ==>
  h (pairing_vertical r P x) = pairing_vertical r P x
Proof
  strip_tac >>
  `h (pairing_vertical r P x) =
   pairing_vertical r (sw_map_point h P) (h x)` by
    metis_tac[pairing_field_homo_vertical] >>
  `pairing_vertical r (sw_neg r P) x = pairing_vertical r P x` by
    (Cases_on `P` >> simp[pairing_vertical_def, sw_neg_def]) >>
  metis_tac[]
QED

(* This is an independently defined mathematical domain, not the set of
   states visited by a particular binary Miller implementation. *)
Definition pairing_antifixed_source_def:
  pairing_antifixed_source (r:'a ring) a b h =
    {P | P IN sw_points r a b /\ sw_map_point h P = sw_neg r P}
End

Theorem pairing_antifixed_source_closed:
  ShortWeierstrassCurve (r:'a ring) a b /\ FieldHomo h r r /\
  h a = a /\ h b = b ==>
  ECInfinity IN pairing_antifixed_source r a b h /\
  (!P. P IN pairing_antifixed_source r a b h ==> P IN sw_points r a b) /\
  (!P Q. P IN pairing_antifixed_source r a b h /\
         Q IN pairing_antifixed_source r a b h ==>
    sw_add r a b P Q IN pairing_antifixed_source r a b h)
Proof
  strip_tac >> rpt conj_tac >| [
    simp[pairing_antifixed_source_def, sw_points_member,
         sw_on_curve_def, sw_map_point_def, sw_neg_def],
    simp[pairing_antifixed_source_def],
    simp[pairing_antifixed_source_def] >>
    metis_tac[SIMP_RULE std_ss[sw_points_member] pairing_antifixed_add]
  ]
QED

Theorem pairing_antifixed_source_regular:
  ShortWeierstrassCurve (r:'a ring) a b /\ FieldHomo h r r /\
  h a = a /\ h b = b /\ sw_on_curve r a b (ECAffine x y) /\
  h x = x /\ h y = y /\ y <> r.sum.inv y ==>
  !P Q. P IN pairing_antifixed_source r a b h /\
        Q IN pairing_antifixed_source r a b h ==>
    pairing_fraction_regular r (pairing_factor r a b P Q x y)
Proof
  strip_tac >>
  simp[pairing_antifixed_source_def] >>
  metis_tac[SIMP_RULE std_ss[sw_points_member] pairing_antifixed_factor_regular]
QED
