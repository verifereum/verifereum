(* Recursive numerator/denominator Miller fractions and addition chains.
   pairing_miller_fraction_addition_chain and pairing_miller_fraction_double
   prove evaluated multiplication and doubling recurrences on a closed
   on-curve source with all required factors regular at the affine target.
   No unconditional absence of poles is assumed. *)

Theory cryptoPairingMiller
Ancestors
  cryptoPairingModel cryptoPairingCocycle
  shortWeierstrass shortWeierstrassGroup field ring group
  list arithmetic pred_set

(* Scalar indices are natural numbers; field multiplication below is always
   written explicitly.  No binary loop is introduced as a specification. *)
val _ = temp_overload_on ("+", numSyntax.plus_tm);

Theorem pairing_closed_source_scalar:
  !n. ECInfinity IN src /\ P IN src /\
  (!U V. U IN src /\ V IN src ==>
     sw_add (r:'a ring) a b U V IN src) ==>
  (sw_group r a b).exp P n IN src
Proof
  Induct >> simp[group_exp_0, group_exp_SUC, sw_group_id, sw_group_op] >>
  metis_tac[]
QED

Theorem pairing_closed_source_miller_regular:
  !n. ECInfinity IN src /\ P IN src /\
  (!U V. U IN src /\ V IN src ==>
     sw_add (r:'a ring) a b U V IN src) /\
  (!U V. U IN src /\ V IN src ==>
     pairing_fraction_regular r (pairing_factor r a b U V x y)) ==>
  pairing_miller_regular r a b P n x y
Proof
  rpt strip_tac >> REWRITE_TAC[pairing_miller_regular_factors] >>
  rpt strip_tac >> metis_tac[pairing_closed_source_scalar]
QED

Theorem pairing_closed_source_miller_value:
  Field (r:'a ring) /\ ECInfinity IN src /\ P IN src /\
  (!U V. U IN src /\ V IN src ==> sw_add r a b U V IN src) /\
  (!U V. U IN src /\ V IN src ==>
     pairing_fraction_regular r (pairing_factor r a b U V x y)) ==>
  !n. ?z.
    pairing_fraction_value r (pairing_miller_fraction r a b P n x y) =
      SOME z /\ z IN ring_nonzero r
Proof
  metis_tac[pairing_closed_source_miller_regular,
            pairing_miller_fraction_value_nonzero]
QED

Theorem pairing_fraction_regular_some_nonzero:
  Field (r:'a ring) /\ pairing_fraction_regular r f /\
  pairing_fraction_value r f = SOME z ==>
  z IN ring_nonzero r
Proof
  metis_tac[pairing_fraction_regular_value, optionTheory.SOME_11]
QED

Theorem pairing_miller_fraction_step_value:
  Field (r:'a ring) /\
  pairing_fraction_regular r (pairing_miller_fraction r a b P n x y) /\
  pairing_fraction_regular r
    (pairing_factor r a b ((sw_group r a b).exp P n) P x y) /\
  pairing_fraction_value r (pairing_miller_fraction r a b P n x y) = SOME u /\
  pairing_fraction_value r
    (pairing_factor r a b ((sw_group r a b).exp P n) P x y) = SOME v ==>
  pairing_fraction_value r (pairing_miller_fraction r a b P (SUC n) x y) =
    SOME (r.prod.op u v)
Proof
  REWRITE_TAC[pairing_miller_fraction_def] >>
  metis_tac[pairing_fraction_mul_value]
QED

Theorem pairing_miller_product_reassociate[local]:
  Field (r:'a ring) /\
  EVERY (\z. z IN r.carrier) [u;v;d;c;gn;w] /\
  r.prod.op d c = r.prod.op gn w ==>
  r.prod.op (r.prod.op (r.prod.op u v) d) c =
    r.prod.op (r.prod.op u (r.prod.op v gn)) w
Proof
  simp[EVERY_DEF] >> rpt strip_tac >>
  ASM_SIMP_TAC bool_ss [field_mult_assoc, field_mult_element]
QED

(* The source hypotheses concern a mathematical closed set of curve points.
   Actual regularity is explicit; no implementation subgroup check is assumed.
   The recurrence is the scalar-linear geometric Model recurrence, and the
   cocycle used in its proof is the proved allcase geometric cocycle. *)
Theorem pairing_miller_fraction_addition_chain:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine x y) /\
  ECInfinity IN src /\ P IN src /\
  (!U. U IN src ==> sw_on_curve r a b U) /\
  (!U V. U IN src /\ V IN src ==> sw_add r a b U V IN src) /\
  (!U V. U IN src /\ V IN src ==>
     pairing_fraction_regular r (pairing_factor r a b U V x y)) ==>
  !n m u v w.
  pairing_fraction_value r (pairing_miller_fraction r a b P m x y) = SOME u /\
  pairing_fraction_value r (pairing_miller_fraction r a b P n x y) = SOME v /\
  pairing_fraction_value r
    (pairing_factor r a b ((sw_group r a b).exp P m)
       ((sw_group r a b).exp P n) x y) = SOME w ==>
  pairing_fraction_value r (pairing_miller_fraction r a b P (m + n) x y) =
    SOME (r.prod.op (r.prod.op u v) w)
Proof
  strip_tac >>
  `Field r /\ Group (sw_group r a b) /\
   P IN (sw_group r a b).carrier` by
    metis_tac[ShortWeierstrassCurve_def, short_weierstrass_group,
              sw_group_carrier, sw_points_member] >>
  `!k. (sw_group r a b).exp P k IN src` by
    metis_tac[pairing_closed_source_scalar] >>
  `!k. pairing_miller_regular r a b P k x y` by
    metis_tac[pairing_closed_source_miller_regular] >>
  `!k. pairing_fraction_regular r (pairing_miller_fraction r a b P k x y)` by
    metis_tac[pairing_miller_fraction_regular] >>
  `!k. ?z.
     pairing_fraction_value r (pairing_miller_fraction r a b P k x y) =
       SOME z /\ z IN ring_nonzero r` by
    metis_tac[pairing_miller_fraction_value_nonzero] >>
  `!U V. U IN src /\ V IN src ==> ?z.
     pairing_fraction_value r (pairing_factor r a b U V x y) = SOME z /\
     z IN ring_nonzero r` by
    metis_tac[pairing_fraction_regular_value] >>
  Induct >-
    (rpt gen_tac >> strip_tac >>
     `u IN r.carrier` by
       metis_tac[pairing_fraction_regular_some_nonzero, field_nonzero_eq] >>
     fs[ADD_CLAUSES, pairing_miller_fraction_def, group_exp_0,
        sw_group_id, pairing_factor_infinity, pairing_fraction_unit_value,
        field_mult_rone] >>
     `v = r.prod.id` by
       metis_tac[pairing_fraction_unit_value, optionTheory.SOME_11] >>
     gvs[field_mult_rone]) >>
  rpt gen_tac >> strip_tac >>
  `?v0. pairing_fraction_value r (pairing_miller_fraction r a b P n x y) =
     SOME v0 /\ v0 IN ring_nonzero r` by metis_tac[] >>
  `?cn. pairing_fraction_value r
     (pairing_factor r a b ((sw_group r a b).exp P n) P x y) = SOME cn /\
     cn IN ring_nonzero r` by metis_tac[] >>
  `?cmn. pairing_fraction_value r
     (pairing_factor r a b ((sw_group r a b).exp P (m + n)) P x y) = SOME cmn /\
     cmn IN ring_nonzero r` by metis_tac[] >>
  `?cmix. pairing_fraction_value r
     (pairing_factor r a b ((sw_group r a b).exp P m)
        ((sw_group r a b).exp P n) x y) = SOME cmix /\
     cmix IN ring_nonzero r` by metis_tac[] >>
  `v = r.prod.op v0 cn` by
    metis_tac[pairing_miller_fraction_step_value, optionTheory.SOME_11] >>
  `sw_add r a b ((sw_group r a b).exp P m) ((sw_group r a b).exp P n) =
   (sw_group r a b).exp P (m + n)` by
    metis_tac[group_exp_add, sw_group_op] >>
  `sw_add r a b ((sw_group r a b).exp P n) P =
   (sw_group r a b).exp P (SUC n)` by
    metis_tac[group_exp_suc, sw_group_op] >>
  `r.prod.op cmix cmn = r.prod.op cn w` by
    (MP_TAC (Q.INST
       [`P` |-> `(sw_group r a b).exp P m`,
        `Q` |-> `(sw_group r a b).exp P n`, `U` |-> `P`,
        `z1` |-> `cmix`, `z2` |-> `cmn`, `z3` |-> `cn`, `z4` |-> `w`]
       pairing_factor_cocycle_regular_values) >>
     ASM_SIMP_TAC bool_ss []) >>
  `EVERY (\z. z IN r.carrier) [u;v0;cmix;cmn;cn;w]` by
    (simp[EVERY_DEF] >>
     metis_tac[pairing_fraction_regular_some_nonzero, field_nonzero_eq]) >>
  `pairing_fraction_value r
     (pairing_miller_fraction r a b P (m + n) x y) =
       SOME (r.prod.op (r.prod.op u v0) cmix)` by
    (qpat_x_assum `!m u v w. _`
       (qspecl_then [`m`,`u`,`v0`,`cmix`] MP_TAC) >>
     ASM_REWRITE_TAC[]) >>
  `pairing_fraction_value r
     (pairing_miller_fraction r a b P (m + SUC n) x y) =
       SOME (r.prod.op (r.prod.op (r.prod.op u v0) cmix) cmn)` by
    (simp[ADD_CLAUSES] >> metis_tac[pairing_miller_fraction_step_value]) >>
  ASM_REWRITE_TAC[optionTheory.SOME_11] >>
  MATCH_MP_TAC pairing_miller_product_reassociate >> ASM_REWRITE_TAC[]
QED

Theorem pairing_miller_fraction_double:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine x y) /\
  ECInfinity IN src /\ P IN src /\
  (!U. U IN src ==> sw_on_curve r a b U) /\
  (!U V. U IN src /\ V IN src ==> sw_add r a b U V IN src) /\
  (!U V. U IN src /\ V IN src ==>
     pairing_fraction_regular r (pairing_factor r a b U V x y)) ==>
  !n u w.
  pairing_fraction_value r (pairing_miller_fraction r a b P n x y) = SOME u /\
  pairing_fraction_value r
    (pairing_factor r a b ((sw_group r a b).exp P n)
       ((sw_group r a b).exp P n) x y) = SOME w ==>
  pairing_fraction_value r (pairing_miller_fraction r a b P (n + n) x y) =
    SOME (r.prod.op (r.prod.op u u) w)
Proof
  metis_tac[pairing_miller_fraction_addition_chain]
QED
