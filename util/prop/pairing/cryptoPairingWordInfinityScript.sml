(* Local normalization at infinity for valid finite descriptor words.
   pairing_word_local_normalization clears powers in the local curve chart;
   pairing_word_local_native_fraction_origin_value proves the normalized
   origin fraction is regular with value one. The normalization identities
   require the chart equation and an explicit inverse for its z coordinate. *)

Theory cryptoPairingWordInfinity
Ancestors
  cryptoPairingModel cryptoPairingReciprocity cryptoPairingWords
  cryptoPairingGeometry cryptoPairingWordGeometry
  shortWeierstrass shortWeierstrassGroup field ring ringLib list arithmetic

val _ = Parse.hide "X";

Overload "+"[local] = ``ring_add (r:'a Ring)``
Overload "*"[local] = ``ring_mul (r:'a Ring)``
Overload "**"[local] = ``ring_pow (r:'a Ring)``

(* Finite products of the existing primitive local polynomials.  Neither
   descriptors nor their root lists are deduplicated.  In particular the
   chart exponent counts every occurrence, including repeated roots. *)
Definition pairing_word_local_numerator_def:
  pairing_word_local_numerator (r:'a Ring) a b ds s z =
    pairing_ring_product r
      (MAP (\d. pairing_intersection_local_numerator r a b d s z) ds)
End

Definition pairing_word_local_fraction_def:
  pairing_word_local_fraction (r:'a Ring) a b fn fd s z =
    (pairing_word_local_numerator r a b fn s z,
     pairing_word_local_numerator r a b fd s z)
End

Theorem pairing_ring_power_add:
  !n m. s IN ring_carrier (r:'a Ring) ==>
    s ** (n + m) = s ** n * s ** m
Proof
  Induct >> ASM_SIMP_TAC bool_ss
    [ADD_CLAUSES, ring_pow, RING_MUL_LID, RING_POW, RING_MUL_ASSOC]
QED

Theorem pairing_ring_product_powers:
  !ds. s IN ring_carrier (r:'a Ring) ==>
    pairing_ring_product r (MAP (\d. s ** LENGTH (rs d)) ds) =
    s ** LENGTH (FLAT (MAP rs ds))
Proof
  Induct >> ASM_SIMP_TAC bool_ss
    [MAP, FLAT, LENGTH, LENGTH_APPEND, pairing_ring_product_def,
     ring_pow, pairing_ring_power_add]
QED

(* Product lifting uses the existing multiplication law, rather than a
   hypothesis asserting the desired whole-word chart identity. *)
Theorem pairing_ring_product_normalization:
  s IN ring_carrier (r:'a Ring) /\
  EVERY (\d. v d IN ring_carrier r /\
             s ** LENGTH (rs d) * v d = w d) ds ==>
  s ** LENGTH (FLAT (MAP rs ds)) *
    pairing_ring_product r (MAP v ds) =
  pairing_ring_product r (MAP w ds)
Proof
  rpt strip_tac >>
  `EVERY (\d. s ** LENGTH (rs d) IN ring_carrier r /\
              v d IN ring_carrier r) ds` by
    (fs[EVERY_MEM] >> metis_tac[RING_POW]) >>
  MP_TAC (Q.SPEC `ds`
    (Q.INST [`f` |-> `\d. s ** LENGTH (rs d)`, `g` |-> `v`]
      pairing_ring_product_map_mul)) >>
  ASM_SIMP_TAC bool_ss [pairing_ring_product_powers] >>
  DISCH_THEN (SUBST1_TAC o SYM) >> AP_TERM_TAC >>
  irule MAP_CONG >> fs[EVERY_MEM]
QED

val LOCAL_CARRIER =
  SIMP_RULE bool_ss [EVERY_DEF] pairing_intersection_local_carrier;
val LOCAL_ORIGIN =
  SIMP_RULE bool_ss [EVERY_DEF] pairing_intersection_local_origin;
val LOCAL_NORMALIZATION =
  SIMP_RULE bool_ss [EVERY_DEF] pairing_intersection_local_normalization;

Theorem pairing_word_local_carrier:
  EVERY (\q. q IN ring_carrier r) [a;b;s;z] /\
  pairing_word_valid (r:'a Ring) a b ds ==>
  pairing_word_local_numerator r a b ds s z IN ring_carrier r
Proof
  rw[pairing_word_local_numerator_def, pairing_word_valid_def] >>
  irule pairing_ring_product_map_carrier >> fs[EVERY_MEM] >>
  metis_tac[LOCAL_CARRIER]
QED

Theorem pairing_word_local_origin:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b ds ==>
  pairing_word_local_numerator r a b ds (ring_0 r) (ring_0 r) = ring_1 r
Proof
  rw[pairing_word_local_numerator_def, pairing_word_valid_def] >>
  `MAP (\d. pairing_intersection_local_numerator r a b d
               (ring_0 r) (ring_0 r)) ds =
   MAP (\d. ring_1 r) ds` by
    (irule MAP_CONG >> fs[EVERY_MEM] >> metis_tac[LOCAL_ORIGIN]) >>
  ASM_REWRITE_TAC [pairing_ring_product_units]
QED

Theorem pairing_word_local_normalization:
  EVERY (\q. q IN ring_carrier r) [a;b;s;z;zi] /\
  pairing_word_valid (r:'a Ring) a b ds /\
  z = s ** 3 + a * s * z ** 2 + b * z ** 3 /\
  z * zi = ring_1 r ==>
  s ** LENGTH (pairing_word_roots r ds) *
    pairing_word_value r ds (s * zi,zi) =
  pairing_word_local_numerator r a b ds s z
Proof
  PURE_REWRITE_TAC
    [pairing_word_value_def, pairing_word_roots_def,
     pairing_word_local_numerator_def, EVERY_DEF, pairing_word_valid_def] >>
  BETA_TAC >> rpt strip_tac >>
  irule pairing_ring_product_normalization >> conj_tac >-
   (PURE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >>
    gen_tac >> DISCH_TAC >> rename1 `MEM d ds` >>
    qpat_x_assum `EVERY _ _` MP_TAC >>
    PURE_REWRITE_TAC [EVERY_MEM] >>
    DISCH_THEN (fn th => ASSUME_TAC (UNDISCH (Q.SPEC `d` th))) >>
    conj_tac >-
     (irule pairing_intersection_value_carrier >>
      conj_tac >-
       (irule RING_MUL >> conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
      conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
      qexists_tac `a` >> qexists_tac `b` >> FIRST_ASSUM ACCEPT_TAC) >>
    MATCH_MP_TAC LOCAL_NORMALIZATION >>
    REPEAT CONJ_TAC >> FIRST_ASSUM ACCEPT_TAC) >>
  FIRST_ASSUM ACCEPT_TAC
QED

Theorem pairing_word_local_fraction_origin:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_word_valid (r:'a Ring) a b fn /\
  pairing_word_valid r a b fd ==>
  pairing_word_local_fraction r a b fn fd (ring_0 r) (ring_0 r) =
    (ring_1 r,ring_1 r)
Proof
  simp[pairing_word_local_fraction_def, pairing_word_local_origin]
QED

(* Signed words retain separate numerator and denominator degrees.  This
   certificate is valid even when a finite value is zero; it makes no
   cancellation or affine evaluation claim at the chart origin. *)
Theorem pairing_word_local_fraction_normalization:
  EVERY (\q. q IN ring_carrier r) [a;b;s;z;zi] /\
  pairing_word_valid (r:'a Ring) a b fn /\
  pairing_word_valid r a b fd /\
  z = s ** 3 + a * s * z ** 2 + b * z ** 3 /\
  z * zi = ring_1 r ==>
  (s ** LENGTH (pairing_word_roots r fn) *
     pairing_word_value r fn (s * zi,zi),
   s ** LENGTH (pairing_word_roots r fd) *
     pairing_word_value r fd (s * zi,zi)) =
  pairing_word_local_fraction r a b fn fd s z
Proof
  PURE_REWRITE_TAC [pairing_word_local_fraction_def, pairTheory.PAIR_EQ] >>
  rpt strip_tac >> MATCH_MP_TAC pairing_word_local_normalization >>
  REPEAT CONJ_TAC >> FIRST_ASSUM ACCEPT_TAC
QED

val WORD_NORMALIZATION =
  SIMP_RULE bool_ss [EVERY_DEF] pairing_word_local_normalization;
val WORD_LOCAL_CARRIER =
  SIMP_RULE bool_ss [EVERY_DEF] pairing_word_local_carrier;

Theorem pairing_word_local_fraction_cleared:
  EVERY (\q. q IN ring_carrier r) [a;b;s;z;zi] /\
  pairing_word_valid (r:'a Ring) a b fn /\
  pairing_word_valid r a b fd /\
  z = s ** 3 + a * s * z ** 2 + b * z ** 3 /\
  z * zi = ring_1 r ==>
  (s ** LENGTH (pairing_word_roots r fn) *
     pairing_word_value r fn (s * zi,zi)) *
    pairing_word_local_numerator r a b fd s z =
  (s ** LENGTH (pairing_word_roots r fd) *
     pairing_word_value r fd (s * zi,zi)) *
    pairing_word_local_numerator r a b fn s z
Proof
  PURE_REWRITE_TAC [EVERY_DEF] >> BETA_TAC >> rpt strip_tac >>
  `s ** LENGTH (pairing_word_roots r fn) *
     pairing_word_value r fn (s * zi,zi) =
   pairing_word_local_numerator r a b fn s z` by
    (MATCH_MP_TAC WORD_NORMALIZATION >>
     REPEAT CONJ_TAC >> FIRST_ASSUM ACCEPT_TAC) >>
  `s ** LENGTH (pairing_word_roots r fd) *
     pairing_word_value r fd (s * zi,zi) =
   pairing_word_local_numerator r a b fd s z` by
    (MATCH_MP_TAC WORD_NORMALIZATION >>
     REPEAT CONJ_TAC >> FIRST_ASSUM ACCEPT_TAC) >>
  PURE_REWRITE_TAC
    [ASSUME ``s ** LENGTH (pairing_word_roots (r:'a Ring) fn) *
       pairing_word_value r fn (s * zi,zi) =
       pairing_word_local_numerator r a b fn s z``,
     ASSUME ``s ** LENGTH (pairing_word_roots (r:'a Ring) fd) *
       pairing_word_value r fd (s * zi,zi) =
       pairing_word_local_numerator r a b fd s z``] >>
  irule RING_MUL_SYM >> conj_tac >> MATCH_MP_TAC WORD_LOCAL_CARRIER >>
  REPEAT CONJ_TAC >> FIRST_ASSUM ACCEPT_TAC
QED

(* These equalities connect polynomial origin coefficients to WordGeometry's
   explicit leading-coefficient convention.  The field hypotheses below
   concern the coefficient ratio 1/1, not evaluation of a pole at infinity.
   No general valuation or local-ring calculus is asserted. *)
Theorem pairing_word_local_native_infinity:
  Field (r:'a ring) /\ EVERY (\q. q IN r.carrier) [a;b] /\
  pairing_word_valid (toRing r) a b ds ==>
  pairing_word_local_numerator (toRing r) a b ds r.sum.id r.sum.id =
    pairing_word_native r ds ECInfinity
Proof
  rpt strip_tac >>
  MP_TAC (Q.ISPEC `toRing r`
    (GEN ``r:'a Ring`` pairing_word_local_origin)) >>
  ASM_SIMP_TAC bool_ss
    [MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``),
     pairing_word_native_def]
QED

Theorem pairing_word_local_native_fraction_infinity:
  Field (r:'a ring) /\ EVERY (\q. q IN r.carrier) [a;b] /\
  pairing_word_valid (toRing r) a b fn /\
  pairing_word_valid (toRing r) a b fd ==>
  pairing_word_local_fraction (toRing r) a b fn fd r.sum.id r.sum.id =
    pairing_word_fraction r fn fd ECInfinity
Proof
  simp[pairing_word_local_fraction_def, pairing_word_fraction_native,
       pairing_word_local_native_infinity]
QED

Theorem pairing_word_local_native_fraction_origin_value:
  Field (r:'a ring) /\ EVERY (\q. q IN r.carrier) [a;b] /\
  pairing_word_valid (toRing r) a b fn /\
  pairing_word_valid (toRing r) a b fd ==>
  pairing_fraction_regular r
    (pairing_word_local_fraction (toRing r) a b fn fd r.sum.id r.sum.id) /\
  pairing_fraction_value r
    (pairing_word_local_fraction (toRing r) a b fn fd r.sum.id r.sum.id) =
    SOME r.prod.id /\
  r.prod.op
    (FST (pairing_word_local_fraction (toRing r) a b fn fd
            r.sum.id r.sum.id))
    (Inv r (SND (pairing_word_local_fraction (toRing r) a b fn fd
                   r.sum.id r.sum.id))) = r.prod.id
Proof
  rpt strip_tac >> ASM_SIMP_TAC bool_ss
    [pairing_word_local_native_fraction_infinity, pairing_word_fraction_def,
     pairing_fraction_regular_def, pairing_fraction_unit_value,
     pairTheory.FST, pairTheory.SND, field_one_nonzero, field_inv_one,
     field_mult_lone, field_one_element]
QED

Overload "+"[local] = ``(r:'a ring).sum.op``
Overload "*"[local] = ``(r:'a ring).prod.op``
Overload "**"[local] = ``(r:'a ring).prod.exp``

(* The affine tuple is the actual WordGeometry fraction, with precisely the
   two powers dictated by the actual primitive root multiplicities. *)
Theorem pairing_word_local_native_fraction_normalization:
  Field (r:'a ring) /\ EVERY (\q. q IN r.carrier) [a;b;s;z;zi] /\
  pairing_word_valid (toRing r) a b fn /\
  pairing_word_valid (toRing r) a b fd /\
  z = s ** 3 + a * s * z ** 2 + b * z ** 3 /\
  z * zi = r.prod.id ==>
  (s ** LENGTH (pairing_word_roots (toRing r) fn) *
     FST (pairing_word_fraction r fn fd (ECAffine (s * zi) zi)),
   s ** LENGTH (pairing_word_roots (toRing r) fd) *
     SND (pairing_word_fraction r fn fd (ECAffine (s * zi) zi))) =
  pairing_word_local_fraction (toRing r) a b fn fd s z
Proof
  rpt strip_tac >> PURE_REWRITE_TAC
    [pairing_word_fraction_def, pairTheory.FST, pairTheory.SND] >>
  MATCH_MP_TAC
    (PURE_REWRITE_RULE
      [MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]
      (Q.ISPEC `toRing r`
        (GEN ``r:'a Ring`` pairing_word_local_fraction_normalization))) >>
  REPEAT CONJ_TAC >> FIRST_ASSUM ACCEPT_TAC
QED
