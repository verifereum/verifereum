(* Honest KZG opening completeness for the fixed BLS12-381 setup.
   kzg_bls_selected_setup_scalar proves a unique canonical scalar represents
   the setup point. kzg_bls_math_honest_setup uses the proved mathematical
   pairing bilinearity to give one such scalar working for every scalar-field
   polynomial and canonical evaluation point; kzg_bls_math_honest_verify
   lifts the construction to executable verification. Zero/constant
   polynomials, zero quotient, tau=z and infinity are included. Existence
   of the scalar is not its computation or secrecy, and completeness is
   not a security, soundness or binding theorem. *)

Theory kzgHonestOpening
Ancestors
  bls12381SourceGroups
  kzgScalarActions kzgSetupCorrectness kzgPolynomialCorrectness
  kzgVerificationCorrectness cryptoPairingFunctions
  cryptoPairingBilinearity cryptoPairingNondegeneracy bls12381
  bls12381G1Instance pairingTwistInstances cryptoPairingGroups
  shortWeierstrassGroup fieldInstances namedPrimes
  group monoid field ring polyRing polyWeak

(* Named BLS honest-construction mathematics. Scalar actions and the actual
   independent pairing's bilinearity are proved on the original subgroups.
   The closed existence theorem chooses one canonical selected-setup scalar
   before quantifying over every polynomial and evaluation point; the actual
   executable verifier then accepts these honest constructions.
   No setup-secrecy, computability, binding or acceptance soundness is claimed. *)

(* Restricting the source groups to the named generated subgroups does not
   change the public expression.  Only the generators need membership: all
   source-group inverses here are applied to generators or their powers. *)
Theorem kzg_public_equation_subgroups:
  Subgroup (h1:'a group) g1 /\ Subgroup (h2:'b group) g2 /\
  generator1 IN h1.carrier /\ generator2 IN h2.carrier ==>
  (kzg_public_equation h1 h2 (gt:'c group) math_pairing
     generator1 generator2 setup commitment z y proof <=>
   kzg_public_equation g1 g2 gt math_pairing
     generator1 generator2 setup commitment z y proof)
Proof
  strip_tac >>
  `Group h1 /\ Group h2 /\ h1.op = g1.op /\ h2.op = g2.op`
    by metis_tac[Subgroup_def] >>
  `h1.exp generator1 y IN h1.carrier /\
   h2.exp generator2 z IN h2.carrier` by simp[group_exp_element] >>
  `h1.inv (h1.exp generator1 y) = g1.inv (g1.exp generator1 y)`
    by metis_tac[subgroup_inv, subgroup_exp] >>
  `h2.inv (h2.exp generator2 z) = g2.inv (g2.exp generator2 z)`
    by metis_tac[subgroup_inv, subgroup_exp] >>
  `h2.inv generator2 = g2.inv generator2` by metis_tac[subgroup_inv] >>
  asm_simp_tac std_ss[kzg_public_equation_def]
QED

Theorem kzg_bls_public_equation_subgroups:
  kzg_bls_public_equation gt math_pairing commitment z y proof <=>
  kzg_public_equation bls12381_g1_subgroup bls12381_g2_subgroup gt
    math_pairing bls12381_g1_generator bls12381_g2_generator
    kzg_setup_point commitment z y proof
Proof
  REWRITE_TAC[kzg_bls_public_equation_def] >>
  metis_tac[kzg_public_equation_subgroups,
            bls12381_g1_subgroup_is_subgroup,
            bls12381_g2_subgroup_is_subgroup, bls12381_pairing_witness_subgroups]
QED

Theorem kzg_bls_honest_inputs:
  Poly (GF bls12381_n) f /\ z < bls12381_n /\ tau < bls12381_n ==>
  poly_eval (GF bls12381_n) f z < bls12381_n /\
  kzg_bls_g1_scalar (poly_eval (GF bls12381_n) f tau) IN
    bls12381_g1_subgroup.carrier /\
  kzg_bls_g1_scalar
    (poly_eval (GF bls12381_n)
      (kzg_quotient (GF bls12381_n) f z) tau) IN
    bls12381_g1_subgroup.carrier
Proof
  strip_tac >>
  `Field (GF bls12381_n) /\ Ring (GF bls12381_n)`
    by metis_tac[kzg_bls_scalar_field, field_is_ring] >>
  `Poly (GF bls12381_n) (kzg_quotient (GF bls12381_n) f z)`
    by metis_tac[kzg_quotient_identity, GF_eval] >>
  `poly_eval (GF bls12381_n) f z IN (GF bls12381_n).carrier /\
   poly_eval (GF bls12381_n) f tau IN (GF bls12381_n).carrier /\
   poly_eval (GF bls12381_n)
     (kzg_quotient (GF bls12381_n) f z) tau IN (GF bls12381_n).carrier`
    by metis_tac[poly_eval_element, GF_eval] >>
  metis_tac[GF_eval, ring_carriers, kzg_bls_g1_scalar_homo,
            group_homo_element]
QED

(* C=[f(tau)]G1 and proof=[q(tau)]G1 for the actual polynomial quotient q.
   The conclusion uses the fixed selected setup and full source-group public
   predicate, not an auxiliary scalar-only equation.  Zero/constant f,
   zero evaluations, zero quotient, tau=z and cancellation are all included. *)
Theorem kzg_bls_honest_public_equation:
  kzg_bls_bilinear math_pairing /\
  e0 IN bls12381_pairing_target.carrier /\
  math_pairing bls12381_g2_generator bls12381_g1_generator = e0 /\
  Poly (GF bls12381_n) f /\ z < bls12381_n /\ tau < bls12381_n /\
  kzg_setup_point = kzg_bls_g2_scalar tau ==>
  kzg_bls_public_equation bls12381_pairing_target math_pairing
    (kzg_bls_g1_scalar (poly_eval (GF bls12381_n) f tau))
    z (poly_eval (GF bls12381_n) f z)
    (kzg_bls_g1_scalar
      (poly_eval (GF bls12381_n)
        (kzg_quotient (GF bls12381_n) f z) tau))
Proof
  strip_tac >>
  `kzg_scalar_pairing (GF bls12381_n)
     bls12381_g1_subgroup bls12381_g2_subgroup bls12381_pairing_target
     kzg_bls_g1_scalar kzg_bls_g2_scalar (kzg_bls_target_scalar e0)
     math_pairing` by metis_tac[kzg_bls_scalar_pairing] >>
  REWRITE_TAC[kzg_bls_public_equation_subgroups,
              kzg_public_equation_def] >>
  REWRITE_TAC[GSYM kzg_bls_g1_scalar_subgroup_exp,
              GSYM kzg_bls_g2_scalar_subgroup_exp] >>
  metis_tac[kzg_honest_polynomial_equation,
            kzg_bls_scalar_generators, GF_eval]
QED

Theorem kzg_bls_constant_witness_identity:
  c < bls12381_n /\ z < bls12381_n /\ tau < bls12381_n ==>
  kzg_bls_g1_scalar
    (poly_eval (GF bls12381_n)
      (kzg_quotient (GF bls12381_n)
        (poly_cmult (GF bls12381_n) c (poly_one (GF bls12381_n))) z)
      tau) = ECInfinity
Proof
  strip_tac >>
  `Field (GF bls12381_n) /\ Ring (GF bls12381_n)`
    by metis_tac[kzg_bls_scalar_field, field_is_ring] >>
  `kzg_quotient (GF bls12381_n)
     (poly_cmult (GF bls12381_n) c (poly_one (GF bls12381_n))) z =
     poly_zero (GF bls12381_n)`
    by metis_tac[kzg_quotient_constant, GF_eval] >>
  simp[poly_eval_zero, kzg_bls_g1_scalar_def, group_exp_0,
       bls12381_g1_group_def, sw_group_id, GF_eval]
QED

(* Membership of the selected setup in the named generated G2 subgroup is
   still a visible premise.  The setup's exact prime order alone must not be
   substituted for that subgroup-identification obligation. *)
Theorem kzg_bls_honest_setup_exists:
  kzg_setup_point IN bls12381_g2_subgroup.carrier /\
  kzg_bls_bilinear math_pairing /\
  e0 IN bls12381_pairing_target.carrier /\
  math_pairing bls12381_g2_generator bls12381_g1_generator = e0 ==>
  ?tau. tau < bls12381_n /\ kzg_setup_point = kzg_bls_g2_scalar tau /\
    !f z. Poly (GF bls12381_n) f /\ z < bls12381_n ==>
      kzg_bls_public_equation bls12381_pairing_target math_pairing
        (kzg_bls_g1_scalar (poly_eval (GF bls12381_n) f tau))
        z (poly_eval (GF bls12381_n) f z)
        (kzg_bls_g1_scalar
          (poly_eval (GF bls12381_n)
            (kzg_quotient (GF bls12381_n) f z) tau))
Proof
  strip_tac >> drule kzg_bls_setup_scalar_exists >>
  disch_then (qx_choose_then `tau` strip_assume_tac) >>
  qexists_tac `tau` >> asm_rewrite_tac[] >> rpt strip_tac >>
  metis_tac[kzg_bls_honest_public_equation]
QED

(* The selected setup's named-subgroup membership is now a closed theorem,
   proved using its full twist cardinality and coprime subgroup index.
   The canonical coordinate exists uniquely without any pairing assumption.
   This is not a discrete-log algorithm or a setup-secrecy assertion. *)
Theorem kzg_bls_selected_setup_scalar:
  ?!tau. tau < bls12381_n /\ kzg_setup_point = kzg_bls_g2_scalar tau
Proof
  metis_tac[kzg_bls_setup_scalar, kzg_setup_subgroup_member]
QED

(* Generic bilinear composition helper. The final fixed-model theorem below
   supplies the actual independently proved bilinearity law. One selected
   setup scalar works for every polynomial and evaluation point. *)
Theorem kzg_bls_honest_setup:
  kzg_bls_bilinear math_pairing ==>
  ?tau. tau < bls12381_n /\ kzg_setup_point = kzg_bls_g2_scalar tau /\
    !f z. Poly (GF bls12381_n) f /\ z < bls12381_n ==>
      kzg_bls_public_equation bls12381_pairing_target math_pairing
        (kzg_bls_g1_scalar (poly_eval (GF bls12381_n) f tau))
        z (poly_eval (GF bls12381_n) f z)
        (kzg_bls_g1_scalar
          (poly_eval (GF bls12381_n)
            (kzg_quotient (GF bls12381_n) f z) tau))
Proof
  strip_tac >>
  `math_pairing bls12381_g2_generator bls12381_g1_generator IN
     bls12381_pairing_target.carrier`
    by (fs[kzg_bls_bilinear_def] >>
        metis_tac[group_homo_element, bls12381_pairing_witness_subgroups]) >>
  mp_tac (MATCH_MP kzg_bls_setup_scalar_exists kzg_setup_subgroup_member) >>
  disch_then (qx_choose_then `tau` strip_assume_tac) >>
  qexists_tac `tau` >> asm_rewrite_tac[] >> rpt strip_tac >>
  metis_tac[kzg_bls_honest_public_equation]
QED

(* Fixed-model composition helper, specialized below with the independently
   proved universal source-group homomorphisms. *)
Theorem kzg_bls_math_honest_setup_from_bilinearity:
  kzg_bls_bilinear bls12381_math_pair ==>
  ?tau. tau < bls12381_n /\ kzg_setup_point = kzg_bls_g2_scalar tau /\
    !f z. Poly (GF bls12381_n) f /\ z < bls12381_n ==>
      kzg_bls_math_opening
        (kzg_bls_g1_scalar (poly_eval (GF bls12381_n) f tau))
        z (poly_eval (GF bls12381_n) f z)
        (kzg_bls_g1_scalar
          (poly_eval (GF bls12381_n)
            (kzg_quotient (GF bls12381_n) f z) tau))
Proof
  strip_tac >>
  drule kzg_bls_honest_setup >>
  disch_then (qx_choose_then `tau` strip_assume_tac) >>
  qexists_tac `tau` >> asm_rewrite_tac[] >> rpt strip_tac >>
  simp[kzg_bls_math_opening_def, kzg_bls_opening_def] >>
  metis_tac[kzg_bls_honest_inputs]
QED

Theorem kzg_bls_math_bilinear:
  kzg_bls_bilinear bls12381_math_pair
Proof
  mp_tac bls12381_math_pair_bilinear >>
  REWRITE_TAC[pairing_bilinear_def, kzg_bls_bilinear_def] >>
  metis_tac[]
QED

Theorem kzg_bls_math_honest_setup =
  MATCH_MP kzg_bls_math_honest_setup_from_bilinearity
    kzg_bls_math_bilinear;

(* Full-domain honest completeness, not binding. The same canonical tau
   covers zero/constant polynomials, zero quotient, tau=z and infinity. *)
Theorem kzg_bls_math_honest_verify:
  ?tau. tau < bls12381_n /\ kzg_setup_point = kzg_bls_g2_scalar tau /\
    !f z. Poly (GF bls12381_n) f /\ z < bls12381_n ==>
      verify_kzg_proof
        (g1_mul g1_gen (poly_eval (GF bls12381_n) f tau))
        z (poly_eval (GF bls12381_n) f z)
        (g1_mul g1_gen
          (poly_eval (GF bls12381_n)
            (kzg_quotient (GF bls12381_n) f z) tau))
Proof
  mp_tac kzg_bls_math_honest_setup >>
  disch_then (qx_choose_then `tau` strip_assume_tac) >>
  qexists_tac `tau` >> asm_rewrite_tac[] >> rpt strip_tac >>
  `kzg_bls_math_opening
    (kzg_bls_g1_scalar (poly_eval (GF bls12381_n) f tau))
    z (poly_eval (GF bls12381_n) f z)
    (kzg_bls_g1_scalar
      (poly_eval (GF bls12381_n)
        (kzg_quotient (GF bls12381_n) f z) tau))`
    by metis_tac[] >>
  fs[kzg_bls_math_opening_def, kzg_bls_opening_def,
     kzg_bls_g1_scalar_def] >>
  metis_tac[kzg_verify_math_equation, kzg_generator_g1_mul_rep]
QED
