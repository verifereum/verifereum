# Elliptic-curve implementation proofs

All 172 named goals in `/home/ubuntu/veriferium_proof_goals.md` are covered by
the checked theorems below. BN254, P-256, secp256k1 and BLS operations refine
independent mathematical models through their byte APIs, exact EVM contracts
and CALL rules. Both pairings have universal two-source bilinearity,
two-sided nondegeneracy and explicit geometric normalization proofs. KZG
verification agrees with its public equation, with honest-polynomial
completeness through the actual verifier and encoded point-evaluation contract.
Concrete contracts retain their stated domain, scalar, fork, gas and state/
frame premises, not external Miller, model-agreement or bilinearity assumptions.

## Revisions and dependency setup

The proof work is rebased onto `develop` commit
`065ad4d6dd4de8a3a9c82ae1a323de91cd31bff8`. That commit pins HOL to
`5da890e716bb47caff1dd1adb23f074a83dd9ec2`, which includes the merged elliptic
package. No further HOL revision change was necessary for DEP-PIN.

`holexamples.manifest.toml` includes `examples/algebra`. Its standalone
`selftest.sml` files are excluded from the dependency package because their
logical module names collide with Crypto selftests; the algebra library
sources remain available. `util/Holmakefile` supplies native algebra,
Keccak and SHA-2 include paths. The upstream BN254 mixed G2 addition helper
already dispatches equal operands to the existing doubling routine; the
proof branch no longer carries a separate implementation change for this fix.

## Proof organization

Theories are grouped by dependency layer while retaining their theory names
and exported bindings. Public operation and API theorem statements are
unchanged. Helpers for implementation loops removed upstream now refer to
the shared `field_inv_loop` and `exp_mod_step` operations; square-root helpers
follow the upstream secp256k1 exponentiation implementation instead of its
removed Tonelli loop. These migrations preserve the mathematical guarantees
without reintroducing obsolete implementation constants.

Each added proof or regression script starts with a high-level comment naming
its principal results and explaining their mathematical meaning and important
domain restrictions. These headers are navigation aids; the theorem statements
remain the authoritative contracts.

| Location | Responsibility |
| --- | --- |
| `util/` | Executable primitives and shared foundational utilities |
| `util/prop/arithmetic/` | Fields, bytes, extension arithmetic, curve operations and codecs |
| `util/prop/maps/` | SWU, isogenies, effective cofactor clearing and map refinements |
| `util/prop/pairing/` | Geometric algebra, source laws, executable refinements and normalization |
| `util/prop/kzg/` | Polynomial, scalar-action, setup, verification and honest-opening proofs |
| `spec/prop/` | Mathematical precompile decisions, gas and state contracts |
| `prog/vfmProgScript.sml` | Foundational program logic and instruction rules |
| `prog/prop/` | CALL clients and transaction/block frame proofs |

Native include paths follow this dependency order without a parent directory
including a child that already imports it. Small generic pairing theories
remain separate when merging would change qualified theorem names or pull
executable witness dependencies into pure mathematics.

The G2 map refinement uses one field/closure environment and shared scaled
Horner reasoning, with SWU, isogeny and final API proofs grouped together.
Both degree-12 inverses share modular-scaling/inverse-identification and
coprimality-update lemmas. Their distinct executable loop, quotient and fuel
arguments remain curve-specific.

The G1/G2 scalar-stream API proofs directly use the induction principles of
their existing 160/288-byte grammars and accumulator decoders. They establish
wire order, accumulator reversal, element validity and exact chunk counts
without a separate generic parser-equation framework. The byte layer retains
the shared zero-filled byte characterization.

The pairing model keeps its existing `pairing_bls_parameter`; the unused
duplicate signed parameter and its companion statement have been removed.
CALL clients use `precompile_failure_charge_bound` directly, rather than
introducing local aliases for the same inequality.

All seven cryptographic CALL clients use the signature-constrained `vfmCryptoCallLib` module
for kernel theorem specialization. Mathematical witnesses, address/gas/output
instantiations and availability/charge facts remain explicit at each client.
The witness premise is discharged into the exported implication, preserving
the existing caller-state conditions and separation-logic model.

The large group-operation theories expose their representation/closure,
polynomial-chart, complete-operation and scalar-loop stages as cohesive
sections. Scalar accumulator steps reuse the existing binary-exponent facts;
addition/doubling agreement uses named coordinates and existing canonicality
and curve-equation consequences instead of repeating expanded equations.

Loop proofs retain their induction hypotheses explicitly or select the
intended quantified equation. Division and SWU proofs name the roles of
case-split values; KZG quotient evaluation carries its factorization directly;
pairing normalization names cocycle witnesses at their source. These choices
avoid relying on the newest assumption or automatically generated names.
Explicit imports are pruned only when their theories remain in the retained
ancestry and no exported ML identifier requires a direct open.
The BLS G2 and SWU case splits name tuple tails and affine coordinates before
using them; fraction-image multiplication chooses its four witnesses by
their represented operands. New local helper declarations use
`Theorem name[local]`, retaining their original names and non-exported status.

Pairing families share three obligation lemmas in `cryptoExtensionEmbedding`:
`extension_curve_image_closed` inherits source closure from group embeddings;
`extension_scale_frobenius_coordinate` transports coordinate powers through
field inclusions; `extension_finite_field_sixth_power_negate` combines
finite-field exponent reduction with the concrete sixth-power calculation.
Curve-specific scales and Euler certificates remain explicit in the BN/BLS
instances. Native inverse identification reuses `sw_field_prod_inv_eq`.

Six proof blocks instantiate upstream results for modular cancellation
(`ADD_MOD`), full BN254 G1 two-torsion exclusion, G2 inverse-coordinate
equations (`field_mult_rinv_eqn`), ring cancellation, and Frobenius
homomorphism (`ring_char_prime_endo`). Theorem statements and export statuses
are unchanged. Ring subtraction uses `ringTheory.ring_sub_def` explicitly
to distinguish it from the `ringLib` representation bridge.


## Checked theorem-to-goal map

A complete row below denotes only that named goal, not the surrounding curve
family or precompile milestone. All representation and nonzero hypotheses are
part of the exported statements.

| Goal | Checked result | Proof file |
| --- | --- | --- |
| DEP-IMPORT / DEP-BUILD — complete | Algebra/Crypto dependencies are available at the recorded pin. The complete aggregate passes native and primary holbuild replay; fresh-process consumers cover all 115 proof/regression theories and the concrete mathematical contracts. | `holexamples.manifest.toml`, `util/Holmakefile`, `verifereumScript.sml`; commands and observed verification below |
| HOL-PRIME / HOL-FIELD — reused and instantiated | All eight named base/scalar moduli reuse upstream primality; named prime, quadratic and degree-12 fields supply the actual arithmetic targets and embeddings. | Upstream `namedPrimes`, `namedPrimeFields`, `pairingQuadraticFields`, `pairingDegree12Fields`; concrete `bn254_fields`, `r1_moduli_prime`, `k1_moduli_prime`, `bls12381_moduli_prime` |
| HOL-CURVE / HOL-GROUP / HOL-ORDER — reused and instantiated | Independent short-Weierstrass curves, full-group laws and prime generated subgroups underpin the concrete operation refinements, not merely point bounds. | `bn254_curve`, `r1_curve`, `k1_curve`, `r1_generator_order`, `k1_generator_order`, `bn254_g2_subgroup_identity`, `bls12381_g1_subgroup_torsion`, `bls12381_g2_subgroup_torsion`; family proof files below |
| HOL-PROJECTIVE / HOL-CM — reused and instantiated | Strict homogeneous decoding/scaling/uniqueness is used where valid; sentinel wrappers are separate. The secp256k1 beta/lambda action is applied to every represented full-group point. | Upstream `sw_projective_rep_scale`, `sw_projective_rep_unique`, `secp256k1_endo_is_lambda_scalar`; concrete `bn254_rep_scale`, `r1_rep_scale`, `k1_rep_scale`, `k1_beta_rep`, `k1_beta_scalar_rep` |
| HOL-CARD — reused and instantiated | Full cardinalities, not generator orders alone, justify reduction and reverse subgroup implications. | `bn254_g1_cardinality`, `bls12381_g1_full_group_cardinality`, upstream `bn254_g2_cardinality`, `bls12381_g2_full_cardinality`; concrete `bn254_g2_subgroup_identity`, `bls12381_g2_subgroup_torsion` |
| VFM-BOUNDS / VFM-STATE — reused within their limited scope | Existing coordinate/length bounds, frame preservation, return-data bounds and gas monotonicity remain distinct from the new functional and exact-charge proofs. | `util/curvePointBoundScript.sml`: `bn254_add_lt`, `bn254_mul_lt`, `decode_fq_lt`, `g1_add_lt`, `g1_mul_lt`; `vfmSameFrame`, `vfmReturndataBound`, `vfmDecreasesGas` precompile instances |
| REP-POINT / REP-INFINITY / REP-CANON — concrete relations checked | All six coordinate families distinguish finite canonical representatives, wire infinity and normalization. BLS zero-denominator sentinels allow arbitrary unused coordinates; BN G2 still requires canonical pairs. | `bn254_rep_def`, `r1_rep_def`, `k1_rep_def`, `bn254_g2_rep_def`, `bls12381_g1_rep_def`, `bls12381_g2_rep_def`; the infinity and conversion theorems in the corresponding family rows |
| ARITH-SCALAR / ARITH-POWER — implemented helpers checked | P-256/K1 scalar-field multiplication, subtraction and inverses include unreduced hash integers. Shared residue reduction and group scalar laws cover BN/BLS uses without inventing separate scalar-helper families. All actual binary power loops include exponent/base zero. | `r1_nmul_field`, `r1_nsub_field`, `r1_finvN_correct`, `k1_nmul_field`, `k1_nsub_field`, `k1_finvN_correct`, `k1_recovery_scalar_algebra`; `k1_fpow_correct`, `bls12381_fexp_correct`, `bls12381_f2exp_rep`, both `fp12_rep_*_exp_loop` results |
| REP-FP / REP-SCALAR, shared portion | Canonical natural residues, carrier membership, reduction, equality and unique representatives in `GF p`; arbitrary-natural add/multiply reduction. The four families identify their distinct named base/scalar fields with these targets; no eight redundant representation aliases are required. | `util/prop/arithmetic/cryptoFieldScript.sml`: `crypto_field_carrier`, `crypto_field_reduce`, `crypto_field_reduce_eq`, `crypto_field_representative`, `crypto_field_add_reduce`, `crypto_field_mul_reduce`; concrete `bn254_fields`, `r1_field_carrier`, `r1_scalar_carrier`, `k1_field_carrier`, `k1_scalar_carrier`, `bls12381_fields`, `bls12381_scalar_carrier` |
| ARITH-REDUCE, shared portion | Conditional natural subtraction and guarded negation refine the field operations with explicit canonical-input conditions; zero and underflow cases included. | `util/prop/arithmetic/cryptoFieldScript.sml`: `crypto_field_sub`, `crypto_field_neg`, `crypto_residue_sub_add`, `crypto_residue_euclid_step` |
| ARITH-FIELD, BN254 portion | Concrete subtraction/negation refinement and closure; add/multiply identification with the named base field. | `util/prop/arithmetic/bn254FieldCorrectnessScript.sml`: `bn254_fsub_field`, `bn254_fneg_field`; `util/prop/arithmetic/bn254CorrectnessScript.sml`: `bn254_fadd_field`, `bn254_fmul_field` |
| ARITH-EUCLID / ARITH-INVERSE, BN254 portion | Actual recursive coefficient invariant, gcd congruence, canonical result, zero behaviour, and nonzero canonical input inverse correctness. Other concrete families are covered separately. | `util/prop/arithmetic/bn254FieldCorrectnessScript.sml`: `bn254_finv_loop_invariant`, `bn254_finv_gcd`, `bn254_finv_zero`, `bn254_finv_product`, `bn254_finv_correct` |
| BN-PARAMS — complete | Executable constants identified with the upstream BN254 field, order and curve coefficient. | `util/prop/arithmetic/bn254CorrectnessScript.sml`: `bn254_params`, `bn254_fields`, `bn254_curve` |
| BN-G1-REP — complete | Strict upstream homogeneous representation, canonical coordinates, mathematical group membership, and the `(0,0)` wire infinity convention. | `util/prop/arithmetic/bn254CorrectnessScript.sml`: `bn254_rep_def`, `bn254_wire_point_def`, `bn254_rep_member`, `bn254_rep_canonical`, `bn254_rep_infinity`, `bn254_zero_rep` |
| BN-G1-VALID — complete | `validAffine` iff canonical coordinates and membership of the independently interpreted wire point. | `util/prop/arithmetic/bn254CorrectnessScript.sml`: `bn254_valid_affine`, `bn254_valid_affine_pair` |
| BN-G1-CONVERT — complete | `fromAffine` and `toAffine` preserve represented points, including zero, unit and general nonzero Z; normalization roundtrip is projective equivalence, not raw-triple equality. | `util/prop/arithmetic/bn254CorrectnessScript.sml`: `bn254_from_affine_rep`, `bn254_to_affine_rep`, `bn254_to_affine_wire`, `bn254_to_affine_projective_roundtrip` |
| BN-G1-REDUCE — complete | Mathematical scalar reduction for every point of the full G1 group, using its full cardinality, instantiated by executable multiplication. | `util/prop/arithmetic/bn254CorrectnessScript.sml`: `bn254_g1_cardinality`, `bn254_g1_annihilated`, `bn254_g1_scalar_reduce` |
| BN-G1-ADD / BN-G1-DOUBLE — complete | Actual complete formulas implement group addition/doubling and preserve strict representation, including infinity/equal/opposite inputs. Zero-triple outputs are excluded. | `util/prop/arithmetic/bn254GroupCorrectnessScript.sml`: `bn254_add_rep`, `bn254_dbl_rep`, `bn254_add_nonzero_triple` |
| BN-G1-LOOP / BN-G1-MUL — complete | Generalized accumulator invariant and multiplication for every natural scalar and represented full-group point, including reduction and exceptional branches. | `util/prop/arithmetic/bn254GroupCorrectnessScript.sml`: `bn254_mul_loop_rep`, `bn254_mul_loop_zero_rep`, `bn254_mul_rep`, `bn254_mul_nonzero_triple` |
| BN-G1-AFFINE-OPS / BN-ECADD / BN-ECMUL — complete | Total option-valued APIs equal independent mathematical group specifications, with exact rejection and canonical successful results; ECMUL has no scalar-range restriction. | `spec/prop/vfmBn254CorrectnessScript.sml`: `bn254_add_affine_correct`, `bn254_mul_affine_correct`, `ecadd_correct`, `ecmul_correct` |
| BN-G1-BOUNDARIES — complete | Universal identity, opposite, doubling agreement, and zero/one/order/order-plus-one scalar facts for every valid input. | `spec/prop/vfmBn254CorrectnessScript.sml`: `ecadd_right_identity`, `ecadd_opposite`, `ecadd_doubling_agrees`, `ecmul_boundary_scalars` |
| BN-ECADD-EVM / BN-ECMUL-EVM — complete primitive contracts | Independent group result or exact failure for every byte input and available gas budget; right-zero-padding, ignored suffixes, 256-bit scalar, canonical 64-byte output, encoded infinity and exact permitted state changes. CALL composition is separate. | `spec/prop/vfmCryptoGasScript.sml`: `precompile_ecadd_contract`, `precompile_ecmul_contract`, `bn254_ecadd_input_padded`, `bn254_ecmul_input_padded`, `bn254_ecadd_ignored_suffix`, `bn254_ecmul_ignored_suffix`, `bn254_input_word_bound`, `bn254_wire_bytes_length`, `bn254_wire_bytes_infinity` |
| REP-SCALING, BN254/P-256 portions | Nonzero homogeneous rescaling preserves representation; equivalent valid representatives denote the same mathematical point. | `util/prop/arithmetic/bn254CorrectnessScript.sml`: `bn254_rep_scale`, `bn254_reps_equivalent`; `util/prop/arithmetic/secp256r1CorrectnessScript.sml`: `r1_rep_scale`, `r1_reps_equivalent` |
| P256-PARAMS — complete | Constants, generator, coefficient `p-3`, base/scalar primality, curve validity and generator order. | `util/prop/arithmetic/secp256r1CorrectnessScript.sml`: `r1_parameters`, `r1_a_minus_three`, `r1_moduli_prime`, `r1_curve`, `r1_generator_order` |
| P256-VALID — complete | Range/on-curve public-key checks characterize the upstream affine group members. Infinity is not an affine constructor. | `util/prop/arithmetic/secp256r1CorrectnessScript.sml`: `r1_on_curve_correct`, `r1_public_key_valid` |
| P256-INVERSE — complete | Actual base/scalar Euclidean loops, canonical outputs, all-natural gcd congruences, zero cases and named-field inverse refinements. | `util/prop/arithmetic/secp256r1FieldCorrectnessScript.sml`: `r1_finv_gcd`, `r1_finvN_gcd`, `r1_finv_correct`, `r1_finvN_correct` |
| P256-REP — complete | Base/infinity/affine representation, zero test and all-Z conversion/normalization correctness. | `util/prop/arithmetic/secp256r1CorrectnessScript.sml`: `r1_rep_base`, `r1_rep_zero`, `r1_rep_is_zero`, `r1_to_affine_correct`, `r1_to_affine_decode` |
| P256-ADD / P256-MUL — complete | Actual addition/doubling and natural scalar loop preserve strict representation and implement the full upstream group; negation is covered by the representation theory. | `util/prop/arithmetic/secp256r1GroupCorrectnessScript.sml`: `r1_dbl_rep`, `r1_add_rep`, `r1_mul_loop_rep`, `r1_mul_rep`; `util/prop/arithmetic/secp256r1CorrectnessScript.sml`: `r1_rep_neg`, `r1_neg_group` |
| ECDSA-MODEL / P256-VERIFY-SOUND / P256-VERIFY-COMPLETE / P256-REJECTION — complete | Independent group/scalar-field ECDSA predicate and unconditional equivalence with the actual verifier, including range/key/infinity rejection. No low-s restriction. | `util/prop/arithmetic/secp256r1CorrectnessScript.sml`: `p256_ecdsa_verify_def`; `util/prop/arithmetic/secp256r1GroupCorrectnessScript.sml`: `p256verify_correct` and its soundness/completeness/rejection corollaries |
| P256-EVM — complete primitive contract | Exact 160-byte parsing, gas 6900 before validation, encoded 32-byte true result and empty invalid/false result on a fresh frame; general states retain existing return data on finish-only branches. Insufficient gas is unchanged-state failure. | `spec/prop/vfmP256CorrectnessScript.sml`: `p256_wire_valid`, `precompile_p256verify_general_contract`, `precompile_p256verify_contract`, `precompile_p256verify_wrong_length` |
| K1-ROUNDING / K1-SPLIT / K1-SPLIT-BOUNDS — complete | Exact quotient/remainder rounding and tie behaviour; signed GLV reconstruction modulo the named scalar order and both component magnitudes strictly below `2 ** 128`, for all natural input scalars. | `util/prop/arithmetic/secp256k1ScalarCorrectnessScript.sml`: `k1_divNearest_interval`, `k1_divNearest_quotient_remainder`, `k1_endo_signed_components`, `k1_endo_reconstruct`, `k1_endo_component_bounds`, `k1_recoverPoint_scalar_range` |
| K1-PARAMS / K1-REP / K1-NEG — complete | Named parameters/generator, strict homogeneous representation, scaling/canonicality and negation. Nonzero represented ordinates justify raw `fneg y=p-y`; `fneg 0=p` is explicitly distinguished. | `util/prop/arithmetic/secp256k1CorrectnessScript.sml`: `k1_parameters`, `k1_rep_base`, `k1_rep_zero`, `k1_rep_affine`, `k1_rep_scale`, `k1_rep_ordinate_nonzero`, `k1_fneg_zero`, `k1_rep_neg` |
| K1-INVERSE / K1-POWER / K1-SQRT — complete | Actual base/scalar Euclidean loops, square-and-multiply, Legendre/residue characterization and square-root correctness on residues, with zero handled separately. The square-root proof uses the implementation's actual constants, not assumed textbook parameters. | `util/prop/arithmetic/secp256k1FieldCorrectnessScript.sml`: `k1_finv_correct`, `k1_finvN_correct`, `k1_fpow_correct`, `k1_fleg_power`, `k1_fsqrt_square`, `k1_fsqrt_correct` |
| K1-OPS / K1-DUAL-LOOP / K1-ENDO / K1-MUL — complete | Actual RCB formulas, both scalar-loop accumulators for arbitrary natural scalars, the beta/lambda action on the full group, and optimized multiplication for every natural scalar. | `util/prop/arithmetic/secp256k1GroupCorrectnessScript.sml`: `k1_dbl_rep`, `k1_add_rep`, `k1_mul_loop_rep`, `k1_beta_rep`, `k1_beta_scalar_rep`, `k1_mul_rep` |
| K1-RECOVERY-MODEL / K1-RECOVER-POINT / K1-RECOVERY-VERIFY / K1-ECRECOVER / K1-ADDRESS — complete | Independent parity-selected `x=r` recovery, `[r^-1]([s]R-[h]G)`, recovered-key ECDSA, infinity rejection, and the low 160 bits of Keccak over exactly 64 coordinate bytes. | `spec/prop/secp256k1RecoveryCorrectnessScript.sml`: `k1_recovery_point_def`, `k1_recovery_key_def`, `k1_ecdsa_verify_def`, `k1_recoverPoint_correct`, `k1_recovered_key_ecdsa`, `k1_ecrecover_success`, `k1_ecrecover_failure`, `k1_ecrecover_ecdsa`, `k1_point_address` |
| K1-SERIALIZE — complete | Finite represented points serialize as exactly 32-byte big-endian x then y, without a format prefix. Equivalent representatives give identical bytes; infinity is specified separately. | `util/prop/arithmetic/secp256k1CorrectnessScript.sml`: `k1_point_bytes_correct`, `k1_point_bytes_equivalent`, `k1_point_bytes_coordinates`, `k1_point_bytes_infinity` |
| K1-EVM — complete primitive contract | Gas 3000 before validation, 128-byte right-padded/truncated input, ignored suffixes, 32-byte successful address and normal rejection. General finish-only rejection preserves old return data; a fresh frame returns empty bytes. | `spec/prop/vfmEcrecoverCorrectnessScript.sml` |
| BLS-PARAMS — complete | Actual moduli, generators, G1/twist coefficients and the quadratic/degree-12 conventions are identified with the independent named instances. | `bls12381_moduli`, `bls12381_moduli_prime`, `bls12381_fields`, `bls12381_g1_parameters`, `bls12381_g2_parameters`, both `bls12381_g1_generator_rep` / `bls12381_g2_generator_rep`, `fp12_bls12381_modulus` |
| BLS-FP — complete | Named base-field add/multiply/subtract/negate, actual Euclidean inverse and square-and-multiply power loops, with canonical/nonzero hypotheses and zero cases stated explicitly. | `util/prop/arithmetic/bls12381FieldCorrectnessScript.sml`: `bls12381_fadd_field`, `bls12381_fmul_field`, `bls12381_fsub_field`, `bls12381_fneg_field`, `bls12381_finv_correct`, `bls12381_fexp_correct` |
| BLS-G1-REP / BLS-G1-CONVERT — complete | Sentinel-aware homogeneous relation: every `z=0` triple represents infinity, without restrictions on unused X/Y; finite points use the strict upstream relation. Canonical conversion and normalization preserve meaning. | `util/prop/arithmetic/bls12381G1CorrectnessScript.sml`: `bls12381_g1_rep_def`, `bls12381_g1_generator_rep`, `bls12381_g1_is_inf_correct`, `bls12381_g1_from_affine_rep`, `bls12381_g1_to_affine_correct`, `bls12381_g1_normalize_rep` |
| BLS-G1-OPS / BLS-G1-LOOP / BLS-G1-MUL-REDUCED / BLS-G1-MUL-EXACT — complete | Actual full-curve addition/doubling/negation, generalized unreduced loop, and reduced public multiplication. Exact `[k]P` requires `k<r` or `[r]P=O`, not an invented full-curve scalar-reduction law. | `util/prop/arithmetic/bls12381G1CorrectnessScript.sml`: `bls12381_g1_add_rep`, `bls12381_g1_double_rep`, `bls12381_g1_neg_rep`, `bls12381_g1_mul_loop_rep`, `bls12381_g1_mul_reduced_rep`, `bls12381_g1_mul_exact_rep` |
| BLS-G1-SUBGROUP / BLS-SUBGROUP-IDENTITY, G1 portion — complete | Actual unreduced-loop subgroup test iff membership in the named generated subgroup, using the full group cardinality and coprime cofactor. Generic quotient-group torsion argument is shared with the other curves. | `util/prop/arithmetic/bls12381G1CorrectnessScript.sml`: `bls12381_g1_full_group_cardinality`, `bls12381_g1_cofactor_coprime`, `bls12381_g1_subgroup_torsion`, `bls12381_g1_in_subgroup_correct`; `util/prop/arithmetic/cryptoSubgroupScript.sml`: `crypto_coprime_index_torsion_subset` |
| BLS-G1-CODEC / BLS-G1-ADD-API / BLS-G1-MSM — complete | Canonical full-curve point codec; independent total ADD/MSM specifications and actual equality. ADD does not impose subgroup membership. MSM validates every point, including zero-scalar terms, and accepts all 256-bit scalars. | `util/prop/arithmetic/bls12381G1ApiCorrectnessScript.sml`: `bls12381_g1add_correct`, `bls12381_g1msm_correct`; `spec/prop/vfmBlsG1CorrectnessScript.sml`: mathematical primitive contracts and the independent discount-table/gas specification |
| BLS-G2-REP / BLS-G2-CONVERT / BLS-G2-OPS / BLS-G2-LOOP / BLS-G2-MUL — complete | Sentinel-aware full-twist representation; canonical affine conversion, infinity and meaning-preserving normalization; actual negation, addition, doubling and generalized scalar loop. Public multiplication is unreduced and correct for every natural scalar. | `util/prop/arithmetic/bls12381G2CorrectnessScript.sml`: `bls12381_g2_from_affine_rep`, `bls12381_g2_to_affine_correct`, `bls12381_g2_normalize_rep`; `util/prop/arithmetic/bls12381G2GroupCorrectnessScript.sml`: `bls12381_g2_double_rep`, `bls12381_g2_add_rep`, `bls12381_g2_mul_loop_rep`, `bls12381_g2_mul_rep` |
| BLS-G2-CODEC / BLS-G2-SUBGROUP / BLS-G2-MSM / BLS-ADD-API / BLS-MSM-API / BLS-MSM-EVM — complete | Canonical ordered codec, sound and complete named-subgroup test, all-natural MSM, unrestricted 256-bit decoded scalars, total mathematical API equalities and exact primitive gas/state contracts. The reverse subgroup implication uses the genuine full twist cardinality, not an assumption. | `util/prop/arithmetic/bls12381G2GroupCorrectnessScript.sml`: `bls12381_g2_subgroup_torsion`, `bls12381_g2_in_subgroup_correct`; `util/prop/arithmetic/bls12381G2ApiCorrectnessScript.sml`: `bls_g2add_correct`, `bls_g2msm_correct`; `spec/prop/vfmBlsG2CorrectnessScript.sml`: `precompile_bls_g2msm_general_contract` |
| BLS-MSM-DECODE / BLS-MSM-GAS / BLS-ADD-EVM — complete | Ordered 160/288-byte MSM chunks accept all 256-bit scalars; malformed lengths retain floor-based charge. Discounts saturate at 519/524 for counts at least 128. ADD has gas 375/600 and full-curve validation without subgroup checks. | Both `bls12381_decode_g1_scalars_correct` / `bls12381_decode_g2_scalars_correct`; `precompile_bls_g1msm_gas_correct`, `bls_g2_msm_gas_exact`, `g1_msm_discount_correct`, `bls_g2_msm_discount_correct`; `precompile_bls_g1add_general_contract`, `precompile_bls_g2add_general_contract` |
| BN-G2-REP / BN-G2-VALID / BN-G2-CONVERT — complete | Exact quadratic twist, canonical affine wire semantics and projective conversion; mixed affine inputs exclude wire infinity, which is handled separately by public operations. | `util/prop/arithmetic/bn254G2CorrectnessScript.sml`; `util/prop/arithmetic/bn254G2SubgroupScript.sml`: `bn254_g2_subgroup_identity` |
| BN-G2-PARAMS — complete | Actual twist coefficient has the named real/imaginary order and equals `3/(9+i)` with a proved nonzero denominator in the independent quadratic field. | `util/prop/arithmetic/bn254G2CorrectnessScript.sml`: `bn254_g2_coefficient_rep`, `bn254_g2_coefficient_order`, `bn254_g2_coefficient_normalization`, `bn254_g2_coefficient_division` |
| BN-G2-OPS / BN-G2-LOOP / BN-G2-MUL / BN-G2-SUBGROUP — complete | Actual mixed addition/doubling and loop, with a separate infinity execution invariant. Public multiplication preserves the exact piecewise scalar policy; it agrees with `[k]P` on all valid full-twist wire inputs for `k<=n`, including the subgroup-check scalar. | `util/prop/arithmetic/bn254G2GroupCorrectnessScript.sml`: `bn254_g2_dbl6_rep`, `bn254_g2_add6_rep`, `bn254_g2_mulF2_loop_rep`, `bn254_g2_mul_affine_wire`, `bn254_g2_mul_affine_exact`, `bn254_g2_subgroup_check` |
| BN-EMBED / BLS-EMBED — complete | Canonical executable base/quadratic casts and twist-coordinate maps agree with the named degree-12 embeddings: BN uses `i = W^6-9`, BLS uses the inverse-W twist. Actual projective decoding and infinity conventions remain explicit; all-zero tuples are not asserted projectively valid. | `util/prop/pairing/cryptoExtensionEmbeddingScript.sml`: `fp12_rep_bn254_twist_x`, `fp12_rep_bn254_twist_y`, `fp12_rep_bn254_twist_point`, `fp12_rep_bls12381_cast_g1`, `fp12_rep_bls12381_twist`, `fp12_rep_bls12381_twist_projective` |
| BN-FROBENIUS — complete | Every canonical twelve-tuple is mapped by actual p1/p2/p3 helpers to the named field powers; actual conjugation is the sixth Frobenius power. All four affine point-map bridges and zero-sentinel behaviors are proved, including the executable negative-second-Frobenius Miller correction. | `util/prop/pairing/cryptoFrobeniusCorrectnessScript.sml`: `fp12_rep_bn254_frobenius_p1`, `fp12_rep_bn254_frobenius_p2`, `fp12_rep_bn254_frobenius_p3`, `fp12_rep_bn254_conj`, their `_point` theorems, `fp12_rep_bn254_miller_q2_point` |
| REP-FP2 — complete | Canonical `a+b*i` coefficient order, zero/one, injection, and reconstruction of every element of the named BN/BLS quadratic fields. | `util/prop/arithmetic/cryptoQuadraticFieldScript.sml`: `fp2_of_pair_coefficients`, `fp2_rep_reconstruct`, `fp2_rep_bn254_iff`, `fp2_rep_bls12381_iff` |
| ARITH-FP2 / BN-FP2 — complete; BLS-FP2 arithmetic — complete | Actual named-field addition/subtraction/negation, multiplication/squaring/scaling, nonzero inversion/division, BN division by two, and BLS all-natural exponentiation loops. Equality and sign helpers retain the exact coefficient convention. | `util/prop/arithmetic/cryptoQuadraticArithmeticScript.sml`; `util/prop/arithmetic/cryptoQuadraticCorrectnessScript.sml`: `bn254_f2mul_rep`, `bls12381_f2mul_rep`, `bn254_f2inv_rep`, `bls12381_f2inv_rep`, `bn254_f2div_rep`, `bls12381_f2div_rep`, `bn254_f2div2_rep`, `bls12381_f2exp_rep`, `bls12381_f2eq_rep`, `bls12381_f2sgn0_coefficients` |
| REP-FP12 — complete | Ascending twelve-tuple coefficients, canonical named quotient carriers, reconstruction, zero/one, actual auxiliary-list conversion, padding and trailing-zero removal. This is not a degree-12 arithmetic correctness claim. | `util/prop/arithmetic/cryptoDegree12FieldScript.sml`: `fp12_rep_bn254_iff`, `fp12_rep_bls12381_iff`, `fp12_rep_ordered_coefficients`, `fp12_bn254_auxiliary_reconstruct`, `fp12_bls12381_auxiliary_reconstruct`, `fp12_chop_trailing_zeros`, `fp12_bn254_identities`, `fp12_bls12381_identities` |
| ARITH-FP12, additive/list portion — complete | Both executable tuple add/subtract/negate families refine the named quotient fields. BLS normalization/addition/scaling and BN polynomial support, leading-cancellation and degree facts are established. | `util/prop/arithmetic/cryptoDegree12ArithmeticScript.sml`: `fp12_bn_add`, `fp12_bls_add`, `fp12_bn_sub`, `fp12_bls_sub`, `fp12_bn_neg`, `fp12_bls_neg`, `fp12_bls_normalize_asc`, `fp12_bls_list_add`, `fp13_rounded_div_leading`, `fp13_rounded_div_degree` |
| ARITH-FP12, multiplication/power portion — complete | Both actual sparse-modulus multiplication and squaring algorithms refine the named quotient fields. Generalized power-loop invariants preserve the implementations' different argument orders. | `util/prop/arithmetic/cryptoDegree12MultiplicationScript.sml`: `fp12_rep_bn254_mul`, `fp12_rep_bls12381_mul`, `fp12_rep_bn254_sqr`, `fp12_rep_bls12381_sqr`, `fp12_rep_bn254_exp_loop`, `fp12_rep_bls12381_exp_loop` |
| PAIR-GROUPS, target/embedding-degree portion; PAIR-FINAL / BN-PAIR-FINAL / BLS-PAIR-FINAL — complete | Independent finite cyclic order-r target groups, literal final-exponent identification, actual final-exponentiation refinement and exact one tests. Target membership explicitly requires nonzero input. This does not identify either Miller loop with a pairing. | `util/prop/pairing/cryptoPairingGroupsScript.sml`; `util/prop/pairing/cryptoFinalExponentiationScript.sml`: `bn254_final_exponentiation_correct`, `bls12381_final_exponentiation_correct`, both `_target` and both `_is_one` theorems |
| ARITH-FP12 / BN-FP12 / BLS-FP12, inverse/division portion — complete | Actual nonzero inverses and divisions refine the named quotient fields. BN uses its unchanged rounded quotient and 30-fuel EEA: oriented rank starts at 24, decreases, excludes zero termination and bounds extraction below degree 12. BLS uses actual normalized long division and EEA. No truncation or zero-divisor case is hidden. | `util/prop/arithmetic/cryptoDegree12InverseScript.sml`: `bn254_poly12_inv_rep`, `bn254_poly12_div_rep`; `util/prop/arithmetic/cryptoDegree12BlsInverseScript.sml`: `bls12381_poly12_inv_rep`, `bls12381_poly12_div_rep`; `util/prop/arithmetic/cryptoDegree12DivisionScript.sml`: normalized upstream quotient/remainder refinement |
| BLS-FQ-CODEC — complete | Exact success/rejection conditions in the named base-field carrier, both roundtrips and unique canonical wire encoding. | `util/prop/arithmetic/bls12381EncodingCorrectnessScript.sml`: `decode_fq_success`, `decode_fq_rejection`, `decode_encode_fq`, `encode_decode_fq`, `decode_fq_canonical` |
| BLS-FQ2-CODEC — complete | Exact ordered `c0+c1*i` decoding into the named quadratic field, canonical pair roundtrips and field-carrier/byte-encoding equivalence. | `util/prop/arithmetic/bls12381EncodingCorrectnessScript.sml`: `decode_fq2_success`, `decode_encode_fq2`, `encode_decode_fq2`, `decode_fq2_field_success`, `decode_fq2_field_canonical` |
| BLS-COMPRESSED-SQRT / BLS-G1-DECOMPRESS — complete | Exact 48-byte compressed flags, canonical x/sign, infinity encoding, square-root recovery and named-subgroup validation; total rejection and soundness/completeness. The square check is complete on canonical residues, including zero. Compressed lexicographic sign is not map `sgn0`. | `util/prop/arithmetic/bls12381CompressedCorrectnessScript.sml`: `bls_fsqrt_power`, `bls_fsqrt_check_iff`, `bls_compressed_sqrt_correct`, `bls_g1_decompress_correct`, `bls_g1_decompress_sound`, `bls_g1_decompress_reject_iff` |
| MAP-PARAMS / MAP-SQRT-DIV, G1 portions; MAP-SWU-G1 / MAP-ISOGENY-G1 / MAP-EFFECTIVE-G1 / MAP-G1-API — complete | Independent RFC/Ethereum constants and prime-field sign, exceptional SWU branches, rational 11-isogeny including zero denominators, and justified effective clearing on the full relevant curve. The actual byte API equals the independent encoded map specification, with exact rejection. These are field-element maps, not arbitrary-message hash-to-curve. | `util/prop/maps/bls12381MapG1CorrectnessScript.sml`; `util/prop/maps/bls12381MapG1RefinementScript.sml`: `bls12381_map_fp_to_g1_correct`; `spec/prop/vfmBlsMapG1CorrectnessScript.sml` |
| MAP-PARAMS / MAP-SQRT-DIV, G2 portions; MAP-SWU-G2 / MAP-ISOGENY-G2 / MAP-EFFECTIVE-G2 / MAP-G2-API — complete | Every canonical Fp2 input, including exceptional square/eta branches, refines the independent SWU point. The rational 3-isogeny has unconditional auxiliary-curve preservation and exact infinity/kernel behavior. Literal effective clearing uses actual unreduced all-natural multiplication and lands in the named subgroup. The public API equals the independent 128-byte ordered `c0` then `c1` specification and exact 256-byte encoding. | `util/prop/maps/bls12381MapG2CorrectnessScript.sml`; `util/prop/maps/bls12381MapG2RefinementScript.sml`: `bls12381_sswu_g2_rep`, `bls12381_map_g2_swu_total`, `bls12381_iso_map_g2_rep`, `bls12381_map_fp2_to_g2_correct`, `bls12381_map_fp2_to_g2_rejection`, `bls12381_map_fp2_to_g2_canonical` |
| BYTES-CORE, shared portion | Big-endian bounds, value-preserving left padding, fixed-width uniqueness/roundtrips, right-padded prefix/slice semantics, ignored suffixes and the 256-bit word interface. Byte injectivity explicitly requires `word8 list`. | `util/prop/arithmetic/cryptoBytesScript.sml`: `padded_be_bytes_decode_encode`, `num_of_be_bytes_injective`, `take_pad_0_append_suffix`, `EL_take_pad_0`, `take_pad_0_slice`, `word256_of_be_bytes` |
| EVM-GAS / EVM-FAILURE, ECADD/ECMUL portion | Exact 150/6000 charge and threshold, successful bytes and permitted state changes; insufficient gas fails unchanged, while invalid points fail after charging. Termination constructors are explicit in the total contracts. Full CALL composition remains separate. | `spec/prop/vfmCryptoGasScript.sml`: `precompile_ecadd_contract`, `precompile_ecmul_contract`, `precompile_ecadd_insufficient_gas`, `precompile_ecmul_insufficient_gas` |
| HASH-KECCAK / HASH-SHA256 / KZG-HASH — complete interfaces | Imported Keccak bit/word equivalence, SHA-256 byte/bit interface, fixed-width hash projections, address suffix, and version byte followed by the original commitment's SHA-256 suffix. No collision-resistance claim. | `util/prop/arithmetic/cryptoHashInterfaceScript.sml`: `keccak_xy_address_interface`, `kzg_versioned_hash_interface`; `spec/prop/vfmKzgHashCorrectnessScript.sml` |
| EVM-FORK-DISPATCH / EVM-CALL, BN/P256/K1 portions — complete | Exact current-fork selection and mathematical client rules, including normal empty P256/recovery rejection versus exceptional insufficient-gas failure, forwarding/refund, memory copy and value rollback. Entry/frame/delegation conditions remain explicit. | `spec/prop/vfmCryptoDispatchScript.sml`; `prog/prop/vfmCryptoCallScript.sml`: `SPEC_Call_ecadd_points`, `SPEC_Call_ecmul_points`, failure rules; `prog/prop/vfmP256CallScript.sml`; `prog/prop/vfmEcrecoverCallScript.sml` |
| KZG-SETUP / KZG-HONEST-PROOFS — complete | Exact public source/sign, named subgroup membership, nonidentity and prime order; one canonical selected-setup scalar is chosen before all polynomials and admissible evaluation points. Honest commitments and quotient witnesses satisfy the fixed equation and actual verifier, including zero/constant polynomials, zero quotient, `tau=z` and infinity. Supplied honest compressed encodings yield exact paid point-evaluation success. This is completeness, not binding or setup secrecy. | `util/prop/kzg/kzgSetupCorrectnessScript.sml`: `kzg_setup_subgroup_member`; `util/prop/kzg/kzgHonestOpeningScript.sml`: `kzg_bls_selected_setup_scalar`, `kzg_bls_math_bilinear`, `kzg_bls_math_honest_setup`, `kzg_bls_math_honest_verify`; `vfmKzgCorrectness.kzg_point_eval_math_honest_setup`; `util/prop/kzg/kzgPolynomialCorrectnessScript.sml` |
| EVM-CONTRACT — complete reusable schema for the checked primitives | Independent mathematical charge/decision contract distinguishes normal finish without a new buffer, explicit bytes, exceptional rejection and unchanged insufficient-gas failure. BN/P256/K1/BLS arithmetic, verification and recovery operations, plus fixed-model BLS pairing, instantiate it; untouched state is framed explicitly. KZG's pre-charge length failure is kept separate. | `spec/prop/vfmCryptoContractScript.sml`: `crypto_precompile_contract_def`, `crypto_contract_state_frame`, `crypto_contract_insufficient_gas`, `crypto_contract_output`, `crypto_contract_finish_without_output`, `crypto_contract_rejected`; `vfmBlsPairingCorrectness.bls_pairing_crypto_contract` |
| MAP-EVM / EVM-CALL-COMPOSITION / EVM-VERIFICATION-INTERFACE, BLS arithmetic/MSM and both field maps — complete | Four ADD/MSM operations and both field maps have independent mathematical step and program rules, including point/list-facing forms, dynamic discount gas, canonical output, forwarded-gas consumption and rollback on failure. Mapping costs are exactly 5500 and 23800, with current-fork dispatch at `0x10` and `0x11`. | `prog/prop/vfmBlsCallScript.sml`; `prog/prop/vfmBlsMapCallScript.sml`; `spec/prop/vfmBlsMapG2CorrectnessScript.sml` |
| BN-PAIR-DECODE / BN-PAIR-ACCUMULATOR / BN-PAIR-API / BN-PAIR-EVM — complete | Independent EIP-197 imaginary-first chunks, full G1 and canonical G2 subgroup admissibility, all-length ordered decoding, exact rejection, empty product and infinity behavior. The final-image accumulator, Boolean result and exact gas/state contract now use the fixed independent geometric model with no external Miller/refinement premises. | `spec/prop/vfmBn254PairingCorrectnessScript.sml`: `bn254_pairing_raw_miller_refinement`, `bn254_pairing_callback`, `bn254_pairing_accumulator_correct`, `bn254_pairing_correct`, `precompile_ecpairing_math_contract`, `bn254_pairing_spec_reject_iff` |
| BN-PAIR-LINES / BN-PAIR-LOOP / BN-PAIR-CORRECT — complete | Actual line/point branches, the complete binary field accumulator and both Frobenius corrections refine the independent scalar-linear optimal-Ate model. Public hypotheses are only canonical valid G1/G2 wire points and named G2 subgroup membership; all pole/regularity/domain premises are discharged, including infinity. | `util/prop/pairing/bn254PairingCorrectnessScript.sml`: `bn254_pairing_miller_iter_value`, `bn254_pairing_miller_corrections_optimal`, `bn254_pairing_miller_loop_refines`, `bn254_pairing_miller_math_pair`, `bn254_pairing_rep`, `bn254_pairing_is_one` |
| BN pairing EVM-CALL-COMPOSITION / EVM-VERIFICATION-INTERFACE — complete | Closed byte and decoded-point client rules use the fixed independent specification with no accumulator/Miller/model-agreement premises. Encoded false is normal success with caller flag one; rejection rules retain exact rollback, return-data clearing and gas burn. | `prog/prop/vfmPairingCallScript.sml`: `witness_precompile_bn254_pairing`, `SPEC_Call_bn254_pairing`, `SPEC_Call_bn254_pairing_points`, `SPEC_Call_bn254_pairing_failure` |
| KZG-EVM / KZG-CALL — complete | Length other than 192 fails with `KZGProofError` before charging; otherwise gas 50000 precedes hash/scalar/point/proof validation. Fixed mathematical success/rejection contracts and CALL rules have no Miller-image or verifier-agreement premise. They distinguish `KZGProofError` from insufficient gas and establish exact 64-byte success output, rollback, empty caller return data and forwarded-gas burn on failure. | `spec/prop/vfmKzgCorrectnessScript.sml`: `precompile_point_eval_math_contract`, `dispatch_point_eval_math_contract`; `prog/prop/vfmKzgCallScript.sml`: `SPEC_Call_kzg`, `SPEC_Call_kzg_rejected`, `SPEC_Call_kzg_invalid_cases`, `SPEC_Call_kzg_wrong_length`, `SPEC_Call_kzg_outofgas`; `tests/cryptoKzgBoundaryScript.sml` |
| PAIR-FUNCTIONS / PAIR-MODEL / PAIR-MILLER / PAIR-EXCEPTIONS — complete | Independent canonical geometric line/fraction models, scalar-linear Miller words, multiplicity-preserving completed-divisor coefficients and infinity normalization are established. Both models are defined and nonzero on every named source-group pair. Frobenius scalar actions and correction-word annihilation discharge denominator, pole, sign and cross-regularity conditions; actual cleared reciprocity establishes the source laws without a divisor-zero-implies-constant assumption. Exact fixed normalization is identified below. | `cryptoPairingFunctions.bls12381_math_pair_geometric`, `bn254PairingFunctions.bn254_math_pair_geometric`; both `PairingEndomorphism` theories; `cryptoPairingLiftModel`; `cryptoPairingMillerGeometry`; `cryptoPairingWordGeometry.pairing_word_source_addition_cleared`; both `PairingSecondSource` theories |
| Geometric root support and infinity normalization — checked auxiliary machinery | Actual line/vertical intersection multisets retain repeated roots. Their canonical scalar-linear Miller words have the exact completed-divisor coefficients, closed-source support and actual geometric values. Factors are regular outside an add/neg-closed source. Products of actual primitive local numerators have leading coefficient one at infinity, matching the explicit word convention. No general valuation or principal-divisor axiom is assumed. | `cryptoPairingGeometry.pairing_factor_intersections_boundary`; `cryptoPairingMillerGeometry.pairing_miller_word_divisor`, `pairing_miller_word_regular_outside`, `pairing_miller_word_geometric`; `cryptoPairingWordInfinity.pairing_word_local_native_fraction_infinity` |
| BLS-PAIR-DECODE / BLS-PAIR-API / BLS-PAIR-EVM — complete | Independent ordered G1-first 384-byte chunks, Fp2 `c0,c1`, canonical/subgroup rejection, empty-input rejection and exact paid/insufficient-gas state contracts. The fixed independent product, reusable schema and byte/decoded-point CALL clients retain no Miller/model-agreement premise. Encoded false is successful with caller flag one; exceptional rejection burns forwarded gas and rolls back value effects. | `util/prop/pairing/bls12381PairingApiCorrectnessScript.sml`: `bls12381_pairing_miller_refinement_correct`, `bls12381_pairing_correct`, `bls12381_pairing_spec_reject_iff`; `spec/prop/vfmBlsPairingCorrectnessScript.sml`: `precompile_bls_pairing_math_contract`, `bls_pairing_crypto_contract`; `prog/prop/vfmPairingCallScript.sml`: `SPEC_Call_bls_pairing`, `SPEC_Call_bls_pairing_points` |
| BLS-PAIR-LINES / BLS-PAIR-ENCODING / BLS-PAIR-LOOP / BLS-PAIR-CORRECT / BLS-PAIR-BATCH — complete | Actual binary point updates, numerator/denominator accumulators, quotient and final exponentiation refine the independent scalar-linear geometric model for every represented named-subgroup pair, including arbitrary unused infinity coordinates. No canonical-only, visited-state, regularity or model-agreement premise remains. Raw `LIST_REL` batches refine the fixed product, not just decoder-selected points. | `util/prop/pairing/bls12381PairingCorrectnessScript.sml`: `bls12381_pairing_miller_loop_image`, `bls12381_pairing_rep`, `bls12381_pairing_is_one`; `util/prop/pairing/bls12381PairingApiCorrectnessScript.sml`: `bls12381_multi_miller_points`, `bls12381_multi_pairing_rep`, `bls12381_multi_pairing_is_one` |
| PAIR-BATCH — complete | Nonzero target arithmetic and multiplicative final exponentiation prove the single-exponent product law; the BN accumulator and BLS raw batch loops are connected to the fixed independent products. | `util/prop/pairing/cryptoPairingGroupsScript.sml`, `util/prop/pairing/cryptoFinalExponentiationScript.sml`; `vfmBn254PairingCorrectness.bn254_pairing_accumulator_correct`; `bls12381PairingApiCorrectness.bls12381_multi_pairing_rep` |
| KZG-SPEC / KZG-GROUP-EXPRESSION — checked | The fixed independent G2-first equation uses `C-[y]G1`, negative G2, proof, and setup-minus-`[z]G2`; actual group expressions cover zero scalars and cancellation. | `kzg_bls_math_opening_def`, `kzg_verifier_fixed_group_arguments`, `kzg_verifier_subgroup_arguments` in `util/prop/kzg/kzgVerificationCorrectnessScript.sml` |
| KZG-DECODE / KZG-VERSIONED-HASH / KZG-VERIFY / KZG-POINT-EVAL / KZG-ERRORS — complete | Compression, subgroup/scalar preconditions and original-commitment-byte hashing are connected to the fixed public equation. The actual verifier's constructed projective representatives are covered by the universal BLS image theorem, including cancellation to infinity. Mathematical acceptance and false-equation rejection retain no external refinement premise. | `kzgVerificationCorrectness.kzg_bls_miller_image_refinement_proved`, `kzg_verify_math_equation`; `vfmKzgCorrectness.kzg_bls_math_encoded_opening_correct`, `kzg_point_eval_math_valid_correct`, `precompile_point_eval_math_contract`; `kzg_versioned_hash_interface` |
| PAIR-BILINEAR — complete | Both independent mathematical models are whole-group homomorphisms in each original source argument, using full BN G1 and the designated BLS H1. Additivity and natural-scalar laws include infinity and retain no extra eigenvalue, pole, reciprocity or implementation-refinement premise. | `util/prop/pairing/cryptoPairingBilinearityScript.sml`: `bls12381_math_pair_bilinear`, `bn254_math_pair_bilinear`; both `PairingFirstSource` theories; `bls12381PairingSecondSource.bls12381_math_pair_h1_additive`, `bls12381_math_pair_h1_homo`, `bls12381_math_pair_h1_scalar`; corresponding BN `_h1_homo`, `_h1_add`, `_h1_scalar` |
| PAIR-NONDEGENERATE — complete | Prime source cardinalities and both universal homomorphism laws turn the actual independent-model nonidentity witnesses into universal two-sided nondegeneracy: every nonidentity source point has a partner with nonidentity pairing. The full BN G1 domain is retained. The generator computations are witnesses, not extrapolated universal proofs. | `util/prop/pairing/cryptoPairingNondegeneracyInstancesScript.sml`: `bn254_math_pair_nondegenerate`, `bls12381_math_pair_nondegenerate`; `cryptoPairingNondegeneracy.pairing_prime_nondegenerate`; `cryptoPairingWitness` |
| BLS signed-parameter normalization — checked | The genuine negative Miller fraction and inverse lift for `x = -15132376222941642752` give signed Ate equal to the inverse of the independently specified positive-word pairing on every original source-group pair. Regularity, nonzero target membership and both infinity cases are explicit. The executable positive-word refinement is closed separately above. | `util/prop/pairing/cryptoPairingSignedMillerScript.sml`: `bls12381_signed_ate_reciprocal`, `bls12381_signed_miller_regular`, `bls12381_signed_ate_cancellation` |
| Fixed geometric normalization — complete | The named models equal the normalized monic-y r-Miller evaluations raised to explicit certified curve-specific powers; inverse-power identities identify the reverse direction. BLS signed Ate is the inverse positive normalization. All original source pairs, including infinity and full BN G1, are covered. Injective `12*p^11`-power recovery gives uniqueness of the target value, not of an exponent for an individual input. No classical Tate quotient descent is claimed. | `util/prop/pairing/cryptoPairingTateScript.sml`; `util/prop/pairing/cryptoPairingNormalizationScript.sml`: `bls12381_positive_tate_normalization`, `bn254_optimal_tate_normalization`, both `_tate_normalization_inverse`, `bls12381_signed_tate_normalization` |

## Verification

Observed with Poly/ML 5.9.2, ARM64, and the HOL revision above:

- The declared HOL toolchain built successfully using holbuild 0.14.77.
- Primary holbuild 0.15.41 replay and fresh artifact checks also passed
  `bn254TwistCardinalityTheory`, `bls12381TwistCardinalityTheory` and
  `pairingTwistMorphismsTheory`. Their full-cardinality results are proved
  prerequisites, not assumptions retained in the subgroup/API contracts.
- Primary holbuild replay also passed the full G2 map, its primitive contract,
  both-map CALL theory, extension embeddings and all actual BN Frobenius/
  conjugation bridges. Native and primary replay passed the closed BLS raw
  pairing, byte API, EVM and CALL graph and the fixed-model KZG verifier,
  point-evaluation and CALL graph. Honest-polynomial completeness is closed
  using the genuine independent bilinearity theorem, through actual verifier
  acceptance and the supplied-encoding point-evaluation state contract.
- Native HOL replay passed for the checked results in the theorem map.
  Primary holbuild 0.15.41 replay and fresh checks passed for the foundational
  field, conversion, quadratic-additive, byte/codec and boundary theories with
  an explicit 30-second tactic allowance and optional theory-module cache
  writes disabled. Additional primary-harness build/check runs passed for the
  BN/P256/K1 CALL roots, K1 GLV/recovery, BLS G1 API, degree-12 multiplication
  and final exponentiation, both complete polynomial inverses/divisions,
  G1 mapping and degree-12 boundary cases. Advanced replay used an explicit
  3600-second tactic allowance; no proof step was skipped. The stable-source
  snapshot for parallel replay avoided the upstream build's per-project lock.
- Subsequent primary replay/check passed the complete BN Miller/correction
  refinement, fixed mathematical EIP-197 contract and closed CALL clients.
  A fresh consumer derived the total fixed-spec byte equation, exact EVM and
  CALL contracts and a genuine BN independent-model nonidentity witness,
  printing `FRESH_BN_CLOSED_CONSUMER_OK`.
- `tests/cryptoBoundaryScript.sml` evaluated actual executable APIs inside HOL:
  byte endianness/right-padding/truncation, BLS zero/max/noncanonical field
  elements, wrong lengths, coefficient order, BN254 infinity/inverses,
  off-curve/noncanonical coordinates, and zero/one/order/order-plus-one scalars.
  These are regressions, not universal arithmetic correctness proofs.
- `tests/cryptoPrecompileBoundaryScript.sml` checked actual empty-input ECADD
  and ECMUL execution at gas budgets 149/150 and 5999/6000, including exact
  termination constructors, charges and the 64-byte infinity result.
- `tests/cryptoP256BoundaryScript.sml` checked actual valid and high-s
  signatures, scalar/key/false-signature rejection, 159/161-byte inputs,
  gas 6899/6900 and exact results.
- `tests/cryptoK1BoundaryScript.sml` checked actual secret-one recovery,
  high-s/parity equivalence, infinity/nonresidue rejection, invalid v/scalars,
  2999/3000 gas, suffix handling, partial-word padding and old return data.
- `tests/cryptoBlsCompressedBoundaryScript.sml` checked both generator signs,
  canonical infinity, malformed flags/lengths, x=p and wrong-subgroup rejection.
- `tests/cryptoBlsApiBoundaryScript.sml` checked both groups' full-curve ADD
  versus subgroup-checked MSM, zero-scalar validation, order-plus-one scalars,
  cancellation, infinity, malformed/noncanonical input and exact ADD gas
  thresholds 374/375 and 599/600.
- `tests/cryptoBn254G2BoundaryScript.sml` exposed a reachable equal-input
  mixed-addition error using a valid full-twist point and scalar 22699.
  The intended nonidentity result failed before the repair and passed after
  it; equal/opposite/infinity and zero/one boundaries also passed. The
  regression is retained alongside the universal full-twist refinement.
- `tests/cryptoDegree12BoundaryScript.sml` checked actual BN inversion of
  `1+W` against the independently derived remainder-65 inverse and its product
  identity, both sparse-modulus `W^12` reductions, and BLS inverses of `W`
  and `1+W`. These exercise long EEA execution, coefficient positions and
  safe final extraction rather than only zero/one identities.
- `tests/cryptoBlsMapBoundaryScript.sml` checked the unchanged published
  [G1](https://raw.githubusercontent.com/ethereum/EIPs/66cf1f2ba4455873a82a59798baa28684d957528/assets/eip-2537/map_fp_to_G1_bls.json)
  and [G2](https://raw.githubusercontent.com/ethereum/EIPs/66cf1f2ba4455873a82a59798baa28684d957528/assets/eip-2537/map_fp2_to_G2_bls.json)
  field-element vectors: exact 128/256-byte outputs, input-width rejection,
  both quadratic coefficient bounds, nonzero high padding, gas thresholds
  5499/5500 and 23799/23800, and charge-before-invalid-input behavior.
  Proof evaluation uses explicit `word8` inputs/outputs and word-dimension
  normalization; no implementation or specification changed for the vectors.
  This runtime G2 conformance case is not a universal G2 mapping proof.
- `tests/cryptoKzgBoundaryScript.sml` checked a valid infinity opening and
  an actually false opening, gas 49999/50000, 191/193-byte pre-charge failure,
  charged hash/scalar/flag/subgroup/proof rejection, exact 64-byte success
  output and preservation of old return data on failure.
- A fresh standalone runtime smoke checked the pinned EIP-2537 nonidentity
  pairing vector (encoded false) and the two-pair inverse cancellation vector
  (encoded true), byte-for-byte. This is conformance evidence, not a universal
  bilinearity or nondegeneracy proof.
- `tests/cryptoPairingBoundaryScript.sml` passed the published false and
  cancellation vectors, infinity, empty/malformed/noncanonical/subgroup
  rejection, gas 70299/70300 and 102899/102900, and paid invalid-input charge.
  BN cases cover empty/infinity gas 44999/45000 and 78999/79000, plus the
  floor-based charge and exceptional rejection of 191/193-byte inputs.
- A fresh HOL process loaded 115 coherent built proof/regression theories and
  checked every exported entry for empty hypotheses, only standard
  `DISK_THM` loading tags, no axioms beyond the initial Boolean foundation,
  and no newly declared axioms. The concrete `(1,2)` BN254 client derived
  the zero/one/order/order-plus-one ECMUL equations. Both unconditional map
  refinements derived the published vectors' independent mathematical
  specification equations. A genuinely polymorphic cocycle-word theorem was
  also instantiated with the actual BLS G2 point group, GT and Frobenius
  endomorphism using typed variable substitution, with the generic map
  parameter eliminated. Fixed BN/BLS byte, EVM and CALL contracts, raw BLS
  batches and both independent-model nonidentity witnesses were derived.
  Exact consumers checked both universal bilinearity predicates, two-sided
  nondegeneracy conclusions, and all five forward/reverse/signed normalization
  identities with their original source domains. KZG consumers checked the
  fixed public equation, encoded opening, validity, EVM and CALL contracts,
  plus one setup scalar before all polynomials/evaluation points and an
  actual-verifier specialization at `tau=z`. No external refinement or
  bilinearity premise remains. It printed
  `FRESH_CRYPTO_CONSUMER_OK theories=115` in 12.43 seconds.
  This is a theorem provenance/assumption audit, not a kernel audit.

The complete native aggregate passed with the freshly built pinned HOL installation:

```sh
# In the repository root
HOL=/home/ubuntu/verifereum/.cache-holbuild/hol-toolchains/35942a809125bbbc5f92e36a8929e7e26cafdc887d57ed1d657fe8c9699950d6/hol
"$HOL/bin/Holmake" --nolmbc --no-project --rebuild=cachekey \
  --heap-size=1536 -j1 verifereumTheory.uo
```

The complete aggregate also passed primary replay and checks using
holbuild 0.15.41:

```sh
HOLBUILD=/tmp/verifereum-proof-holbuild/bin/holbuild
CACHE=/home/ubuntu/verifereum/.cache-holbuild
"$HOLBUILD" --cache-dir "$CACHE" -j1 --max-heap 1536 \
  build --skip-checkpoints --tactic-timeout 3600 verifereumTheory
"$HOLBUILD" --cache-dir "$CACHE" -j1 --max-heap 1536 check \
  bls12381MapG2RefinementTheory cryptoDegree12BlsInverseTheory \
  cryptoDegree12InverseTheory vfmProgCallTheory vfmPairingCallTheory \
  vfmKzgCallTheory verifereumTheory
```

Native dependent replay uses `--rebuild=cachekey` when an ancestor theory
changes. After the directory reorganization, cached native dependencies still
referenced the old source locations. Obsolete moved-theory artifacts in
`util/.hol/objs` and `prog/.hol/objs`, together with the project's generated
`.hol/make-deps` caches, were removed before the successful aggregate replay.
Theory UID checks remained enabled.

The reorganization was also checked in a fresh pinned HOL process across
146 affected and aggregate-imported theories. Canonical serialization of the
fully typed statements, kernel hypotheses and axiom tags preserved all 4,915
original exported results exactly: no removed or changed results. The only
additions were `cryptoDegree12BlsInverse.bls_inverse_coprime_update` and
`cryptoDegree12BlsInverse.bls_inverse_modular_scale`, giving 4,917 results.
Every result had empty kernel hypotheses and axiom tags; the encoder rejected
oracle tags other than the normal `DISK_THM` loading tag. This checks exported
theorem preservation and provenance, not the soundness of the HOL kernel.

The subsequent shared-proof pass replayed the complete native aggregate at
the same HOL pin. A fresh-process comparison covered 183 project theories
and preserved all 11,667 original exported results: identical fully typed
conclusions, kernel hypotheses and axiom tags, with no nonstandard oracle
tags. Its only additions were `cryptoBytes.fixed_width_stream_acc_refinement`,
`cryptoBytes.fixed_width_stream_valid`, `cryptoBytes.num_of_be_bytes_eq_zero`
and `vfmCryptoCall.precompile_failure_charge_bound`.

Fresh concrete consumers also proved G1/G2 scalar-stream ordering with a
nonempty initial accumulator and distinct scalar values, and rejection of
trailing incomplete chunks, both before and after the shared-proof changes.
The existing crypto boundary theories replayed with the aggregate. This pass
did not rerun primary holbuild or the full EEST suite. Pre-existing suspended
framework obligations, including transaction/account and generic CALL frame
obligations, remain; aggregate success does not claim their full discharge.

The arithmetic, pairing, proof-robustness and import cleanup also passed the
complete native aggregate at the same pin. Fresh-process comparison across
183 project theories preserved all 11,671 preceding exported results exactly,
including their fully typed conclusions, hypotheses and axiom tags. Only the
three shared embedding lemmas described above were added. The cleanup removed
109 redundant explicit ancestor opens and nine redundant theory reopens;
their retained transitive ancestry still supplies the required load closure.

Before/after fresh consumers derived the concrete BN254 `(1,2)` scalar
contracts at zero, one, the group order and order-plus-one; checked G1/G2
stream ordering/truncated-chunk rejection; and evaluated the published BLS
false/cancellation pairing vectors. The same primary-build, full-EEST and
pre-existing suspended-obligation limitations stated above apply.

The review-driven naming, local-theorem syntax and indentation fixes passed
the complete native aggregate, rebuilding 135 theories. Fresh-process typed
snapshots of all 11,674 exports across 183 project theories were identical
before and after: no changed or removed statements, hypotheses or axiom tags.
Fresh clients also derived the G2 infinity-addition representation contract
and evaluated the published BLS false/cancellation pairing vectors before
and after these fixes. The same verification limitations above remain.

The dead-weight cleanup removed the two generic fixed-width stream lemmas
and replaced their four uses with direct inductions over the existing
decoder/grammar equations, following the pairing decoder proof pattern.
It also removed the unused duplicate signed parameter and its companion
theorem, and four local charge-bound aliases; all clients now use the single
directly proved `precompile_failure_charge_bound`.

The direct stream theories and complete native aggregate passed. Fresh
typed-export comparison retained all 11,670 remaining entries unchanged;
the only four removed exports were `cryptoBytes.fixed_width_stream_acc_refinement`,
`cryptoBytes.fixed_width_stream_valid`,
`cryptoPairingSignedMiller.bls12381_pairing_signed_parameter_def` and
`cryptoPairingSignedMiller.bls12381_pairing_signed_parameter_absx`.
No new exports were introduced. Fresh G1/G2 consumers also checked nonempty
accumulator ordering and rejection of trailing incomplete chunks. The same
verification limitations above apply.

The six upstream proof substitutions passed the complete native aggregate.
A fresh aggregate consumer checked the fully typed conclusions and empty
hypotheses of all five directly changed exported theorems and
`fp2_of_pair_mult`, which consumes the changed local reduction proof.
Concrete quadratic products over `GF 3` covered cancellation to zero and
negative-coefficient modular wraparound. Primary holbuild and the full EEST
suite were not rerun for this pass; existing suspended framework obligations
remain unchanged.

All new theories are dependencies of `verifereumScript.sml`, not unreachable
proof files. The complete aggregate passed native and primary builds.
The full EEST execution suite was not replayed.

The initial holbuild runs stalled while writing optional theory-module cache
entries. Making that cache store and its existing `.lock` files read-only
allowed the same prerequisite theories to finish. This disabled an optional
loading optimization, not any proof or kernel check. Owner-write permissions
were restored after final verification; the cache store and its existing
locks are not left read-only. This workaround required no HOL-source,
toolchain-pin or manifest-schema change.

The default 2.5-second tactic limit subsequently expired in unchanged
`bn254.poly13_get_zero` and `blake2f.body_pre_length` proofs. The focused replay
passed with `--tactic-timeout 30`; no proof step was skipped. The command shape
is:

```sh
holbuild -j4 --max-heap 4096 build --skip-checkpoints --tactic-timeout 30 \
  cryptoFieldTheory cryptoBytesTheory bn254CorrectnessTheory \
  secp256r1CorrectnessTheory bls12381EncodingCorrectnessTheory \
  cryptoBoundaryTheory vfmCryptoGasTheory cryptoPrecompileBoundaryTheory
```
The fixed KZG setup is linked to the public
[`KZG_SETUP_G2_MONOMIAL_1` entry in execution-specs at
`4ac7a9ba5c545487cd6fbebbabbd16779f25cbf9`](https://github.com/ethereum/execution-specs/blob/4ac7a9ba5c545487cd6fbebbabbd16779f25cbf9/src/ethereum/crypto/kzg.py).
The proof checks the selected sign, exact compressed entry, curve equation
and order; it does not assert knowledge or secrecy of its discrete logarithm.


## Scope limits

These are implementation/specification contracts and honest-construction
completeness results, not cryptographic security proofs. They do not assert
binding, knowledge extraction, hash collision resistance, honest setup
generation or setup secrecy. The explicit canonical geometric normalization
does not assert descent to the full classical Tate quotient.
