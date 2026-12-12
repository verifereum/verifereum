(* EIP-2537 pairing decoding, rejection and multi-pairing refinement.
   bls12381_pairing_reject_iff matches executable rejection to the input
   specification; bls12381_multi_pairing_rep and
   bls12381_multi_pairing_is_one identify represented subgroup inputs with
   the product of G2-first mathematical pairing values. Wire pairs are
   G1-first, and successful API inputs are nonempty subgroup-valid lists. *)

Theory bls12381PairingApiCorrectness
Ancestors
  bls12381G1ApiCorrectness bls12381G2ApiCorrectness
  cryptoDegree12Field cryptoDegree12Multiplication cryptoFinalExponentiation
  cryptoPairingGroups pairingDegree12Fields namedPrimes
  bls12381G1Correctness bls12381G2GroupCorrectness bls12381
  bls12381PairingCorrectness
  arithmetic list rich_list option pair pred_set words

(* EIP-2537 serializes G1 first, then G2; each Fp2 coordinate is c0,c1.
   The executable pairing takes G2 first. Mathematical payloads here are
   named-curve points, never executable projective tuples. *)
Definition bls12381_pairing_canonical_def:
  bls12381_pairing_canonical (P,Q) =
    (bls12381_g1_canonical P, bls12381_g2_canonical Q)
End

Definition bls12381_pairing_pair_spec_def:
  bls12381_pairing_pair_spec bytes =
    if LENGTH bytes <> 384 then NONE
    else case bls12381_g1_wire_spec (TAKE 128 bytes) of
      NONE => NONE
    | SOME P => case bls12381_g2_wire_spec (DROP 128 bytes) of
        NONE => NONE
      | SOME Q => SOME (P,Q)
End

Definition bls12381_pairing_pairs_spec_def:
  bls12381_pairing_pairs_spec bytes =
    if bytes = [] then SOME []
    else if LENGTH bytes < 384 then NONE
    else case bls12381_pairing_pair_spec (TAKE 384 bytes) of
      NONE => NONE
    | SOME pq => OPTION_MAP (CONS pq)
        (bls12381_pairing_pairs_spec (DROP 384 bytes))
Termination
  WF_REL_TAC `measure LENGTH` >> rw[] >> simp[]
End

Theorem bls12381_decode_pairing_pair_correct:
  decode_pairing_pair bytes = OPTION_MAP bls12381_pairing_canonical
    (bls12381_pairing_pair_spec bytes)
Proof
  rw[decode_pairing_pair_def, bls12381_pairing_pair_spec_def,
     bls12381_decode_g1_correct, bls12381_decode_g2_correct] >>
  Cases_on `bls12381_g1_wire_spec (TAKE 128 bytes)` >>
  Cases_on `bls12381_g2_wire_spec (DROP 128 bytes)` >>
  simp[bls12381_pairing_canonical_def]
QED

Theorem bls12381_decode_pairing_pairs_acc_correct:
  !acc bytes.
  decode_pairing_pairs_acc acc bytes =
    OPTION_MAP (\ps. REVERSE acc ++ MAP bls12381_pairing_canonical ps)
      (bls12381_pairing_pairs_spec bytes)
Proof
  ho_match_mp_tac decode_pairing_pairs_acc_ind >> rpt gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC [decode_pairing_pairs_acc_def,
                     bls12381_pairing_pairs_spec_def] >>
  Cases_on `bytes = []` >> fs[] >>
  Cases_on `LENGTH bytes < 384` >> fs[] >>
  Cases_on `bls12381_pairing_pair_spec (TAKE 384 bytes)` >>
  fs[bls12381_decode_pairing_pair_correct] >>
  Cases_on `bls12381_pairing_pairs_spec (DROP 384 bytes)` >>
  fs[REVERSE_APPEND, APPEND_ASSOC]
QED

Theorem bls12381_decode_pairing_pairs_correct:
  decode_pairing_pairs bytes = OPTION_MAP (MAP bls12381_pairing_canonical)
    (bls12381_pairing_pairs_spec bytes)
Proof
  simp[decode_pairing_pairs_def, bls12381_decode_pairing_pairs_acc_correct] >>
  Cases_on `bls12381_pairing_pairs_spec bytes` >> simp[]
QED

Theorem bls12381_pairing_pair_spec_valid:
  bls12381_pairing_pair_spec bytes = SOME (P,Q) ==>
  LENGTH bytes = 384 /\ P IN bls12381_g1_group.carrier /\
  Q IN bls12381_g2_group.carrier
Proof
  Cases_on `bls12381_g1_wire_spec (TAKE 128 bytes)` >>
  Cases_on `bls12381_g2_wire_spec (DROP 128 bytes)` >>
  rw[bls12381_pairing_pair_spec_def] >>
  gvs[bls12381_g1_wire_spec_def, bls12381_g2_wire_spec_def,
      LET_THM, AllCaseEqs()]
QED

Theorem bls12381_pairing_pairs_spec_valid:
  !bytes ps. bls12381_pairing_pairs_spec bytes = SOME ps ==>
  EVERY (\(P,Q). P IN bls12381_g1_group.carrier /\
                   Q IN bls12381_g2_group.carrier) ps /\
  LENGTH bytes = 384 * LENGTH ps
Proof
  ho_match_mp_tac bls12381_pairing_pairs_spec_ind >> gen_tac >> strip_tac >>
  gen_tac >> ONCE_REWRITE_TAC [bls12381_pairing_pairs_spec_def] >>
  Cases_on `bytes = []` >> fs[] >>
  Cases_on `LENGTH bytes < 384` >> fs[] >>
  Cases_on `bls12381_pairing_pair_spec (TAKE 384 bytes)` >> fs[] >>
  Cases_on `bls12381_pairing_pairs_spec (DROP 384 bytes)` >> fs[] >>
  PairCases_on `x` >>
  drule bls12381_pairing_pair_spec_valid >> fs[LENGTH_TAKE_EQ] >> decide_tac
QED

Theorem bls12381_pairing_pairs_subgroup_correct:
  !ps. EVERY (\(P,Q). P IN bls12381_g1_group.carrier /\
                     Q IN bls12381_g2_group.carrier) ps ==>
  (pairing_pairs_in_subgroup (MAP bls12381_pairing_canonical ps) <=>
   EVERY (\(P,Q). P IN bls12381_g1_subgroup.carrier /\
                  Q IN bls12381_g2_subgroup.carrier) ps)
Proof
  Induct >- simp[pairing_pairs_in_subgroup_def] >>
  gen_tac >> PairCases_on `h` >>
  simp[bls12381_pairing_canonical_def, pairing_pairs_in_subgroup_def] >>
  strip_tac >>
  metis_tac[bls12381_g1_canonical_rep, bls12381_g2_canonical_rep,
            bls12381_g1_in_subgroup_correct, bls12381_g2_in_subgroup_correct]
QED

(* The public API rejects empty input, although the internal list grammar
   has the usual empty-list identity. Every pair is subgroup checked. *)
Definition bls12381_pairing_inputs_spec_def:
  bls12381_pairing_inputs_spec bytes =
    if bytes = [] then NONE
    else case bls12381_pairing_pairs_spec bytes of
      NONE => NONE
    | SOME ps => if EVERY (\(P,Q).
        P IN bls12381_g1_subgroup.carrier /\
        Q IN bls12381_g2_subgroup.carrier) ps then SOME ps else NONE
End

Theorem bls12381_pairing_reject_iff:
  bls_pairing bytes = NONE <=> bls12381_pairing_inputs_spec bytes = NONE
Proof
  Cases_on `bytes = []` >>
  simp[bls_pairing_def, bls12381_pairing_inputs_spec_def] >>
  Cases_on `bls12381_pairing_pairs_spec bytes` >>
  fs[bls12381_decode_pairing_pairs_correct] >>
  imp_res_tac bls12381_pairing_pairs_spec_valid >>
  asm_simp_tac std_ss [bls12381_pairing_pairs_subgroup_correct] >>
  simp[]
QED

Theorem bls12381_pairing_inputs_spec_success:
  bls12381_pairing_inputs_spec bytes = SOME ps <=>
  bytes <> [] /\ bls12381_pairing_pairs_spec bytes = SOME ps /\
  EVERY (\(P,Q). P IN bls12381_g1_subgroup.carrier /\
                 Q IN bls12381_g2_subgroup.carrier) ps
Proof
  Cases_on `bytes = []` >>
  Cases_on `bls12381_pairing_pairs_spec bytes` >>
  simp[bls12381_pairing_inputs_spec_def, AllCaseEqs()] >> metis_tac[]
QED

Definition bls12381_pairing_bool_bytes_def:
  bls12381_pairing_bool_bytes b : word8 list =
    REPLICATE 31 0w ++ [if b then 1w else 0w]
End

(* This is a product of independently supplied mathematical values.
   The G2-first argument order is explicit; no executable pairing occurs. *)
Definition bls12381_pairing_product_def:
  (bls12381_pairing_product math_pair [] = bls12381_fp12.prod.id) /\
  (bls12381_pairing_product math_pair ((P,Q)::ps) =
    bls12381_fp12.prod.op (math_pair Q P)
      (bls12381_pairing_product math_pair ps))
End

Definition bls12381_pairing_bytes_spec_def:
  bls12381_pairing_bytes_spec math_pair bytes =
    OPTION_MAP (\ps. bls12381_pairing_bool_bytes
      (bls12381_pairing_product math_pair ps = bls12381_fp12.prod.id))
      (bls12381_pairing_inputs_spec bytes)
End

(* A proof obligation for the concrete independent pairing, not its
   specification. The actual Miller bridge must establish this predicate. *)
Definition bls12381_pairing_miller_refinement_def:
  bls12381_pairing_miller_refinement math_pair <=>
    !P Q. P IN bls12381_g1_subgroup.carrier /\
          Q IN bls12381_g2_subgroup.carrier ==>
      ?f. fp12_rep bls12381_p
            (bls12381$miller_loop (bls12381_g2_canonical Q)
                                  (bls12381_g1_canonical P)) f /\
          bls12381_pairing_final f = math_pair Q P
End

val bls_pairing_final_one = SIMP_RULE (srw_ss()) []
  (Q.INST [`xs` |-> `[]`] bls12381_pairing_final_batch);

Theorem bls12381_multi_miller_refinement:
  bls12381_pairing_miller_refinement math_pair ==>
  !ps. EVERY (\(P,Q). P IN bls12381_g1_subgroup.carrier /\
                     Q IN bls12381_g2_subgroup.carrier) ps ==>
    ?f. fp12_rep bls12381_p
          (bls12381$multi_miller_loop
            (MAP bls12381_pairing_canonical ps)) f /\
        bls12381_pairing_final f = bls12381_pairing_product math_pair ps
Proof
  strip_tac >> Induct
  >- (simp[] >> qexists_tac `bls12381_fp12.prod.id` >>
      simp[bls12381Theory.multi_miller_loop_def, bls12381_pairing_product_def,
           fp12_bls12381_identities, bls_pairing_final_one]) >>
  gen_tac >> PairCases_on `h` >>
  simp[bls12381_pairing_canonical_def, bls12381Theory.multi_miller_loop_def,
       bls12381_pairing_product_def] >> strip_tac >>
  `?x. fp12_rep bls12381_p
      (bls12381$miller_loop (bls12381_g2_canonical h1)
                            (bls12381_g1_canonical h0)) x /\
      bls12381_pairing_final x = math_pair h1 h0` by
    metis_tac[bls12381_pairing_miller_refinement_def] >>
  `?y. fp12_rep bls12381_p
      (bls12381$multi_miller_loop (MAP bls12381_pairing_canonical ps)) y /\
      bls12381_pairing_final y = bls12381_pairing_product math_pair ps` by
    metis_tac[] >>
  qexists_tac `bls12381_fp12.prod.op x y` >>
  conj_tac >- metis_tac[fp12_rep_bls12381_mul] >>
  `x IN bls12381_fp12.carrier /\ y IN bls12381_fp12.carrier` by
    metis_tac[fp12_rep_bls12381_iff] >>
  metis_tac[bls12381_pairing_final_mult]
QED

(* Exact operational projection; unlike bytes_spec above, its success
   branch intentionally still mentions the executable batch. *)
Theorem bls12381_pairing_operational_projection:
  bls12381$bls_pairing bytes =
    OPTION_MAP (\ps. bls12381_pairing_bool_bytes
      (bls12381$multi_pairing (MAP bls12381_pairing_canonical ps) =
       bls12381$poly12_one)) (bls12381_pairing_inputs_spec bytes)
Proof
  Cases_on `bytes = []` >>
  simp[bls_pairing_def, bls12381_pairing_inputs_spec_def] >>
  Cases_on `bls12381_pairing_pairs_spec bytes` >>
  fs[bls12381_decode_pairing_pairs_correct] >>
  imp_res_tac bls12381_pairing_pairs_spec_valid >>
  asm_simp_tac std_ss [bls12381_pairing_pairs_subgroup_correct] >>
  PURE_REWRITE_TAC [GSYM NOT_EVERY] >>
  Cases_on `EVERY (\(P,Q). P IN bls12381_g1_subgroup.carrier /\
                         Q IN bls12381_g2_subgroup.carrier) x` >>
  asm_simp_tac std_ss [bls12381_pairing_bool_bytes_def, OPTION_MAP_DEF] >>
  simp[]
QED

Theorem bls12381_pairing_correct_from_miller_refinement:
  bls12381_pairing_miller_refinement math_pair ==>
  bls12381$bls_pairing bytes = bls12381_pairing_bytes_spec math_pair bytes
Proof
  strip_tac >>
  Cases_on `bls12381_pairing_inputs_spec bytes` >>
  simp[bls12381_pairing_operational_projection,
       bls12381_pairing_bytes_spec_def] >>
  `EVERY (\(P,Q). P IN bls12381_g1_subgroup.carrier /\
                 Q IN bls12381_g2_subgroup.carrier) x` by
    metis_tac[bls12381_pairing_inputs_spec_success] >>
  `?f. fp12_rep bls12381_p
      (bls12381$multi_miller_loop (MAP bls12381_pairing_canonical x)) f /\
      bls12381_pairing_final f = bls12381_pairing_product math_pair x` by
    metis_tac[bls12381_multi_miller_refinement] >>
  `(bls12381$multi_pairing (MAP bls12381_pairing_canonical x) =
      bls12381$poly12_one) <=>
    (bls12381_pairing_product math_pair x = bls12381_fp12.prod.id)` by
    metis_tac[bls12381Theory.multi_pairing_def,
              bls12381_final_exponentiation_is_one] >>
  simp[]
QED

Theorem bls12381_pairing_miller_refinement_correct:
  bls12381_pairing_miller_refinement bls12381_math_pair
Proof
  rw[bls12381_pairing_miller_refinement_def] >>
  `P IN bls12381_g1_group.carrier /\ Q IN bls12381_g2_group.carrier` by
    metis_tac[bls12381G1InstanceTheory.bls12381_g1_subgroup_is_subgroup,
      pairingTwistInstancesTheory.bls12381_g2_subgroup_is_subgroup,
      groupTheory.Subgroup_def,pred_setTheory.SUBSET_DEF] >>
  `bls12381_g1_rep (bls12381_g1_canonical P) P /\
   bls12381_g2_rep (bls12381_g2_canonical Q) Q` by
    metis_tac[bls12381_g1_canonical_rep,bls12381_g2_canonical_rep] >>
  metis_tac[bls12381_pairing_miller_loop_image]
QED

Definition bls12381_pairing_spec_def:
  bls12381_pairing_spec data =
    bls12381_pairing_bytes_spec bls12381_math_pair data
End

val bls12381_pairing_correct =
  save_thm ("bls12381_pairing_correct",
    REWRITE_RULE [GSYM bls12381_pairing_spec_def]
      (MATCH_MP bls12381_pairing_correct_from_miller_refinement
        bls12381_pairing_miller_refinement_correct));

Theorem bls12381_pairing_spec_reject_iff:
  bls12381_pairing_spec data = NONE <=>
  bls12381_pairing_inputs_spec data = NONE
Proof
  Cases_on `bls12381_pairing_inputs_spec data` >>
  simp[bls12381_pairing_spec_def,bls12381_pairing_bytes_spec_def]
QED

Theorem bls12381_multi_miller_points:
  !ps rs.
    LIST_REL
      (\(p,q) (P,Q).
        bls12381_g1_rep p P /\ bls12381_g2_rep q Q /\
        P IN bls12381_g1_subgroup.carrier /\
        Q IN bls12381_g2_subgroup.carrier) rs ps ==>
    ?f. fp12_rep bls12381_p (bls12381$multi_miller_loop rs) f /\
        bls12381_pairing_final f =
          bls12381_pairing_product bls12381_math_pair ps
Proof
  Induct
  >- (gen_tac >> Cases_on `rs` >>
      simp[LIST_REL_def,bls12381Theory.multi_miller_loop_def,
           bls12381_pairing_product_def] >>
      qexists_tac `bls12381_fp12.prod.id` >>
      simp[fp12_bls12381_identities,bls_pairing_final_one]) >>
  rpt gen_tac >> Cases_on `rs`
  >- simp[LIST_REL_def] >>
  rename1 `LIST_REL _ (rawh::rawt) (h::ps)` >>
  PairCases_on `h` >> Cases_on `rawh` >>
  rename1 `LIST_REL _ ((rawp,rawq)::rawt) ((P,Q)::ps)` >>
  simp[LIST_REL_def,bls12381Theory.multi_miller_loop_def,
       bls12381_pairing_product_def] >> strip_tac >>
  `?x. fp12_rep bls12381_p (bls12381$miller_loop rawq rawp) x /\
       bls12381_pairing_final x = bls12381_math_pair Q P` by
    metis_tac[bls12381_pairing_miller_loop_image] >>
  `?y. fp12_rep bls12381_p (bls12381$multi_miller_loop rawt) y /\
       bls12381_pairing_final y =
         bls12381_pairing_product bls12381_math_pair ps` by metis_tac[] >>
  qexists_tac `bls12381_fp12.prod.op x y` >>
  conj_tac >- metis_tac[fp12_rep_bls12381_mul] >>
  `x IN bls12381_fp12.carrier /\ y IN bls12381_fp12.carrier` by
    metis_tac[fp12_rep_bls12381_iff] >>
  metis_tac[bls12381_pairing_final_mult]
QED

Theorem bls12381_multi_pairing_rep:
  LIST_REL
    (\(p,q) (P,Q).
      bls12381_g1_rep p P /\ bls12381_g2_rep q Q /\
      P IN bls12381_g1_subgroup.carrier /\
      Q IN bls12381_g2_subgroup.carrier) rs ps ==>
  fp12_rep bls12381_p (bls12381$multi_pairing rs)
    (bls12381_pairing_product bls12381_math_pair ps)
Proof
  strip_tac >>
  `?f. fp12_rep bls12381_p (bls12381$multi_miller_loop rs) f /\
       bls12381_pairing_final f =
         bls12381_pairing_product bls12381_math_pair ps` by
    metis_tac[bls12381_multi_miller_points] >>
  fs[bls12381Theory.multi_pairing_def] >>
  metis_tac[bls12381_final_exponentiation_correct]
QED

Theorem bls12381_multi_pairing_is_one:
  LIST_REL
    (\(p,q) (P,Q).
      bls12381_g1_rep p P /\ bls12381_g2_rep q Q /\
      P IN bls12381_g1_subgroup.carrier /\
      Q IN bls12381_g2_subgroup.carrier) rs ps ==>
  (bls12381$multi_pairing rs = bls12381$poly12_one <=>
   bls12381_pairing_product bls12381_math_pair ps = bls12381_fp12.prod.id)
Proof
  metis_tac[bls12381_multi_pairing_rep,fp12_bls12381_identities,
            fp12_rep_unique,fp12_rep_tuple_unique]
QED
