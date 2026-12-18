(* Executable bls12381 Miller-loop and final pairing refinement.
   bls12381_pairing_rep represents the G2-first mathematical pairing
   on represented G2 and G1 prime-subgroup points;
   bls12381_pairing_is_one equates executable equality to one with
   mathematical identity. Loop invariants retain the actual normalization
   rather than inferring bilinearity from a scalar encoding. *)

Theory bls12381PairingCorrectness
Ancestors
  cryptoDegree12Multiplication cryptoDegree12Arithmetic cryptoPairingGroups
  cryptoExtensionEmbedding
  cryptoPairingModel cryptoDegree12Field cryptoPairingNaturality
  cryptoPairingFunctions
  cryptoPairingMiller cryptoDegree12BlsInverse
  cryptoFinalExponentiation
  bls12381G2GroupCorrectness bls12381G2Correctness
  bls12381G1Correctness bls12381FieldCorrectness bls12381G1Instance
  pairingTwistInstances pairingTwistMorphisms
  shortWeierstrass shortWeierstrassGroup shortWeierstrassProjective
  bls12381 pairingDegree12Fields namedPrimes field ring ringLib group
  arithmetic divides list rich_list
  ellipticMorphisms fieldMap fieldInstances namedPrimeFields polyWeak polynomial
Libs
  ringLib

(* These are positive-|x| scalar encodings, exactly as executed.  No signed-x
   conjugation/inversion convention, Miller divisor identity, or denominator
   elimination is inferred from this bit calculation. *)
Theorem bls12381_pairing_bits:
  LENGTH bls12381$pseudo_binary_encoding = 64 /\
  EVERY (\b. b = 0 \/ b = 1) bls12381$pseudo_binary_encoding /\
  LENGTH bls12381$pseudo_binary_encoding_rev = 63 /\
  bls12381$pseudo_binary_encoding_rev =
    REVERSE (TAKE 63 bls12381$pseudo_binary_encoding)
Proof
  EVAL_TAC
QED

Theorem bls12381_pairing_loop_scalar:
  FOLDL (\n b. 2*n+b) 1 bls12381$pseudo_binary_encoding_rev =
    bls12381$ate_loop_count /\
  FOLDL (\n b. 2*n+b) 0 (REVERSE bls12381$pseudo_binary_encoding) =
    bls12381$ate_loop_count /\
  bls12381$ate_loop_count = 15132376222941642752
Proof
  EVAL_TAC
QED

Theorem bls12381_pairing_loop_parameter:
  bls12381$ate_loop_count = Num (-pairing_bls_parameter)
Proof
  REWRITE_TAC[bls12381Theory.ate_loop_count_def] >>
  ACCEPT_TAC pairing_bls_loop_parameter
QED

Theorem pairing_binary_fold_lower:
  !bits:num list. !a:num.
  a <= FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) a bits
Proof
  Induct_on `bits` >- simp_tac std_ss[FOLDL] >>
  rpt gen_tac >> REWRITE_TAC[FOLDL] >>
  qpat_x_assum `!a. _`
    (qspec_then `arithmetic$+ (arithmetic$* 2 a) h` mp_tac) >>
  BETA_TAC >> decide_tac
QED

Theorem pairing_binary_prefix_bound:
  !bits:num list. !i a.
  FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) a (TAKE i bits) <=
  FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) a bits
Proof
  rpt strip_tac >>
  `FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) a bits =
   FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b)
     (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) a (TAKE i bits))
     (DROP i bits)` by metis_tac[FOLDL_APPEND, TAKE_DROP] >>
  metis_tac[pairing_binary_fold_lower]
QED

Theorem bls12381_pairing_prefix_range:
  !i.
  0 < FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
        (TAKE i bls12381$pseudo_binary_encoding_rev) /\
  FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
    (TAKE i bls12381$pseudo_binary_encoding_rev) < bls12381_n
Proof
  gen_tac >>
  `1 <= FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
    (TAKE i bls12381$pseudo_binary_encoding_rev)` by
    metis_tac[pairing_binary_fold_lower] >>
  `FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
    (TAKE i bls12381$pseudo_binary_encoding_rev) <=
    bls12381$ate_loop_count` by
    metis_tac[pairing_binary_prefix_bound, bls12381_pairing_loop_scalar] >>
  `bls12381$ate_loop_count < bls12381_n` by
    (REWRITE_TAC[bls12381Theory.ate_loop_count_def, bls12381_n_def] >>
     CONV_TAC numLib.REDUCE_CONV) >>
  decide_tac
QED
(* Bounds cover both the doubling state and the optional addition state,
   not merely the stored state after processing a bit. *)
Theorem bls12381_pairing_stage_range:
  !i k.
  k = FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
              (TAKE i bls12381$pseudo_binary_encoding_rev) ==>
  0 < k /\ 2*k+1 < bls12381_n
Proof
  CONV_TAC (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV) >>
  gen_tac >>
  `1 <= FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
    (TAKE i bls12381$pseudo_binary_encoding_rev)` by
    metis_tac[pairing_binary_fold_lower] >>
  `FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
    (TAKE i bls12381$pseudo_binary_encoding_rev) <=
   bls12381$ate_loop_count` by
    metis_tac[pairing_binary_prefix_bound, bls12381_pairing_loop_scalar] >>
  `2*bls12381$ate_loop_count+1 < bls12381_n` by
    (REWRITE_TAC[bls12381Theory.ate_loop_count_def, bls12381_n_def] >>
     CONV_TAC numLib.REDUCE_CONV) >>
  simp_tac std_ss[LET_THM] >> decide_tac
QED


Theorem pairing_binary_group_step:
  Group (g:'a group) /\ Q IN g.carrier /\ (b = 0 \/ b = 1) ==>
  g.exp Q (2*k+b) =
    if b = 1 then g.op (g.op (g.exp Q k) (g.exp Q k)) Q
    else g.op (g.exp Q k) (g.exp Q k)
Proof
  strip_tac >>
  `g.exp Q (2*k) = g.op (g.exp Q k) (g.exp Q k)` by
    (`2*k=k+k` by decide_tac >> metis_tac[group_exp_add]) >>
  `g.exp Q (2*k+1) = g.op (g.op (g.exp Q k) (g.exp Q k)) Q` by
    metis_tac[group_exp_add, group_exp_1] >>
  Cases_on `b=1` >> fs[]
QED

Theorem pairing_prime_annihilator_order:
  Group (g:'a group) /\ Q IN g.carrier /\ prime n /\
  g.exp Q n = g.id /\ Q <> g.id ==> order g Q = n
Proof
  strip_tac >>
  `order g Q divides n` by metis_tac[group_order_divides_exp] >>
  `order g Q = 1 \/ order g Q = n` by metis_tac[prime_def] >>
  metis_tac[group_order_eq_1]
QED

Theorem pairing_group_binary_stage_regular:
  Group (g:'a group) /\ Q IN g.carrier /\
  0 < k /\ 2*k+1 < order g Q ==>
  g.exp Q k <> g.id /\ g.exp Q (2*k) <> g.id /\
  g.exp Q k <> g.inv (g.exp Q k) /\
  g.exp Q (2*k) <> Q /\ g.exp Q (2*k) <> g.inv Q /\
  g.op (g.exp Q (2*k)) Q <> g.id
Proof
  strip_tac >>
  `0 < 2*k /\ 0 < 2*k+1 /\ k < order g Q /\ 2*k < order g Q /\
   1 < order g Q /\ 2*k <> 1` by decide_tac >>
  `g.exp Q k <> g.id /\ g.exp Q (2*k) <> g.id /\
   g.exp Q (2*k+1) <> g.id` by
    metis_tac[group_order_condition, NOT_LT_DIVIDES] >>
  `g.op (g.exp Q k) (g.exp Q k) = g.exp Q (2*k)` by
    (`2*k=k+k` by decide_tac >> metis_tac[group_exp_add]) >>
  `g.op (g.exp Q (2*k)) Q = g.exp Q (2*k+1)` by
    metis_tac[group_exp_add, group_exp_1] >>
  `g.exp Q k IN g.carrier` by metis_tac[group_exp_element] >>
  `g.exp Q k <> g.inv (g.exp Q k)` by metis_tac[group_rinv] >>
  `g.exp Q (2*k) <> Q` by metis_tac[group_exp_equal, group_exp_1] >>
  `g.exp Q (2*k) <> g.inv Q` by metis_tac[group_linv] >>
  asm_rewrite_tac[]
QED

Theorem pairing_group_power_prefix_nonidentity:
  Group (g:'a group) /\ Q IN g.carrier /\
  0 < k /\ k < order g Q ==> g.exp Q k <> g.id
Proof
  metis_tac[group_order_condition, NOT_LT_DIVIDES]
QED

(* This is exactly the point update used by miller_iter, not equality of
   projective coordinate representatives.  The full G2 group refinement
   supplies the equal/opposite/infinity and zero-y cases. *)
Theorem bls12381_pairing_point_step:
  bls12381_g2_rep q Q /\
  bls12381_g2_rep r (bls12381_g2_group.exp Q k) /\
  (b = 0 \/ b = 1) ==>
  bls12381_g2_rep
    (if b = 1 then bls12381$g2_add (bls12381$g2_double r) q
     else bls12381$g2_double r)
    (bls12381_g2_group.exp Q (2*k+b))
Proof
  strip_tac >>
  `Group bls12381_g2_group /\ Q IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_finite_group, FiniteAbelianGroup_def,
              AbelianGroup_def, bls12381_g2_rep_member] >>
  `bls12381_g2_rep (bls12381$g2_double r)
    (bls12381_g2_group.op (bls12381_g2_group.exp Q k)
                             (bls12381_g2_group.exp Q k))` by
    metis_tac[bls12381_g2_double_rep] >>
  `bls12381_g2_rep (bls12381$g2_add (bls12381$g2_double r) q)
    (bls12381_g2_group.op
      (bls12381_g2_group.op (bls12381_g2_group.exp Q k)
                               (bls12381_g2_group.exp Q k)) Q)` by
    metis_tac[bls12381_g2_add_rep] >>
  `bls12381_g2_group.exp Q (2*k+b) =
    if b = 1 then
      bls12381_g2_group.op
        (bls12381_g2_group.op (bls12381_g2_group.exp Q k)
                                 (bls12381_g2_group.exp Q k)) Q
    else bls12381_g2_group.op (bls12381_g2_group.exp Q k)
                                  (bls12381_g2_group.exp Q k)` by
    (match_mp_tac pairing_binary_group_step >> asm_rewrite_tac[]) >>
  Cases_on `b=1` >> asm_rewrite_tac[]
QED

Theorem bls12381_pairing_point_fold:
  !bits p k.
  bls12381_g2_rep q Q /\
  bls12381_g2_rep p (bls12381_g2_group.exp Q k) /\
  EVERY (\b. b = 0 \/ b = 1) bits ==>
  bls12381_g2_rep
    (FOLDL
      (\r b. if b = 1 then bls12381$g2_add (bls12381$g2_double r) q
             else bls12381$g2_double r) p bits)
    (bls12381_g2_group.exp Q
      (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) k bits))
Proof
  Induct_on `bits` >- simp_tac std_ss[FOLDL] >>
  rpt gen_tac >> simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  REWRITE_TAC[FOLDL] >> BETA_TAC >>
  qpat_x_assum `!p k. _` match_mp_tac >>
  rpt conj_tac >>
  FIRST [FIRST_ASSUM ACCEPT_TAC,
         match_mp_tac bls12381_pairing_point_step >> asm_rewrite_tac[]]
QED

Theorem bls12381_pairing_point_prefix_rep:
  bls12381_g2_rep q Q ==>
  !i. bls12381_g2_rep
    (FOLDL
      (\r b. if b = 1 then bls12381$g2_add (bls12381$g2_double r) q
             else bls12381$g2_double r)
      q (TAKE i bls12381$pseudo_binary_encoding_rev))
    (bls12381_g2_group.exp Q
      (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
        (TAKE i bls12381$pseudo_binary_encoding_rev)))
Proof
  rpt strip_tac >>
  `Group bls12381_g2_group /\ Q IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_finite_group, FiniteAbelianGroup_def,
              AbelianGroup_def, bls12381_g2_rep_member] >>
  `bls12381_g2_rep q (bls12381_g2_group.exp Q 1)` by
    metis_tac[group_exp_1] >>
  match_mp_tac bls12381_pairing_point_fold >>
  asm_rewrite_tac[] >>
  metis_tac[bls12381_pairing_bits, EVERY_REVERSE, EVERY_TAKE]
QED

Theorem bls12381_pairing_point_prefix_noninfinity:
  bls12381_g2_rep q Q /\
  order bls12381_g2_group Q = bls12381_n ==>
  !i. ~bls12381$g2_is_inf
    (FOLDL
      (\r b. if b = 1 then bls12381$g2_add (bls12381$g2_double r) q
             else bls12381$g2_double r)
      q (TAKE i bls12381$pseudo_binary_encoding_rev))
Proof
  rpt strip_tac >>
  `Group bls12381_g2_group /\ Q IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_finite_group, FiniteAbelianGroup_def,
              AbelianGroup_def, bls12381_g2_rep_member] >>
  `bls12381_g2_group.id = ECInfinity` by
    simp[bls12381_g2_group_def, sw_group_id] >>
  `bls12381_g2_group.exp Q
    (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
      (TAKE i bls12381$pseudo_binary_encoding_rev)) <>
    bls12381_g2_group.id` by
    (match_mp_tac pairing_group_power_prefix_nonidentity >>
     asm_rewrite_tac[] >> metis_tac[bls12381_pairing_prefix_range]) >>
  metis_tac[bls12381_pairing_point_prefix_rep,
            bls12381_g2_is_inf_correct]
QED

(* Torsion validation and nonidentity suffice for exact prime order.
   This does not identify all rational n-torsion with a named Generated
   subgroup and therefore needs no full-curve cardinality converse. *)
Theorem bls12381_pairing_checked_order:
  bls12381_g2_rep q Q /\ bls12381$g2_in_subgroup q /\
  ~bls12381$g2_is_inf q ==> order bls12381_g2_group Q = bls12381_n
Proof
  strip_tac >>
  `Group bls12381_g2_group /\ Q IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_finite_group, FiniteAbelianGroup_def,
              AbelianGroup_def, bls12381_g2_rep_member] >>
  `bls12381_g2_group.id = ECInfinity` by
    simp[bls12381_g2_group_def, sw_group_id] >>
  `bls12381$bls12381n = bls12381_n` by
    simp[bls12381Theory.bls12381n_def, bls12381_n_def] >>
  match_mp_tac pairing_prime_annihilator_order >>
  asm_rewrite_tac[bls12381_n_prime] >>
  metis_tac[bls12381_g2_in_subgroup_torsion, bls12381_g2_is_inf_correct]
QED

Theorem bls12381_pairing_embedded_order:
  bls12381_g2_rep q Q /\ bls12381$g2_in_subgroup q /\
  ~bls12381$g2_is_inf q ==>
  order bls12381_fp12_curve_group (bls12381_twist_embedding Q) = bls12381_n
Proof
  metis_tac[bls12381_pairing_checked_order, bls12381_g2_rep_member,
            bls12381_twist_embedding_order]
QED

Theorem bls12381_pairing_embedded_point_prefix:
  bls12381_g2_rep q Q ==>
  !i. ?R.
    bls12381_g2_rep
      (FOLDL
        (\r b. if b = 1 then bls12381$g2_add (bls12381$g2_double r) q
               else bls12381$g2_double r)
        q (TAKE i bls12381$pseudo_binary_encoding_rev)) R /\
    bls12381_twist_embedding R =
      bls12381_fp12_curve_group.exp (bls12381_twist_embedding Q)
        (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
          (TAKE i bls12381$pseudo_binary_encoding_rev))
Proof
  rpt strip_tac >>
  qexists_tac
    `bls12381_g2_group.exp Q
      (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
        (TAKE i bls12381$pseudo_binary_encoding_rev))` >>
  metis_tac[bls12381_pairing_point_prefix_rep, bls12381_g2_rep_member,
            bls12381_twist_embedding_scalar]
QED

Theorem bls12381_pairing_g2_finite_decode[local]:
  bls12381_g2_rep (x,y,z) P /\ P <> ECInfinity ==>
  ?X Y Z.
    fp2_rep bls12381_p x X /\ fp2_rep bls12381_p y Y /\
    fp2_rep bls12381_p z Z /\
    sw_projective_to_point bls12381_fp2 (X,Y,Z) = P
Proof
  strip_tac >> Cases_on `z=bls12381$f2zero`
  >- fs[bls12381_g2_rep_def] >>
  metis_tac[bls12381_g2_rep_def, sw_projective_rep_def]
QED

Theorem bls12381_pairing_finite_twist:
  bls12381_g2_rep r P /\ P <> ECInfinity /\
  bls12381$twist r = (tx,ty,tz) ==>
  ?X Y Z.
    fp12_rep bls12381_p tx X /\ fp12_rep bls12381_p ty Y /\
    fp12_rep bls12381_p tz Z /\
    sw_projective_to_point bls12381_fp12 (X,Y,Z) = bls12381_twist_embedding P
Proof
  PairCases_on `r` >> strip_tac >>
  qsuff_tac
    `?xx yy zz.
       fp2_rep bls12381_p (r0,r1) xx /\
       fp2_rep bls12381_p (r2,r3) yy /\
       fp2_rep bls12381_p (r4,r5) zz /\
       sw_projective_to_point bls12381_fp2 (xx,yy,zz) = P`
  >- (disch_then
        (qx_choose_then `xx`
          (qx_choose_then `yy` (qx_choose_then `zz` strip_assume_tac))) >>
      mp_tac (Q.INST
        [`x0` |-> `r0`, `x1` |-> `r1`,
         `y0` |-> `r2`, `y1` |-> `r3`,
         `z0` |-> `r4`, `z1` |-> `r5`,
         `x` |-> `xx`, `y` |-> `yy`, `z` |-> `zz`]
        fp12_rep_bls12381_twist) >>
      asm_rewrite_tac[]) >>
  metis_tac[bls12381_pairing_g2_finite_decode]
QED

Theorem bls12381_pairing_point_stage_regular:
  bls12381_g2_rep q Q /\ order bls12381_g2_group Q = bls12381_n ==>
  !i k p.
  k = FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
              (TAKE i bls12381$pseudo_binary_encoding_rev) /\
  p = FOLDL
        (\r b. if b = 1 then bls12381$g2_add (bls12381$g2_double r) q
               else bls12381$g2_double r)
        q (TAKE i bls12381$pseudo_binary_encoding_rev) ==>
  bls12381_g2_rep p (bls12381_g2_group.exp Q k) /\
      bls12381_g2_rep (bls12381$g2_double p)
        (bls12381_g2_group.exp Q (2*k)) /\
      bls12381_g2_rep (bls12381$g2_add (bls12381$g2_double p) q)
        (bls12381_g2_group.exp Q (2*k+1)) /\
      ~bls12381$g2_is_inf p /\
      ~bls12381$g2_is_inf (bls12381$g2_double p) /\
      ~bls12381$g2_is_inf (bls12381$g2_add (bls12381$g2_double p) q) /\
      bls12381_g2_group.exp Q k <>
        bls12381_g2_group.inv (bls12381_g2_group.exp Q k) /\
      bls12381_g2_group.exp Q (2*k) <> Q /\
      bls12381_g2_group.exp Q (2*k) <> bls12381_g2_group.inv Q
Proof
  CONV_TAC (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV) >>
  rpt strip_tac >> simp_tac std_ss[LET_THM] >>
  qabbrev_tac
    `k = FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
       (TAKE i bls12381$pseudo_binary_encoding_rev)` >>
  qabbrev_tac
    `p = FOLDL
       (\r b. if b = 1 then bls12381$g2_add (bls12381$g2_double r) q
              else bls12381$g2_double r)
       q (TAKE i bls12381$pseudo_binary_encoding_rev)` >>
  `Group bls12381_g2_group /\ Q IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_finite_group, FiniteAbelianGroup_def,
              AbelianGroup_def, bls12381_g2_rep_member] >>
  `bls12381_g2_rep p (bls12381_g2_group.exp Q k)` by
    (unabbrev_all_tac >> metis_tac[bls12381_pairing_point_prefix_rep]) >>
  `0 < k /\ 2*k+1 < order bls12381_g2_group Q` by
    (qunabbrev_tac `k` >>
     metis_tac[CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV)
       bls12381_pairing_stage_range]) >>
  `bls12381_g2_group.op (bls12381_g2_group.exp Q k)
      (bls12381_g2_group.exp Q k) = bls12381_g2_group.exp Q (2*k)` by
    (`2*k=k+k` by decide_tac >> metis_tac[group_exp_add]) >>
  `bls12381_g2_group.op (bls12381_g2_group.exp Q (2*k)) Q =
   bls12381_g2_group.exp Q (2*k+1)` by
    metis_tac[group_exp_add, group_exp_1] >>
  `bls12381_g2_rep (bls12381$g2_double p)
      (bls12381_g2_group.exp Q (2*k)) /\
   bls12381_g2_rep (bls12381$g2_add (bls12381$g2_double p) q)
      (bls12381_g2_group.exp Q (2*k+1))` by
    metis_tac[bls12381_g2_double_rep, bls12381_g2_add_rep] >>
  `bls12381_g2_group.id = ECInfinity` by
    simp[bls12381_g2_group_def, sw_group_id] >>
  metis_tac[pairing_group_binary_stage_regular, bls12381_g2_is_inf_correct]
QED

(* Operational decomposition connects the proved point invariant with the
   actual recursive Miller calls.  The accumulator pair remains the actual
   pair here; this is not a canonical Miller-function refinement. *)
val bls_miller_nil =
  SIMP_RULE std_ss [LET_THM, list_case_def]
    (Q.INST [`bits` |-> `[]`] (SPEC_ALL bls12381Theory.miller_iter_def))

val bls_miller_cons =
  SIMP_RULE std_ss [LET_THM, list_case_def]
    (Q.INST [`bits` |-> `h::rest`] (SPEC_ALL bls12381Theory.miller_iter_def))

Theorem bls12381_pairing_miller_iter_append:
  !bs cs r f_num f_den nd.
  nd = bls12381$miller_iter r q twist_q f_num f_den cast_p bs ==>
  bls12381$miller_iter r q twist_q f_num f_den cast_p (bs++cs) = bls12381$miller_iter
        (FOLDL
          (\u b. if b = 1 then bls12381$g2_add (bls12381$g2_double u) q
                 else bls12381$g2_double u) r bs)
        q twist_q (FST nd) (SND nd) cast_p cs
Proof
  CONV_TAC (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV) >>
  Induct_on `bs`
  >- simp_tac std_ss[APPEND, FOLDL, bls_miller_nil, LET_THM] >>
  rpt gen_tac >> Cases_on `h=1` >>
  asm_simp_tac std_ss[APPEND, FOLDL, bls_miller_cons, LET_THM]
QED

Theorem bls12381_pairing_miller_point_prefix:
  bls12381_g2_rep q Q ==>
  !i nd.
  nd = bls12381$miller_iter q q twist_q
           bls12381$poly12_one bls12381$poly12_one cast_p
           (TAKE i bls12381$pseudo_binary_encoding_rev) ==>
  ?r.
      bls12381_g2_rep r
        (bls12381_g2_group.exp Q
          (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
            (TAKE i bls12381$pseudo_binary_encoding_rev))) /\
  bls12381$miller_iter q q twist_q
           bls12381$poly12_one bls12381$poly12_one cast_p
           bls12381$pseudo_binary_encoding_rev =
         bls12381$miller_iter r q twist_q (FST nd) (SND nd) cast_p
           (DROP i bls12381$pseudo_binary_encoding_rev)
Proof
  CONV_TAC (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV) >>
  rpt strip_tac >>
  qexists_tac
    `FOLDL
      (\r b. if b = 1 then bls12381$g2_add (bls12381$g2_double r) q
             else bls12381$g2_double r)
      q (TAKE i bls12381$pseudo_binary_encoding_rev)` >>
  conj_tac >- metis_tac[bls12381_pairing_point_prefix_rep] >>
  mp_tac (Q.SPECL
    [`TAKE i bls12381$pseudo_binary_encoding_rev`,
     `DROP i bls12381$pseudo_binary_encoding_rev`, `q`,
     `bls12381$poly12_one`, `bls12381$poly12_one`]
    (CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV)
      bls12381_pairing_miller_iter_append)) >>
  simp_tac std_ss[TAKE_DROP, LET_THM]
QED

(* Every actual recursive call can be cut at a prefix with its source
   point and its actual twist decoded as the same native Fp12-curve
   scalar multiple.  No equality of projective representatives is used.
   The numerator/denominator pair is deliberately not identified here
   with the canonical linear Miller fraction. *)
Theorem bls12381_pairing_miller_twisted_point_prefix:
  bls12381_g2_rep q Q /\ bls12381$g2_in_subgroup q /\
    ~bls12381$g2_is_inf q ==>
  !i nd.
  nd = bls12381$miller_iter q q twist_q
           bls12381$poly12_one bls12381$poly12_one cast_p
           (TAKE i bls12381$pseudo_binary_encoding_rev) ==>
  ?r X Y Z.
      bls12381_g2_rep r
        (bls12381_g2_group.exp Q
          (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
            (TAKE i bls12381$pseudo_binary_encoding_rev))) /\
      fp12_rep bls12381_p (FST (bls12381$twist r)) X /\
      fp12_rep bls12381_p (FST (SND (bls12381$twist r))) Y /\
      fp12_rep bls12381_p (SND (SND (bls12381$twist r))) Z /\
      sw_projective_to_point bls12381_fp12 (X,Y,Z) =
        bls12381_fp12_curve_group.exp (bls12381_twist_embedding Q)
          (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
            (TAKE i bls12381$pseudo_binary_encoding_rev)) /\
  bls12381$miller_iter q q twist_q
           bls12381$poly12_one bls12381$poly12_one cast_p
           bls12381$pseudo_binary_encoding_rev =
         bls12381$miller_iter r q twist_q (FST nd) (SND nd) cast_p
           (DROP i bls12381$pseudo_binary_encoding_rev)
Proof
  CONV_TAC (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV) >>
  rpt strip_tac >>
  `Group bls12381_g2_group /\ Q IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_finite_group, FiniteAbelianGroup_def,
              AbelianGroup_def, bls12381_g2_rep_member] >>
  `order bls12381_g2_group Q = bls12381_n` by
    metis_tac[bls12381_pairing_checked_order] >>
  `0 < FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
         (TAKE i bls12381$pseudo_binary_encoding_rev) /\
   2*(FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
        (TAKE i bls12381$pseudo_binary_encoding_rev))+1 <
     order bls12381_g2_group Q` by
    metis_tac[CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV)
       bls12381_pairing_stage_range] >>
  `bls12381_g2_group.id = ECInfinity` by
    simp[bls12381_g2_group_def, sw_group_id] >>
  `bls12381_g2_group.exp Q
     (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
       (TAKE i bls12381$pseudo_binary_encoding_rev)) <> ECInfinity` by
    metis_tac[pairing_group_binary_stage_regular] >>
  mp_tac (Q.SPEC `i`
    (MATCH_MP (CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV)
      bls12381_pairing_miller_point_prefix)
      (ASSUME ``bls12381_g2_rep q Q``))) >>
  disch_then (qx_choose_then `r` strip_assume_tac) >>
  `(FST (bls12381$twist r), FST (SND (bls12381$twist r)),
    SND (SND (bls12381$twist r))) = bls12381$twist r` by
    REWRITE_TAC[pairTheory.PAIR] >>
  `?X Y Z.
     fp12_rep bls12381_p (FST (bls12381$twist r)) X /\
     fp12_rep bls12381_p (FST (SND (bls12381$twist r))) Y /\
     fp12_rep bls12381_p (SND (SND (bls12381$twist r))) Z /\
     sw_projective_to_point bls12381_fp12 (X,Y,Z) =
       bls12381_twist_embedding
         (bls12381_g2_group.exp Q
           (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
             (TAKE i bls12381$pseudo_binary_encoding_rev)))` by
    (mp_tac (Q.INST
       [`P` |-> `bls12381_g2_group.exp Q
          (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
            (TAKE i bls12381$pseudo_binary_encoding_rev))`,
        `tx` |-> `FST (bls12381$twist r)`,
        `ty` |-> `FST (SND (bls12381$twist r))`,
        `tz` |-> `SND (SND (bls12381$twist r))`]
       bls12381_pairing_finite_twist) >>
     asm_rewrite_tac[]) >>
  `bls12381_twist_embedding
     (bls12381_g2_group.exp Q
       (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
         (TAKE i bls12381$pseudo_binary_encoding_rev))) =
   bls12381_fp12_curve_group.exp (bls12381_twist_embedding Q)
     (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
       (TAKE i bls12381$pseudo_binary_encoding_rev))` by
    metis_tac[bls12381_twist_embedding_scalar] >>
  metis_tac[]
QED

Theorem bls12381_pairing_miller_infinity:
  bls12381$miller_loop (qx,qy,bls12381$f2zero) p = bls12381$poly12_one /\
  bls12381$miller_loop q (px,py,0) = bls12381$poly12_one
Proof
  PairCases_on `p` >> PairCases_on `q` >>
  simp[bls12381Theory.miller_loop_def,
       bls12381Theory.g1_is_inf_def, bls12381Theory.g2_is_inf_def]
QED

(* A purely algebraic homogeneous-line identity.  Its right hand side is
   the negative monic affine line, multiplied by its cleared denominator.
   The inverse equations are explicit mathematical ring equations, not
   assumptions about any executable inverse routine. *)
Theorem pairing_homogeneous_secant_algebra:
  !(r:'a Ring) x y z xt yt zt mn md di zi ti.
  EVERY (\a. a IN ring_carrier r)
    [x;y;z;xt;yt;zt;mn;md;di;zi;ti] /\
  ring_mul r md di = ring_1 r /\
  ring_mul r z zi = ring_1 r /\
  ring_mul r zt ti = ring_1 r ==>
  ring_sub r
    (ring_mul r mn (ring_sub r (ring_mul r xt z) (ring_mul r x zt)))
    (ring_mul r md (ring_sub r (ring_mul r yt z) (ring_mul r y zt))) =
  ring_mul r
    (ring_neg r
      (ring_sub r
        (ring_sub r (ring_mul r yt ti) (ring_mul r y zi))
        (ring_mul r (ring_mul r mn di)
          (ring_sub r (ring_mul r xt ti) (ring_mul r x zi)))))
    (ring_mul r (ring_mul r md zt) z)
Proof
  simp[EVERY_DEF, ringTheory.ring_sub_def] >> ringLib.RING_TAC
QED

Overload "+"[local] = ``(r:'a ring).sum.op``
Overload "-"[local] = ``\x y. (r:'a ring).sum.op x (r.sum.inv y)``
Overload "*"[local] = ``(r:'a ring).prod.op``

Theorem pairing_homogeneous_secant_clear:
  Field (r:'a ring) /\
  EVERY (\a. a IN r.carrier) [x;y;z;xt;yt;zt;mn;md] /\
  z <> r.sum.id /\ zt <> r.sum.id /\ md <> r.sum.id ==>
  mn * (xt * z - x * zt) - md * (yt * z - y * zt) =
  r.sum.inv
    ((yt * Inv r zt - y * Inv r z) -
     (mn * Inv r md) * (xt * Inv r zt - x * Inv r z)) * ((md * zt) * z)
Proof
  simp_tac std_ss[EVERY_DEF] >> rpt strip_tac >>
  `Ring r` by metis_tac[field_is_ring] >>
  `z IN ring_nonzero r /\ zt IN ring_nonzero r /\
   md IN ring_nonzero r` by fs[field_nonzero_eq] >>
  `Inv r z IN r.carrier /\ Inv r zt IN r.carrier /\
   Inv r md IN r.carrier` by metis_tac[field_inv_element] >>
  `md * Inv r md = r.prod.id /\ z * Inv r z = r.prod.id /\
   zt * Inv r zt = r.prod.id` by metis_tac[field_mult_rinv] >>
  mp_tac (Q.SPECL
    [`toRing r`,`x`,`y`,`z`,`xt`,`yt`,`zt`,`mn`,`md`,
     `Inv r md`,`Inv r z`,`Inv r zt`]
    pairing_homogeneous_secant_algebra) >>
  asm_simp_tac std_ss
    [EVERY_DEF, ringLibTheory.toRing_operations,
     ringLibTheory.ring_sub_def, ringLibTheory.ring_neg_def,
     ringLibTheory.from_toRing, ringTheory.ring_sub_def]
QED

(* Canonicalize the field's interleaved quantifiers/implications once, so
   closure proofs recurse structurally rather than unfolding field records. *)
val pairing_field_closure_rules = map
  (fn th => REWRITE_RULE [AND_IMP_INTRO]
    (DISCH_ALL (SPEC_ALL (UNDISCH (SPEC_ALL th)))))
  [fieldTheory.field_add_element, fieldTheory.field_mult_element,
   fieldTheory.field_neg_element];

val pairing_field_closed_tac =
  rpt (FIRST (map match_mp_tac pairing_field_closure_rules) >>
       rpt conj_tac) >> asm_rewrite_tac[];

val pairing_field_rinv_eqn =
  REWRITE_RULE [AND_IMP_INTRO]
    (DISCH_ALL
      (SPEC_ALL (UNDISCH (SPEC_ALL fieldTheory.field_mult_rinv_eqn))));

Theorem pairing_homogeneous_secant_value:
  Field (r:'a ring) /\
  EVERY (\a. a IN r.carrier) [x;y;z;xt;yt;zt;mn;md] /\
  z <> r.sum.id /\ zt <> r.sum.id /\ md <> r.sum.id ==>
  field_div r
    (mn * (xt * z - x * zt) - md * (yt * z - y * zt)) ((md * zt) * z) =
  r.sum.inv
    ((yt * Inv r zt - y * Inv r z) -
     (mn * Inv r md) * (xt * Inv r zt - x * Inv r z))
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `z IN ring_nonzero r /\ zt IN ring_nonzero r /\
   md IN ring_nonzero r` by asm_simp_tac bool_ss[field_nonzero_eq] >>
  `Inv r z IN r.carrier /\ Inv r zt IN r.carrier /\
   Inv r md IN r.carrier` by metis_tac[field_inv_element] >>
  `(md * zt) * z IN ring_nonzero r` by metis_tac[field_mult_nonzero] >>
  `mn * (xt * z - x * zt) - md * (yt * z - y * zt) IN r.carrier /\
   r.sum.inv
     ((yt * Inv r zt - y * Inv r z) -
      (mn * Inv r md) * (xt * Inv r zt - x * Inv r z)) IN r.carrier` by
    (conj_tac >> pairing_field_closed_tac) >>
  asm_simp_tac bool_ss[field_div_def, pairing_field_rinv_eqn] >>
  match_mp_tac pairing_homogeneous_secant_clear >>
  asm_simp_tac bool_ss[EVERY_DEF]
QED

Theorem pairing_homogeneous_vertical_algebra:
  !(r:'a Ring) x z xt zt zi ti.
  EVERY (\a. a IN ring_carrier r) [x;z;xt;zt;zi;ti] /\
  ring_mul r z zi = ring_1 r /\ ring_mul r zt ti = ring_1 r ==>
  ring_sub r (ring_mul r xt z) (ring_mul r x zt) =
  ring_mul r
    (ring_sub r (ring_mul r xt ti) (ring_mul r x zi)) (ring_mul r z zt)
Proof
  simp[EVERY_DEF, ringTheory.ring_sub_def] >> ringLib.RING_TAC
QED

Theorem pairing_homogeneous_vertical_value:
  Field (r:'a ring) /\ EVERY (\a. a IN r.carrier) [x;z;xt;zt] /\
  z <> r.sum.id /\ zt <> r.sum.id ==>
  field_div r (xt * z - x * zt) (z * zt) = xt * Inv r zt - x * Inv r z
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `Ring r` by metis_tac[field_is_ring] >>
  `z IN ring_nonzero r /\ zt IN ring_nonzero r` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `Inv r z IN r.carrier /\ Inv r zt IN r.carrier` by
    metis_tac[field_inv_element] >>
  `z * zt IN ring_nonzero r` by metis_tac[field_mult_nonzero] >>
  `xt * z - x * zt IN r.carrier /\
   xt * Inv r zt - x * Inv r z IN r.carrier` by
    (conj_tac >> pairing_field_closed_tac) >>
  asm_simp_tac bool_ss[field_div_def, pairing_field_rinv_eqn] >>
  `z * Inv r z = r.prod.id /\ zt * Inv r zt = r.prod.id` by
    metis_tac[field_mult_rinv] >>
  mp_tac (Q.SPECL
    [`toRing r`,`x`,`z`,`xt`,`zt`,`Inv r z`,`Inv r zt`]
    pairing_homogeneous_vertical_algebra) >>
  asm_simp_tac std_ss
    [EVERY_DEF, ringLibTheory.toRing_operations,
     ringLibTheory.ring_sub_def, ringLibTheory.ring_neg_def,
     ringLibTheory.from_toRing, ringTheory.ring_sub_def]
QED

val pairing_field_div_rdiv =
  REWRITE_RULE [AND_IMP_INTRO]
    (DISCH_ALL (SPEC_ALL (UNDISCH (SPEC_ALL fieldTheory.field_div_rdiv))));

val pairing_field_div_mult_cancel =
  REWRITE_RULE [AND_IMP_INTRO]
    (DISCH_ALL
      (SPEC_ALL (UNDISCH (SPEC_ALL fieldTheory.field_div_mult_cancel))));

Theorem pairing_fraction_common_scale:
  Field (r:'a ring) /\ a IN r.carrier /\
  b IN ring_nonzero r /\ d IN ring_nonzero r ==>
  field_div r (field_div r a d) (field_div r b d) = field_div r a b
Proof
  strip_tac >>
  `field_div r a d IN r.carrier` by metis_tac[field_div_element] >>
  asm_simp_tac bool_ss
    [pairing_field_div_rdiv, pairing_field_div_mult_cancel]
QED

Theorem pairing_homogeneous_slope:
  Field (r:'a ring) /\
  EVERY (\a. a IN r.carrier) [x1;y1;z1;x2;y2;z2] /\
  z1 <> r.sum.id /\ z2 <> r.sum.id /\
  x2 * z1 - x1 * z2 <> r.sum.id ==>
  field_div r (field_div r y2 z2 - field_div r y1 z1)
              (field_div r x2 z2 - field_div r x1 z1) =
  field_div r (y2 * z1 - y1 * z2) (x2 * z1 - x1 * z2)
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `z1 IN ring_nonzero r /\ z2 IN ring_nonzero r` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `z1 * z2 IN ring_nonzero r` by metis_tac[field_mult_nonzero] >>
  `y2 * z1 - y1 * z2 IN r.carrier /\
   x2 * z1 - x1 * z2 IN r.carrier` by
    (conj_tac >> pairing_field_closed_tac) >>
  `x2 * z1 - x1 * z2 IN ring_nonzero r` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `field_div r (y2 * z1 - y1 * z2) (z1 * z2) =
     field_div r y2 z2 - field_div r y1 z1 /\
   field_div r (x2 * z1 - x1 * z2) (z1 * z2) =
     field_div r x2 z2 - field_div r x1 z1` by
    (conj_tac >> REWRITE_TAC[field_div_def] >>
     match_mp_tac
       (REWRITE_RULE[field_div_def] pairing_homogeneous_vertical_value) >>
     asm_simp_tac bool_ss[EVERY_DEF]) >>
  metis_tac[pairing_fraction_common_scale]
QED

Theorem pairing_homogeneous_abscissa_distinct:
  Field (r:'a ring) /\ EVERY (\a. a IN r.carrier) [x1;z1;x2;z2] /\
  z1 <> r.sum.id /\ z2 <> r.sum.id /\
  x2 * z1 - x1 * z2 <> r.sum.id ==>
  field_div r x2 z2 <> field_div r x1 z1
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `z1 IN ring_nonzero r /\ z2 IN ring_nonzero r` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `z1 * z2 IN ring_nonzero r` by metis_tac[field_mult_nonzero] >>
  `x2 * z1 - x1 * z2 IN r.carrier` by pairing_field_closed_tac >>
  `x2 * z1 - x1 * z2 IN ring_nonzero r` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `field_div r (x2 * z1 - x1 * z2) (z1 * z2) IN ring_nonzero r` by
    metis_tac[field_div_nonzero] >>
  `field_div r (x2 * z1 - x1 * z2) (z1 * z2) =
     field_div r x2 z2 - field_div r x1 z1` by
    (REWRITE_TAC[field_div_def] >>
     match_mp_tac
       (REWRITE_RULE[field_div_def] pairing_homogeneous_vertical_value) >>
     asm_simp_tac bool_ss[EVERY_DEF]) >>
  `field_div r x1 z1 IN r.carrier` by metis_tac[field_div_element] >>
  metis_tac[REWRITE_RULE[field_sub_def] field_sub_eq, field_nonzero_eq]
QED

Theorem pairing_homogeneous_tangent_algebra:
  !(r:'a Ring) x y z zi c2 c3.
  EVERY (\a. a IN ring_carrier r) [x;y;z;zi;c2;c3] /\
  ring_mul r z zi = ring_1 r ==>
  ring_mul r
    (ring_mul r c3 (ring_mul r (ring_mul r x zi) (ring_mul r x zi)))
    (ring_mul r z z) = ring_mul r c3 (ring_mul r x x) /\
  ring_mul r (ring_mul r c2 (ring_mul r y zi)) (ring_mul r z z) =
    ring_mul r c2 (ring_mul r y z)
Proof
  simp_tac std_ss[EVERY_DEF] >> rpt strip_tac >> ringLib.RING_TAC
QED

Theorem pairing_homogeneous_tangent_slope:
  Field (r:'a ring) /\ EVERY (\a. a IN r.carrier) [x;y;z;c2;c3] /\
  z <> r.sum.id /\ c2 * (y * z) <> r.sum.id ==>
  field_div r (c3 * (x * x)) (c2 * (y * z)) =
  field_div r
    (c3 * ((x * Inv r z) * (x * Inv r z))) (c2 * (y * Inv r z))
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `Ring r` by metis_tac[field_is_ring] >>
  `z IN ring_nonzero r` by asm_simp_tac bool_ss[field_nonzero_eq] >>
  `Inv r z IN r.carrier` by metis_tac[field_inv_element] >>
  `z * z IN ring_nonzero r` by metis_tac[field_mult_nonzero] >>
  `c3 * (x * x) IN r.carrier /\ c2 * (y * z) IN r.carrier /\
   c3 * ((x * Inv r z) * (x * Inv r z)) IN r.carrier /\
   c2 * (y * Inv r z) IN r.carrier` by
    (rpt conj_tac >> pairing_field_closed_tac) >>
  `c2 * (y * z) IN ring_nonzero r` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `z * Inv r z = r.prod.id` by metis_tac[field_mult_rinv] >>
  `c3 * ((x * Inv r z) * (x * Inv r z)) * (z * z) = c3 * (x * x) /\
   c2 * (y * Inv r z) * (z * z) = c2 * (y * z)` by
    (mp_tac (Q.SPECL [`toRing r`,`x`,`y`,`z`,`Inv r z`,`c2`,`c3`]
      pairing_homogeneous_tangent_algebra) >>
     asm_simp_tac std_ss
       [EVERY_DEF, ringLibTheory.toRing_operations,
        ringLibTheory.from_toRing]) >>
  `field_div r (c3 * (x * x)) (z * z) =
     c3 * ((x * Inv r z) * (x * Inv r z)) /\
   field_div r (c2 * (y * z)) (z * z) = c2 * (y * Inv r z)` by
    asm_simp_tac bool_ss[field_div_def, pairing_field_rinv_eqn] >>
  metis_tac[pairing_fraction_common_scale]
QED

Theorem pairing_homogeneous_tangent_denominator:
  Field (r:'a ring) /\ EVERY (\a. a IN r.carrier) [y;z;c2] /\
  c2 * (y * z) <> r.sum.id ==>
  c2 * (y * Inv r z) IN ring_nonzero r
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `y * z IN r.carrier` by pairing_field_closed_tac >>
  `c2 IN ring_nonzero r /\ y IN ring_nonzero r /\
   z IN ring_nonzero r` by
    metis_tac[field_mult_eq_zero, field_nonzero_eq] >>
  `Inv r z IN ring_nonzero r` by metis_tac[field_inv_nonzero] >>
  metis_tac[field_mult_nonzero]
QED

(* These bridge the native curve's mathematical inverse record to the
   field inverse.  They make no assertion about an executable EEA routine. *)
Theorem pairing_native_inverse:
  Field (r:'a ring) /\ d IN ring_nonzero r ==>
  r.prod.inv d = Inv r d
Proof
  metis_tac[field_nonzero_eq, sw_field_prod_inv_eq]
QED

Theorem pairing_native_secant_slope:
  Field (r:'a ring) /\ EVERY (\x. x IN r.carrier) [u;v;s;t] /\
  u <> s ==> sw_slope r a u v s t = field_div r (t-v) (s-u)
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `s-u IN r.carrier` by pairing_field_closed_tac >>
  `s-u <> r.sum.id` by
    metis_tac[REWRITE_RULE[field_sub_def] field_sub_eq_zero] >>
  `s-u IN ring_nonzero r` by asm_simp_tac bool_ss[field_nonzero_eq] >>
  asm_simp_tac bool_ss
    [sw_slope_secant, field_div_def, pairing_native_inverse,
     ringTheory.ring_sub_def, field_sub_def]
QED

Theorem pairing_native_tangent_slope:
  Field (r:'a ring) /\ EVERY (\x. x IN r.carrier) [u;v] /\
  r.prod.op (r.sum.exp r.prod.id 2) v <> r.sum.id ==>
  sw_slope r r.sum.id u v u v =
  field_div r (r.prod.op (r.sum.exp r.prod.id 3) (r.prod.op u u))
              (r.prod.op (r.sum.exp r.prod.id 2) v)
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `r.sum.exp r.prod.id 2 IN r.carrier /\
   r.sum.exp r.prod.id 3 IN r.carrier` by metis_tac[field_num_element] >>
  `r.prod.op (r.sum.exp r.prod.id 2) v IN r.carrier /\
   r.prod.op (r.sum.exp r.prod.id 3) (r.prod.op u u) IN r.carrier` by
    (conj_tac >> pairing_field_closed_tac) >>
  `r.prod.op (r.sum.exp r.prod.id 2) v IN ring_nonzero r` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  asm_simp_tac bool_ss
    [sw_slope_tangent, field_div_def, pairing_native_inverse,
     field_exp_small, field_add_rzero]
QED

Theorem pairing_homogeneous_secant_native_slope:
  Field (r:'a ring) /\
  EVERY (\x. x IN r.carrier) [x1;y1;z1;x2;y2;z2] /\
  z1 <> r.sum.id /\ z2 <> r.sum.id /\
  x2 * z1 - x1 * z2 <> r.sum.id ==>
  sw_slope r a (field_div r x1 z1) (field_div r y1 z1)
               (field_div r x2 z2) (field_div r y2 z2) =
  field_div r (y2 * z1 - y1 * z2) (x2 * z1 - x1 * z2)
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `z1 IN ring_nonzero r /\ z2 IN ring_nonzero r` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `field_div r x1 z1 IN r.carrier /\ field_div r y1 z1 IN r.carrier /\
   field_div r x2 z2 IN r.carrier /\ field_div r y2 z2 IN r.carrier` by
    metis_tac[field_div_element] >>
  `field_div r x2 z2 <> field_div r x1 z1` by
    (match_mp_tac pairing_homogeneous_abscissa_distinct >>
     asm_simp_tac bool_ss[EVERY_DEF]) >>
  `field_div r x1 z1 <> field_div r x2 z2` by metis_tac[] >>
  `sw_slope r a (field_div r x1 z1) (field_div r y1 z1)
                (field_div r x2 z2) (field_div r y2 z2) =
   field_div r (field_div r y2 z2 - field_div r y1 z1)
               (field_div r x2 z2 - field_div r x1 z1)` by
    (match_mp_tac pairing_native_secant_slope >>
     asm_simp_tac bool_ss[EVERY_DEF]) >>
  `field_div r (field_div r y2 z2 - field_div r y1 z1)
               (field_div r x2 z2 - field_div r x1 z1) =
   field_div r (y2 * z1 - y1 * z2) (x2 * z1 - x1 * z2)` by
    (match_mp_tac pairing_homogeneous_slope >>
     asm_simp_tac bool_ss[EVERY_DEF]) >>
  metis_tac[]
QED

Theorem pairing_homogeneous_tangent_native_slope:
  Field (r:'a ring) /\ EVERY (\a. a IN r.carrier) [x;y;z] /\
  z <> r.sum.id /\
  r.prod.op (r.sum.exp r.prod.id 2) (y * z) <> r.sum.id ==>
  sw_slope r r.sum.id (field_div r x z) (field_div r y z)
                      (field_div r x z) (field_div r y z) =
  field_div r (r.prod.op (r.sum.exp r.prod.id 3) (x * x))
              (r.prod.op (r.sum.exp r.prod.id 2) (y * z))
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `r.sum.exp r.prod.id 2 IN r.carrier /\
   r.sum.exp r.prod.id 3 IN r.carrier` by metis_tac[field_num_element] >>
  `z IN ring_nonzero r` by asm_simp_tac bool_ss[field_nonzero_eq] >>
  `field_div r x z IN r.carrier /\ field_div r y z IN r.carrier` by
    metis_tac[field_div_element] >>
  `r.prod.op (r.sum.exp r.prod.id 2) (y * Inv r z) IN ring_nonzero r` by
    (match_mp_tac pairing_homogeneous_tangent_denominator >>
     asm_simp_tac bool_ss[EVERY_DEF]) >>
  `r.prod.op (r.sum.exp r.prod.id 2) (field_div r y z) <> r.sum.id` by
    (REWRITE_TAC[field_div_def] >> metis_tac[field_nonzero_eq]) >>
  `sw_slope r r.sum.id (field_div r x z) (field_div r y z)
                      (field_div r x z) (field_div r y z) =
   field_div r
     (r.prod.op (r.sum.exp r.prod.id 3)
       ((field_div r x z) * (field_div r x z)))
     (r.prod.op (r.sum.exp r.prod.id 2) (field_div r y z))` by
    (match_mp_tac pairing_native_tangent_slope >>
     asm_simp_tac bool_ss[EVERY_DEF]) >>
  `field_div r (r.prod.op (r.sum.exp r.prod.id 3) (x * x))
               (r.prod.op (r.sum.exp r.prod.id 2) (y * z)) =
   field_div r
     (r.prod.op (r.sum.exp r.prod.id 3)
       ((field_div r x z) * (field_div r x z)))
     (r.prod.op (r.sum.exp r.prod.id 2) (field_div r y z))` by
    (REWRITE_TAC[field_div_def] >>
     match_mp_tac
       (REWRITE_RULE[field_div_def] pairing_homogeneous_tangent_slope) >>
     asm_simp_tac bool_ss[EVERY_DEF]) >>
  metis_tac[]
QED

Theorem pairing_homogeneous_coordinate_equal:
  Field (r:'a ring) /\ EVERY (\a. a IN r.carrier) [x1;z1;x2;z2] /\
  z1 <> r.sum.id /\ z2 <> r.sum.id ==>
  (field_div r x2 z2 = field_div r x1 z1 <=>
   x2 * z1 - x1 * z2 = r.sum.id)
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `z1 IN ring_nonzero r /\ z2 IN ring_nonzero r` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `z1 * z2 IN ring_nonzero r` by metis_tac[field_mult_nonzero] >>
  `x2 * z1 - x1 * z2 IN r.carrier` by pairing_field_closed_tac >>
  `field_div r x2 z2 IN r.carrier /\
   field_div r x1 z1 IN r.carrier` by metis_tac[field_div_element] >>
  `field_div r (x2 * z1 - x1 * z2) (z1 * z2) =
   field_div r x2 z2 - field_div r x1 z1` by
    (REWRITE_TAC[field_div_def] >>
     match_mp_tac
       (REWRITE_RULE[field_div_def] pairing_homogeneous_vertical_value) >>
     asm_simp_tac bool_ss[EVERY_DEF]) >>
  metis_tac[REWRITE_RULE[field_sub_def] field_sub_eq_zero, field_div_eq_zero]
QED

Theorem pairing_homogeneous_tangent_regular:
  Field (r:'a ring) /\ y IN r.carrier /\ z IN r.carrier /\
  z <> r.sum.id /\ field_div r y z <> r.sum.inv (field_div r y z) ==>
  r.prod.op (r.sum.exp r.prod.id 2) (r.prod.op y z) <> r.sum.id
Proof
  strip_tac >>
  `z IN ring_nonzero r` by asm_simp_tac bool_ss[field_nonzero_eq] >>
  `field_div r y z IN r.carrier /\
   r.sum.exp r.prod.id 2 IN r.carrier` by
    metis_tac[field_div_element, field_num_element] >>
  `r.prod.op (r.sum.exp r.prod.id 2) (field_div r y z) <> r.sum.id` by
    metis_tac[pairing_tangent_denominator] >>
  `r.sum.exp r.prod.id 2 <> r.sum.id /\ field_div r y z <> r.sum.id` by
    metis_tac[field_mult_eq_zero] >>
  `y <> r.sum.id` by metis_tac[field_div_eq_zero] >>
  `r.prod.op y z IN r.carrier /\ r.prod.op y z <> r.sum.id` by
    metis_tac[field_mult_element, field_mult_eq_zero] >>
  metis_tac[field_mult_eq_zero]
QED

Theorem pairing_fraction_product_value:
  Field (r:'a ring) /\ a IN r.carrier /\ c IN r.carrier /\
  b IN ring_nonzero r /\ d IN ring_nonzero r ==>
  field_div r (r.prod.op a c) (r.prod.op b d) =
  r.prod.op (field_div r a b) (field_div r c d)
Proof
  strip_tac >>
  `b IN r.carrier /\ d IN r.carrier` by
    metis_tac[field_nonzero_element] >>
  `field_div r a b IN r.carrier /\ r.prod.op a c IN r.carrier` by
    metis_tac[field_div_element, field_mult_element] >>
  `r.prod.op (field_div r a b) (field_div r c d) =
   field_div r (r.prod.op (field_div r a b) c) d` by
    metis_tac[field_div_lmult] >>
  `r.prod.op (field_div r a b) c = field_div r (r.prod.op a c) b` by
    metis_tac[field_div_rmult] >>
  `field_div r (field_div r (r.prod.op a c) b) d =
   field_div r (r.prod.op a c) (r.prod.op b d)` by
    metis_tac[field_div_ldiv] >>
  metis_tac[]
QED

Theorem pairing_fraction_square_step:
  Field (r:'a ring) /\ a IN r.carrier /\ c IN r.carrier /\
  b IN ring_nonzero r /\ d IN ring_nonzero r ==>
  field_div r (r.prod.op (r.prod.op a a) c)
              (r.prod.op (r.prod.op b b) d) =
  r.prod.op (r.prod.op (field_div r a b) (field_div r a b))
            (field_div r c d)
Proof
  strip_tac >>
  `b IN r.carrier` by metis_tac[field_nonzero_element] >>
  `r.prod.op a a IN r.carrier /\ r.prod.op b b IN ring_nonzero r` by
    metis_tac[field_mult_element, field_mult_nonzero] >>
  metis_tac[pairing_fraction_product_value]
QED

Overload "+"[local] = ``bls12381_fp12.sum.op``
Overload "-"[local] =
  ``\x y. bls12381_fp12.sum.op x (bls12381_fp12.sum.inv y)``
Overload "*"[local] = ``bls12381_fp12.prod.op``
Overload "##"[local] =
  ``bls12381_fp12.sum.exp bls12381_fp12.prod.id``

val bls_fp12_refine_tac =
  rpt (FIRST [match_mp_tac fp12_bls_sub,
              match_mp_tac fp12_rep_bls12381_mul,
              match_mp_tac fp12_bls_add,
              match_mp_tac fp12_rep_bls12381_scale] >> conj_tac) >>
  asm_rewrite_tac[];

Theorem bls12381_pairing_line_secant_field:
  fp12_rep bls12381_p x1 X1 /\ fp12_rep bls12381_p y1 Y1 /\
  fp12_rep bls12381_p z1 Z1 /\ fp12_rep bls12381_p x2 X2 /\
  fp12_rep bls12381_p y2 Y2 /\ fp12_rep bls12381_p z2 Z2 /\
  fp12_rep bls12381_p xt Xt /\ fp12_rep bls12381_p yt Yt /\
  fp12_rep bls12381_p zt Zt /\
  X2 * Z1 - X1 * Z2 <> bls12381_fp12.sum.id ==>
  fp12_rep bls12381_p
    (FST (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
    ((Y2 * Z1 - Y1 * Z2) * (Xt * Z1 - X1 * Zt) -
     (X2 * Z1 - X1 * Z2) * (Yt * Z1 - Y1 * Zt)) /\
  fp12_rep bls12381_p
    (SND (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
    (((X2 * Z1 - X1 * Z2) * Zt) * Z1)
Proof
  strip_tac >>
  `fp12_rep bls12381_p
    (bls12381$poly12_sub (bls12381$poly12_mul x2 z1)
                       (bls12381$poly12_mul x1 z2))
    (X2 * Z1 - X1 * Z2)` by bls_fp12_refine_tac >>
  `bls12381$poly12_sub (bls12381$poly12_mul x2 z1)
    (bls12381$poly12_mul x1 z2) <> bls12381$poly12_zero` by
    metis_tac[fp12_rep_unique, fp12_bls12381_identities] >>
  asm_simp_tac std_ss[bls12381Theory.poly12_linefunc_def, LET_THM] >>
  conj_tac >> bls_fp12_refine_tac
QED

Theorem bls12381_pairing_line_vertical_field:
  fp12_rep bls12381_p x1 X1 /\ fp12_rep bls12381_p y1 Y1 /\
  fp12_rep bls12381_p z1 Z1 /\ fp12_rep bls12381_p x2 X2 /\
  fp12_rep bls12381_p y2 Y2 /\ fp12_rep bls12381_p z2 Z2 /\
  fp12_rep bls12381_p xt Xt /\ fp12_rep bls12381_p yt Yt /\
  fp12_rep bls12381_p zt Zt /\
  X2 * Z1 - X1 * Z2 = bls12381_fp12.sum.id /\
  Y2 * Z1 - Y1 * Z2 <> bls12381_fp12.sum.id ==>
  fp12_rep bls12381_p
    (FST (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
    (Xt * Z1 - X1 * Zt) /\
  fp12_rep bls12381_p
    (SND (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
    (Z1 * Zt)
Proof
  strip_tac >>
  `fp12_rep bls12381_p
    (bls12381$poly12_sub (bls12381$poly12_mul x2 z1)
                       (bls12381$poly12_mul x1 z2))
    (X2 * Z1 - X1 * Z2)` by bls_fp12_refine_tac >>
  `fp12_rep bls12381_p
    (bls12381$poly12_sub (bls12381$poly12_mul y2 z1)
                       (bls12381$poly12_mul y1 z2))
    (Y2 * Z1 - Y1 * Z2)` by bls_fp12_refine_tac >>
  `bls12381$poly12_sub (bls12381$poly12_mul x2 z1)
     (bls12381$poly12_mul x1 z2) = bls12381$poly12_zero /\
   bls12381$poly12_sub (bls12381$poly12_mul y2 z1)
     (bls12381$poly12_mul y1 z2) <> bls12381$poly12_zero` by
    metis_tac[fp12_rep_tuple_unique, fp12_rep_unique,
              fp12_bls12381_identities] >>
  asm_simp_tac std_ss[bls12381Theory.poly12_linefunc_def, LET_THM] >>
  conj_tac >> bls_fp12_refine_tac
QED

Theorem bls12381_pairing_line_tangent_field:
  fp12_rep bls12381_p x1 X1 /\ fp12_rep bls12381_p y1 Y1 /\
  fp12_rep bls12381_p z1 Z1 /\ fp12_rep bls12381_p x2 X2 /\
  fp12_rep bls12381_p y2 Y2 /\ fp12_rep bls12381_p z2 Z2 /\
  fp12_rep bls12381_p xt Xt /\ fp12_rep bls12381_p yt Yt /\
  fp12_rep bls12381_p zt Zt /\
  X2 * Z1 - X1 * Z2 = bls12381_fp12.sum.id /\
  Y2 * Z1 - Y1 * Z2 = bls12381_fp12.sum.id ==>
  fp12_rep bls12381_p
    (FST (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
    ((##3 * (X1 * X1)) * (Xt * Z1 - X1 * Zt) -
     (##2 * (Y1 * Z1)) * (Yt * Z1 - Y1 * Zt)) /\
  fp12_rep bls12381_p
    (SND (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
    (((##2 * (Y1 * Z1)) * Zt) * Z1)
Proof
  strip_tac >>
  `2 < bls12381_p /\ 3 < bls12381_p` by
    (REWRITE_TAC[bls12381_p_def] >> CONV_TAC numLib.REDUCE_CONV) >>
  `fp12_rep bls12381_p
    (bls12381$poly12_sub (bls12381$poly12_mul x2 z1)
                       (bls12381$poly12_mul x1 z2))
    (X2 * Z1 - X1 * Z2)` by bls_fp12_refine_tac >>
  `fp12_rep bls12381_p
    (bls12381$poly12_sub (bls12381$poly12_mul y2 z1)
                       (bls12381$poly12_mul y1 z2))
    (Y2 * Z1 - Y1 * Z2)` by bls_fp12_refine_tac >>
  `bls12381$poly12_sub (bls12381$poly12_mul x2 z1)
     (bls12381$poly12_mul x1 z2) = bls12381$poly12_zero /\
   bls12381$poly12_sub (bls12381$poly12_mul y2 z1)
     (bls12381$poly12_mul y1 z2) = bls12381$poly12_zero` by
    metis_tac[fp12_rep_tuple_unique, fp12_bls12381_identities] >>
  asm_simp_tac std_ss
    [bls12381Theory.poly12_linefunc_def, LET_THM,
     bls12381Theory.poly12_sqr_def] >>
  conj_tac >> bls_fp12_refine_tac
QED

Theorem bls12381_pairing_line_secant_normalized:
  fp12_rep bls12381_p x1 X1 /\ fp12_rep bls12381_p y1 Y1 /\
  fp12_rep bls12381_p z1 Z1 /\ fp12_rep bls12381_p x2 X2 /\
  fp12_rep bls12381_p y2 Y2 /\ fp12_rep bls12381_p z2 Z2 /\
  fp12_rep bls12381_p xt Xt /\ fp12_rep bls12381_p yt Yt /\
  fp12_rep bls12381_p zt Zt /\
  Z1 <> bls12381_fp12.sum.id /\ Z2 <> bls12381_fp12.sum.id /\
  Zt <> bls12381_fp12.sum.id /\
  X2 * Z1 - X1 * Z2 <> bls12381_fp12.sum.id ==>
  ?N D.
    fp12_rep bls12381_p
      (FST (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt))) N /\
    fp12_rep bls12381_p
      (SND (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt))) D /\
    D IN ring_nonzero bls12381_fp12 /\
    field_div bls12381_fp12 N D =
    bls12381_fp12.sum.inv
      (pairing_affine_line bls12381_fp12
        (sw_slope bls12381_fp12 bls12381_fp12.sum.id
          (field_div bls12381_fp12 X1 Z1)
          (field_div bls12381_fp12 Y1 Z1)
          (field_div bls12381_fp12 X2 Z2)
          (field_div bls12381_fp12 Y2 Z2))
        (field_div bls12381_fp12 X1 Z1)
        (field_div bls12381_fp12 Y1 Z1)
        (field_div bls12381_fp12 Xt Zt)
        (field_div bls12381_fp12 Yt Zt))
Proof
  REWRITE_TAC[pairing_affine_line_def] >>
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `X1 IN bls12381_fp12.carrier /\ Y1 IN bls12381_fp12.carrier /\
   Z1 IN bls12381_fp12.carrier /\ X2 IN bls12381_fp12.carrier /\
   Y2 IN bls12381_fp12.carrier /\ Z2 IN bls12381_fp12.carrier /\
   Xt IN bls12381_fp12.carrier /\ Yt IN bls12381_fp12.carrier /\
   Zt IN bls12381_fp12.carrier` by
    metis_tac[fp12_rep_bls12381_iff] >>
  `sw_slope bls12381_fp12 bls12381_fp12.sum.id
     (field_div bls12381_fp12 X1 Z1) (field_div bls12381_fp12 Y1 Z1)
     (field_div bls12381_fp12 X2 Z2) (field_div bls12381_fp12 Y2 Z2) =
   field_div bls12381_fp12
     (Y2 * Z1 - Y1 * Z2) (X2 * Z1 - X1 * Z2)` by
    (match_mp_tac pairing_homogeneous_secant_native_slope >>
     asm_simp_tac bool_ss[EVERY_DEF]) >>
  `X2 * Z1 - X1 * Z2 IN bls12381_fp12.carrier /\
   Y2 * Z1 - Y1 * Z2 IN bls12381_fp12.carrier` by
    (conj_tac >> pairing_field_closed_tac) >>
  `Z1 IN ring_nonzero bls12381_fp12 /\
   Zt IN ring_nonzero bls12381_fp12 /\
   X2 * Z1 - X1 * Z2 IN ring_nonzero bls12381_fp12` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `((X2 * Z1 - X1 * Z2) * Zt) * Z1 IN ring_nonzero bls12381_fp12` by
    metis_tac[field_mult_nonzero] >>
  qexists_tac
    `(Y2 * Z1 - Y1 * Z2) * (Xt * Z1 - X1 * Zt) -
     (X2 * Z1 - X1 * Z2) * (Yt * Z1 - Y1 * Zt)` >>
  qexists_tac `((X2 * Z1 - X1 * Z2) * Zt) * Z1` >>
  `fp12_rep bls12381_p
     (FST (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
     ((Y2 * Z1 - Y1 * Z2) * (Xt * Z1 - X1 * Zt) -
      (X2 * Z1 - X1 * Z2) * (Yt * Z1 - Y1 * Zt)) /\
   fp12_rep bls12381_p
     (SND (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
     (((X2 * Z1 - X1 * Z2) * Zt) * Z1)` by
    (match_mp_tac bls12381_pairing_line_secant_field >>
     asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >> REWRITE_TAC[field_div_def] >>
  match_mp_tac
    (REWRITE_RULE[field_div_def] pairing_homogeneous_secant_value) >>
  asm_simp_tac bool_ss[EVERY_DEF]
QED

Theorem bls12381_pairing_infinity:
  bls12381$pairing (qx,qy,bls12381$f2zero) p = bls12381$poly12_one /\
  bls12381$pairing q (px,py,0) = bls12381$poly12_one
Proof
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `fp12_rep bls12381_p
    (bls12381$final_exponentiation bls12381$poly12_one)
    bls12381_fp12.prod.id` by
    metis_tac[fp12_rep_bls12381_final_exponentiation,
              fp12_bls12381_identities, field_one_exp] >>
  `bls12381$final_exponentiation bls12381$poly12_one =
   bls12381$poly12_one` by
    metis_tac[fp12_rep_tuple_unique, fp12_bls12381_identities] >>
  REWRITE_TAC[bls12381Theory.pairing_def] >>
  asm_simp_tac std_ss[bls12381_pairing_miller_infinity]
QED

Theorem bls12381_pairing_line_vertical_normalized:
  fp12_rep bls12381_p x1 X1 /\ fp12_rep bls12381_p y1 Y1 /\
  fp12_rep bls12381_p z1 Z1 /\ fp12_rep bls12381_p x2 X2 /\
  fp12_rep bls12381_p y2 Y2 /\ fp12_rep bls12381_p z2 Z2 /\
  fp12_rep bls12381_p xt Xt /\ fp12_rep bls12381_p yt Yt /\
  fp12_rep bls12381_p zt Zt /\
  Z1 <> bls12381_fp12.sum.id /\ Zt <> bls12381_fp12.sum.id /\
  X2 * Z1 - X1 * Z2 = bls12381_fp12.sum.id /\
  Y2 * Z1 - Y1 * Z2 <> bls12381_fp12.sum.id ==>
  ?N D.
    fp12_rep bls12381_p
      (FST (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt))) N /\
    fp12_rep bls12381_p
      (SND (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt))) D /\
    D IN ring_nonzero bls12381_fp12 /\
    field_div bls12381_fp12 N D =
    pairing_vertical bls12381_fp12
      (ECAffine (field_div bls12381_fp12 X1 Z1)
                (field_div bls12381_fp12 Y1 Z1))
      (field_div bls12381_fp12 Xt Zt)
Proof
  REWRITE_TAC[pairing_vertical_def] >> strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `X1 IN bls12381_fp12.carrier /\ Z1 IN bls12381_fp12.carrier /\
   Xt IN bls12381_fp12.carrier /\ Zt IN bls12381_fp12.carrier` by
    metis_tac[fp12_rep_bls12381_iff] >>
  `Z1 IN ring_nonzero bls12381_fp12 /\
   Zt IN ring_nonzero bls12381_fp12` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `Z1 * Zt IN ring_nonzero bls12381_fp12` by
    metis_tac[field_mult_nonzero] >>
  `fp12_rep bls12381_p
     (FST (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
     (Xt * Z1 - X1 * Zt) /\
   fp12_rep bls12381_p
     (SND (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
     (Z1 * Zt)` by
    (match_mp_tac bls12381_pairing_line_vertical_field >>
     asm_rewrite_tac[]) >>
  qexists_tac `Xt * Z1 - X1 * Zt` >> qexists_tac `Z1 * Zt` >>
  asm_rewrite_tac[] >> REWRITE_TAC[field_div_def] >>
  match_mp_tac
    (REWRITE_RULE[field_div_def] pairing_homogeneous_vertical_value) >>
  asm_simp_tac bool_ss[EVERY_DEF]
QED

(* A nonzero tangent denominator is explicit.  In particular this is not
   a claim that the executable 0/0 tangent case is a regular line value. *)
Theorem bls12381_pairing_line_tangent_normalized:
  fp12_rep bls12381_p x1 X1 /\ fp12_rep bls12381_p y1 Y1 /\
  fp12_rep bls12381_p z1 Z1 /\ fp12_rep bls12381_p x2 X2 /\
  fp12_rep bls12381_p y2 Y2 /\ fp12_rep bls12381_p z2 Z2 /\
  fp12_rep bls12381_p xt Xt /\ fp12_rep bls12381_p yt Yt /\
  fp12_rep bls12381_p zt Zt /\
  Z1 <> bls12381_fp12.sum.id /\ Z2 <> bls12381_fp12.sum.id /\
  Zt <> bls12381_fp12.sum.id /\
  X2 * Z1 - X1 * Z2 = bls12381_fp12.sum.id /\
  Y2 * Z1 - Y1 * Z2 = bls12381_fp12.sum.id /\
  ##2 * (Y1 * Z1) <> bls12381_fp12.sum.id ==>
  ?N D.
    fp12_rep bls12381_p
      (FST (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt))) N /\
    fp12_rep bls12381_p
      (SND (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt))) D /\
    D IN ring_nonzero bls12381_fp12 /\
    field_div bls12381_fp12 N D =
    bls12381_fp12.sum.inv
      (pairing_affine_line bls12381_fp12
        (sw_slope bls12381_fp12 bls12381_fp12.sum.id
          (field_div bls12381_fp12 X1 Z1)
          (field_div bls12381_fp12 Y1 Z1)
          (field_div bls12381_fp12 X1 Z1)
          (field_div bls12381_fp12 Y1 Z1))
        (field_div bls12381_fp12 X1 Z1)
        (field_div bls12381_fp12 Y1 Z1)
        (field_div bls12381_fp12 Xt Zt)
        (field_div bls12381_fp12 Yt Zt))
Proof
  REWRITE_TAC[pairing_affine_line_def] >> strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `X1 IN bls12381_fp12.carrier /\ Y1 IN bls12381_fp12.carrier /\
   Z1 IN bls12381_fp12.carrier /\ Xt IN bls12381_fp12.carrier /\
   Yt IN bls12381_fp12.carrier /\ Zt IN bls12381_fp12.carrier` by
    metis_tac[fp12_rep_bls12381_iff] >>
  `sw_slope bls12381_fp12 bls12381_fp12.sum.id
     (field_div bls12381_fp12 X1 Z1) (field_div bls12381_fp12 Y1 Z1)
     (field_div bls12381_fp12 X1 Z1) (field_div bls12381_fp12 Y1 Z1) =
   field_div bls12381_fp12 (##3 * (X1 * X1)) (##2 * (Y1 * Z1))` by
    (match_mp_tac pairing_homogeneous_tangent_native_slope >>
     asm_simp_tac bool_ss[EVERY_DEF]) >>
  `##2 IN bls12381_fp12.carrier /\ ##3 IN bls12381_fp12.carrier` by
    metis_tac[field_num_element] >>
  `##2 * (Y1 * Z1) IN bls12381_fp12.carrier /\
   ##3 * (X1 * X1) IN bls12381_fp12.carrier` by
    (conj_tac >> pairing_field_closed_tac) >>
  `Z1 IN ring_nonzero bls12381_fp12 /\
   Zt IN ring_nonzero bls12381_fp12 /\
   ##2 * (Y1 * Z1) IN ring_nonzero bls12381_fp12` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `((##2 * (Y1 * Z1)) * Zt) * Z1 IN ring_nonzero bls12381_fp12` by
    metis_tac[field_mult_nonzero] >>
  `fp12_rep bls12381_p
     (FST (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
     ((##3 * (X1 * X1)) * (Xt * Z1 - X1 * Zt) -
      (##2 * (Y1 * Z1)) * (Yt * Z1 - Y1 * Zt)) /\
   fp12_rep bls12381_p
     (SND (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
     (((##2 * (Y1 * Z1)) * Zt) * Z1)` by
    (match_mp_tac bls12381_pairing_line_tangent_field >>
     asm_rewrite_tac[]) >>
  qexists_tac
    `(##3 * (X1 * X1)) * (Xt * Z1 - X1 * Zt) -
     (##2 * (Y1 * Z1)) * (Yt * Z1 - Y1 * Zt)` >>
  qexists_tac `((##2 * (Y1 * Z1)) * Zt) * Z1` >>
  asm_rewrite_tac[] >> REWRITE_TAC[field_div_def] >>
  match_mp_tac
    (REWRITE_RULE[field_div_def] pairing_homogeneous_secant_value) >>
  asm_simp_tac bool_ss[EVERY_DEF]
QED

(* Exact field refinements of the two executable numerator/denominator
   updates.  Only denominators must be nonzero; zero numerators are allowed.
   The line inputs are represented field values, not assumed correctness
   of a line implementation or of a canonical Miller function. *)
Theorem bls12381_pairing_accumulator_mul:
  fp12_rep bls12381_p f_num fnv /\ fp12_rep bls12381_p f_den fdv /\
  fp12_rep bls12381_p n_line lnv /\ fp12_rep bls12381_p d_line ldv /\
  fdv <> bls12381_fp12.sum.id /\ ldv <> bls12381_fp12.sum.id ==>
  fp12_rep bls12381_p (bls12381$poly12_mul f_num n_line) (fnv * lnv) /\
  fp12_rep bls12381_p (bls12381$poly12_mul f_den d_line) (fdv * ldv) /\
  fdv * ldv IN ring_nonzero bls12381_fp12 /\
  field_div bls12381_fp12 (fnv * lnv) (fdv * ldv) =
    field_div bls12381_fp12 fnv fdv * field_div bls12381_fp12 lnv ldv
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `fnv IN bls12381_fp12.carrier /\ fdv IN bls12381_fp12.carrier /\
   lnv IN bls12381_fp12.carrier /\ ldv IN bls12381_fp12.carrier` by
    metis_tac[fp12_rep_bls12381_iff] >>
  `fdv IN ring_nonzero bls12381_fp12 /\
   ldv IN ring_nonzero bls12381_fp12` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `fp12_rep bls12381_p (bls12381$poly12_mul f_num n_line) (fnv * lnv) /\
   fp12_rep bls12381_p (bls12381$poly12_mul f_den d_line) (fdv * ldv)` by
    metis_tac[fp12_rep_bls12381_mul] >>
  `fdv * ldv IN ring_nonzero bls12381_fp12` by
    metis_tac[field_mult_nonzero] >>
  asm_rewrite_tac[] >>
  match_mp_tac pairing_fraction_product_value >> asm_rewrite_tac[]
QED

Theorem bls12381_pairing_accumulator_sqr:
  fp12_rep bls12381_p f_num fnv /\ fp12_rep bls12381_p f_den fdv /\
  fp12_rep bls12381_p n_line lnv /\ fp12_rep bls12381_p d_line ldv /\
  fdv <> bls12381_fp12.sum.id /\ ldv <> bls12381_fp12.sum.id ==>
  fp12_rep bls12381_p
    (bls12381$poly12_mul (bls12381$poly12_sqr f_num) n_line)
    ((fnv * fnv) * lnv) /\
  fp12_rep bls12381_p
    (bls12381$poly12_mul (bls12381$poly12_sqr f_den) d_line)
    ((fdv * fdv) * ldv) /\
  (fdv * fdv) * ldv IN ring_nonzero bls12381_fp12 /\
  field_div bls12381_fp12 ((fnv * fnv) * lnv) ((fdv * fdv) * ldv) =
    (field_div bls12381_fp12 fnv fdv * field_div bls12381_fp12 fnv fdv) *
    field_div bls12381_fp12 lnv ldv
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `fnv IN bls12381_fp12.carrier /\ fdv IN bls12381_fp12.carrier /\
   lnv IN bls12381_fp12.carrier /\ ldv IN bls12381_fp12.carrier` by
    metis_tac[fp12_rep_bls12381_iff] >>
  `fdv IN ring_nonzero bls12381_fp12 /\
   ldv IN ring_nonzero bls12381_fp12` by
    asm_simp_tac bool_ss[field_nonzero_eq] >>
  `fp12_rep bls12381_p (bls12381$poly12_sqr f_num) (fnv * fnv) /\
   fp12_rep bls12381_p (bls12381$poly12_sqr f_den) (fdv * fdv)` by
    metis_tac[fp12_rep_bls12381_sqr] >>
  `fp12_rep bls12381_p
     (bls12381$poly12_mul (bls12381$poly12_sqr f_num) n_line)
     ((fnv * fnv) * lnv) /\
   fp12_rep bls12381_p
     (bls12381$poly12_mul (bls12381$poly12_sqr f_den) d_line)
     ((fdv * fdv) * ldv)` by
    metis_tac[fp12_rep_bls12381_mul] >>
  `fdv * fdv IN ring_nonzero bls12381_fp12` by
    metis_tac[field_mult_nonzero] >>
  `(fdv * fdv) * ldv IN ring_nonzero bls12381_fp12` by
    metis_tac[field_mult_nonzero] >>
  asm_rewrite_tac[] >>
  match_mp_tac pairing_fraction_square_step >> asm_rewrite_tac[]
QED

(* Geometric denominators and the executable homogeneous-line denominator are
   different objects.  The former may be removed only after its nonzero,
   sixth-Frobenius-fixed obligations have been proved. *)
Theorem bls12381_pairing_factor_final_value[local]:
  P <> ECInfinity /\ Q <> ECInfinity /\
  pairing_fraction_regular bls12381_fp12
    (pairing_factor bls12381_fp12 [] [4] P Q x y) /\
  pairing_fraction_value bls12381_fp12
    (pairing_factor bls12381_fp12 [] [4] P Q x y) = SOME z /\
  bls12381_fp12.prod.exp
    (pairing_vertical bls12381_fp12
      (sw_add bls12381_fp12 [] ([4]:num list) P Q) x)
    (arithmetic$EXP bls12381_p 6) =
  pairing_vertical bls12381_fp12
    (sw_add bls12381_fp12 [] ([4]:num list) P Q) x ==>
  bls12381_pairing_final z =
  bls12381_pairing_final (pairing_chord bls12381_fp12 [] P Q x y)
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `pairing_factor bls12381_fp12 [] [4] P Q x y =
   (pairing_chord bls12381_fp12 [] P Q x y,
    pairing_vertical bls12381_fp12
      (sw_add bls12381_fp12 [] ([4]:num list) P Q) x)` by
    ASM_SIMP_TAC std_ss[pairing_factor_def] >>
  `pairing_chord bls12381_fp12 [] P Q x y IN ring_nonzero bls12381_fp12 /\
   pairing_vertical bls12381_fp12
     (sw_add bls12381_fp12 [] ([4]:num list) P Q) x
     IN ring_nonzero bls12381_fp12` by
    fs[pairing_fraction_regular_def] >>
  `pairing_chord bls12381_fp12 [] P Q x y IN bls12381_fp12.carrier /\
   pairing_vertical bls12381_fp12
     (sw_add bls12381_fp12 [] ([4]:num list) P Q) x <>
       bls12381_fp12.sum.id` by
    metis_tac[field_nonzero_element, field_nonzero_eq] >>
  `z = bls12381_fp12.prod.op
     (pairing_chord bls12381_fp12 [] P Q x y)
     (Inv bls12381_fp12
       (pairing_vertical bls12381_fp12
         (sw_add bls12381_fp12 [] ([4]:num list) P Q) x))` by
    fs[pairing_fraction_value_def] >>
  metis_tac[bls12381_pairing_final_vertical_elimination]
QED

Theorem pairing_fraction_numerator_nonzero[local]:
  Field (r:'a ring) /\ n IN r.carrier /\ d IN ring_nonzero r /\
  field_div r n d IN ring_nonzero r ==> n IN ring_nonzero r
Proof
  strip_tac >>
  `field_div r n d <> r.sum.id` by metis_tac[field_nonzero_eq] >>
  `n <> r.sum.id` by metis_tac[field_div_eq_zero] >>
  asm_simp_tac bool_ss[field_nonzero_eq]
QED

(* This transports total decoding, not validity of a zero projective vector.
   The finite cast theorem below separately establishes a strict native
   projective representation. *)
Theorem pairing_field_homo_projective_decode[local]:
  Field (r:'a ring) /\ Field (s:'b ring) /\ FieldHomo f r s /\
  EVERY (\z. z IN r.carrier) [cx;cy;cz] ==>
  sw_map_point f (sw_projective_to_point r (cx,cy,cz)) =
    sw_projective_to_point s (f cx,f cy,f cz)
Proof
  simp_tac std_ss[EVERY_DEF] >> strip_tac >>
  `f cz = s.sum.id <=> cz = r.sum.id` by metis_tac[field_homo_eq_zero] >>
  Cases_on `cz = r.sum.id`
  >- ASM_SIMP_TAC bool_ss[sw_projective_to_point_def, sw_map_point_def] >>
  `cz IN ring_nonzero r` by asm_simp_tac bool_ss[field_nonzero_eq] >>
  `f (field_div r cx cz) = field_div s (f cx) (f cz) /\
   f (field_div r cy cz) = field_div s (f cy) (f cz)` by
    metis_tac[pairing_field_homo_division] >>
  ASM_SIMP_TAC bool_ss
    [sw_projective_to_point_def, sw_map_point_def, GSYM field_div_def]
QED

Theorem bls12381_pairing_cast_finite:
  bls12381_g1_rep p P /\ P <> ECInfinity /\
  bls12381$cast_g1_to_fq12 p = (tx,ty,tz) ==>
  ?cx cy cz.
    fp12_rep bls12381_p tx cx /\ fp12_rep bls12381_p ty cy /\
    fp12_rep bls12381_p tz cz /\ cz <> bls12381_fp12.sum.id /\
    sw_projective_rep bls12381_fp12 [] [4] (cx,cy,cz)
      (bls12381_pairing_base_embedding P)
Proof
  PairCases_on `p` >> strip_tac >>
  `p2 <> 0` by (CCONTR_TAC >> fs[bls12381_g1_rep_def]) >>
  `p0 < bls12381_p /\ p1 < bls12381_p /\ p2 < bls12381_p` by
    metis_tac[bls12381_g1_rep_finite_canonical, bls12381_g1_parameters] >>
  `p0 IN bls12381_base_field.carrier /\
   p1 IN bls12381_base_field.carrier /\
   p2 IN bls12381_base_field.carrier /\
   sw_projective_to_point bls12381_base_field (p0,p1,p2) = P` by
    fs[bls12381_g1_rep_def, sw_projective_rep_def, sw_projective_valid_def] >>
  `Field bls12381_base_field /\ Field bls12381_fp12` by
    metis_tac[bls12381_base_field_field, bls12381_fp12_finite_field,
              finite_field_is_field] >>
  `fp12_rep bls12381_p tx (poly_chop (GF bls12381_p) [p0]) /\
   fp12_rep bls12381_p ty (poly_chop (GF bls12381_p) [p1]) /\
   fp12_rep bls12381_p tz (poly_chop (GF bls12381_p) [p2])` by
    metis_tac[fp12_rep_bls12381_cast_g1, bls12381_pairing_base_field_num] >>
  `poly_chop (GF bls12381_p) [p2] <> bls12381_fp12.sum.id` by
    ASM_SIMP_TAC (srw_ss())
      [bls12381_pairing_field_constants, poly_chop_def, zero_poly_def, GF_eval] >>
  `sw_projective_to_point bls12381_fp12
     (poly_chop (GF bls12381_p) [p0],
      poly_chop (GF bls12381_p) [p1],
      poly_chop (GF bls12381_p) [p2]) =
   bls12381_pairing_base_embedding P` by
    (mp_tac (BETA_RULE (Q.INST
       [`r` |-> `bls12381_base_field`, `s` |-> `bls12381_fp12`,
        `f` |-> `\c. poly_chop (GF bls12381_p) [c]`,
        `cx` |-> `p0`, `cy` |-> `p1`, `cz` |-> `p2`]
       (INST_TYPE [alpha |-> ``:num``, beta |-> ``:num list``]
         pairing_field_homo_projective_decode))) >>
     asm_simp_tac std_ss
       [EVERY_DEF, bls12381_pairing_base_field_homo,
        bls12381_pairing_base_embedding_def] >>
     metis_tac[]) >>
  `sw_on_curve bls12381_fp12 [] [4] (bls12381_pairing_base_embedding P)` by
    metis_tac[bls12381_pairing_base_embedding_member,
              bls12381_g1_rep_member, bls12381_fp12_curve_group_def,
              sw_group_carrier, sw_points_member] >>
  `poly_chop (GF bls12381_p) [p0] IN bls12381_fp12.carrier /\
   poly_chop (GF bls12381_p) [p1] IN bls12381_fp12.carrier /\
   poly_chop (GF bls12381_p) [p2] IN bls12381_fp12.carrier` by
    metis_tac[fp12_rep_bls12381_iff] >>
  qexists_tac `poly_chop (GF bls12381_p) [p0]` >>
  qexists_tac `poly_chop (GF bls12381_p) [p1]` >>
  qexists_tac `poly_chop (GF bls12381_p) [p2]` >>
  ASM_SIMP_TAC std_ss[sw_projective_rep_def, sw_projective_valid_def]
QED

Theorem bls12381_pairing_twist_finite_rep:
  bls12381_g2_rep r pt /\ bls12381_twist_embedding pt <> ECInfinity /\
  bls12381$twist r = (tx,ty,tz) ==>
  ?cx cy cz.
    fp12_rep bls12381_p tx cx /\ fp12_rep bls12381_p ty cy /\
    fp12_rep bls12381_p tz cz /\ cz <> bls12381_fp12.sum.id /\
    sw_projective_rep bls12381_fp12 [] [4] (cx,cy,cz)
      (bls12381_twist_embedding pt)
Proof
  strip_tac >>
  `pt <> ECInfinity` by
    metis_tac[bls12381_pairing_twist_embedding_infinity] >>
  qsuff_tac
    `?cx cy cz.
       fp12_rep bls12381_p tx cx /\ fp12_rep bls12381_p ty cy /\
       fp12_rep bls12381_p tz cz /\
       sw_projective_to_point bls12381_fp12 (cx,cy,cz) =
         bls12381_twist_embedding pt`
  >- (disch_then
        (qx_choose_then `cx`
          (qx_choose_then `cy` (qx_choose_then `cz` strip_assume_tac))) >>
      `cz <> bls12381_fp12.sum.id` by
        (CCONTR_TAC >> fs[sw_projective_to_point_def]) >>
      `pt IN bls12381_g2_group.carrier` by
        metis_tac[bls12381_g2_rep_member] >>
      `bls12381_twist_embedding pt IN
         pairing_antifixed_source bls12381_fp12 [] [4]
           (\z. bls12381_fp12.prod.exp z (arithmetic$EXP bls12381_p 6))` by
        metis_tac[bls12381_pairing_source_member] >>
      `sw_on_curve bls12381_fp12 [] [4] (bls12381_twist_embedding pt)` by
        fs[pairing_antifixed_source_def] >>
      `cx IN bls12381_fp12.carrier /\ cy IN bls12381_fp12.carrier /\
       cz IN bls12381_fp12.carrier` by metis_tac[fp12_rep_bls12381_iff] >>
      qexists_tac `cx` >> qexists_tac `cy` >> qexists_tac `cz` >>
      ASM_SIMP_TAC std_ss[sw_projective_rep_def, sw_projective_valid_def]) >>
  metis_tac[bls12381_pairing_finite_twist]
QED

(* These are images of the true geometric factor, not of a binary-defined
   surrogate.  Both the sign and the omitted vertical denominator are
   discharged before the accumulator can use the result. *)
Theorem bls12381_pairing_line_tangent_final:
  fp12_rep bls12381_p x1 X1 /\ fp12_rep bls12381_p y1 Y1 /\
  fp12_rep bls12381_p z1 Z1 /\ fp12_rep bls12381_p xt Xt /\
  fp12_rep bls12381_p yt Yt /\ fp12_rep bls12381_p zt Zt /\
  sw_projective_rep bls12381_fp12 [] [4] (X1,Y1,Z1) (ECAffine u v) /\
  sw_projective_rep bls12381_fp12 [] [4] (Xt,Yt,Zt) (ECAffine ex ey) /\
  v <> bls12381_fp12.sum.inv v /\
  pairing_fraction_regular bls12381_fp12
    (pairing_factor bls12381_fp12 [] [4]
      (ECAffine u v) (ECAffine u v) ex ey) /\
  pairing_fraction_value bls12381_fp12
    (pairing_factor bls12381_fp12 [] [4]
      (ECAffine u v) (ECAffine u v) ex ey) = SOME w /\
  bls12381_fp12.prod.exp
    (pairing_vertical bls12381_fp12
      (sw_add bls12381_fp12 [] ([4]:num list)
        (ECAffine u v) (ECAffine u v)) ex)
    (arithmetic$EXP bls12381_p 6) =
  pairing_vertical bls12381_fp12
    (sw_add bls12381_fp12 [] ([4]:num list)
      (ECAffine u v) (ECAffine u v)) ex ==>
  ?nval dval.
    fp12_rep bls12381_p
      (FST (bls12381$poly12_linefunc (x1,y1,z1) (x1,y1,z1) (xt,yt,zt)))
      nval /\
    fp12_rep bls12381_p
      (SND (bls12381$poly12_linefunc (x1,y1,z1) (x1,y1,z1) (xt,yt,zt)))
      dval /\
    nval IN ring_nonzero bls12381_fp12 /\
    dval IN ring_nonzero bls12381_fp12 /\
    bls12381_pairing_final (field_div bls12381_fp12 nval dval) =
      bls12381_pairing_final w
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `X1 IN bls12381_fp12.carrier /\ Y1 IN bls12381_fp12.carrier /\
   Z1 IN bls12381_fp12.carrier /\ Xt IN bls12381_fp12.carrier /\
   Yt IN bls12381_fp12.carrier /\ Zt IN bls12381_fp12.carrier` by
    metis_tac[fp12_rep_bls12381_iff] >>
  `Z1 <> bls12381_fp12.sum.id /\ Zt <> bls12381_fp12.sum.id /\
   field_div bls12381_fp12 X1 Z1 = u /\
   field_div bls12381_fp12 Y1 Z1 = v /\
   field_div bls12381_fp12 Xt Zt = ex /\
   field_div bls12381_fp12 Yt Zt = ey` by
    full_simp_tac std_ss[sw_projective_rep_affine, GSYM field_div_def] >>
  `bls12381_fp12.prod.op X1 Z1 IN bls12381_fp12.carrier /\
   bls12381_fp12.prod.op Y1 Z1 IN bls12381_fp12.carrier` by
    ASM_SIMP_TAC bool_ss[field_mult_element] >>
  `bls12381_fp12.prod.op (bls12381_fp12.sum.exp bls12381_fp12.prod.id 2)
     (bls12381_fp12.prod.op Y1 Z1) <> bls12381_fp12.sum.id` by
    metis_tac[pairing_homogeneous_tangent_regular] >>
  mp_tac (Q.INST
    [`x2` |-> `x1`, `y2` |-> `y1`, `z2` |-> `z1`,
     `X2` |-> `X1`, `Y2` |-> `Y1`, `Z2` |-> `Z1`]
    bls12381_pairing_line_tangent_normalized) >>
  ASM_SIMP_TAC bool_ss[field_add_rneg] >>
  disch_then (qx_choose_then `nval` (qx_choose_then `dval` strip_assume_tac)) >>
  `pairing_chord bls12381_fp12 [] (ECAffine u v) (ECAffine u v) ex ey =
   pairing_affine_line bls12381_fp12
     (sw_slope bls12381_fp12 bls12381_fp12.sum.id u v u v) u v ex ey` by
    ASM_SIMP_TAC bool_ss[pairing_chord_def, bls12381_pairing_field_constants] >>
  `pairing_chord bls12381_fp12 [] (ECAffine u v) (ECAffine u v) ex ey
     IN ring_nonzero bls12381_fp12` by
    fs[pairing_fraction_regular_def, pairing_factor_def] >>
  `field_div bls12381_fp12 nval dval =
   bls12381_fp12.sum.inv
     (pairing_chord bls12381_fp12 [] (ECAffine u v) (ECAffine u v) ex ey)` by
    metis_tac[] >>
  `field_div bls12381_fp12 nval dval IN ring_nonzero bls12381_fp12` by
    metis_tac[field_neg_nonzero] >>
  `nval IN ring_nonzero bls12381_fp12` by
    metis_tac[pairing_fraction_numerator_nonzero, fp12_rep_bls12381_iff] >>
  `ECAffine u v <> ECInfinity` by simp[] >>
  `bls12381_pairing_final w =
   bls12381_pairing_final
     (pairing_chord bls12381_fp12 [] (ECAffine u v) (ECAffine u v) ex ey)` by
    metis_tac[bls12381_pairing_factor_final_value] >>
  qexists_tac `nval` >> qexists_tac `dval` >> asm_rewrite_tac[] >>
  metis_tac[bls12381_pairing_final_neg, field_nonzero_element]
QED

Theorem bls12381_pairing_line_secant_final:
  fp12_rep bls12381_p x1 X1 /\ fp12_rep bls12381_p y1 Y1 /\
  fp12_rep bls12381_p z1 Z1 /\ fp12_rep bls12381_p x2 X2 /\
  fp12_rep bls12381_p y2 Y2 /\ fp12_rep bls12381_p z2 Z2 /\
  fp12_rep bls12381_p xt Xt /\ fp12_rep bls12381_p yt Yt /\
  fp12_rep bls12381_p zt Zt /\
  sw_projective_rep bls12381_fp12 [] [4] (X1,Y1,Z1) (ECAffine u1 v1) /\
  sw_projective_rep bls12381_fp12 [] [4] (X2,Y2,Z2) (ECAffine u2 v2) /\
  sw_projective_rep bls12381_fp12 [] [4] (Xt,Yt,Zt) (ECAffine ex ey) /\
  u1 <> u2 /\
  pairing_fraction_regular bls12381_fp12
    (pairing_factor bls12381_fp12 [] [4]
      (ECAffine u1 v1) (ECAffine u2 v2) ex ey) /\
  pairing_fraction_value bls12381_fp12
    (pairing_factor bls12381_fp12 [] [4]
      (ECAffine u1 v1) (ECAffine u2 v2) ex ey) = SOME w /\
  bls12381_fp12.prod.exp
    (pairing_vertical bls12381_fp12
      (sw_add bls12381_fp12 [] ([4]:num list)
        (ECAffine u1 v1) (ECAffine u2 v2)) ex)
    (arithmetic$EXP bls12381_p 6) =
  pairing_vertical bls12381_fp12
    (sw_add bls12381_fp12 [] ([4]:num list)
      (ECAffine u1 v1) (ECAffine u2 v2)) ex ==>
  ?nval dval.
    fp12_rep bls12381_p
      (FST (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
      nval /\
    fp12_rep bls12381_p
      (SND (bls12381$poly12_linefunc (x1,y1,z1) (x2,y2,z2) (xt,yt,zt)))
      dval /\
    nval IN ring_nonzero bls12381_fp12 /\
    dval IN ring_nonzero bls12381_fp12 /\
    bls12381_pairing_final (field_div bls12381_fp12 nval dval) =
      bls12381_pairing_final w
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `X1 IN bls12381_fp12.carrier /\ Y1 IN bls12381_fp12.carrier /\
   Z1 IN bls12381_fp12.carrier /\ X2 IN bls12381_fp12.carrier /\
   Y2 IN bls12381_fp12.carrier /\ Z2 IN bls12381_fp12.carrier /\
   Xt IN bls12381_fp12.carrier /\ Yt IN bls12381_fp12.carrier /\
   Zt IN bls12381_fp12.carrier` by metis_tac[fp12_rep_bls12381_iff] >>
  `Z1 <> bls12381_fp12.sum.id /\ Z2 <> bls12381_fp12.sum.id /\
   Zt <> bls12381_fp12.sum.id /\
   field_div bls12381_fp12 X1 Z1 = u1 /\
   field_div bls12381_fp12 Y1 Z1 = v1 /\
   field_div bls12381_fp12 X2 Z2 = u2 /\
   field_div bls12381_fp12 Y2 Z2 = v2 /\
   field_div bls12381_fp12 Xt Zt = ex /\
   field_div bls12381_fp12 Yt Zt = ey` by
    full_simp_tac std_ss[sw_projective_rep_affine, GSYM field_div_def] >>
  `bls12381_fp12.sum.op (bls12381_fp12.prod.op X2 Z1)
     (bls12381_fp12.sum.inv (bls12381_fp12.prod.op X1 Z2)) <>
       bls12381_fp12.sum.id` by
    metis_tac[SIMP_RULE std_ss[EVERY_DEF]
                pairing_homogeneous_coordinate_equal] >>
  mp_tac bls12381_pairing_line_secant_normalized >>
  ASM_SIMP_TAC bool_ss[] >>
  disch_then (qx_choose_then `nval` (qx_choose_then `dval` strip_assume_tac)) >>
  `pairing_chord bls12381_fp12 []
     (ECAffine u1 v1) (ECAffine u2 v2) ex ey =
   pairing_affine_line bls12381_fp12
     (sw_slope bls12381_fp12 bls12381_fp12.sum.id u1 v1 u2 v2)
     u1 v1 ex ey` by
    ASM_SIMP_TAC bool_ss[pairing_chord_def, bls12381_pairing_field_constants] >>
  `pairing_chord bls12381_fp12 []
     (ECAffine u1 v1) (ECAffine u2 v2) ex ey IN ring_nonzero bls12381_fp12` by
    fs[pairing_fraction_regular_def, pairing_factor_def] >>
  `field_div bls12381_fp12 nval dval =
   bls12381_fp12.sum.inv
     (pairing_chord bls12381_fp12 []
       (ECAffine u1 v1) (ECAffine u2 v2) ex ey)` by metis_tac[] >>
  `field_div bls12381_fp12 nval dval IN ring_nonzero bls12381_fp12` by
    metis_tac[field_neg_nonzero] >>
  `nval IN ring_nonzero bls12381_fp12` by
    metis_tac[pairing_fraction_numerator_nonzero, fp12_rep_bls12381_iff] >>
  `ECAffine u1 v1 <> ECInfinity /\ ECAffine u2 v2 <> ECInfinity` by simp[] >>
  `bls12381_pairing_final w =
   bls12381_pairing_final
     (pairing_chord bls12381_fp12 []
       (ECAffine u1 v1) (ECAffine u2 v2) ex ey)` by
    metis_tac[bls12381_pairing_factor_final_value] >>
  qexists_tac `nval` >> qexists_tac `dval` >> asm_rewrite_tac[] >>
  metis_tac[bls12381_pairing_final_neg, field_nonzero_element]
QED

(* A representation relation for the two executable accumulators.  The
   mathematical value supplied to it is the independently defined, scalar-
   linear geometric Miller function; this does not define a pairing. *)
Definition bls12381_pairing_fraction_image_def:
  bls12381_pairing_fraction_image fn fd z <=>
  ?n d.
    fp12_rep bls12381_p fn n /\ fp12_rep bls12381_p fd d /\
    n IN ring_nonzero bls12381_fp12 /\ d IN ring_nonzero bls12381_fp12 /\
    bls12381_pairing_final (field_div bls12381_fp12 n d) =
      bls12381_pairing_final z
End

Theorem bls12381_pairing_fraction_image_cong:
  bls12381_pairing_fraction_image fn fd u /\
  bls12381_pairing_final u = bls12381_pairing_final v ==>
  bls12381_pairing_fraction_image fn fd v
Proof
  metis_tac[bls12381_pairing_fraction_image_def]
QED

Theorem bls12381_pairing_fraction_image_mul:
  bls12381_pairing_fraction_image fn fd u /\
  bls12381_pairing_fraction_image ln ld v /\
  u IN bls12381_fp12.carrier /\ v IN bls12381_fp12.carrier ==>
  bls12381_pairing_fraction_image
    (bls12381$poly12_mul fn ln) (bls12381$poly12_mul fd ld)
    (bls12381_fp12.prod.op u v)
Proof
  strip_tac >>
  Q.UNDISCH_THEN `bls12381_pairing_fraction_image fn fd u`
    (qx_choose_then `nval` (qx_choose_then `dval` strip_assume_tac) o
     REWRITE_RULE [bls12381_pairing_fraction_image_def]) >>
  Q.UNDISCH_THEN `bls12381_pairing_fraction_image ln ld v`
    (qx_choose_then `lval` (qx_choose_then `kval` strip_assume_tac) o
     REWRITE_RULE [bls12381_pairing_fraction_image_def]) >>
  rw[bls12381_pairing_fraction_image_def] >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `nval IN bls12381_fp12.carrier /\ lval IN bls12381_fp12.carrier /\
   dval IN bls12381_fp12.carrier /\ kval IN bls12381_fp12.carrier` by
    metis_tac[field_nonzero_element] >>
  `fp12_rep bls12381_p (bls12381$poly12_mul fn ln)
     (bls12381_fp12.prod.op nval lval) /\
   fp12_rep bls12381_p (bls12381$poly12_mul fd ld)
     (bls12381_fp12.prod.op dval kval) /\
   bls12381_fp12.prod.op nval lval IN ring_nonzero bls12381_fp12 /\
   bls12381_fp12.prod.op dval kval IN ring_nonzero bls12381_fp12` by
    metis_tac[fp12_rep_bls12381_mul, field_mult_nonzero] >>
  qexists_tac `bls12381_fp12.prod.op nval lval` >>
  qexists_tac `bls12381_fp12.prod.op dval kval` >> asm_rewrite_tac[] >>
  `field_div bls12381_fp12 (bls12381_fp12.prod.op nval lval)
     (bls12381_fp12.prod.op dval kval) =
   bls12381_fp12.prod.op (field_div bls12381_fp12 nval dval)
     (field_div bls12381_fp12 lval kval)` by
    metis_tac[pairing_fraction_product_value] >>
  `field_div bls12381_fp12 nval dval IN bls12381_fp12.carrier /\
   field_div bls12381_fp12 lval kval IN bls12381_fp12.carrier` by
    metis_tac[field_div_element] >>
  metis_tac[bls12381_pairing_final_mult, field_div_def]
QED

Theorem bls12381_pairing_fraction_image_sqr:
  bls12381_pairing_fraction_image fn fd u /\
  u IN bls12381_fp12.carrier ==>
  bls12381_pairing_fraction_image
    (bls12381$poly12_sqr fn) (bls12381$poly12_sqr fd)
    (bls12381_fp12.prod.op u u)
Proof
  rw[bls12381_pairing_fraction_image_def] >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `n IN bls12381_fp12.carrier /\ d IN bls12381_fp12.carrier` by
    metis_tac[field_nonzero_element] >>
  `fp12_rep bls12381_p (bls12381$poly12_sqr fn)
     (bls12381_fp12.prod.op n n) /\
   fp12_rep bls12381_p (bls12381$poly12_sqr fd)
     (bls12381_fp12.prod.op d d) /\
   bls12381_fp12.prod.op n n IN ring_nonzero bls12381_fp12 /\
   bls12381_fp12.prod.op d d IN ring_nonzero bls12381_fp12` by
    metis_tac[fp12_rep_bls12381_sqr, field_mult_nonzero] >>
  qexists_tac `bls12381_fp12.prod.op n n` >>
  qexists_tac `bls12381_fp12.prod.op d d` >> asm_rewrite_tac[] >>
  `field_div bls12381_fp12 (bls12381_fp12.prod.op n n)
     (bls12381_fp12.prod.op d d) =
   bls12381_fp12.prod.op (field_div bls12381_fp12 n d)
     (field_div bls12381_fp12 n d)` by
    metis_tac[pairing_fraction_product_value] >>
  `field_div bls12381_fp12 n d IN bls12381_fp12.carrier` by
    metis_tac[field_div_element] >>
  metis_tac[bls12381_pairing_final_mult, field_div_def]
QED

Theorem bls12381_pairing_fraction_image_one:
  bls12381_pairing_fraction_image bls12381$poly12_one bls12381$poly12_one
    bls12381_fp12.prod.id
Proof
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  REWRITE_TAC[bls12381_pairing_fraction_image_def] >>
  qexists_tac `bls12381_fp12.prod.id` >>
  qexists_tac `bls12381_fp12.prod.id` >>
  ASM_SIMP_TAC bool_ss
    [fp12_bls12381_identities, field_one_nonzero, field_div_def,
     field_inv_one, field_mult_rone, field_one_element]
QED

Theorem bls12381_pairing_fraction_image_div:
  bls12381_pairing_fraction_image fn fd z ==>
  ?f.
    fp12_rep bls12381_p (bls12381$poly12_div fn fd) f /\
    f IN ring_nonzero bls12381_fp12 /\
    bls12381_pairing_final f = bls12381_pairing_final z
Proof
  rw[bls12381_pairing_fraction_image_def] >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `d <> bls12381_fp12.sum.id` by metis_tac[field_nonzero_eq] >>
  qexists_tac `field_div bls12381_fp12 n d` >>
  metis_tac[bls12381_poly12_div_rep, field_div_nonzero, field_div_def]
QED

(* Geometric source domains discharge regularity and denominator
   elimination from the actual embedded G1/G2 groups, before loop induction. *)
Theorem bls12381_pairing_geometric_domain:
  P IN bls12381_g1_subgroup.carrier /\
    bls12381_pairing_base_embedding P = ECAffine ex ey /\
  src = pairing_antifixed_source bls12381_fp12 [] [4]
      (\z. bls12381_fp12.prod.exp z (arithmetic$EXP bls12381_p 6)) ==>
  sw_on_curve bls12381_fp12 [] [4] (ECAffine ex ey) /\
  ECInfinity IN src /\
      (!aa. aa IN src ==> aa IN sw_points bls12381_fp12 [] [4]) /\
      (!aa bb. aa IN src /\ bb IN src ==>
         sw_add bls12381_fp12 [] ([4]:num list) aa bb IN src) /\
      (!aa bb. aa IN src /\ bb IN src ==>
         pairing_fraction_regular bls12381_fp12
           (pairing_factor bls12381_fp12 [] [4] aa bb ex ey) /\
         bls12381_fp12.prod.exp
           (pairing_vertical bls12381_fp12
             (sw_add bls12381_fp12 [] ([4]:num list) aa bb) ex)
           (arithmetic$EXP bls12381_p 6) =
         pairing_vertical bls12381_fp12
           (sw_add bls12381_fp12 [] ([4]:num list) aa bb) ex)
Proof
  strip_tac >> qpat_x_assum `src = pairing_antifixed_source _ _ _ _` SUBST_ALL_TAC >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `P IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_subgroup_is_subgroup, subgroup_element] >>
  `sw_on_curve bls12381_fp12 [] [4] (ECAffine ex ey)` by
    metis_tac[bls12381_pairing_base_embedding_member,
              bls12381_fp12_curve_group_def, sw_group_carrier, sw_points_member] >>
  `ex IN bls12381_fp12.carrier /\ ey IN bls12381_fp12.carrier` by
    metis_tac[sw_on_curve_ECAffine] >>
  `bls12381_fp12.prod.exp ex (arithmetic$EXP bls12381_p 6) = ex /\
   bls12381_fp12.prod.exp ey (arithmetic$EXP bls12381_p 6) = ey` by
    (mp_tac bls12381_pairing_base_embedding_frobenius_sixth >>
     asm_simp_tac (srw_ss())[sw_map_point_def]) >>
  `ey <> bls12381_fp12.sum.inv ey` by
    metis_tac[bls12381_pairing_base_affine_nonself] >>
  mp_tac (BETA_RULE (Q.INST
    [`r` |-> `bls12381_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[4]:num list`,
     `h` |-> `\z. bls12381_fp12.prod.exp z (arithmetic$EXP bls12381_p 6)`]
    (INST_TYPE [alpha |-> ``:num list``] pairing_antifixed_source_closed))) >>
  asm_simp_tac std_ss
    [bls12381_fp12_curve, bls12381_pairing_sixth_homo,
     bls12381_pairing_sixth_coefficients] >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST
    [`r` |-> `bls12381_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[4]:num list`, `x` |-> `ex`, `y` |-> `ey`,
     `h` |-> `\z. bls12381_fp12.prod.exp z (arithmetic$EXP bls12381_p 6)`]
    (INST_TYPE [alpha |-> ``:num list``] pairing_antifixed_source_regular))) >>
  asm_simp_tac std_ss
    [bls12381_fp12_curve, bls12381_pairing_sixth_homo,
     bls12381_pairing_sixth_coefficients] >> strip_tac >>
  asm_rewrite_tac[] >>
  map_every qx_gen_tac [`aa`, `bb`] >> strip_tac >>
  qsuff_tac
    `bls12381_fp12.prod.exp
       (pairing_vertical bls12381_fp12
         (sw_add bls12381_fp12 [] ([4]:num list) aa bb) ex)
       (arithmetic$EXP bls12381_p 6) =
     pairing_vertical bls12381_fp12
       (sw_add bls12381_fp12 [] ([4]:num list) aa bb) ex`
  >- metis_tac[] >>
  `sw_add bls12381_fp12 [] ([4]:num list) aa bb IN
     pairing_antifixed_source bls12381_fp12 [] [4]
       (\z. bls12381_fp12.prod.exp z (arithmetic$EXP bls12381_p 6))` by
    metis_tac[] >>
  mp_tac (BETA_RULE (Q.INST
    [`r` |-> `bls12381_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[4]:num list`,
     `P` |-> `sw_add bls12381_fp12 [] ([4]:num list) aa bb`, `x` |-> `ex`,
     `h` |-> `\z. bls12381_fp12.prod.exp z (arithmetic$EXP bls12381_p 6)`]
    (INST_TYPE [alpha |-> ``:num list``] pairing_antifixed_vertical_fixed))) >>
  asm_simp_tac std_ss[bls12381_pairing_sixth_homo] >>
  disch_then match_mp_tac >> fs[pairing_antifixed_source_def]
QED

(* A closed mathematical source and its evaluation point.  In particular,
   regularity is required for every pair in the source, not a list of states
   visited by the executable loop. *)
Definition bls12381_pairing_miller_domain_def:
  bls12381_pairing_miller_domain src Q ex ey <=>
  sw_on_curve bls12381_fp12 [] [4] (ECAffine ex ey) /\
  Q IN src /\ ECInfinity IN src /\
  (!aa. aa IN src ==> aa IN sw_points bls12381_fp12 [] [4]) /\
  (!aa bb. aa IN src /\ bb IN src ==>
     sw_add bls12381_fp12 [] ([4]:num list) aa bb IN src) /\
  (!aa bb. aa IN src /\ bb IN src ==>
     pairing_fraction_regular bls12381_fp12
       (pairing_factor bls12381_fp12 [] [4] aa bb ex ey) /\
     bls12381_fp12.prod.exp
       (pairing_vertical bls12381_fp12
         (sw_add bls12381_fp12 [] ([4]:num list) aa bb) ex)
       (arithmetic$EXP bls12381_p 6) =
     pairing_vertical bls12381_fp12
       (sw_add bls12381_fp12 [] ([4]:num list) aa bb) ex)
End

Theorem bls12381_pairing_miller_domain_scalar:
  bls12381_pairing_miller_domain src Q ex ey ==>
  !n. bls12381_fp12_curve_group.exp Q n IN src
Proof
  rw[bls12381_pairing_miller_domain_def, bls12381_fp12_curve_group_def] >>
  metis_tac[pairing_closed_source_scalar]
QED

Theorem bls12381_pairing_miller_domain_value:
  bls12381_pairing_miller_domain src Q ex ey ==>
  !n. ?v.
    pairing_fraction_value bls12381_fp12
      (pairing_miller_fraction bls12381_fp12 [] [4] Q n ex ey) = SOME v /\
    v IN ring_nonzero bls12381_fp12
Proof
  rw[bls12381_pairing_miller_domain_def] >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  metis_tac[pairing_closed_source_miller_value]
QED

Theorem bls12381_pairing_miller_domain_factor_value:
  bls12381_pairing_miller_domain src Q ex ey /\ aa IN src /\ bb IN src ==>
  ?w.
    pairing_fraction_value bls12381_fp12
      (pairing_factor bls12381_fp12 [] [4] aa bb ex ey) = SOME w /\
    w IN ring_nonzero bls12381_fp12
Proof
  rw[bls12381_pairing_miller_domain_def] >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  metis_tac[pairing_fraction_regular_value]
QED

Theorem bls12381_pairing_concrete_miller_domain:
  P IN bls12381_g1_subgroup.carrier /\ Q IN bls12381_g2_group.carrier /\
  bls12381_pairing_base_embedding P = ECAffine ex ey ==>
  bls12381_pairing_miller_domain
    (pairing_antifixed_source bls12381_fp12 [] [4]
      (\z. bls12381_fp12.prod.exp z (arithmetic$EXP bls12381_p 6)))
    (bls12381_twist_embedding Q) ex ey
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `P`, `ex` |-> `ex`, `ey` |-> `ey`,
    `src` |-> `pairing_antifixed_source bls12381_fp12 [] [4]
       (\z. bls12381_fp12.prod.exp z (arithmetic$EXP bls12381_p 6))`]
    bls12381_pairing_geometric_domain) >>
  asm_rewrite_tac[LET_THM] >> disch_tac >>
  rw[bls12381_pairing_miller_domain_def] >>
  metis_tac[bls12381_pairing_source_member]
QED

Theorem bls12381_pairing_domain_fraction_regular:
  bls12381_pairing_miller_domain src Q ex ey ==>
  !n. pairing_fraction_regular bls12381_fp12
    (pairing_miller_fraction bls12381_fp12 [] [4] Q n ex ey)
Proof
  rw[bls12381_pairing_miller_domain_def] >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  metis_tac[pairing_closed_source_miller_regular, pairing_miller_fraction_regular]
QED

Theorem bls12381_pairing_domain_value_nonzero:
  bls12381_pairing_miller_domain src Q ex ey /\
  pairing_fraction_value bls12381_fp12
    (pairing_miller_fraction bls12381_fp12 [] [4] Q n ex ey) = SOME u ==>
  u IN ring_nonzero bls12381_fp12
Proof
  metis_tac[bls12381_pairing_miller_domain_value, optionTheory.SOME_11]
QED

Theorem bls12381_pairing_domain_double_value:
  bls12381_pairing_miller_domain src Q ex ey /\
  pairing_fraction_value bls12381_fp12
    (pairing_miller_fraction bls12381_fp12 [] [4] Q n ex ey) = SOME u /\
  pairing_fraction_value bls12381_fp12
    (pairing_factor bls12381_fp12 [] [4]
      (bls12381_fp12_curve_group.exp Q n)
      (bls12381_fp12_curve_group.exp Q n) ex ey) = SOME w ==>
  pairing_fraction_value bls12381_fp12
    (pairing_miller_fraction bls12381_fp12 [] [4] Q (arithmetic$* 2 n) ex ey) =
  SOME (bls12381_fp12.prod.op (bls12381_fp12.prod.op u u) w)
Proof
  strip_tac >> fs[bls12381_pairing_miller_domain_def] >>
  `(2:num)*n = n+n` by decide_tac >>
  `!aa. aa IN src ==> sw_on_curve bls12381_fp12 [] [4] aa` by
    metis_tac[sw_points_member] >>
  mp_tac (Q.ISPECL
    [`bls12381_fp12`, `[]:num list`, `[4]:num list`, `Q:num list sw_point`,
     `src:num list sw_point->bool`, `ex:num list`, `ey:num list`]
    (Q.GENL [`r`, `a`, `b`, `P`, `src`, `x`, `y`]
      pairing_miller_fraction_double)) >>
  ASM_SIMP_TAC (srw_ss())[bls12381_fp12_curve] >>
  disch_then (qspecl_then [`n:num`, `u:num list`, `w:num list`] mp_tac) >>
  ASM_REWRITE_TAC[GSYM bls12381_fp12_curve_group_def]
QED

Theorem bls12381_pairing_domain_step_value:
  bls12381_pairing_miller_domain src Q ex ey /\
  pairing_fraction_value bls12381_fp12
    (pairing_miller_fraction bls12381_fp12 [] [4] Q n ex ey) = SOME u /\
  pairing_fraction_value bls12381_fp12
    (pairing_factor bls12381_fp12 [] [4]
      (bls12381_fp12_curve_group.exp Q n) Q ex ey) = SOME w ==>
  pairing_fraction_value bls12381_fp12
    (pairing_miller_fraction bls12381_fp12 [] [4] Q (arithmetic$+ n 1) ex ey) =
  SOME (bls12381_fp12.prod.op u w)
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `pairing_fraction_regular bls12381_fp12
     (pairing_miller_fraction bls12381_fp12 [] [4] Q n ex ey)` by
    metis_tac[bls12381_pairing_domain_fraction_regular] >>
  `bls12381_fp12_curve_group.exp Q n IN src` by
    metis_tac[bls12381_pairing_miller_domain_scalar] >>
  `pairing_fraction_regular bls12381_fp12
     (pairing_factor bls12381_fp12 [] [4]
       (bls12381_fp12_curve_group.exp Q n) Q ex ey)` by
    (fs[bls12381_pairing_miller_domain_def] >> metis_tac[]) >>
  `n+1 = SUC n` by decide_tac >>
  mp_tac (Q.ISPECL
    [`bls12381_fp12`, `[]:num list`, `[4]:num list`, `Q:num list sw_point`,
     `n:num`, `ex:num list`, `ey:num list`, `u:num list`, `w:num list`]
    (Q.GENL [`r`, `a`, `b`, `P`, `n`, `x`, `y`, `u`, `v`]
      pairing_miller_fraction_step_value)) >>
  ASM_REWRITE_TAC[GSYM bls12381_fp12_curve_group_def]
QED

Theorem bls12381_pairing_curve_inverse[local]:
  pt IN bls12381_fp12_curve_group.carrier ==>
  bls12381_fp12_curve_group.inv pt = sw_neg bls12381_fp12 pt
Proof
  simp_tac std_ss[bls12381_fp12_curve_group_def, sw_group_carrier] >>
  metis_tac[sw_group_inv, bls12381_fp12_curve]
QED

Theorem bls12381_pairing_domain_generator:
  bls12381_pairing_miller_domain src Q ex ey ==>
  Q IN bls12381_fp12_curve_group.carrier
Proof
  simp_tac std_ss[bls12381_fp12_curve_group_def, sw_group_carrier] >>
  fs[bls12381_pairing_miller_domain_def] >> metis_tac[]
QED

Theorem bls12381_pairing_native_stage_regular:
  Q IN bls12381_fp12_curve_group.carrier /\ 0 < k /\
  arithmetic$+ (arithmetic$* 2 k) 1 < order bls12381_fp12_curve_group Q ==>
  Q <> ECInfinity /\
  bls12381_fp12_curve_group.exp Q k <> ECInfinity /\
  bls12381_fp12_curve_group.exp Q (arithmetic$* 2 k) <> ECInfinity /\
  bls12381_fp12_curve_group.exp Q k <>
    sw_neg bls12381_fp12 (bls12381_fp12_curve_group.exp Q k) /\
  bls12381_fp12_curve_group.exp Q (arithmetic$* 2 k) <> Q /\
  bls12381_fp12_curve_group.exp Q (arithmetic$* 2 k) <> sw_neg bls12381_fp12 Q
Proof
  strip_tac >>
  `Group bls12381_fp12_curve_group` by
    simp[bls12381_fp12_curve_group_def, short_weierstrass_group, bls12381_fp12_curve] >>
  `1 < order bls12381_fp12_curve_group Q /\
   order bls12381_fp12_curve_group Q <> 1` by decide_tac >>
  `Q <> bls12381_fp12_curve_group.id` by
    metis_tac[group_order_eq_1] >>
  `bls12381_fp12_curve_group.id = ECInfinity` by
    simp[bls12381_fp12_curve_group_def] >>
  `bls12381_fp12_curve_group.exp Q k IN bls12381_fp12_curve_group.carrier` by
    metis_tac[group_exp_element] >>
  `bls12381_fp12_curve_group.inv Q = sw_neg bls12381_fp12 Q /\
   bls12381_fp12_curve_group.inv (bls12381_fp12_curve_group.exp Q k) =
     sw_neg bls12381_fp12 (bls12381_fp12_curve_group.exp Q k)` by
    metis_tac[bls12381_pairing_curve_inverse] >>
  metis_tac[pairing_group_binary_stage_regular]
QED

Theorem bls12381_pairing_tangent_line_cell:
  bls12381_pairing_miller_domain src Q ex ey /\ bls12381_g2_rep r pt /\
  bls12381_twist_embedding pt IN src /\
  bls12381_twist_embedding pt <> ECInfinity /\
  bls12381_twist_embedding pt <>
    sw_neg bls12381_fp12 (bls12381_twist_embedding pt) /\
  fp12_rep bls12381_p xt Xt /\ fp12_rep bls12381_p yt Yt /\
  fp12_rep bls12381_p zt Zt /\
  sw_projective_rep bls12381_fp12 [] [4] (Xt,Yt,Zt) (ECAffine ex ey) ==>
  ?w.
    pairing_fraction_value bls12381_fp12
      (pairing_factor bls12381_fp12 [] [4]
        (bls12381_twist_embedding pt) (bls12381_twist_embedding pt) ex ey) =
      SOME w /\
    w IN ring_nonzero bls12381_fp12 /\
    bls12381_pairing_fraction_image
      (FST (bls12381$poly12_linefunc
        (bls12381$twist r) (bls12381$twist r) (xt,yt,zt)))
      (SND (bls12381$poly12_linefunc
        (bls12381$twist r) (bls12381$twist r) (xt,yt,zt))) w
Proof
  strip_tac >>
  `?u v. bls12381_twist_embedding pt = ECAffine u v` by
    (Cases_on `bls12381_twist_embedding pt` >> fs[]) >>
  `?x1 y1 z1. bls12381$twist r = (x1,y1,z1)` by
    metis_tac[pairTheory.pair_CASES] >>
  `?X1 Y1 Z1.
     fp12_rep bls12381_p x1 X1 /\ fp12_rep bls12381_p y1 Y1 /\
     fp12_rep bls12381_p z1 Z1 /\ Z1 <> bls12381_fp12.sum.id /\
     sw_projective_rep bls12381_fp12 [] [4] (X1,Y1,Z1) (ECAffine u v)` by
    metis_tac[bls12381_pairing_twist_finite_rep] >>
  `v <> bls12381_fp12.sum.inv v` by fs[sw_neg_def] >>
  `?w.
     pairing_fraction_value bls12381_fp12
       (pairing_factor bls12381_fp12 [] [4]
         (ECAffine u v) (ECAffine u v) ex ey) = SOME w /\
     w IN ring_nonzero bls12381_fp12` by
    metis_tac[bls12381_pairing_miller_domain_factor_value] >>
  `pairing_fraction_regular bls12381_fp12
     (pairing_factor bls12381_fp12 [] [4]
       (ECAffine u v) (ECAffine u v) ex ey) /\
   bls12381_fp12.prod.exp
     (pairing_vertical bls12381_fp12
       (sw_add bls12381_fp12 [] ([4]:num list)
         (ECAffine u v) (ECAffine u v)) ex)
     (arithmetic$EXP bls12381_p 6) =
   pairing_vertical bls12381_fp12
     (sw_add bls12381_fp12 [] ([4]:num list)
       (ECAffine u v) (ECAffine u v)) ex` by
    (fs[bls12381_pairing_miller_domain_def] >> metis_tac[]) >>
  mp_tac bls12381_pairing_line_tangent_final >> ASM_REWRITE_TAC[] >>
  disch_then (qx_choose_then `nval` (qx_choose_then `dval` strip_assume_tac)) >>
  qexists_tac `w` >>
  ASM_REWRITE_TAC[bls12381_pairing_fraction_image_def] >> metis_tac[]
QED

Theorem bls12381_pairing_secant_line_cell:
  bls12381_pairing_miller_domain src Q ex ey /\
  bls12381_g2_rep r pt1 /\ bls12381_g2_rep s pt2 /\
  bls12381_twist_embedding pt1 IN src /\
  bls12381_twist_embedding pt2 IN src /\
  bls12381_twist_embedding pt1 <> ECInfinity /\
  bls12381_twist_embedding pt2 <> ECInfinity /\
  bls12381_twist_embedding pt1 <> bls12381_twist_embedding pt2 /\
  bls12381_twist_embedding pt1 <>
    sw_neg bls12381_fp12 (bls12381_twist_embedding pt2) /\
  fp12_rep bls12381_p xt Xt /\ fp12_rep bls12381_p yt Yt /\
  fp12_rep bls12381_p zt Zt /\
  sw_projective_rep bls12381_fp12 [] [4] (Xt,Yt,Zt) (ECAffine ex ey) ==>
  ?w.
    pairing_fraction_value bls12381_fp12
      (pairing_factor bls12381_fp12 [] [4]
        (bls12381_twist_embedding pt1) (bls12381_twist_embedding pt2) ex ey) =
      SOME w /\
    w IN ring_nonzero bls12381_fp12 /\
    bls12381_pairing_fraction_image
      (FST (bls12381$poly12_linefunc
        (bls12381$twist r) (bls12381$twist s) (xt,yt,zt)))
      (SND (bls12381$poly12_linefunc
        (bls12381$twist r) (bls12381$twist s) (xt,yt,zt))) w
Proof
  strip_tac >>
  `?u1 v1. bls12381_twist_embedding pt1 = ECAffine u1 v1` by
    (Cases_on `bls12381_twist_embedding pt1` >> fs[]) >>
  `?u2 v2. bls12381_twist_embedding pt2 = ECAffine u2 v2` by
    (Cases_on `bls12381_twist_embedding pt2` >> fs[]) >>
  `?x1 y1 z1. bls12381$twist r = (x1,y1,z1)` by
    metis_tac[pairTheory.pair_CASES] >>
  `?x2 y2 z2. bls12381$twist s = (x2,y2,z2)` by
    metis_tac[pairTheory.pair_CASES] >>
  `?X1 Y1 Z1.
     fp12_rep bls12381_p x1 X1 /\ fp12_rep bls12381_p y1 Y1 /\
     fp12_rep bls12381_p z1 Z1 /\ Z1 <> bls12381_fp12.sum.id /\
     sw_projective_rep bls12381_fp12 [] [4] (X1,Y1,Z1) (ECAffine u1 v1)` by
    metis_tac[bls12381_pairing_twist_finite_rep] >>
  `?X2 Y2 Z2.
     fp12_rep bls12381_p x2 X2 /\ fp12_rep bls12381_p y2 Y2 /\
     fp12_rep bls12381_p z2 Z2 /\ Z2 <> bls12381_fp12.sum.id /\
     sw_projective_rep bls12381_fp12 [] [4] (X2,Y2,Z2) (ECAffine u2 v2)` by
    metis_tac[bls12381_pairing_twist_finite_rep] >>
  `sw_on_curve bls12381_fp12 [] [4] (ECAffine u1 v1) /\
   sw_on_curve bls12381_fp12 [] [4] (ECAffine u2 v2)` by
    (fs[bls12381_pairing_miller_domain_def] >>
     metis_tac[sw_points_member]) >>
  `u1 <> u2` by
    (CCONTR_TAC >>
     `v1 = v2 \/ v1 = bls12381_fp12.sum.inv v2` by
       metis_tac[sw_same_x_on_curve, bls12381_fp12_curve] >>
     fs[sw_neg_def]) >>
  `?w.
     pairing_fraction_value bls12381_fp12
       (pairing_factor bls12381_fp12 [] [4]
         (ECAffine u1 v1) (ECAffine u2 v2) ex ey) = SOME w /\
     w IN ring_nonzero bls12381_fp12` by
    metis_tac[bls12381_pairing_miller_domain_factor_value] >>
  `pairing_fraction_regular bls12381_fp12
     (pairing_factor bls12381_fp12 [] [4]
       (ECAffine u1 v1) (ECAffine u2 v2) ex ey) /\
   bls12381_fp12.prod.exp
     (pairing_vertical bls12381_fp12
       (sw_add bls12381_fp12 [] ([4]:num list)
         (ECAffine u1 v1) (ECAffine u2 v2)) ex)
     (arithmetic$EXP bls12381_p 6) =
   pairing_vertical bls12381_fp12
     (sw_add bls12381_fp12 [] ([4]:num list)
       (ECAffine u1 v1) (ECAffine u2 v2)) ex` by
    (fs[bls12381_pairing_miller_domain_def] >> metis_tac[]) >>
  mp_tac bls12381_pairing_line_secant_final >> ASM_REWRITE_TAC[] >>
  disch_then (qx_choose_then `nval` (qx_choose_then `dval` strip_assume_tac)) >>
  qexists_tac `w` >>
  ASM_REWRITE_TAC[bls12381_pairing_fraction_image_def] >> metis_tac[]
QED

Theorem bls12381_pairing_miller_singleton[local]:
  ld = bls12381$poly12_linefunc (bls12381$twist r) (bls12381$twist r) castp /\
  nd = bls12381$poly12_mul (bls12381$poly12_sqr fn) (FST ld) /\
  dd = bls12381$poly12_mul (bls12381$poly12_sqr fd) (SND ld) /\
  la = bls12381$poly12_linefunc
          (bls12381$twist (bls12381$g2_double r)) (bls12381$twist q) castp ==>
  bls12381$miller_iter r q (bls12381$twist q) fn fd castp [b] = if b = 1 then (bls12381$poly12_mul nd (FST la), bls12381$poly12_mul dd (SND la)) else (nd,dd)
Proof
  strip_tac >>
  qpat_x_assum `la = bls12381$poly12_linefunc (bls12381$twist (bls12381$g2_double _)) _ _`
    SUBST_ALL_TAC >>
  qpat_x_assum `dd = bls12381$poly12_mul _ (SND _)` SUBST_ALL_TAC >>
  qpat_x_assum `nd = bls12381$poly12_mul _ (FST _)` SUBST_ALL_TAC >>
  qpat_x_assum `ld = bls12381$poly12_linefunc _ _ _` SUBST_ALL_TAC >>
  Cases_on `b=1` >>
  ASM_SIMP_TAC std_ss[bls12381Theory.miller_iter_def, LET_THM, list_case_def]
QED

val bls_miller_singleton = CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV)
  (Q.GENL [`ld`, `nd`, `dd`, `la`] bls12381_pairing_miller_singleton);

(* A bit refines the canonical scalar-linear Miller value by its proved
   addition-chain law.  The bounds are the already certified bounds for the
   actual loop; they exclude infinity and two-torsion tangent states. *)
Theorem bls12381_pairing_miller_step_image:
  bls12381_pairing_miller_domain src (bls12381_twist_embedding Q) ex ey /\
  bls12381_g2_rep q Q /\
  bls12381_g2_rep r (bls12381_g2_group.exp Q k) /\
  order bls12381_fp12_curve_group (bls12381_twist_embedding Q) = bls12381_n /\
  0 < k /\ arithmetic$+ (arithmetic$* 2 k) 1 < bls12381_n /\
  (b = 0 \/ b = 1) /\
  fp12_rep bls12381_p xt Xt /\ fp12_rep bls12381_p yt Yt /\
  fp12_rep bls12381_p zt Zt /\
  sw_projective_rep bls12381_fp12 [] [4] (Xt,Yt,Zt) (ECAffine ex ey) /\
  pairing_fraction_value bls12381_fp12
    (pairing_miller_fraction bls12381_fp12 [] [4]
      (bls12381_twist_embedding Q) k ex ey) = SOME u /\
  bls12381_pairing_fraction_image fn fd u ==>
  ?v.
    pairing_fraction_value bls12381_fp12
      (pairing_miller_fraction bls12381_fp12 [] [4]
        (bls12381_twist_embedding Q)
        (arithmetic$+ (arithmetic$* 2 k) b) ex ey) = SOME v /\
    v IN ring_nonzero bls12381_fp12 /\
    bls12381_pairing_fraction_image
      (FST (bls12381$miller_iter r q (bls12381$twist q) fn fd (xt,yt,zt) [b]))
      (SND (bls12381$miller_iter r q (bls12381$twist q) fn fd (xt,yt,zt) [b])) v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `Q IN bls12381_g2_group.carrier` by metis_tac[bls12381_g2_rep_member] >>
  `bls12381_twist_embedding Q IN bls12381_fp12_curve_group.carrier` by
    metis_tac[bls12381_pairing_domain_generator] >>
  `bls12381_twist_embedding (bls12381_g2_group.exp Q k) =
     bls12381_fp12_curve_group.exp (bls12381_twist_embedding Q) k /\
   bls12381_twist_embedding (bls12381_g2_group.exp Q (arithmetic$* 2 k)) =
     bls12381_fp12_curve_group.exp (bls12381_twist_embedding Q)
       (arithmetic$* 2 k)` by metis_tac[bls12381_twist_embedding_scalar] >>
  mp_tac (Q.INST
    [`Q` |-> `bls12381_twist_embedding Q`, `k` |-> `k`]
    bls12381_pairing_native_stage_regular) >>
  asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`b` |-> `0n`] bls12381_pairing_point_step) >>
  asm_simp_tac std_ss[ADD_CLAUSES] >> disch_tac >>
  `bls12381_fp12_curve_group.exp (bls12381_twist_embedding Q) k IN src /\
   bls12381_fp12_curve_group.exp (bls12381_twist_embedding Q)
     (arithmetic$* 2 k) IN src` by
    metis_tac[bls12381_pairing_miller_domain_scalar] >>
  `bls12381_twist_embedding Q IN src` by
    fs[bls12381_pairing_miller_domain_def] >>
  mp_tac (Q.INST
    [`Q` |-> `bls12381_twist_embedding Q`,
     `pt` |-> `bls12381_g2_group.exp Q k`]
    bls12381_pairing_tangent_line_cell) >>
  asm_rewrite_tac[] >> disch_then (qx_choose_then `wd` strip_assume_tac) >>
  `u IN ring_nonzero bls12381_fp12` by
    metis_tac[bls12381_pairing_domain_value_nonzero] >>
  `u IN bls12381_fp12.carrier /\ wd IN bls12381_fp12.carrier` by
    metis_tac[field_nonzero_element] >>
  `bls12381_fp12.prod.op u u IN bls12381_fp12.carrier` by
    metis_tac[field_mult_element] >>
  `pairing_fraction_value bls12381_fp12
     (pairing_miller_fraction bls12381_fp12 [] [4]
       (bls12381_twist_embedding Q) (arithmetic$* 2 k) ex ey) =
     SOME (bls12381_fp12.prod.op (bls12381_fp12.prod.op u u) wd)` by
    metis_tac[bls12381_pairing_domain_double_value] >>
  `bls12381_pairing_fraction_image
     (bls12381$poly12_sqr fn) (bls12381$poly12_sqr fd)
     (bls12381_fp12.prod.op u u)` by
    metis_tac[bls12381_pairing_fraction_image_sqr] >>
  `bls12381_pairing_fraction_image
     (bls12381$poly12_mul (bls12381$poly12_sqr fn)
       (FST (bls12381$poly12_linefunc
         (bls12381$twist r) (bls12381$twist r) (xt,yt,zt))))
     (bls12381$poly12_mul (bls12381$poly12_sqr fd)
       (SND (bls12381$poly12_linefunc
         (bls12381$twist r) (bls12381$twist r) (xt,yt,zt))))
     (bls12381_fp12.prod.op (bls12381_fp12.prod.op u u) wd)` by
    metis_tac[bls12381_pairing_fraction_image_mul] >>
  `bls12381_fp12.prod.op (bls12381_fp12.prod.op u u) wd
     IN ring_nonzero bls12381_fp12` by
    metis_tac[bls12381_pairing_domain_value_nonzero] >>
  Cases_on `b=1`
  >- (mp_tac (Q.INST
        [`Q` |-> `bls12381_twist_embedding Q`,
         `r` |-> `bls12381$g2_double r`, `s` |-> `q`,
         `pt1` |-> `bls12381_g2_group.exp Q (arithmetic$* 2 k)`,
         `pt2` |-> `Q`]
        bls12381_pairing_secant_line_cell) >>
      asm_rewrite_tac[] >> disch_then (qx_choose_then `wa` strip_assume_tac) >>
      `pairing_fraction_value bls12381_fp12
         (pairing_miller_fraction bls12381_fp12 [] [4]
           (bls12381_twist_embedding Q)
           (arithmetic$+ (arithmetic$* 2 k) 1) ex ey) =
         SOME (bls12381_fp12.prod.op
           (bls12381_fp12.prod.op (bls12381_fp12.prod.op u u) wd) wa)` by
        metis_tac[bls12381_pairing_domain_step_value] >>
      `bls12381_fp12.prod.op (bls12381_fp12.prod.op u u) wd
         IN bls12381_fp12.carrier /\ wa IN bls12381_fp12.carrier` by
        metis_tac[field_nonzero_element] >>
      `bls12381_pairing_fraction_image
         (bls12381$poly12_mul
           (bls12381$poly12_mul (bls12381$poly12_sqr fn)
             (FST (bls12381$poly12_linefunc
               (bls12381$twist r) (bls12381$twist r) (xt,yt,zt))))
           (FST (bls12381$poly12_linefunc
             (bls12381$twist (bls12381$g2_double r))
             (bls12381$twist q) (xt,yt,zt))))
         (bls12381$poly12_mul
           (bls12381$poly12_mul (bls12381$poly12_sqr fd)
             (SND (bls12381$poly12_linefunc
               (bls12381$twist r) (bls12381$twist r) (xt,yt,zt))))
           (SND (bls12381$poly12_linefunc
             (bls12381$twist (bls12381$g2_double r))
             (bls12381$twist q) (xt,yt,zt))))
         (bls12381_fp12.prod.op
           (bls12381_fp12.prod.op (bls12381_fp12.prod.op u u) wd) wa)` by
        metis_tac[bls12381_pairing_fraction_image_mul] >>
      `bls12381_fp12.prod.op
         (bls12381_fp12.prod.op (bls12381_fp12.prod.op u u) wd) wa
         IN ring_nonzero bls12381_fp12` by
        metis_tac[bls12381_pairing_domain_value_nonzero] >>
      qexists_tac `bls12381_fp12.prod.op
        (bls12381_fp12.prod.op (bls12381_fp12.prod.op u u) wd) wa` >>
      ASM_SIMP_TAC (srw_ss())[bls_miller_singleton, LET_THM]) >>
  `b=0` by metis_tac[] >>
  qexists_tac `bls12381_fp12.prod.op (bls12381_fp12.prod.op u u) wd` >>
  ASM_SIMP_TAC (srw_ss())[bls_miller_singleton, LET_THM]
QED

(* The prefix invariant combines the independently proved point update
   with both executable field accumulators and their geometric quotient. *)
Theorem bls12381_pairing_miller_prefix_image:
  bls12381_pairing_miller_domain src (bls12381_twist_embedding Q) ex ey /\
  bls12381_g2_rep q Q /\
  order bls12381_fp12_curve_group (bls12381_twist_embedding Q) = bls12381_n /\
  fp12_rep bls12381_p xt Xt /\ fp12_rep bls12381_p yt Yt /\
  fp12_rep bls12381_p zt Zt /\
  sw_projective_rep bls12381_fp12 [] [4] (Xt,Yt,Zt) (ECAffine ex ey) ==>
  !i. i <= LENGTH bls12381$pseudo_binary_encoding_rev ==>
  ?v.
    pairing_fraction_value bls12381_fp12
      (pairing_miller_fraction bls12381_fp12 [] [4] (bls12381_twist_embedding Q)
        (FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
          (TAKE i bls12381$pseudo_binary_encoding_rev)) ex ey) = SOME v /\
    v IN ring_nonzero bls12381_fp12 /\
    bls12381_pairing_fraction_image
      (FST (bls12381$miller_iter q q (bls12381$twist q)
        bls12381$poly12_one bls12381$poly12_one (xt,yt,zt)
        (TAKE i bls12381$pseudo_binary_encoding_rev)))
      (SND (bls12381$miller_iter q q (bls12381$twist q)
        bls12381$poly12_one bls12381$poly12_one (xt,yt,zt)
        (TAKE i bls12381$pseudo_binary_encoding_rev))) v
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  Induct_on `i`
  >- (simp_tac std_ss[TAKE, FOLDL] >>
      qexists_tac `bls12381_fp12.prod.id` >>
      conj_tac
      >- ASM_SIMP_TAC bool_ss
           [pairing_miller_fraction_one, pairing_fraction_unit_value] >>
      conj_tac >- metis_tac[field_one_nonzero] >>
      ASM_SIMP_TAC std_ss[bls_miller_nil, bls12381_pairing_fraction_image_one]) >>
  strip_tac >>
  `i < LENGTH bls12381$pseudo_binary_encoding_rev /\
   i <= LENGTH bls12381$pseudo_binary_encoding_rev` by decide_tac >>
  qpat_x_assum
    `i <= LENGTH bls12381$pseudo_binary_encoding_rev ==> ?v. _`
    mp_tac >> asm_rewrite_tac[] >>
  disch_then (qx_choose_then `u` strip_assume_tac) >>
  qabbrev_tac
    `k = FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
       (TAKE i bls12381$pseudo_binary_encoding_rev)` >>
  qabbrev_tac
    `r = FOLDL
       (\r b. if b=1 then bls12381$g2_add (bls12381$g2_double r) q
              else bls12381$g2_double r)
       q (TAKE i bls12381$pseudo_binary_encoding_rev)` >>
  qabbrev_tac
    `nd = bls12381$miller_iter q q (bls12381$twist q)
       bls12381$poly12_one bls12381$poly12_one (xt,yt,zt)
       (TAKE i bls12381$pseudo_binary_encoding_rev)` >>
  `TAKE (SUC i) bls12381$pseudo_binary_encoding_rev =
     TAKE i bls12381$pseudo_binary_encoding_rev ++
       [EL i bls12381$pseudo_binary_encoding_rev]` by
    metis_tac[SNOC_EL_TAKE, SNOC_APPEND] >>
  `bls12381_g2_rep r (bls12381_g2_group.exp Q k)` by
    (qunabbrev_tac `r` >> qunabbrev_tac `k` >>
     metis_tac[bls12381_pairing_point_prefix_rep]) >>
  `0 < k /\ arithmetic$+ (arithmetic$* 2 k) 1 < bls12381_n` by
    (qunabbrev_tac `k` >>
     metis_tac[CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV)
       bls12381_pairing_stage_range]) >>
  `EL i bls12381$pseudo_binary_encoding_rev = 0 \/
   EL i bls12381$pseudo_binary_encoding_rev = 1` by
    (`EVERY (\b. b=0 \/ b=1) bls12381$pseudo_binary_encoding_rev` by
       metis_tac[bls12381_pairing_bits, EVERY_REVERSE, EVERY_TAKE] >>
     fs[EVERY_EL]) >>
  `FOLDL (\n b. arithmetic$+ (arithmetic$* 2 n) b) 1
     (TAKE (SUC i) bls12381$pseudo_binary_encoding_rev) =
     arithmetic$+ (arithmetic$* 2 k)
       (EL i bls12381$pseudo_binary_encoding_rev)` by
    (qunabbrev_tac `k` >> ASM_SIMP_TAC std_ss[FOLDL_APPEND, FOLDL]) >>
  `bls12381$miller_iter q q (bls12381$twist q)
     bls12381$poly12_one bls12381$poly12_one (xt,yt,zt)
     (TAKE (SUC i) bls12381$pseudo_binary_encoding_rev) =
   bls12381$miller_iter r q (bls12381$twist q) (FST nd) (SND nd) (xt,yt,zt)
     [EL i bls12381$pseudo_binary_encoding_rev]` by
    (qunabbrev_tac `r` >> qunabbrev_tac `nd` >>
     ASM_SIMP_TAC std_ss
        [CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV)
          bls12381_pairing_miller_iter_append, LET_THM]) >>
  `pairing_fraction_value bls12381_fp12
     (pairing_miller_fraction bls12381_fp12 [] [4]
       (bls12381_twist_embedding Q) k ex ey) = SOME u /\
   bls12381_pairing_fraction_image (FST nd) (SND nd) u` by
    (unabbrev_all_tac >> asm_rewrite_tac[]) >>
  qunabbrev_tac `nd` >>
  mp_tac (Q.INST
    [`r` |-> `r`, `k` |-> `k`,
     `fn` |-> `FST (bls12381$miller_iter q q (bls12381$twist q)
       bls12381$poly12_one bls12381$poly12_one (xt,yt,zt)
       (TAKE i bls12381$pseudo_binary_encoding_rev))`,
     `fd` |-> `SND (bls12381$miller_iter q q (bls12381$twist q)
       bls12381$poly12_one bls12381$poly12_one (xt,yt,zt)
       (TAKE i bls12381$pseudo_binary_encoding_rev))`,
     `b` |-> `EL i bls12381$pseudo_binary_encoding_rev`, `u` |-> `u`]
    bls12381_pairing_miller_step_image) >>
  ASM_REWRITE_TAC[]
QED

Theorem pairing_fraction_value_projection[local]:
  pairing_fraction_value (r:'a ring) f = SOME v ==>
  pairing_fraction_projection r f = v
Proof
  PairCases_on `f` >> Cases_on `f1=r.sum.id` >>
  simp[pairing_fraction_value_def, pairing_fraction_projection_def]
QED

Theorem bls12381_pairing_math_value[local]:
  bls12381_twist_embedding Q <> ECInfinity /\
  bls12381_pairing_base_embedding P = ECAffine ex ey /\
  pairing_fraction_value bls12381_fp12
    (pairing_miller_fraction bls12381_fp12 [] [4]
      (bls12381_twist_embedding Q) 15132376222941642752 ex ey) = SOME v ==>
  bls12381_math_pair Q P = bls12381_pairing_final v
Proof
  strip_tac >>
  `pairing_fraction_projection bls12381_fp12
     (pairing_miller_fraction bls12381_fp12 [] [4]
       (bls12381_twist_embedding Q) 15132376222941642752 ex ey) = v` by
    metis_tac[pairing_fraction_value_projection] >>
  ASM_SIMP_TAC std_ss
    [bls12381_math_pair_def, bls12381_geometric_positive_miller_def,
     pairing_geometric_miller_def, bls12381_pairing_field_constants]
QED

Theorem bls12381_pairing_miller_loop_image_finite[local]:
  bls12381_g2_rep q Q /\ bls12381_g1_rep p P /\
  Q IN bls12381_g2_subgroup.carrier /\ P IN bls12381_g1_subgroup.carrier /\
  Q <> ECInfinity /\ P <> ECInfinity ==>
  ?f.
    fp12_rep bls12381_p (bls12381$miller_loop q p) f /\
    f IN ring_nonzero bls12381_fp12 /\
    bls12381_pairing_final f = bls12381_math_pair Q P
Proof
  strip_tac >>
  `Group bls12381_fp12_curve_group` by
    simp[bls12381_fp12_curve_group_def, short_weierstrass_group, bls12381_fp12_curve] >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `~bls12381$g2_is_inf q /\ ~bls12381$g1_is_inf p` by
    metis_tac[bls12381_g2_is_inf_correct, bls12381_g1_is_inf_correct] >>
  `bls12381$g2_in_subgroup q` by
    metis_tac[bls12381_g2_in_subgroup_complete] >>
  `order bls12381_fp12_curve_group (bls12381_twist_embedding Q) =
     bls12381_n` by metis_tac[bls12381_pairing_embedded_order] >>
  `Q IN bls12381_g2_group.carrier` by metis_tac[bls12381_g2_rep_member] >>
  `?tx ty tz. bls12381$cast_g1_to_fq12 p = (tx,ty,tz)` by
    metis_tac[pairTheory.pair_CASES] >>
  `?cx cy cz.
     fp12_rep bls12381_p tx cx /\ fp12_rep bls12381_p ty cy /\
     fp12_rep bls12381_p tz cz /\ cz <> bls12381_fp12.sum.id /\
     sw_projective_rep bls12381_fp12 [] [4] (cx,cy,cz)
       (bls12381_pairing_base_embedding P)` by
    metis_tac[bls12381_pairing_cast_finite] >>
  `bls12381_pairing_base_embedding P <> ECInfinity` by
    metis_tac[sw_projective_rep_infinity] >>
  `?ex ey. bls12381_pairing_base_embedding P = ECAffine ex ey` by
    (Cases_on `bls12381_pairing_base_embedding P` >> fs[]) >>
  `bls12381_pairing_miller_domain
     (pairing_antifixed_source bls12381_fp12 [] [4]
       (\z. bls12381_fp12.prod.exp z (arithmetic$EXP bls12381_p 6)))
     (bls12381_twist_embedding Q) ex ey` by
    metis_tac[bls12381_pairing_concrete_miller_domain] >>
  `bls12381_twist_embedding Q IN bls12381_fp12_curve_group.carrier` by
    metis_tac[bls12381_pairing_domain_generator] >>
  `order bls12381_fp12_curve_group (bls12381_twist_embedding Q) <> 1` by
    ASM_SIMP_TAC (srw_ss())[bls12381_n_def] >>
  `bls12381_twist_embedding Q <> bls12381_fp12_curve_group.id` by
    metis_tac[group_order_eq_1] >>
  `bls12381_twist_embedding Q <> ECInfinity` by
    fs[bls12381_fp12_curve_group_def] >>
  `sw_projective_rep bls12381_fp12 [] [4] (cx,cy,cz) (ECAffine ex ey)` by
    metis_tac[] >>
  mp_tac (Q.INST
    [`src` |-> `pairing_antifixed_source bls12381_fp12 [] [4]
       (\z. bls12381_fp12.prod.exp z (arithmetic$EXP bls12381_p 6))`,
     `xt` |-> `tx`, `yt` |-> `ty`, `zt` |-> `tz`,
     `Xt` |-> `cx`, `Yt` |-> `cy`, `Zt` |-> `cz`]
    bls12381_pairing_miller_prefix_image) >>
  ASM_REWRITE_TAC[] >>
  disch_then (mp_tac o Q.SPEC `LENGTH bls12381$pseudo_binary_encoding_rev`) >>
  ASM_SIMP_TAC std_ss[TAKE_LENGTH_ID, bls12381_pairing_loop_scalar] >>
  disch_then (qx_choose_then `v` strip_assume_tac) >>
  `bls12381_math_pair Q P = bls12381_pairing_final v` by
    metis_tac[bls12381_pairing_math_value] >>
  mp_tac (Q.INST
    [`fn` |-> `FST (bls12381$miller_iter q q (bls12381$twist q)
       bls12381$poly12_one bls12381$poly12_one (tx,ty,tz)
       bls12381$pseudo_binary_encoding_rev)`,
     `fd` |-> `SND (bls12381$miller_iter q q (bls12381$twist q)
       bls12381$poly12_one bls12381$poly12_one (tx,ty,tz)
       bls12381$pseudo_binary_encoding_rev)`, `z` |-> `v`]
    bls12381_pairing_fraction_image_div) >>
  ASM_REWRITE_TAC[] >>
  disch_then (qx_choose_then `f` strip_assume_tac) >>
  qexists_tac `f` >>
  ASM_SIMP_TAC std_ss[bls12381Theory.miller_loop_def, LET_THM]
QED

Theorem bls12381_pairing_final_one:
  bls12381_pairing_final bls12381_fp12.prod.id = bls12381_fp12.prod.id
Proof
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  ASM_SIMP_TAC std_ss
    [bls12381_pairing_final_def, pairing_final_exponent_def, field_one_exp]
QED

(* No canonical-coordinate restriction: group-operation outputs and every
   valid projective representative are covered, including infinity.  The
   numerator and denominator interpretation is proved first, so the final
   projection is never asserted to place zero in the multiplicative target. *)
Theorem bls12381_pairing_miller_loop_image:
  bls12381_g2_rep q Q /\ bls12381_g1_rep p P /\
  Q IN bls12381_g2_subgroup.carrier /\ P IN bls12381_g1_subgroup.carrier ==>
  ?f.
    fp12_rep bls12381_p (bls12381$miller_loop q p) f /\
    f IN ring_nonzero bls12381_fp12 /\
    bls12381_pairing_final f = bls12381_math_pair Q P
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  Cases_on `Q=ECInfinity`
  >- (`bls12381$g2_is_inf q` by metis_tac[bls12381_g2_is_inf_correct] >>
      qexists_tac `bls12381_fp12.prod.id` >>
      ASM_SIMP_TAC std_ss
        [bls12381Theory.miller_loop_def, fp12_bls12381_identities,
         field_one_nonzero, bls12381_math_pair_infinity,
         bls12381_pairing_final_one]) >>
  Cases_on `P=ECInfinity`
  >- (`bls12381$g1_is_inf p` by metis_tac[bls12381_g1_is_inf_correct] >>
      qexists_tac `bls12381_fp12.prod.id` >>
      ASM_SIMP_TAC std_ss
        [bls12381Theory.miller_loop_def, fp12_bls12381_identities,
         field_one_nonzero, bls12381_math_pair_infinity,
         bls12381_pairing_final_one]) >>
  metis_tac[bls12381_pairing_miller_loop_image_finite]
QED

Theorem bls12381_pairing_rep:
  bls12381_g2_rep q Q /\ bls12381_g1_rep p P /\
  Q IN bls12381_g2_subgroup.carrier /\ P IN bls12381_g1_subgroup.carrier ==>
  fp12_rep bls12381_p (bls12381$pairing q p) (bls12381_math_pair Q P)
Proof
  strip_tac >>
  `?f. fp12_rep bls12381_p (bls12381$miller_loop q p) f /\
    bls12381_pairing_final f = bls12381_math_pair Q P` by
    metis_tac[bls12381_pairing_miller_loop_image] >>
  fs[bls12381Theory.pairing_def] >>
  metis_tac[bls12381_final_exponentiation_correct]
QED

Theorem bls12381_pairing_is_one:
  bls12381_g2_rep q Q /\ bls12381_g1_rep p P /\
  Q IN bls12381_g2_subgroup.carrier /\ P IN bls12381_g1_subgroup.carrier ==>
  (bls12381$pairing q p = bls12381$poly12_one <=>
   bls12381_math_pair Q P = bls12381_fp12.prod.id)
Proof
  metis_tac[bls12381_pairing_rep,fp12_bls12381_identities,
            fp12_rep_unique,fp12_rep_tuple_unique]
QED
