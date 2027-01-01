Theory vfmCompute
Ancestors
  arithmetic byte combin pair option list rich_list expMod
  finite_set sptree words While
  cv cv_type cv_std
  blake2f
  vfmTypes vfmState vfmContext vfmBlockAccessList vfmExecution vfmDecreasesGas
  vfmBlockDecode
Libs
  cv_transLib cv_typeLib
  blastLib dep_rewrite

Overload Num[local] = “cv$Num”

Theorem word_lsl_modexp:
  word_lsl (w:'a word) n =
  if n < dimindex(:'a) then
    n2w (exp_mod_step 2 n (dimword(:'a)) (w2n w))
  else 0w
Proof
  Cases_on`w`
  \\ simp[word_lsl_n2w, exp_mod_step_eqn]
  \\ rw[]
  \\ fs[dimword_def]
  \\ gvs[]
QED

(* -- *)

Definition to_transient_storage_def:
  to_transient_storage cv : transient_storage =
  let t = to_sptree_spt to_storage cv in
    FOLDR (λ(k,v) f. (n2w k =+ v) f) (λk. empty_storage) (toSortedAList t)
End

Definition from_transient_storage_def:
  from_transient_storage (t: transient_storage) =
  from_sptree_sptree_spt from_storage
    (build_spt empty_storage (dimword (:160)) t)
End

val from_to_transient_storage_spt = from_to_thm_for “:storage num_map”;

Theorem from_to_transient_storage[cv_from_to]:
  from_to from_transient_storage to_transient_storage
Proof
  rw[from_to_def, from_transient_storage_def, to_transient_storage_def]
  \\ rw[from_to_transient_storage_spt |> REWRITE_RULE[from_to_def]]
  \\ qmatch_goalsub_abbrev_tac`toSortedAList t`
  \\ DEP_REWRITE_TAC[Q.ISPEC`w2n`FOLDR_UPDATE_lookup]
  \\ simp[ALL_DISTINCT_MAP_FST_toSortedAList, ALOOKUP_toSortedAList]
  \\ simp[Abbr`t`, lookup_build_spt, domain_lookup, FUN_EQ_THM]
  \\ rw[]
  \\ qspec_then`k`mp_tac w2n_lt
  \\ gs[]
QED

Theorem build_spt_empty_transient_storage[simp]:
  ∀n. build_spt empty_storage n empty_transient_storage = LN
Proof
  Induct \\ rw[build_spt_def]
  \\ gs[empty_transient_storage_def]
QED

Theorem empty_transient_storage_cv_rep[cv_rep]:
  from_transient_storage empty_transient_storage = Num 0
Proof
  rw[from_transient_storage_def, from_sptree_sptree_spt_def]
QED

Definition cv_lookup_transient_storage_def:
  cv_lookup_transient_storage (a:cv) (t:cv) =
  let v = cv_lookup a t in
    cv_if (cv_ispair v) (cv_snd v) (Num 0)
End

Theorem lookup_transient_storage_cv_rep[cv_rep]:
  from_storage (lookup_transient_storage k t) =
  cv_lookup_transient_storage (from_word k) (from_transient_storage t)
Proof
  gs[lookup_transient_storage_def, cv_lookup_transient_storage_def,
     from_transient_storage_def,
     GSYM cv_lookup_thm, from_word_def, from_storage_def, lookup_build_spt]
  \\ qspec_then`k`strip_assume_tac w2n_lt
  \\ gs[]
  \\ Cases_on`t k = empty_storage`
  \\ gs[from_option_def, from_storage_def, from_sptree_eq_Num_iff]
QED

Definition cv_update_transient_storage_def:
  cv_update_transient_storage (k:cv) (v:cv) (a:cv) =
  cv_if (cv_eq v (Num 0))
    (cv_delete k a)
    (cv_insert k v a)
End

Theorem update_transient_storage_cv_rep[cv_rep]:
  from_transient_storage (update_transient_storage k v a) =
  cv_update_transient_storage (from_word k) (from_storage v)
    (from_transient_storage a)
Proof
  gs[from_transient_storage_def, cv_update_transient_storage_def,
     update_transient_storage_def, from_word_def, cv_eq_def]
  \\ qmatch_goalsub_abbrev_tac`Num (COND ve _ _)`
  \\ `ve ⇔ v = empty_storage` by (
    simp[from_storage_def, Abbr`ve`, from_sptree_eq_Num_iff,
         build_spt_empty_iff, FUN_EQ_THM, empty_storage_def]
    \\ simp[EQ_IMP_THM] \\ strip_tac
    \\ Cases \\ gs[] )
  \\ simp[Abbr`ve`]
  \\ gs[GSYM cv_insert_thm, GSYM cv_delete_thm]
  \\ IF_CASES_TAC
  \\ AP_TERM_TAC
  \\ DEP_REWRITE_TAC[spt_eq_thm]
  \\ simp[wf_delete, wf_insert, lookup_delete, lookup_insert,
          lookup_build_spt, APPLY_UPDATE_THM]
  \\ rw[] \\ gvs[]
  \\ TRY (qspec_then`k`strip_assume_tac w2n_lt \\ gs[] \\ NO_TAC)
  \\ qpat_x_assum`_ = empty_storage`mp_tac \\ rw[] \\ gs[]
QED

Definition from_word_fset_def:
  from_word_fset (fs: 'a word fset) = from_num_fset (fIMAGE w2n fs)
End

Definition to_word_fset_def:
  to_word_fset cv = fIMAGE n2w $ to_num_fset cv
End

Theorem from_to_word_fset[cv_from_to]:
  from_to from_word_fset to_word_fset
Proof
  mp_tac from_to_num_fset
  \\ rw[from_to_def, from_word_fset_def, to_word_fset_def]
  \\ gs[GSYM fIMAGE_COMPOSE, o_DEF]
QED

Theorem from_list_from_word_MAP_w2n:
  from_list from_word l =
  from_list Num (MAP w2n l)
Proof
  Induct_on`l`
  \\ rw[cv_typeTheory.from_list_def, cv_typeTheory.from_word_def]
QED

Theorem fset_ABS_word_cv_rep[cv_rep]:
  from_word_fset (fset_ABS l) =
  cv_list_to_num_set (from_list from_word l)
Proof
  rw[from_word_fset_def, from_num_fset_def,
     from_list_from_word_MAP_w2n,
     GSYM cv_list_to_num_set_thm]
  \\ AP_TERM_TAC
  \\ DEP_REWRITE_TAC[spt_eq_thm]
  \\ simp[wf_list_to_num_set, lookup_list_to_num_set, MEM_fset_REP]
  \\ simp[GSYM fromSet_set, IN_fromSet, MEM_MAP]
  \\ metis_tac[]
QED

Definition from_storage_key_def:
  from_storage_key (s: storage_key) =
  Num (w2n (case s of SK x y => word_join y x))
End

Definition to_storage_key_def:
  to_storage_key cv =
  let w: (256 + 160) word = to_word cv in
    SK ((160 >< 0) w) ((256 + 160 >< 160) w)
End

Theorem from_to_storage_key[cv_from_to]:
  from_to from_storage_key to_storage_key
Proof
  rw[from_to_def, from_storage_key_def, to_storage_key_def, to_word_def]
  \\ CASE_TAC \\ BBLAST_TAC
QED

Theorem SK_cv_rep[cv_rep]:
  from_storage_key (SK x y) =
  cv_add (cv_mul (from_word y) (cv_exp (Num 2) (Num 160))) (from_word x)
Proof
  rw[from_storage_key_def]
  \\ `160 = dimindex (:160)` by rw[]
  \\ pop_assum SUBST1_TAC
  \\ rw[GSYM cv_primTheory.cv_word_join_thm, from_word_def]
QED

Definition from_storage_key_fset_def:
  from_storage_key_fset (fs: storage_key fset) =
    from_num_fset (fIMAGE (λk. case k of SK a b => w2n (word_join b a)) fs)
End

Definition to_storage_key_fset_def:
  to_storage_key_fset cv =
  fIMAGE (λn.
    let w : (256 + 160) word = n2w n in
      SK ((160 >< 0) w) ((256 + 160 >< 160) w)
  ) $ to_num_fset cv
End

Theorem from_to_storage_key_fset[cv_from_to]:
  from_to from_storage_key_fset to_storage_key_fset
Proof
  mp_tac from_to_num_fset
  \\ rw[from_to_def, from_storage_key_fset_def, to_storage_key_fset_def]
  \\ gs[GSYM fIMAGE_COMPOSE, o_DEF]
  \\ qmatch_goalsub_abbrev_tac`fIMAGE f`
  \\ `f = I` suffices_by rw[]
  \\ simp[Abbr`f`, FUN_EQ_THM]
  \\ Cases \\ simp[]
  \\ BBLAST_TAC
QED

Theorem from_list_from_storage_key_MAP_w2n:
  from_list from_storage_key l =
  from_list Num (MAP (λs. w2n (case s of SK x y => word_join y x)) l)
Proof
  Induct_on`l`
  \\ rw[cv_typeTheory.from_list_def, from_storage_key_def]
QED

Theorem fset_ABS_storage_key_cv_rep[cv_rep]:
  from_storage_key_fset (fset_ABS l) =
  cv_list_to_num_set (from_list from_storage_key l)
Proof
  rw[from_storage_key_fset_def, from_num_fset_def,
     from_list_from_storage_key_MAP_w2n,
     GSYM cv_list_to_num_set_thm]
  \\ AP_TERM_TAC
  \\ DEP_REWRITE_TAC[spt_eq_thm]
  \\ simp[wf_list_to_num_set, lookup_list_to_num_set, MEM_fset_REP]
  \\ simp[GSYM fromSet_set, IN_fromSet, MEM_MAP, CaseEq"storage_key"]
  \\ rw[PULL_EXISTS] \\ gs[]
  \\ Cases_on`s` \\ gs[]
QED

Theorem fINSERT_word_cv_rep[cv_rep]:
  from_word_fset (fINSERT e s) =
  cv_insert (from_word e) (Num 0) (from_word_fset s)
Proof
  rw[from_word_fset_def, fINSERT_num_cv_rep, from_word_def]
QED

Theorem fIN_word_cv_rep[cv_rep]:
  b2c (fIN e s) =
  cv_ispair (cv_lookup (from_word e) (from_word_fset s))
Proof
  rw[from_word_fset_def, GSYM fIN_num_cv_rep, from_word_def]
QED

Theorem fUNION_word_cv_rep[cv_rep]:
  from_word_fset (fUNION s1 s2) =
  cv_union (from_word_fset s1) (from_word_fset s2)
Proof
  rw[from_word_fset_def, fIMAGE_fUNION, fUNION_num_cv_rep]
QED

Theorem fEMPTY_word_cv_rep[cv_rep]:
  from_word_fset fEMPTY = Num 0
Proof
  rw[from_word_fset_def, fEMPTY_num_cv_rep]
QED

Theorem fINSERT_storage_key_cv_rep[cv_rep]:
  from_storage_key_fset (fINSERT e s) =
  cv_insert (from_storage_key e) (Num 0) (from_storage_key_fset s)
Proof
  rw[from_storage_key_fset_def, GSYM fINSERT_num_cv_rep,
     from_storage_key_def] \\ CASE_TAC \\ rw[]
QED

Theorem fIN_storage_key_cv_rep[cv_rep]:
  b2c (fIN e s) =
  cv_ispair (cv_lookup (from_storage_key e) (from_storage_key_fset s))
Proof
  rw[from_storage_key_fset_def, GSYM fIN_num_cv_rep,
     from_storage_key_def]
  \\ AP_TERM_TAC
  \\ CASE_TAC \\ rw[]
  \\ rw[EQ_IMP_THM] >- (
       goal_assum(first_assum o mp_then Any mp_tac)
       \\ rw[] )
  \\ pop_assum mp_tac \\ CASE_TAC
  \\ qmatch_asmsub_rename_tac`fIN (SK e1 e2)`
  \\ qmatch_goalsub_rename_tac`fIN (SK d1 d2)`
  \\ strip_tac
  \\ `(d1, d2) = (e1, e2)` suffices_by rw[]
  \\ pop_assum mp_tac
  \\ simp[]
  \\ BBLAST_TAC
QED

Theorem fUNION_storage_key_cv_rep[cv_rep]:
  from_storage_key_fset (fUNION s1 s2) =
  cv_union (from_storage_key_fset s1) (from_storage_key_fset s2)
Proof
  rw[from_storage_key_fset_def, fIMAGE_fUNION, fUNION_num_cv_rep]
QED

Theorem fEMPTY_storage_key_cv_rep[cv_rep]:
  from_storage_key_fset fEMPTY = Num 0
Proof
  rw[from_storage_key_fset_def, fEMPTY_num_cv_rep]
QED

Theorem fCARD_word_cv_rep[cv_rep]:
  Num (fCARD s) = cv_size' (from_word_fset s)
Proof
  rw[from_word_fset_def, GSYM cv_stdTheory.fCARD_num_cv_rep, GSYM CARD_toSet, toSet_fIMAGE]
  \\ irule EQ_SYM
  \\ irule pred_setTheory.CARD_INJ_IMAGE
  \\ simp[]
QED

Theorem fCARD_storage_key_cv_rep[cv_rep]:
  Num (fCARD s) = cv_size' (from_storage_key_fset s)
Proof
  rw[from_storage_key_fset_def, GSYM cv_stdTheory.fCARD_num_cv_rep,
     GSYM CARD_toSet, toSet_fIMAGE]
  \\ irule EQ_SYM
  \\ irule pred_setTheory.CARD_INJ_IMAGE
  \\ simp[]
  \\ Cases \\ Cases
  \\ simp[EQ_IMP_THM]
  \\ blastLib.BBLAST_TAC
QED

Definition MAP_word_join_num_def:
  MAP_word_join_num x ls =
  MAP (w2n : (256 + 160) word -> num o flip word_join x o n2w) ls
End

val () = MAP_word_join_num_def |> SIMP_RULE std_ss [combinTheory.C_DEF] |> cv_auto_trans;
val cv_MAP_word_join_num_thm = theorem "cv_MAP_word_join_num_thm";

Theorem from_storage_key_fset_fIMAGE_SK_cv_rep[cv_rep]:
  from_storage_key_fset (fIMAGE (SK x) s) =
  cv_list_to_num_set $
    cv_MAP_word_join_num (from_word x) (cv_domain_list (from_word_fset s))
Proof
  rw[from_storage_key_fset_def, from_num_fset_def,
     from_word_fset_def, GSYM cv_domain_list_thm,
     GSYM cv_MAP_word_join_num_thm,
     GSYM cv_list_to_num_set_thm]
  \\ AP_TERM_TAC
  \\ DEP_REWRITE_TAC[spt_eq_thm]
  \\ simp[wf_list_to_num_set, lookup_list_to_num_set,
          MEM_fset_REP, MAP_word_join_num_def, MEM_MAP,
          set_domain_list, domain_list_to_num_set, PULL_EXISTS]
  \\ metis_tac[]
QED

Definition sorted_num_set_keys_def:
  sorted_num_set_keys (s : unit spt) = MAP FST (toSortedAList s)
End

val () = cv_auto_trans sorted_num_set_keys_def;

Theorem sorted_touched_addresses_cv_rep[cv_rep]:
  from_list Num (sorted_touched_addresses s) =
  cv_sorted_num_set_keys (from_word_fset s)
Proof
  simp[sorted_touched_addresses_def, sorted_access_keys_def,
       from_word_fset_def, from_num_fset_def,
       GSYM (theorem "cv_sorted_num_set_keys_thm"), sorted_num_set_keys_def]
QED

Theorem sorted_touched_slots_cv_rep[cv_rep]:
  from_list Num (sorted_touched_slots s) =
  cv_sorted_num_set_keys (from_storage_key_fset s)
Proof
  simp[sorted_touched_slots_def, sorted_access_keys_def,
       from_storage_key_fset_def, from_num_fset_def,
       GSYM (theorem "cv_sorted_num_set_keys_thm"), sorted_num_set_keys_def]
QED

val () = cv_auto_trans empty_access_sets_def;
val () = cv_auto_trans union_access_sets_def;

val from_to_execution_state = from_to_thm_for “:execution_state”;

val () = cv_auto_trans empty_domain_def;

val sign_extend_pre_def = cv_auto_trans_pre "sign_extend_pre" $
  REWRITE_RULE [GSYM word_of_bytes_be_def, GSYM word_to_bytes_be_def]
    sign_extend_def;

Theorem sign_extend_pre[cv_pre]:
  sign_extend_pre n w
Proof
  rw[sign_extend_pre_def, NULL_EQ]
QED

val () = cv_auto_trans $
  REWRITE_RULE [GSYM word_of_bytes_be_def] address_for_create_def;

val () = cv_auto_trans $
  REWRITE_RULE [GSYM word_of_bytes_be_def] address_for_create2_def;

val () = cv_auto_trans vfmConstantsTheory.transfer_log_def;

val () = “get_gas_left s” |>
  SIMP_CONV std_ss [get_gas_left_def, bind_def]
  |> cv_auto_trans;

val () = “get_callee s” |>
  SIMP_CONV std_ss [get_callee_def, bind_def]
  |> cv_auto_trans;

val () = “get_caller s” |>
  SIMP_CONV std_ss [get_caller_def, bind_def]
  |> cv_auto_trans;

val () = “get_value s” |>
  SIMP_CONV std_ss [get_value_def, bind_def]
  |> cv_auto_trans;

val () = “get_output_to s” |>
  SIMP_CONV std_ss [get_output_to_def, bind_def]
  |> cv_auto_trans;

val () = “get_return_data s” |>
  SIMP_CONV std_ss [get_return_data_def, bind_def]
  |> cv_auto_trans;

val () = “get_return_data_check x y s” |>
  SIMP_CONV std_ss [get_return_data_check_def, bind_def, ignore_bind_def]
  |> cv_auto_trans;

val set_current_context_pre_def = cv_auto_trans_pre "set_current_context_pre" set_current_context_def;

Theorem set_current_context_pre[cv_pre]:
  set_current_context_pre c s
Proof
  rw[set_current_context_pre_def]
  \\ Cases_on`s` \\ rw[] \\ gs[]
QED

val () = “set_return_data r s” |>
  SIMP_CONV std_ss [set_return_data_def, bind_def, LET_RATOR]
  |> cv_auto_trans;

val () = “get_static s” |>
  SIMP_CONV std_ss [get_static_def, bind_def]
  |> cv_auto_trans;

val () = “get_code s” |>
  SIMP_CONV std_ss [get_code_def, bind_def]
  |> cv_auto_trans;

val () = “get_current_code s” |>
  SIMP_CONV std_ss [get_current_code_def, bind_def]
  |> cv_auto_trans;

val () = “get_call_data s” |>
  SIMP_CONV std_ss [get_call_data_def, bind_def]
  |> cv_auto_trans;

(* the size bytes of call data starting at offset, without converting all
   of the call data to a list: used for CALLDATALOAD and CALLDATACOPY *)
Definition read_call_data_def:
  read_call_data offset size = do
    context <- get_current_context;
    return $ buffer_read offset size context.msgParams.data
  od
End

val () = “read_call_data x y s” |>
  SIMP_CONV std_ss [read_call_data_def, bind_def]
  |> cv_auto_trans;

val () = “set_jump_dest j s” |>
  SIMP_CONV std_ss [set_jump_dest_def, bind_def]
  |> cv_auto_trans;

val () = “push_logs ls s” |>
  SIMP_CONV std_ss [push_logs_def, bind_def, C_DEF]
  |> cv_auto_trans;

val () = “update_gas_refund (a, b) s” |>
  SIMP_CONV std_ss [update_gas_refund_def, bind_def]
  |> cv_auto_trans;

val () = “consume_gas n s” |>
  SIMP_CONV std_ss [consume_gas_def, bind_def, ignore_bind_def, LET_RATOR] |>
  cv_auto_trans;

val () = “unuse_gas n s” |>
  SIMP_CONV std_ss [unuse_gas_def, bind_def, ignore_bind_def, LET_RATOR] |>
  cv_auto_trans;

(* EIP-8037's state gas meter operations. *)
val () = “get_state_gas_left s” |>
  SIMP_CONV std_ss [get_state_gas_left_def, bind_def] |>
  cv_auto_trans;

val () = “charge_state_gas n s” |>
  SIMP_CONV std_ss [charge_state_gas_def, bind_def, ignore_bind_def,
                    LET_RATOR, COND_RATOR] |>
  cv_auto_trans;

val () = “credit_state_gas_refund n s” |>
  SIMP_CONV std_ss [credit_state_gas_refund_def, bind_def, ignore_bind_def,
                    LET_RATOR, COND_RATOR] |>
  cv_auto_trans;

val () = “restore_state_gas s” |>
  SIMP_CONV std_ss [restore_state_gas_def, bind_def, ignore_bind_def,
                    COND_RATOR] |>
  cv_auto_trans;

val () = “commit_state_gas s” |>
  SIMP_CONV std_ss [commit_state_gas_def, bind_def, ignore_bind_def,
                    COND_RATOR] |>
  cv_auto_trans;

val () = “restore_state_gas_to_entry sg s” |>
  SIMP_CONV std_ss [restore_state_gas_to_entry_def, bind_def, ignore_bind_def,
                    COND_RATOR] |>
  cv_auto_trans;

val () = “repay_state_gas_spill s” |>
  SIMP_CONV std_ss [repay_state_gas_spill_def, bind_def, ignore_bind_def,
                    COND_RATOR] |>
  cv_auto_trans;

val () = “forfeit_remaining_gas s” |>
  SIMP_CONV std_ss [forfeit_remaining_gas_def, bind_def, ignore_bind_def,
                    COND_RATOR] |>
  cv_auto_trans;

val () = “withhold_create_gas s” |>
  SIMP_CONV std_ss [withhold_create_gas_def, bind_def, ignore_bind_def,
                    LET_RATOR, COND_RATOR] |>
  cv_auto_trans;

val () = “drain_state_gas_reservoir s” |>
  SIMP_CONV std_ss [drain_state_gas_reservoir_def, bind_def, ignore_bind_def,
                    COND_RATOR] |>
  cv_auto_trans;

val () = “restore_child_gas g sr s” |>
  SIMP_CONV std_ss [restore_child_gas_def, bind_def, ignore_bind_def,
                    COND_RATOR] |>
  cv_auto_trans;

(* EIP-8037: the top frame's own state-gas charge, as a pure function used by
   `run_create` before any step runs. *)
val () = cv_auto_trans charge_state_gas_context_def;

val () = “pop_stack n s” |>
  SIMP_CONV std_ss [pop_stack_def, bind_def, ignore_bind_def, LET_RATOR] |>
  cv_auto_trans;

val () = “push_stack v s” |>
  SIMP_CONV std_ss [
    push_stack_def, bind_def, ignore_bind_def, LET_RATOR
  ] |> cv_auto_trans;

val () = “precompile_identity s” |>
   SIMP_CONV std_ss [
       precompile_identity_def, bind_def, ignore_bind_def, LET_RATOR
     ] |> cv_auto_trans;

val () = “precompile_modexp s” |>
   SIMP_CONV std_ss [
       precompile_modexp_def, bind_def, ignore_bind_def, LET_RATOR,
       GSYM word_of_bytes_be_def
     ] |> cv_auto_trans;

val () = “precompile_ecrecover s” |>
   SIMP_CONV std_ss [
       precompile_ecrecover_def, bind_def, ignore_bind_def, LET_RATOR,
       option_CASE_rator, GSYM word_of_bytes_be_def, GSYM word_to_bytes_be_def
     ] |> cv_auto_trans;

val () = “precompile_ecadd s” |>
   SIMP_CONV std_ss [
       precompile_ecadd_def, bind_def, ignore_bind_def, LET_RATOR,
       option_CASE_rator, prod_CASE_rator
     ] |> cv_auto_trans;

val () = “precompile_ecmul s” |>
   SIMP_CONV std_ss [
       precompile_ecmul_def, bind_def, ignore_bind_def, LET_RATOR,
       option_CASE_rator, prod_CASE_rator
     ] |> cv_auto_trans;

val () = “precompile_ecpairing s” |>
   SIMP_CONV std_ss [
       precompile_ecpairing_def, bind_def, ignore_bind_def, LET_RATOR,
       option_CASE_rator, COND_RATOR
     ] |> cv_auto_trans;

val point_eval_output_eq = CONV_RULE (RAND_CONV cv_eval) point_eval_output_def;

val () = cv_trans_deep_embedding EVAL point_eval_output_eq;

val () = “precompile_point_eval s” |>
   SIMP_CONV std_ss [
       precompile_point_eval_def, bind_def, ignore_bind_def, LET_RATOR,
       option_CASE_rator, prod_CASE_rator, COND_RATOR
     ] |> cv_auto_trans;

val precompile_blake2f_pre_def = “precompile_blake2f s” |>
   SIMP_CONV std_ss [
       precompile_blake2f_def, bind_def, ignore_bind_def,
       LET_RATOR, COND_RATOR, GSYM word_of_bytes_le_def
     ] |> cv_auto_trans_pre "precompile_blake2f_pre";

Theorem precompile_blake2f_pre[cv_pre]:
  precompile_blake2f_pre s
Proof
  rw[precompile_blake2f_pre_def]
  \\ irule blake2f_pre_length
  \\ rw[]
  \\ DEP_REWRITE_TAC[LENGTH_chunks]
  \\ rw[NULL_EQ]
  \\ EVAL_TAC \\ rw[bool_to_bit_def]
QED

val () = “precompile_bls_g1add s” |>
  SIMP_CONV std_ss [
    precompile_bls_g1add_def, bind_def, ignore_bind_def,
    LET_RATOR, option_CASE_rator
  ] |> cv_auto_trans;

val () = “precompile_bls_g1msm s” |>
  SIMP_CONV std_ss [
    precompile_bls_g1msm_def, bind_def, ignore_bind_def,
    LET_RATOR, option_CASE_rator
  ] |> cv_auto_trans;

val () = “precompile_bls_g2add s” |>
  SIMP_CONV std_ss [
    precompile_bls_g2add_def, bind_def, ignore_bind_def,
    LET_RATOR, option_CASE_rator
  ] |> cv_auto_trans;

val () = “precompile_bls_g2msm s” |>
  SIMP_CONV std_ss [
    precompile_bls_g2msm_def, bind_def, ignore_bind_def,
    LET_RATOR, option_CASE_rator
  ] |> cv_auto_trans;

val () = “precompile_bls_pairing s” |>
  SIMP_CONV std_ss [
    precompile_bls_pairing_def, bind_def, ignore_bind_def,
    LET_RATOR, option_CASE_rator
  ] |> cv_auto_trans;

val () = “precompile_bls_map_fp_to_g1 s” |>
  SIMP_CONV std_ss [
    precompile_bls_map_fp_to_g1_def, bind_def, ignore_bind_def,
    LET_RATOR, option_CASE_rator
  ] |> cv_auto_trans;

val () = “precompile_bls_map_fp2_to_g2 s” |>
  SIMP_CONV std_ss [
    precompile_bls_map_fp2_to_g2_def, bind_def, ignore_bind_def,
    LET_RATOR, option_CASE_rator
  ] |> cv_auto_trans;

val () = “precompile_p256verify s” |>
  SIMP_CONV std_ss [
    precompile_p256verify_def, bind_def, ignore_bind_def, LET_RATOR,
    COND_RATOR, GSYM word_of_bytes_be_def
  ] |> cv_auto_trans;

val () = “precompile_sha2_256 s” |>
   SIMP_CONV std_ss [
       precompile_sha2_256_def, bind_def, ignore_bind_def, LET_RATOR,
       GSYM word_to_bytes_be_def
     ] |> cv_auto_trans;

val () = “precompile_ripemd_160 s” |>
   SIMP_CONV std_ss [
       precompile_ripemd_160_def, bind_def, ignore_bind_def, LET_RATOR,
       option_CASE_rator, GSYM word_to_bytes_be_def
     ] |> cv_auto_trans;

Theorem pop_stack_INL_LENGTH:
  pop_stack n s = (INL x, y) ⇒
  LENGTH x = n ∧
  s.contexts ≠ [] ∧
  n ≤ LENGTH (FST (HD s.contexts)).stack
Proof
  rw[pop_stack_def, bind_def, ignore_bind_def, get_current_context_def,
     fail_def, return_def, assert_def, CaseEq"sum", CaseEq"prod"]
  \\ rw[LENGTH_TAKE_EQ]
QED

val from_to_memory_expansion_info = from_to_thm_for “:memory_expansion_info”;

(* n ≤ LENGTH l, walking at most n elements of l *)
Definition length_geq_def:
  length_geq (n:num) l =
  if n = 0 then T else
  case l of [] => F | _::t => length_geq (n - 1) t
End

val () = cv_auto_trans length_geq_def;

Theorem length_geq:
  ∀n l. length_geq n l ⇔ n ≤ LENGTH l
Proof
  recInduct length_geq_ind
  \\ rw[]
  \\ rw[Once length_geq_def]
  \\ CASE_TAC \\ gvs[]
  \\ Cases_on`n` \\ gvs[]
QED

val () = “memory_expansion_info x y s” |>
  SIMP_CONV std_ss [
    memory_expansion_info_def, bind_def, ignore_bind_def, LET_RATOR
  ] |> cv_auto_trans;

val () = “expand_memory x s” |>
  SIMP_CONV std_ss [
    expand_memory_def, bind_def, ignore_bind_def
  ] |> cv_auto_trans;

val () = “read_memory x y s” |>
  SIMP_CONV std_ss [
    read_memory_def, bind_def
  ] |> cv_auto_trans;

(* the memory a call passes as call data, as a buffer: used for calls *)
Definition read_memory_sub_def:
  read_memory_sub offset size = do
    context <- get_current_context;
    return $ buffer_sub offset size context.memory
  od
End

val () = “read_memory_sub x y s” |>
  SIMP_CONV std_ss [
    read_memory_sub_def, bind_def
  ] |> cv_auto_trans;

val () = “write_memory x y s” |>
  SIMP_CONV std_ss [
    write_memory_def, bind_def, LET_RATOR
  ] |> cv_auto_trans;

val () = “write_storage x y z s” |>
  SIMP_CONV std_ss [ write_storage_def, update_accounts_def ]
  |> cv_auto_trans;

val () = “write_transient_storage x y z s” |>
  SIMP_CONV std_ss [ write_transient_storage_def, bind_def, LET_RATOR ]
  |> cv_auto_trans;

val () = “assert_not_static s” |>
  SIMP_CONV std_ss [
    assert_not_static_def, bind_def, ignore_bind_def
  ] |> cv_auto_trans;

val () = transfer_value_def |>
  SIMP_RULE std_ss [combinTheory.C_DEF] |>
  cv_auto_trans;

val () = “access_slot x s” |>
  SIMP_CONV std_ss [
    access_slot_def, domain_check_def, bind_def, ignore_bind_def,
    COND_RATOR, LET_RATOR
  ] |> cv_auto_trans;

val () = “access_address x s” |>
  SIMP_CONV std_ss [
    access_address_def, domain_check_def, bind_def, ignore_bind_def,
    COND_RATOR, LET_RATOR
  ] |> cv_auto_trans;

val () = “ensure_storage_in_domain x s” |>
  SIMP_CONV std_ss [
    ensure_storage_in_domain_def, domain_check_def, bind_def, ignore_bind_def,
    COND_RATOR, LET_RATOR
  ] |> cv_auto_trans;

val () = cv_auto_trans set_original_def;

val () = cv_auto_trans $ REWRITE_RULE [GSYM word_of_bytes_be_def]
  get_delegate_def;

(*
  set_goal([], pre_a)
*)
fun step_x_pre_tac pre_def =
  rw[pre_def, assert_def, LENGTH_TL]
  \\ TRY strip_tac \\ gvs[]
  \\ drule pop_stack_INL_LENGTH
  \\ rw[] \\ strip_tac \\ gvs[]

Triviality LET_PROD_RATOR:
  (let (x,y) = M in N x y) b = let (x,y) = M in N x y b
Proof
  rw[LET_THM, UNCURRY]
QED

Triviality LET_UNCURRY:
  (let (x,y) = M in N x y) = let p = M; x = FST p; y = SND p in N x y
Proof
  rw[UNCURRY]
QED

fun mconv def =
  SIMP_CONV std_ss [
    def, copy_to_memory_def,
    code_byte_def, exchange_stack_def,
    bind_def,
    ignore_bind_def,
    COND_RATOR,
    LET_RATOR,
    LET_PROD_RATOR,
    option_CASE_rator,
    prod_CASE_rator,
    LET_UNCURRY, UNCURRY,
    GSYM word_of_bytes_be_def,
    GSYM word_of_bytes_le_def
];

fun trans_step_x need_pre def = let
  val const_app = def |> SPEC_ALL |> concl |> lhs
  val const = const_app |> strip_comb |> #1
  val const_name = const |> dest_const |> #1
  val stype = #1 $ dom_rng $ type_of const_app
  val s = mk_var("s", stype)
  val tm = mk_comb(const_app, s)
  val xdef = mconv def tm
in
  if need_pre then let
    val pre_name = const_name^"_pre"
    val pre_def = cv_auto_trans_pre pre_name xdef
    val pre_a = pre_def |> SPEC_ALL |> concl |> lhs
  in
    store_thm(pre_name ^ "[cv_pre]", pre_a, step_x_pre_tac pre_def)
  end
  else
    (cv_auto_trans xdef; TRUTH)
end
val tf = trans_step_x false;
val tt = trans_step_x true;

val () = cv_auto_trans $ INST_TYPE[alpha |-> “:(256)”] word_exp_tailrec_def;

val () = cv_auto_trans $ INST_TYPE[alpha |-> “:(256)”] word_exp_tailrec;

val th = tt step_exp_def;
val th = tt step_keccak256_def;
val () = cv_auto_trans touch_address_def;
val () = cv_auto_trans touch_slot_def;
val th = tt step_sload_def;
val () = cv_auto_trans sstore_base_gas_def;
val () = cv_auto_trans sstore_refund_updates_def;
val th = tf step_sstore_gas_consumption_def;
val th = tt step_sstore_def;
val th = tt step_balance_def;
Theorem step_call_data_load_eq:
  step_call_data_load = do
    args <- pop_stack 1;
    index <<- w2n $ EL 0 args;
    consume_gas $ static_gas CallDataLoad;
    bytes <- read_call_data index 32;
    push_stack $ word_of_bytes F 0w (REVERSE bytes)
  od
Proof
  rw[FUN_EQ_THM, step_call_data_load_def, get_call_data_def,
     read_call_data_def, vfmBufferTheory.buffer_read_to_list,
     bind_def, ignore_bind_def]
  \\ rpt (CASE_TAC \\ gvs[return_def])
QED

val th = tt step_call_data_load_eq;
val th = tt step_return_data_copy_def;
val th = tt step_ext_code_size_def;
val th = tt step_ext_code_copy_def;
val th = tt step_ext_code_hash_def;
val th = tt step_block_hash_def;
val th = tt step_blob_hash_def;
val th = tf step_self_balance_def;
val th = tt step_mload_def;
val th = tt step_mstore_def;
val th = tt step_jump_def;
val th = tt step_jumpi_def;
val th = tf step_push_def;
val th = tf step_pop_def;
val th = tt step_dup_def;
val th = tt step_swap_def;
val th = tt step_dupn_def;
val th = tt step_swapn_def;

(* EXCHANGE asserts on a decoded pair, so the translation precondition
   (which bounds both decoded indices) is not discharged by step_x_pre_tac.
   Expose it and prove it directly. *)
val step_exchange_pre_def = let
    val const_app = step_exchange_def |> SPEC_ALL |> concl |> lhs
    val stype = #1 $ dom_rng $ type_of const_app
    val s = mk_var("s", stype)
    val xdef = mconv step_exchange_def (mk_comb(const_app, s))
  in
    cv_auto_trans_pre "step_exchange_pre" xdef
  end;

Theorem step_exchange_pre[cv_pre]:
  ∀s. step_exchange_pre s
Proof
  rw[step_exchange_pre_def]
QED
(* EIP-8037's account-creation charge and credit are monadic operations over
   the state-gas meter, so the step bodies that use them need a translation of
   each before they can be translated themselves. *)
val () = “charge_new_account b s” |>
  SIMP_CONV std_ss [charge_new_account_def, COND_RATOR, bind_def] |>
  cv_auto_trans;

val () = “credit_new_account b s” |>
  SIMP_CONV std_ss [credit_new_account_def, COND_RATOR, bind_def] |>
  cv_auto_trans;

val th = tt step_log_def;
val th = tt step_return_def;
val th = tt step_self_destruct_def;

val () = “abort_unuse n s” |>
  SIMP_CONV std_ss [
    abort_unuse_def, bind_def, ignore_bind_def
  ] |> cv_auto_trans;

val () = “abort_create s” |>
  SIMP_CONV std_ss [
    abort_create_def, bind_def, ignore_bind_def
  ] |> cv_auto_trans;

val () = “abort_create_exists x s” |>
  SIMP_CONV std_ss [
    abort_create_exists_def, bind_def, ignore_bind_def
  ] |> cv_auto_trans;

val () = “proceed_create a b c d e s” |>
  SIMP_CONV std_ss [
    proceed_create_def, bind_def, ignore_bind_def, LET_RATOR, o_DEF
  ] |> cv_auto_trans;

val th = tt step_create_def;

val () = “abort_call_value x s” |>
  SIMP_CONV std_ss [
    abort_call_value_def, bind_def, ignore_bind_def
  ] |> cv_auto_trans;

val () = “dispatch_precompiles a s” |>
  SIMP_CONV std_ss [
    dispatch_precompiles_def, COND_RATOR
  ] |> cv_auto_trans;

(* a call copies its call data from memory without going through a list *)
Theorem proceed_call_eq:
  proceed_call op sender address value argsOffset argsSize code stipend
    outputTo = do
    accounts <- get_accounts;
    charged <<- op = Call ∧ 0 < value ∧
               account_empty $ lookup_account address accounts;
    reservoir <- drain_state_gas_reservoir;
    rollback <- get_rollback;
    data <- read_memory_sub argsOffset argsSize;
    if op ≠ CallCode ∧ 0 < value then
      update_accounts $ transfer_value sender address value
    else return ();
    caller <- get_caller;
    callValue <- get_value;
    callee <<- if op = CallCode ∨ op = DelegateCall
               then sender else address;
    subContextTx <<- <|
        from     := if op = DelegateCall then caller else sender
      ; to       := SOME callee
      ; value    := if op = DelegateCall then callValue else value
      ; gasLimit := stipend
      ; data     := []
      ; nonce := 0; gasPrice := 0; accessList := []
      ; blobVersionedHashes := []
      ; maxFeePerGas := NONE; maxFeePerBlobGas := NONE
      ; authorizationList := []
    |>;
    static <- get_static;
    subStatic <<- (op = StaticCall ∨ static);
    context <<- initial_context callee code subStatic outputTo charged reservoir subContextTx;
    context <<- context with msgParams := context.msgParams with data := data;
    push_context (context with logs := transfer_log sender callee value, rollback);
    if fIN address precompile_addresses
    then dispatch_precompiles address
    else return ()
  od
Proof
  simp[FUN_EQ_THM] \\ qx_gen_tac `s` \\ Cases_on `s.contexts = []`
  \\ rw[proceed_call_def, read_memory_def, read_memory_sub_def,
     bind_def, ignore_bind_def, get_rollback_def, get_current_context_def,
     get_caller_def, get_value_def, get_static_def, update_accounts_def,
     get_accounts_def, push_context_def, return_def, fail_def,
     drain_state_gas_reservoir_def, set_current_context_def]
  \\ gvs[initial_context_def, initial_msg_params_def,
         vfmBufferTheory.buffer_of_list_take]
QED

val () = “proceed_call a b c d e f g h i s” |>
  SIMP_CONV std_ss [
    proceed_call_eq, bind_def, ignore_bind_def, LET_RATOR, COND_RATOR
  ] |> cv_auto_trans;

val th = tt step_call_def;

(* CALLDATACOPY reads only the copied range of the call data *)
Theorem copy_to_memory_call_data:
  copy_to_memory gas offset sourceOffset sz (SOME get_call_data) = do
    minimumWordSize <<- word_size sz;
    mx <- memory_expansion_info offset sz;
    dynamicGas <<- memory_copy_cost * minimumWordSize + mx.cost;
    consume_gas $ gas + dynamicGas;
    bytes <- read_call_data sourceOffset sz;
    expand_memory mx.expand_by;
    write_memory offset bytes
  od
Proof
  rw[FUN_EQ_THM, copy_to_memory_def, get_call_data_def, read_call_data_def,
     vfmBufferTheory.buffer_read_to_list, bind_def, ignore_bind_def]
  \\ rpt (CASE_TAC \\ gvs[return_def])
QED

val step_inst_pre_def = step_inst_def |>
  ONCE_REWRITE_RULE[FUN_EQ_THM] |>
  SIMP_RULE std_ss [step_copy_to_memory_def] |>
  REWRITE_RULE [copy_to_memory_call_data] |>
  SIMP_RULE std_ss [
    step_monop_def,
    step_binop_def,
    step_modop_def,
    word_lsl_modexp,
    with_zero_def,
    step_context_def,
    step_msgParams_def,
    step_txParams_def,
    step_copy_to_memory_def,
    copy_to_memory_def,
    bind_def, ignore_bind_def, LET_RATOR,
    LET_PROD_RATOR, option_CASE_rator, LET_UNCURRY
  ] |> cv_auto_trans_pre "step_inst_pre";

Theorem step_inst_pre[cv_pre]:
  step_inst_pre i s
Proof
  simp[step_inst_pre_def]
  \\ rpt gen_tac
  \\ rpt conj_tac
  \\ rpt gen_tac
  \\ TRY(disch_then(assume_tac o ONCE_REWRITE_RULE[GSYM markerTheory.Abbrev_def]))
  \\ rpt strip_tac \\ gvs[]
  \\ drule pop_stack_INL_LENGTH \\ gvs[]
QED

val () = “inc_pc_or_jump n s” |>
  SIMP_CONV std_ss [
    inc_pc_or_jump_def, bind_def, ignore_bind_def,
    LET_RATOR, COND_RATOR, option_CASE_rator] |>
  cv_auto_trans;

val () = “pop_and_incorporate_context b s” |>
  SIMP_CONV std_ss [
    pop_and_incorporate_context_def, LET_RATOR,
    bind_def, ignore_bind_def, COND_RATOR
  ] |> cv_auto_trans;

val () = “handle_create e s” |>
  SIMP_CONV std_ss [
    handle_create_def,
    bind_def, ignore_bind_def, LET_RATOR,
    update_accounts_def, COND_RATOR, LET_PROD_RATOR,
    option_CASE_rator,
    prod_CASE_rator, return_destination_CASE_rator
  ] |> cv_auto_trans;

val () = “handle_exception e s” |>
  SIMP_CONV std_ss [
    handle_exception_def,
    bind_def, ignore_bind_def, LET_RATOR,
    update_accounts_def, COND_RATOR, LET_PROD_RATOR,
    prod_CASE_rator, return_destination_CASE_rator
  ] |> cv_auto_trans;

val () = cv_auto_trans vfm_abort_def;

val () = “handle_step e s” |>
  SIMP_CONV std_ss [
    handle_step_def, bind_def, ignore_bind_def, COND_RATOR
  ] |> cv_auto_trans;

val () = “step s” |>
  SIMP_CONV std_ss [
    step_def, bind_def, ignore_bind_def, LET_RATOR,
    COND_RATOR, option_CASE_rator, handle_def
  ] |> cv_auto_trans;

val () = initial_access_sets_def
 |> SIMP_RULE std_ss [
      GSYM fset_ABS_MAP,
      fBIGUNION_fset_ABS_FOLDL
    ] |> cv_auto_trans;

Definition fake_exp_aux_def:
  fake_exp_aux n d a i r =
  if 0 < a then
    fake_exp_aux n d (a * n DIV (d * i)) (i + 1) (r + a)
  else r
Termination
  WF_REL_TAC‘inv_image ($< LEX $<) (λ(n,d,a,i,r). (SUC (MAX n d) - i, a))’
  \\ rw[]
  \\ Cases_on`n = 0`
  \\ gs[DIV_LT_X, LEFT_ADD_DISTRIB, ADD1]
  \\ Cases_on`d = 0` \\ gvs[]
  \\ Cases_on`i * d = 0` \\ gvs[DIV_LT_X, MAX_DEF]
  \\ Cases_on`n < d * i` \\ gs[]
  \\ gs[SUB_LEFT_LESS]
  \\ Cases_on`i < d` \\ gs[]
  \\ Cases_on`i < n` \\ gs[]
  \\ `d ≤ i` by gs[]
  \\ `n ≤ i` by gs[]
  \\ `d * i ≤ n` by gs[]
  \\ `d * n ≤ d * i` by gs[]
  \\ `d * n ≤ n` by metis_tac[LESS_EQ_TRANS]
  \\ gs[]
  \\ `d = 1` by gs[]
  \\ gvs[]
End

val () = cv_auto_trans fake_exp_aux_def;

Theorem fake_exp_eq:
  fake_exponential f n d =
  fake_exp_aux n d (f * d) 1 0 DIV d
Proof
  rw[fake_exponential_def]
  \\ AP_THM_TAC \\ AP_TERM_TAC
  \\ qmatch_goalsub_abbrev_tac`WHILE nz fz`
  \\ qspec_tac(`0n`,`x`)
  \\ qspec_tac(`1n`,`y`)
  \\ qspec_tac(`d * f`,`z`)
  \\ qunabbrev_tac`fz`
  \\ qid_spec_tac`d`
  \\ qid_spec_tac`n`
  \\ qunabbrev_tac`nz`
  \\ recInduct fake_exp_aux_ind
  \\ rw[]
  \\ simp[Once fake_exp_aux_def]
  \\ simp[Once WHILE]
QED

val () = cv_auto_trans fake_exp_eq;

val () = cv_auto_trans initial_tx_params_def;

val () = cv_auto_trans initial_rollback_def;

val () = cv_auto_trans pre_transaction_updates_def;

val () = cv_auto_trans code_from_tx_def;

val () = cv_auto_trans authorization_access_steps_def;
val () = cv_auto_trans transaction_settlement_touches_def;

val () = initial_state_def |>
  ONCE_REWRITE_RULE[GSYM lookup_account_def] |>
  ONCE_REWRITE_RULE[GSYM update_account_def] |>
  cv_auto_trans;

val run_tr_pre_def = cv_trans_pre "run_tr_pre" run_tr_def;

Theorem run_tr_pre[cv_pre]:
  !x. run_tr_pre x
Proof
  Cases
  \\ map_every qid_spec_tac[`r`,`q`]
  \\ recInduct run_tr_ind
  \\ rw[]
  \\ rw[Once run_tr_pre_def]
QED

val () = cv_trans run_eq_tr;

val run_call_tr_pre_def = cv_trans_pre "run_call_tr_pre" run_call_tr_def;

Theorem run_call_tr_pre[cv_pre]:
  !n x. run_call_tr_pre n x
Proof
  simp[FORALL_PROD]
  \\ recInduct run_call_tr_ind
  \\ rw[]
  \\ rw[Once run_call_tr_pre_def]
QED

val () = cv_trans run_call_eq_tr;

val run_within_frame_tr_pre_def =
  cv_trans_pre "run_within_frame_tr_pre" run_within_frame_tr_def;

Theorem run_within_frame_tr_pre[cv_pre]:
  !n x. run_within_frame_tr_pre n x
Proof
  simp[FORALL_PROD]
  \\ recInduct run_within_frame_tr_ind
  \\ rw[]
  \\ rw[Once run_within_frame_tr_pre_def]
QED

val () = cv_trans run_within_frame_eq_tr;

val () = cv_auto_trans process_deletions_def;

val () = cv_auto_trans transaction_gas_accounting_def;

val post_transaction_accounting_pre_def = post_transaction_accounting_def
  |> cv_auto_trans_pre "post_transaction_accounting_pre";

Theorem post_transaction_accounting_pre[cv_pre]:
  ∀blk tx result s t.
    post_transaction_accounting_pre blk tx result s t
Proof
  rw[post_transaction_accounting_pre_def]
  \\ strip_tac \\ gs[]
QED

val update_history_block_pre_def =
  cv_auto_trans_pre "update_history_block_pre" update_history_block_def;

Theorem update_history_block_pre[cv_pre]:
  update_history_block_pre prevHashes b accounts
Proof
  rw[update_history_block_pre_def]
QED

val () = dequeue_withdrawal_requests_def
  |> SRULE [dequeue_requests_def]
  |> cv_auto_trans;

val () = dequeue_consolidation_requests_def
  |> SRULE [dequeue_requests_def]
  |> cv_auto_trans;

val () = cv_auto_trans update_beacon_block_def;

val apply_authorization_charges_pre_def =
  cv_auto_trans_pre "apply_authorization_charges_pre" apply_authorization_charges_def;

Theorem apply_authorization_charges_pre[cv_pre]:
  !cs ctxt. apply_authorization_charges_pre cs ctxt
Proof
  Induct >> simp[Once apply_authorization_charges_pre_def] >>
  Cases_on `h` >> simp[Once apply_authorization_charges_pre_def]
QED

val () = cv_auto_trans preparation_failure_touches_def;

val () = cv_auto_trans settle_preparation_failure_def;

val () = cv_auto_trans commit_state_gas_context_def;

val () = cv_auto_trans apply_and_commit_authorization_charges_def;

val run_create_pre_def = run_create_def
  |> SIMP_RULE std_ss [o_DEF]
  |> cv_auto_trans_pre "run_create_pre";

Theorem run_create_pre[cv_pre]:
  run_create_pre d st c p b a t
Proof
  rw[run_create_pre_def]
  >> gvs[initial_state_def, CaseEq "option"]
  >> pairarg_tac >> gvs[]
  >> pairarg_tac >> gvs[CaseEq "option"]
QED

val () = run_transaction_def |> cv_auto_trans;

val () = run_system_transaction_def
  |> SIMP_RULE std_ss [domain_check_def, bind_def, ignore_bind_def, LET_THM,
                       LET_RATOR, COND_RATOR, LET_PROD_RATOR,
                       option_CASE_rator, prod_CASE_rator, LET_UNCURRY, UNCURRY]
  |> cv_auto_trans;

Definition run_transactions_def:
  run_transactions d st c h b beforeTx rs steps [] =
    SOME (REVERSE rs, beforeTx, d, steps) ∧
  run_transactions d st c h b beforeTx rs steps (tx::txs) =
  if MIN tx_max_gas_limit tx.gasLimit >
       b.gasLimit - SUM (MAP (λr. r.executionGasUsed) rs) ∨
     tx.gasLimit > b.gasLimit - SUM (MAP (λr. r.stateGasUsed) rs) ∨
     (case tx.maxFeePerGas of SOME x => x | NONE => tx.gasPrice)
       < b.baseFeePerGas
  then NONE else
  case run_transaction d st c h b beforeTx tx of
  | NONE => NONE
  | SOME (r, a) =>
    let step = <| touched := r.touched; beforeAccounts := beforeTx;
                  afterAccounts := a |> in
    run_transactions r.domain st c h b a (r::rs) (step::steps) txs
End

val () = cv_auto_trans run_transactions_def;

Theorem is_deposit_event_alt:
  is_deposit_event e ⇔
  case e.topics of [] => F
     | t::_ => (e.logger = deposit_contract_address ∧
                t = deposit_event_topic)
Proof
  rw[is_deposit_event_def]
  \\ CASE_TAC \\ gvs[]
QED

val () = cv_auto_trans is_deposit_event_alt;

val () = cv_auto_trans header_invalid_def;

val () = cv_auto_trans $
  REWRITE_RULE [GSYM word_of_bytes_be_def] block_invalid_def;

Theorem run_transactions_fold:
  FOLDL
    (λx tx.
       OPTION_BIND x (λ(ls, beforeTx, dom, steps).
         if MIN tx_max_gas_limit tx.gasLimit >
              b.gasLimit - SUM (MAP (λr. r.executionGasUsed) ls) ∨
            tx.gasLimit > b.gasLimit - SUM (MAP (λr. r.stateGasUsed) ls) ∨
            (case tx.maxFeePerGas of SOME x => x | NONE => tx.gasPrice)
              < b.baseFeePerGas
         then NONE else
         OPTION_MAP (λ(r, a). (SNOC r ls, a, r.domain,
           <| touched := r.touched; beforeAccounts := beforeTx;
              afterAccounts := a |> :: steps)) $
         run_transaction dom F chainId h b beforeTx tx))
    (SOME (rs, a, d, steps)) ts =
  run_transactions d F chainId h b a (REVERSE rs) steps ts
Proof
  simp_tac (srw_ss()) [vfmConstantsTheory.tx_max_gas_limit_def]
  \\ qmatch_goalsub_abbrev_tac`FOLDL f`
  \\ `∀xs. FOLDL f NONE xs = NONE` by
       (Induct \\ simp[Abbr`f`, vfmConstantsTheory.tx_max_gas_limit_def])
  \\ map_every qid_spec_tac [`d`, `a`, `rs`, `steps`]
  \\ Induct_on`ts`
  \\ rw[run_transactions_def, Abbr`f`, vfmConstantsTheory.tx_max_gas_limit_def,
        MAP_REVERSE, SUM_REVERSE]
  \\ rpt (CASE_TAC \\ gvs[REVERSE_SNOC, vfmConstantsTheory.tx_max_gas_limit_def])
QED

(* Executable block equation: transaction recursion uses a reversed accumulator. *)
Theorem run_block_system_eq:
  run_block d chainId h p a b =
  if b.rlpSize > max_rlp_block_size then NONE else
  if header_invalid p b then NONE else
  case run_system_transaction F d chainId h b a beacon_roots_address
         (word_to_bytes b.parentBeaconBlockRoot T) of
    NONE => NONE
  | SOME (_, beaconAccounts, d, beaconTouched) =>
  case run_system_transaction F d chainId h b beaconAccounts history_storage_address
         (word_to_bytes p.hash T) of
    NONE => NONE
  | SOME (_, preAccounts, d, historyTouched) =>
  case run_transactions d F chainId h b preAccounts []
         [<| touched := union_access_sets beaconTouched historyTouched;
             beforeAccounts := a; afterAccounts := preAccounts |>]
         b.transactions of
    NONE => NONE
  | SOME (rs, beforePost, d, steps) =>
  case process_withdrawals b.withdrawals (beforePost, d) of
    NONE => NONE
  | SOME (a, d) =>
  case extract_deposit_requests (FLAT (MAP (λr. r.logs) rs)) of
    NONE => NONE
  | SOME deposits =>
  case run_general_purpose_requests d chainId h b a general_purpose_requests of
    NONE => NONE
  | SOME (a, requests, d, requestTouched) =>
    if block_invalid rs (if NULL deposits then requests
                         else (0x00w :: FLAT deposits) :: requests) b ∨
       block_access_list_invalid
         (REVERSE (<| touched := union_access_sets
           (empty_access_sets with addresses :=
             fset_ABS (MAP (λw. w.withdrawalAddress) b.withdrawals)) requestTouched;
           beforeAccounts := beforePost; afterAccounts := a |> :: steps)) b
    then NONE
    else SOME (rs, a, d)
Proof
  rewrite_tac[run_block_def, run_transactions_fold]
  \\ simp[OPTION_BIND_eq_case]
  \\ rpt (CASE_TAC \\ gvs[])
QED

val () = cv_auto_trans parse_deposit_request_def;

val () = cv_auto_trans process_withdrawal_def;

val () = process_withdrawals_def
         |> SRULE [OPTION_BIND_eq_case]
         |> cv_auto_trans;

val () = cv_auto_trans general_purpose_requests_def;

val run_general_purpose_requests_pre_def =
  cv_auto_trans_pre "run_general_purpose_requests_pre"
    run_general_purpose_requests_def;

Theorem run_general_purpose_requests_pre[cv_pre]:
  !dom chainId prevHashes blk accounts targets.
    run_general_purpose_requests_pre dom chainId prevHashes blk accounts targets
Proof
  Induct_on `targets`
  >- simp[Once run_general_purpose_requests_pre_def]
  \\ Cases_on `h`
  \\ simp[Once run_general_purpose_requests_pre_def]
QED

val () = cv_auto_trans $
  REWRITE_RULE [GSYM word_to_bytes_be_def, o_DEF] rlp_block_account_changes_def;

val () = cv_auto_trans $
  REWRITE_RULE [GSYM word_of_bytes_be_def] block_access_list_invalid_def;

val () = cv_auto_trans run_block_system_eq;

val () = cv_auto_trans run_block_to_hash_def;

val () = cv_auto_trans run_blocks_to_hash_def;
