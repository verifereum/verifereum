(* Transaction positions in block runs and the system call and withdrawal
   frames that connect them. *)
Theory vfmBlockRun
Ancestors
  arithmetic list pair rich_list
  vfmState vfmContext vfmConstants vfmExecution vfmCompute vfmSystemContracts
  combin finite_map finite_set While
  vfmExecutionProp vfmPreserves vfmDecreasesGas vfmStaticCalls
  vfmAccountDeletion vfmRunCall vfmDomainCollection vfmTotalBalance vfmCodeFrame
Libs
  BasicProvers cv_transLib

(* The run of the blocks bs up to transaction k of block j, as run_blocks
   and run_block compute it (run_block_system_eq): the blocks before j in
   full, then block j's size and header checks, its two system calls and
   its first k transactions. Gives the block hashes, the accounts and the
   domain that transaction k of block j starts from. *)
Definition run_blocks_to_tx_def:
  run_blocks_to_tx dom chainId prevHashes parent accounts bs j k =
  case run_blocks dom chainId prevHashes parent accounts (TAKE j bs) of
    NONE => NONE
  | SOME (_, h, p, a, d) =>
  if (EL j bs).rlpSize > max_rlp_block_size then NONE else
  if header_invalid p (EL j bs) then NONE else
  case run_system_transaction F d chainId h (EL j bs) a beacon_roots_address
         (word_to_bytes (EL j bs).parentBeaconBlockRoot T) of
    NONE => NONE
  | SOME (_, a, d) =>
  case run_system_transaction F d chainId h (EL j bs) a history_storage_address
         (word_to_bytes p.hash T) of
    NONE => NONE
  | SOME (_, a, d) =>
  case run_transactions d F chainId h (EL j bs) a [] (TAKE k (EL j bs).transactions) of
    NONE => NONE
  | SOME (_, a, d) => SOME (h, a, d)
End

Theorem run_blocks_snoc[local]:
  run_blocks dom chainId ph parent accs (SNOC b bs) =
  OPTION_BIND (run_blocks dom chainId ph parent accs bs)
    (λ(rss, h, p, a, d).
      OPTION_MAP (λ(rs, a', d'). (SNOC rs rss, b.hash::h, b, a', d'))
        (run_block d chainId h p a b))
Proof
  simp[vfmExecutionTheory.run_blocks_def, FOLDL_SNOC]
QED

Theorem run_blocks_snoc_some[local]:
  run_blocks dom chainId ph parent accs (SNOC b bs) = SOME (rss', h', p', a', d') <=>
  ?rss h p a d rs.
    run_blocks dom chainId ph parent accs bs = SOME (rss, h, p, a, d) /\
    run_block d chainId h p a b = SOME (rs, a', d') /\
    rss' = SNOC rs rss /\ h' = b.hash::h /\ p' = b
Proof
  simp[run_blocks_snoc, EXISTS_PROD, EQ_SYM_EQ, GSYM RIGHT_EXISTS_AND_THM]
QED

Theorem run_blocks_hashes[local]:
  !bs rss h p a d.
    run_blocks dom chainId ph parent accs bs = SOME (rss, h, p, a, d) ==>
    h = REVERSE (MAP (λb. b.hash) bs) ++ ph
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  conj_tac >- simp[vfmExecutionTheory.run_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  simp[run_blocks_snoc_some] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum drule >>
  simp[MAP_SNOC, REVERSE_SNOC]
QED

(* The block hashes transaction k of block j sees: run_blocks conses one
   hash per block onto the hashes it started with. *)
Theorem run_blocks_to_tx_hashes:
  run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h, a, d) ==>
  h = REVERSE (MAP (λb. b.hash) (TAKE j bs)) ++ ph
Proof
  Cases_on `run_blocks dom chainId ph parent accs (TAKE j bs)` >-
    simp[run_blocks_to_tx_def] >>
  rename1 `_ = SOME prefix` >>
  PairCases_on `prefix` >>
  drule run_blocks_hashes >>
  simp[run_blocks_to_tx_def, AllCaseEqs(), EXISTS_PROD] >>
  rpt strip_tac >> gvs[]
QED

(* The four system contracts hold their canonical code. *)
Definition system_code_ok_def:
  system_code_ok accs <=>
    (lookup_account beacon_roots_address accs).code = beacon_roots_code /\
    (lookup_account history_storage_address accs).code = history_storage_code /\
    (lookup_account withdrawal_request_contract accs).code =
      withdrawal_request_code /\
    (lookup_account consolidation_request_contract accs).code =
      consolidation_request_code /\
    (lookup_account builder_deposit_request_contract accs).code = [0w] /\
    (lookup_account builder_exit_request_contract accs).code = [0w]
End

(* The ether the withdrawals of the blocks bs add, in wei. *)
Definition blocks_withdrawn_def:
  blocks_withdrawn bs =
    SUM (MAP (λb. SUM (MAP (λw. w.withdrawalAmount * 10 ** 9) b.withdrawals)) bs)
End

Theorem run_transactions_snoc[local]:
  run_transactions d F chainId h b a [] (SNOC tx ts) =
  OPTION_BIND (run_transactions d F chainId h b a [] ts)
    (λ(rs, a', d').
      if MIN tx_max_gas_limit tx.gasLimit >
           b.gasLimit - SUM (MAP (λr. r.executionGasUsed) rs) \/
         tx.gasLimit > b.gasLimit - SUM (MAP (λr. r.stateGasUsed) rs) \/
         (case tx.maxFeePerGas of SOME x => x | NONE => tx.gasPrice) <
           b.baseFeePerGas
      then NONE
      else OPTION_MAP (λ(r, a''). (SNOC r rs, a'', r.domain))
             (run_transaction d' F chainId h b a' tx))
Proof
  let
    val fold = run_transactions_fold |> Q.INST [`rs` |-> `[]`]
                 |> SIMP_RULE (srw_ss()) []
  in
    simp[GSYM fold, FOLDL_SNOC]
  end
QED

Theorem run_transactions_snoc_some[local]:
  run_transactions d F chainId h b a [] (SNOC tx ts) = SOME (rs', a', d') <=>
  ?rs a0 d0 r.
    run_transactions d F chainId h b a [] ts = SOME (rs, a0, d0) /\
    MIN tx_max_gas_limit tx.gasLimit <=
      b.gasLimit - SUM (MAP (λr. r.executionGasUsed) rs) /\
    tx.gasLimit <= b.gasLimit - SUM (MAP (λr. r.stateGasUsed) rs) /\
    b.baseFeePerGas <=
      (case tx.maxFeePerGas of SOME x => x | NONE => tx.gasPrice) /\
    run_transaction d0 F chainId h b a0 tx = SOME (r, a') /\
    rs' = SNOC r rs /\ d' = r.domain
Proof
  simp[run_transactions_snoc, EXISTS_PROD, COND_RAND, COND_RATOR,
       GSYM RIGHT_EXISTS_AND_THM, EQ_SYM_EQ, NOT_LESS, NOT_GREATER] >>
  metis_tac[]
QED

Theorem run_blocks_receipt_prefix[local]:
  !bs rss h p a d.
    run_blocks dom chainId ph parent accs bs = SOME (rss, h, p, a, d) ==>
    LENGTH rss = LENGTH bs /\
    !j. j <= LENGTH bs ==> ?h0 p0 a0 d0.
      run_blocks dom chainId ph parent accs (TAKE j bs) =
        SOME (TAKE j rss, h0, p0, a0, d0)
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  conj_tac >- simp[vfmExecutionTheory.run_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  simp[run_blocks_snoc_some] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  simp[LENGTH_SNOC] >>
  rpt strip_tac >>
  Cases_on `j <= LENGTH bs` >-
    (res_tac >> gvs[TAKE_SNOC]) >>
  `j = SUC (LENGTH bs)` by decide_tac >>
  gvs[run_blocks_snoc, TAKE_LENGTH_TOO_LONG]
QED

Theorem run_transactions_receipt_prefix[local]:
  !ts rs a' d'.
    run_transactions d F chainId h b a [] ts = SOME (rs, a', d') ==>
    LENGTH rs = LENGTH ts /\
    !k. k <= LENGTH ts ==> ?a0 d0.
      run_transactions d F chainId h b a [] (TAKE k ts) =
        SOME (TAKE k rs, a0, d0)
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  conj_tac >- simp[run_transactions_def] >>
  rpt gen_tac >> strip_tac >>
  simp[run_transactions_snoc_some, Excl "MIN_LE"] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  simp[LENGTH_SNOC] >>
  rpt strip_tac >>
  Cases_on `k <= LENGTH ts` >-
    (qpat_x_assum `∀k. k ≤ LENGTH ts ⇒ _`
       (qspec_then `k` assume_tac) >>
     `k <= LENGTH rs'` by fs[] >>
     gvs[TAKE_SNOC]) >>
  `k = SUC (LENGTH ts)` by decide_tac >>
  gvs[run_transactions_snoc_some, TAKE_LENGTH_TOO_LONG] >>
  metis_tac[]
QED

(* Once the block has opened, all positions share the same transaction fold. *)
Theorem run_blocks_to_tx_same_block:
  run_blocks_to_tx dom chainId ph parent accs bs j k =
  OPTION_BIND (run_blocks_to_tx dom chainId ph parent accs bs j 0)
    (λ(h, a, d).
      OPTION_MAP (λ(_, a', d'). (h, a', d'))
        (run_transactions d F chainId h (EL j bs) a []
          (TAKE k (EL j bs).transactions)))
Proof
  simp[run_blocks_to_tx_def, run_transactions_def] >>
  rpt (CASE_TAC >> gvs[])
QED

Theorem run_blocks_to_tx_next_tx_eq:
  k < LENGTH (EL j bs).transactions /\
  run_blocks_to_tx dom chainId ph parent accs bs j 0 = SOME (h, a, d) /\
  run_transactions d F chainId h (EL j bs) a [] (TAKE k (EL j bs).transactions) =
    SOME (rs, a0, d0) ==>
  run_blocks_to_tx dom chainId ph parent accs bs j (SUC k) =
    OPTION_MAP (λ(_, a', d'). (h, a', d'))
      (run_transactions d0 F chainId h (EL j bs) a0 (REVERSE rs)
        [EL k (EL j bs).transactions])
Proof
  strip_tac >>
  simp[run_blocks_to_tx_same_block, TAKE_SUC_BY_TAKE, run_transactions_snoc,
       run_transactions_def, MAP_REVERSE, SUM_REVERSE, REVERSE_SNOC] >>
  rpt (CASE_TAC >> gvs[])
QED

Theorem run_blocks_to_tx_next_tx:
  k < LENGTH (EL j bs).transactions /\
  run_blocks_to_tx dom chainId ph parent accs bs j (SUC k) = SOME (h, a', d') ==>
  ?a d r.
    run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h, a, d) /\
    run_transaction d F chainId h (EL j bs) a (EL k (EL j bs).transactions) =
      SOME (r, a') /\
    d' = r.domain
Proof
  simp[run_blocks_to_tx_same_block |> Q.INST [`k` |-> `SUC k:num`],
       EXISTS_PROD, GSYM RIGHT_EXISTS_AND_THM] >>
  rpt strip_tac >>
  gvs[TAKE_SUC_BY_TAKE, run_transactions_snoc_some] >>
  simp[run_blocks_to_tx_same_block] >>
  metis_tac[]
QED

Theorem run_blocks_to_tx_empty:
  (EL j bs).transactions = [] ==>
  run_blocks_to_tx dom chainId ph parent accs bs j k =
    run_blocks_to_tx dom chainId ph parent accs bs j 0
Proof
  simp[run_blocks_to_tx_def]
QED

Theorem run_blocks_chain_block_at[local]:
  run_blocks dom chainId ph parent accs bs = SOME (rss, hs, p, a', d') /\
  j < LENGTH bs ==>
  ?h p0 a0 d0 a1 d1.
    run_blocks dom chainId ph parent accs (TAKE j bs) =
      SOME (TAKE j rss, h, p0, a0, d0) /\
    run_block d0 chainId h p0 a0 (EL j bs) = SOME (EL j rss, a1, d1)
Proof
  strip_tac >>
  drule run_blocks_receipt_prefix >> strip_tac >>
  first_x_assum (qspec_then `SUC j` mp_tac) >>
  impl_tac >- decide_tac >>
  simp[TAKE_SUC_BY_TAKE, run_blocks_snoc_some, SNOC_11] >>
  metis_tac[]
QED

Theorem run_transactions_at[local]:
  run_transactions d F chainId h b a [] b.transactions = SOME (rs, a', d') /\
  k < LENGTH b.transactions ==>
  ?a0 d0 a1.
    run_transactions d F chainId h b a [] (TAKE k b.transactions) =
      SOME (TAKE k rs, a0, d0) /\
    run_transaction d0 F chainId h b a0 (EL k b.transactions) =
      SOME (EL k rs, a1) /\
    run_transactions d F chainId h b a [] (TAKE (SUC k) b.transactions) =
      SOME (TAKE (SUC k) rs, a1, (EL k rs).domain)
Proof
  strip_tac >>
  drule run_transactions_receipt_prefix >> strip_tac >>
  first_x_assum (qspec_then `SUC k` mp_tac) >>
  impl_tac >- decide_tac >>
  simp[TAKE_SUC_BY_TAKE, run_transactions_snoc_some, SNOC_11] >>
  metis_tac[]
QED

(* A successful block exposes both the transaction fold and the end-of-block
   steps that follow it. *)
Theorem run_blocks_to_tx_block_end[local]:
  run_blocks dom chainId ph parent accs (TAKE j bs) = SOME (rss, h, p, a, d) /\
  run_block d chainId h p a (EL j bs) = SOME (rs, a', d') ==>
  ?a0 d0 a1 d1 aw dw deposits requests.
    run_blocks_to_tx dom chainId ph parent accs bs j 0 = SOME (h, a0, d0) /\
    run_transactions d0 F chainId h (EL j bs) a0 [] (EL j bs).transactions =
      SOME (rs, a1, d1) /\
    run_blocks_to_tx dom chainId ph parent accs bs j (LENGTH (EL j bs).transactions) =
      SOME (h, a1, d1) /\
    process_withdrawals (EL j bs).withdrawals (a1, d1) = SOME (aw, dw) /\
    extract_deposit_requests (FLAT (MAP (λr. r.logs) rs)) = SOME deposits /\
    run_general_purpose_requests dw chainId h (EL j bs) aw general_purpose_requests =
      SOME (a', requests, d') /\
    ~block_invalid rs
       (if NULL deposits then requests
        else (0x00w :: FLAT deposits) :: requests) (EL j bs)
Proof
  simp[run_block_system_eq, AllCaseEqs(), EXISTS_PROD] >>
  rpt strip_tac >>
  simp[run_blocks_to_tx_def, run_transactions_def] >>
  metis_tac[]
QED

Theorem run_blocks_to_tx_next_block_eq:
  SUC j < LENGTH bs ==>
  run_blocks_to_tx dom chainId ph parent accs bs (SUC j) 0 =
    OPTION_BIND (run_blocks dom chainId ph parent accs (TAKE j bs))
      (λ(_, h, p, a, d).
        OPTION_BIND (run_block d chainId h p a (EL j bs))
          (λ(_, a', d').
            run_blocks_to_tx d' chainId ((EL j bs).hash::h) (EL j bs) a'
              (DROP (SUC j) bs) 0 0))
Proof
  strip_tac >>
  `j < LENGTH bs` by decide_tac >>
  Cases_on `run_blocks dom chainId ph parent accs (TAKE j bs)` >-
    simp[run_blocks_to_tx_def, TAKE_SUC_BY_TAKE, run_blocks_snoc] >>
  rename1 `_ = SOME prefix` >>
  PairCases_on `prefix` >>
  rename1 `_ = SOME (_, ph0, p0, a0, d0)` >>
  Cases_on `run_block d0 chainId ph0 p0 a0 (EL j bs)` >-
    simp[run_blocks_to_tx_def, TAKE_SUC_BY_TAKE, run_blocks_snoc] >>
  rename1 `run_block _ _ _ _ _ _ = SOME result` >>
  PairCases_on `result` >>
  simp[run_blocks_to_tx_def, TAKE_SUC_BY_TAKE, run_blocks_snoc, EL_DROP] >>
  simp[vfmExecutionTheory.run_blocks_def]
QED

(* Opening the next block requires successful settlement of the current
   block, including when its transaction list is empty. *)
Theorem run_blocks_to_tx_next_block:
  SUC j < LENGTH bs /\
  run_blocks_to_tx dom chainId ph parent accs bs (SUC j) 0 = SOME (h', a', d') ==>
  ?h a d rs aw dw deposits requests a1 d1 beacon_result ah dh history_result.
    run_blocks_to_tx dom chainId ph parent accs bs j (LENGTH (EL j bs).transactions) =
      SOME (h, a, d) /\
    process_withdrawals (EL j bs).withdrawals (a, d) = SOME (aw, dw) /\
    extract_deposit_requests (FLAT (MAP (λr. r.logs) rs)) = SOME deposits /\
    run_general_purpose_requests dw chainId h (EL j bs) aw general_purpose_requests =
      SOME (a1, requests, d1) /\
    ~block_invalid rs
       (if NULL deposits then requests
        else (0x00w :: FLAT deposits) :: requests) (EL j bs) /\
    h' = (EL j bs).hash::h /\
    (EL (SUC j) bs).rlpSize <= max_rlp_block_size /\
    ~header_invalid (EL j bs) (EL (SUC j) bs) /\
    run_system_transaction F d1 chainId h' (EL (SUC j) bs) a1 beacon_roots_address
      (word_to_bytes (EL (SUC j) bs).parentBeaconBlockRoot T) =
        SOME (beacon_result, ah, dh) /\
    run_system_transaction F dh chainId h' (EL (SUC j) bs) ah history_storage_address
      (word_to_bytes (EL j bs).hash T) =
        SOME (history_result, a', d')
Proof
  strip_tac >>
  `j < LENGTH bs` by decide_tac >>
  qpat_x_assum `run_blocks_to_tx _ _ _ _ _ _ (SUC j) 0 = _` mp_tac >>
  simp[Once run_blocks_to_tx_def, run_transactions_def, AllCaseEqs(),
       EXISTS_PROD, TAKE_SUC_BY_TAKE, run_blocks_snoc_some, NOT_GREATER] >>
  rpt strip_tac >>
  drule_all run_blocks_to_tx_block_end >> strip_tac >>
  rename1 `run_general_purpose_requests dw chainId h _ aw general_purpose_requests =
             SOME (ga, requests, gd)` >>
  rename1 `run_system_transaction F gd chainId _ _ ga beacon_roots_address _ =
             SOME (beacon_result, ah, dh)` >>
  rename1 `run_system_transaction F dh chainId _ _ ah history_storage_address _ =
             SOME (history_result, a', d')` >>
  qexistsl_tac [`h`, `a1`, `d1`, `rs`, `aw`, `dw`, `deposits`, `requests`,
                `ga`, `gd`, `beacon_result`, `ah`, `dh`, `history_result`] >>
  metis_tac[]
QED

(* run_blocks_to_tx follows run_blocks: on a successful run, every
   transaction starts where run_blocks_to_tx says, and its receipt is the
   one run_blocks returns. *)
Theorem run_blocks_to_tx_receipt:
  run_blocks dom chainId ph parent accs bs = SOME (rss, hs, p, accs', dom') /\
  j < LENGTH bs /\ k < LENGTH (EL j bs).transactions ==>
  ?h a d a'.
    run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h, a, d) /\
    run_transaction d F chainId h (EL j bs) a (EL k (EL j bs).transactions) =
      SOME (EL k (EL j rss), a') /\
    run_blocks_to_tx dom chainId ph parent accs bs j (SUC k) =
      SOME (h, a', (EL k (EL j rss)).domain)
Proof
  strip_tac >>
  drule_all run_blocks_chain_block_at >> strip_tac >>
  drule_all run_blocks_to_tx_block_end >> strip_tac >>
  drule_all run_transactions_at >> strip_tac >>
  rename1 `run_transaction pre_d F chainId hashes (EL j bs) pre_a
             (EL k (EL j bs).transactions) = SOME (EL k (EL j rss), post_a)` >>
  qexistsl_tac [`hashes`, `pre_a`, `pre_d`, `post_a`] >>
  simp[run_blocks_to_tx_same_block]
QED

(* Mask the callee's storage to express the account frame as an equality. *)
val without_storage = “λa accs.
  update_account a (lookup_account a accs with storage := empty_storage)
    accs”;

val root_frame = “λ(s:execution_state) (t:execution_state).
  LENGTH t.contexts = 1 ∧
  (FST (HD t.contexts)).msgParams = (FST (HD s.contexts)).msgParams ∧
  t.rollback.toDelete = s.rollback.toDelete ∧
  ^without_storage (FST (HD s.contexts)).msgParams.callee t.rollback.accounts =
  ^without_storage (FST (HD s.contexts)).msgParams.callee s.rollback.accounts”;

val one_context = “λs:execution_state. LENGTH s.contexts = 1”;
val root_at = “λa (s:execution_state).
  LENGTH s.contexts = 1 ∧ (FST (HD s.contexts)).msgParams.callee = a”;

Triviality root_frame_trans:
  ^root_frame s t ∧ ^root_frame t u ⇒ ^root_frame s u
Proof
  simp[] >> metis_tac[]
QED

Triviality root_bind:
  preserves_when ^one_context ^root_frame m ∧
  (∀x. preserves_when ^one_context ^root_frame (k x)) ⇒
  preserves_when ^one_context ^root_frame (bind m k)
Proof
  strip_tac >> irule preserves_when_bind >> simp[] >>
  rpt strip_tac >> gvs[]
QED

Triviality root_ignore_bind:
  preserves_when ^one_context ^root_frame m ∧
  preserves_when ^one_context ^root_frame k ⇒
  preserves_when ^one_context ^root_frame (ignore_bind m k)
Proof
  strip_tac >> irule preserves_when_ignore_bind >> simp[] >>
  rpt strip_tac >> gvs[]
QED

Triviality root_at_ignore_bind:
  preserves_when ^one_context ^root_frame m ∧
  preserves_when (^root_at a) ^root_frame k ⇒
  preserves_when (^root_at a) ^root_frame (ignore_bind m k)
Proof
  strip_tac >> irule preserves_when_ignore_bind >>
  simp[] >> rpt conj_tac
  >- (rpt strip_tac >> gvs[]) >>
  irule preserves_when_mono_pre >> qexists_tac ‘^one_context’ >> fs[]
QED

Triviality root_cp:
  cp m ⇒ preserves_when ^one_context ^root_frame m
Proof
  rw[cp_def, preserves_when_def] >>
  Cases_on ‘s.contexts’ >> gvs[] >>
  first_x_assum drule >> simp[] >> strip_tac >> gvs[]
QED

Triviality root_storage_write:
  preserves_when (^root_at a) ^root_frame (write_storage a key value)
Proof
  rw[preserves_when_def, write_storage_def, update_accounts_def, return_def] >>
  gvs[lookup_account_def, update_account_def, APPLY_UPDATE_THM, UPDATE_EQ]
QED

Triviality root_transient_write:
  preserves_when (^root_at callee) ^root_frame
    (write_transient_storage a key value)
Proof
  irule preserves_when_mono_pre >> qexists_tac ‘^one_context’ >> simp[] >>
  simp[write_transient_storage_def] >>
  irule (BETA_RULE root_bind) >> simp[BETA_RULE root_cp] >>
  simp[preserves_when_def, set_tStorage_def, return_def]
QED

Triviality root_get_callee:
  (∀a. preserves_when (^root_at a) ^root_frame (k a)) ⇒
  preserves_when ^one_context ^root_frame (bind get_callee k)
Proof
  rw[preserves_when_def, bind_def, get_callee_def,
     get_current_context_def, return_def] >>
  Cases_on ‘s.contexts’ >> gvs[] >>
  first_x_assum (qspecl_then [‘s’, ‘r’, ‘t’] mp_tac) >> simp[]
QED

Triviality root_sstore:
  preserves_when ^one_context ^root_frame (step_sstore transient)
Proof
  simp[step_sstore_def] >>
  irule (BETA_RULE root_bind) >> simp[BETA_RULE root_cp] >> gen_tac >>
  irule (BETA_RULE root_get_callee) >> gen_tac >>
  Cases_on ‘transient’ >> simp[] >>
  irule (BETA_RULE root_at_ignore_bind) >> simp[BETA_RULE root_cp] >>
  irule (BETA_RULE root_at_ignore_bind) >>
  simp[BETA_RULE root_cp, BETA_RULE root_transient_write, BETA_RULE root_storage_write]
QED

Triviality root_push_logs:
  preserves_when ^one_context ^root_frame (push_logs ls)
Proof
  rw[preserves_when_def, push_logs_def, bind_def, get_current_context_def,
     set_current_context_def, return_def] >>
  Cases_on ‘s.contexts’ >> gvs[]
QED

Triviality root_log:
  preserves_when ^one_context ^root_frame (step_log n)
Proof
  simp[step_log_def] >>
  rpt (irule (BETA_RULE root_bind) >> simp[BETA_RULE root_cp] >> gen_tac ORELSE
       irule (BETA_RULE root_ignore_bind) >>
         simp[BETA_RULE root_cp, BETA_RULE root_push_logs])
QED

Triviality root_inst:
  ¬is_call op ∧ op ≠ SelfDestruct ⇒
  preserves_when ^one_context ^root_frame (step_inst op)
Proof
  strip_tac >>
  Cases_on ‘op = SStore’ >- gvs[step_inst_def, BETA_RULE root_sstore] >>
  Cases_on ‘op = TStore’ >- gvs[step_inst_def, BETA_RULE root_sstore] >>
  Cases_on ‘∃n. op = Log n’ >- gvs[step_inst_def, BETA_RULE root_log] >>
  simp[] >> irule (BETA_RULE root_cp) >> irule cp_step_inst_non_call >>
  simp[] >> rpt conj_tac >> CCONTR_TAC >> gvs[is_call_def]
QED

val no_call_or_delete = “λ(parsed:num |-> opname).
  ∀pc op. FLOOKUP parsed pc = SOME op ⇒ ¬is_call op ∧ op ≠ SelfDestruct”;

Triviality parsed_no_call_or_delete_update:
  (¬is_call op ∧ op ≠ SelfDestruct) ∧ ^no_call_or_delete parsed ⇒
  ^no_call_or_delete (parsed |+ (pc,op))
Proof
  rw[FLOOKUP_UPDATE] >> gvs[AllCaseEqs()] >> metis_tac[]
QED

(* Parse once per contract, then check the opcode in each map update. *)
Theorem canonical_system_code_frame:
  MEM code [beacon_roots_code; history_storage_code; withdrawal_request_code;
            consolidation_request_code] ⇒
  code ≠ [] ∧ get_delegate code = NONE ∧
  (∀pc op. FLOOKUP (parse_code 0 FEMPTY code) pc = SOME op ⇒
           ¬is_call op ∧ op ≠ SelfDestruct)
Proof
  simp[] >> strip_tac >> gvs[] >>
  (conj_tac >- EVAL_TAC >>
   conj_tac >- CONV_TAC cv_eval >>
   CONV_TAC (STRIP_QUANT_CONV (LAND_CONV (LAND_CONV (LAND_CONV cv_eval)))) >>
   rpt (match_mp_tac (BETA_RULE parsed_no_call_or_delete_update) >>
        conj_tac >- EVAL_TAC) >>
   simp[FLOOKUP_EMPTY])
QED

Triviality root_inner:
  LENGTH s.contexts = 1 ∧ ^no_call_or_delete (FST (HD s.contexts)).msgParams.parsed ⇒
  ^root_frame s (SND ((do
    ctxt <- get_current_context;
    case FLOOKUP ctxt.msgParams.parsed ctxt.pc of
    | SOME op => do step_inst op; inc_pc_or_jump op od
    | NONE => if LENGTH ctxt.msgParams.code ≤ ctxt.pc
              then step_inst Stop else step_inst Invalid
  od) s))
Proof
  Cases_on ‘s.contexts’ >> simp[] >>
  PairCases_on ‘h’ >> simp[bind_def, get_current_context_def, return_def] >>
  strip_tac >>
  qmatch_goalsub_rename_tac ‘FLOOKUP c.msgParams.parsed c.pc’ >>
  Cases_on ‘FLOOKUP c.msgParams.parsed c.pc’
  >- (IF_CASES_TAC >>
      gvs[step_inst_def, finish_def, fail_def, ignore_bind_def, bind_def,
          set_return_data_def, get_current_context_def, set_current_context_def,
          return_def]) >>
  simp[] >>
  rename1 ‘FLOOKUP _ _ = SOME op’ >>
  ‘preserves_when ^one_context ^root_frame
     (ignore_bind (step_inst op) (inc_pc_or_jump op))’ by
    (simp[] >> irule (BETA_RULE root_ignore_bind) >>
     simp[BETA_RULE root_cp] >> irule (BETA_RULE root_inst) >> metis_tac[]) >>
  Cases_on ‘ignore_bind (step_inst op) (inc_pc_or_jump op) s’ >>
  rename1 ‘_ = (res, u)’ >>
  fs[preserves_when_def] >>
  first_x_assum (qspecl_then [‘s’, ‘res’, ‘u’] mp_tac) >> simp[]
QED

Triviality root_exception:
  LENGTH s.contexts = 1 ⇒ ^root_frame s (SND (handle_exception e s))
Proof
  strip_tac >> simp[handle_exception_decomp] >>
  qmatch_goalsub_abbrev_tac ‘bind prefix _ s’ >>
  ‘cp prefix’ by simp[Abbr‘prefix’, cp_handle_exception_prefix] >>
  ‘preserves_when ^one_context ^root_frame prefix’ by simp[root_cp] >>
  Cases_on ‘prefix s’ >> rename1 ‘_ = (res,u)’ >>
  ‘^root_frame s u’ by
    (fs[preserves_when_def] >>
     first_x_assum (qspecl_then [‘s’, ‘res’, ‘u’] mp_tac) >> simp[]) >>
  Cases_on ‘res’ >>
  gvs[bind_def, handle_ex_helper_def, get_num_contexts_def, return_def, reraise_def]
QED

Triviality root_handler:
  LENGTH s.contexts = 1 ∧
  (∀a. (FST (HD s.contexts)).msgParams.outputTo ≠ Code a) ⇒
  ^root_frame s (SND (handle_step e s))
Proof
  strip_tac >> simp[handle_step_def] >>
  IF_CASES_TAC >> simp[reraise_def, handle_def] >>
  ‘s.contexts ≠ []’ by (Cases_on ‘s.contexts’ >> fs[]) >>
  ‘handle_create e s = ((INR e, s): (unit + exception option) # execution_state)’
    by (irule (REWRITE_RULE [reraise_def] handle_create_reraises) >> simp[]) >>
  simp[BETA_RULE root_exception]
QED

Triviality root_step_cases:
  LENGTH s.contexts = 1 ∧
  ^no_call_or_delete (FST (HD s.contexts)).msgParams.parsed ∧
  step s = (r, t) ⇒
  ^root_frame s t ∨
  ∃e u. ^root_frame s u ∧ handle_step e u = (r,t)
Proof
  strip_tac >>
  pop_assum mp_tac >> simp[step_def] >>
  qmatch_goalsub_abbrev_tac ‘handle inner handle_step s’ >>
  ‘^root_frame s (SND (inner s))’ by simp[Abbr‘inner’, root_inner] >>
  Cases_on ‘inner s’ >> rename1 ‘_ = (res, u)’ >>
  Cases_on ‘res’ >> simp[handle_def] >>
  strip_tac >> gvs[] >> metis_tac[]
QED

(* A root halt may install code in a creation frame. It still cannot push a
   frame or enqueue a deletion, and only a continuing step needs its parse. *)
Theorem step_single_context_no_call_or_delete:
  LENGTH s.contexts = 1 ∧
  (∀pc op. FLOOKUP (FST (HD s.contexts)).msgParams.parsed pc = SOME op ⇒
           ¬is_call op ∧ op ≠ SelfDestruct) ∧
  step s = (r,t) ⇒
  LENGTH t.contexts = 1 ∧ t.rollback.toDelete = s.rollback.toDelete ∧
  (ISL r ⇒ (FST (HD t.contexts)).msgParams = (FST (HD s.contexts)).msgParams)
Proof
  strip_tac >> drule_all (BETA_RULE root_step_cases) >>
  strip_tac >- fs[] >>
  rename1 ‘handle_step err u = (r,t)’ >>
  ‘u.contexts ≠ []’ by (Cases_on ‘u.contexts’ >> fs[]) >>
  drule_all handle_step_deletion_projections >> strip_tac >> fs[] >>
  Cases_on ‘r’ >> fs[] >>
  drule_all handle_step_inl_pops >> simp[]
QED

Theorem run_single_context_no_call_or_delete:
  LENGTH s.contexts = 1 ∧
  (∀pc op. FLOOKUP (FST (HD s.contexts)).msgParams.parsed pc = SOME op ⇒
           ¬is_call op ∧ op ≠ SelfDestruct) ∧
  run s = SOME (r,t) ⇒
  LENGTH t.contexts = 1 ∧ t.rollback.toDelete = s.rollback.toDelete
Proof
  strip_tac >> fs[run_def] >>
  ‘(λp. LENGTH (SND p).contexts = 1 ∧
        (SND p).rollback.toDelete = s.rollback.toDelete ∧
        (ISL (FST p) ⇒
          (FST (HD (SND p).contexts)).msgParams = (FST (HD s.contexts)).msgParams))
    (r,t)’ suffices_by simp[] >>
  irule (MP_CANON OWHILE_INV_IND) >>
  goal_assum (first_assum o mp_then Any mp_tac) >> simp[] >>
  Cases_on ‘x’ >> simp[] >> strip_tac >>
  qmatch_goalsub_rename_tac ‘SND (step u)’ >>
  Cases_on ‘step u’ >> rename1 ‘_ = (res,v)’ >> simp[] >>
  mp_tac (Q.INST [‘s’ |-> ‘u’, ‘r’ |-> ‘res’, ‘t’ |-> ‘v’]
    step_single_context_no_call_or_delete) >>
  fs[] >> impl_tac >- first_assum ACCEPT_TAC >> simp[]
QED

Triviality root_step:
  LENGTH s.contexts = 1 ∧
  (∀a. (FST (HD s.contexts)).msgParams.outputTo ≠ Code a) ∧
  ^no_call_or_delete (FST (HD s.contexts)).msgParams.parsed ∧
  step s = (r,t) ⇒
  ^root_frame s t
Proof
  simp[] >> strip_tac >> drule_all (BETA_RULE root_step_cases) >>
  strip_tac >- fs[] >>
  rename1 ‘handle_step err u = (_,t)’ >>
  ‘^root_frame u t’ suffices_by metis_tac[root_frame_trans] >>
  drule (GEN_ALL root_handler) >> simp[] >>
  disch_then (qspec_then ‘err’ mp_tac) >> simp[]
QED

Triviality run_root_frame:
  LENGTH s.contexts = 1 ∧
  (∀a. (FST (HD s.contexts)).msgParams.outputTo ≠ Code a) ∧
  ^no_call_or_delete (FST (HD s.contexts)).msgParams.parsed ∧
  (?d. s.msdomain = Collect d) ∧
  run s = SOME (r, t) ⇒
  ^root_frame s t ∧ (?d. t.msdomain = Collect d)
Proof
  strip_tac >> gvs[run_def] >>
  ‘(λp. ^root_frame s (SND p) ∧ ∃d. (SND p).msdomain = Collect d) (r,t)’
    suffices_by simp[] >>
  irule (MP_CANON OWHILE_INV_IND) >>
  goal_assum (first_assum o mp_then Any mp_tac) >> simp[] >>
  Cases_on ‘x’ >> simp[] >> strip_tac >>
  qmatch_goalsub_rename_tac ‘SND (step u)’ >>
  Cases_on ‘step u’ >> rename1 ‘_ = (res,v)’ >> simp[] >>
  ‘^root_frame u v’ by
    (mp_tac (Q.INST [‘s’ |-> ‘u’, ‘r’ |-> ‘res’, ‘t’ |-> ‘v’] root_step) >>
     fs[] >> metis_tac[]) >>
  conj_tac >- gvs[] >>
  metis_tac[step_preserves_collect]
QED

Triviality without_storage_eq:
  ^without_storage a next = ^without_storage a prev ⇒
  next = update_account a
    (lookup_account a prev with storage := (lookup_account a next).storage) prev
Proof
  simp[lookup_account_def, update_account_def, FUN_EQ_THM, APPLY_UPDATE_THM] >>
  strip_tac >> gen_tac >>
  first_x_assum (qspec_then ‘x’ mp_tac) >>
  Cases_on ‘x = a’ >> simp[account_state_component_equality]
QED

Triviality wf_accounts_storage_update:
  wf_accounts accs ⇒
  wf_accounts (update_account a (lookup_account a accs with storage := st) accs)
Proof
  strip_tac >> irule wf_accounts_update_account >>
  fs[wf_accounts_def, lookup_account_def, wf_account_state_def]
QED

val system_call_tx = “λblk (target:address) data.
  <| from := system_address; to := SOME target; value := 0;
     gasLimit := system_transaction_gas; data := data; nonce := 0;
     gasPrice := blk.baseFeePerGas; accessList := [];
     blobVersionedHashes := []; maxFeePerGas := NONE;
     maxFeePerBlobGas := NONE; authorizationList := [] |>”;

val system_call_rollback = “λaccounts.
  initial_rollback accounts <| addresses := fEMPTY; storageKeys := fEMPTY |>”;

(* State after the system runner's domain check in Collect mode, when the
   stored code has no delegate. *)
val system_call_start = “λd chainId prevHashes blk accounts target data.
  <| contexts := [(initial_context target (lookup_account target accounts).code
         F empty_return_destination F system_state_gas_reservoir
         (^system_call_tx blk target data),
       ^system_call_rollback accounts)];
     txParams := initial_tx_params chainId prevHashes blk
                   (^system_call_tx blk target data) 0 system_state_gas_reservoir;
     rollback := ^system_call_rollback accounts; originalAccounts := accounts;
     msdomain := Collect (d with addresses updated_by fINSERT target) |>”;

Triviality system_call_start_frame:
  ^no_call_or_delete (parse_code 0 FEMPTY (lookup_account target accounts).code) ∧
  st = ^system_call_start d chainId prevHashes blk accounts target data ∧
  run st = SOME (r,t) ⇒
  LENGTH t.contexts = 1 ∧ t.rollback.toDelete = [] ∧
  (?d'. t.msdomain = Collect d') ∧
  t.rollback.accounts = update_account target
    (lookup_account target accounts with
       storage := (lookup_account target t.rollback.accounts).storage) accounts ∧
  total_balance t.rollback.accounts ≤ total_balance accounts
Proof
  strip_tac >>
  ‘LENGTH st.contexts = 1 ∧
   (FST (HD st.contexts)).msgParams.callee = target ∧
   st.rollback.toDelete = [] ∧ st.rollback.accounts = accounts’ by
    simp[initial_rollback_def, initial_msg_params_def] >>
  ‘^root_frame st t ∧ ∃d'. t.msdomain = Collect d'’ by
    (mp_tac (Q.INST [‘s’ |-> ‘st’] run_root_frame) >>
     fs[initial_msg_params_def, empty_return_destination_def] >>
     impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  ‘balance_bounded (total_balance accounts) st’ by
    simp[balance_bounded_one_context] >>
  ‘st.contexts ≠ []’ by (Cases_on ‘st.contexts’ >> fs[]) >>
  drule_all run_balance_bounded >>
  disch_then (assume_tac o MATCH_MP balance_bounded_rollback) >>
  fs[] >> irule (BETA_RULE without_storage_eq) >>
  qpat_x_assum ‘update_account _ _ t.rollback.accounts = _’ mp_tac >>
  ASM_REWRITE_TAC []
QED

Theorem run_system_transaction_collect_outcome:
  ¬fIN target precompile_addresses ∧
  (lookup_account target accounts).code ≠ [] ∧
  get_delegate (lookup_account target accounts).code = NONE ∧
  ^no_call_or_delete (parse_code 0 FEMPTY (lookup_account target accounts).code) ∧
  st = ^system_call_start d chainId prevHashes blk accounts target data ⇒
  run_system_transaction checked (Collect d) chainId prevHashes blk accounts target data =
  case run st of
  | SOME (INR e,t) =>
      if vfm_abort e ∨ (checked ∧ e ≠ NONE) then NONE else
        SOME ((FST (HD t.contexts)).returnData,
              (if e = NONE then t.rollback.accounts else accounts), t.msdomain)
  | _ => NONE
Proof
  strip_tac >>
  ‘∀r t. run st = SOME (r,t) ⇒ LENGTH t.contexts = 1 ∧ t.rollback.toDelete = []’
    by metis_tac[system_call_start_frame] >>
  ‘run_system_transaction checked (Collect d) chainId prevHashes blk accounts
     target data =
     (case run st of
     | SOME (INR e,t) =>
         if vfm_abort e ∨ (checked ∧ e ≠ NONE) then NONE else
           (case t.contexts of
            | [(c,_)] => SOME (c.returnData,
                (if e = NONE then
                  process_deletions t.rollback.toDelete t.rollback.accounts
                 else accounts), t.msdomain)
            | _ => NONE)
     | _ => NONE)’ by
    simp[run_system_transaction_def, code_from_tx_def, domain_check_def,
         ignore_bind_def, bind_def, set_domain_def, return_def, NULL_EQ] >>
  pop_assum SUBST1_TAC >>
  Cases_on ‘run st’ >> simp[] >> rename1 ‘run st = SOME result’ >>
  PairCases_on ‘result’ >> rename1 ‘run st = SOME (res,fin)’ >>
  Cases_on ‘res’ >> simp[] >>
  rename1 ‘run st = SOME (INR err,fin)’ >>
  first_x_assum (qspecl_then [‘INR err’, ‘fin’] mp_tac) >> simp[] >>
  strip_tac >> Cases_on ‘fin.contexts’ >> gvs[process_deletions_def] >>
  rename1 ‘fin.contexts = [entry]’ >> PairCases_on ‘entry’ >> simp[]
QED

Triviality run_system_transaction_storage_frame:
  ¬fIN target precompile_addresses ∧
  (lookup_account target accounts).code ≠ [] ∧
  get_delegate (lookup_account target accounts).code = NONE ∧
  ^no_call_or_delete (parse_code 0 FEMPTY (lookup_account target accounts).code) ∧
  run_system_transaction checked (Collect d) chainId prevHashes blk accounts target data =
    SOME (ret, accounts', dom') ⇒
  accounts' = update_account target
    (lookup_account target accounts with storage := (lookup_account target accounts').storage)
    accounts ∧
  (wf_accounts accounts ⇒ wf_accounts accounts') ∧
  total_balance accounts' ≤ total_balance accounts ∧
  ∃d'. dom' = Collect d'
Proof
  strip_tac >>
  qabbrev_tac ‘st = ^system_call_start d chainId prevHashes blk accounts target data’ >>
  ‘st = ^system_call_start d chainId prevHashes blk accounts target data’
    by simp[Abbr‘st’] >>
  ‘∀r fin. run st = SOME (r,fin) ⇒
     (∃d'. fin.msdomain = Collect d') ∧
     total_balance fin.rollback.accounts ≤ total_balance accounts ∧
     fin.rollback.accounts = update_account target
       (lookup_account target accounts with
          storage := (lookup_account target fin.rollback.accounts).storage) accounts’
    by (rpt gen_tac >> strip_tac >> drule_all system_call_start_frame >> simp[]) >>
  drule_all run_system_transaction_collect_outcome >>
  disch_then (qspec_then ‘checked’ assume_tac) >>
  Cases_on ‘run st’ >> gvs[] >> rename1 ‘run st = SOME result’ >>
  PairCases_on ‘result’ >> rename1 ‘run st = SOME (res,fin)’ >>
  Cases_on ‘res’ >> fs[] >>
  rename1 ‘run st = SOME (INR err,fin)’ >>
  Cases_on ‘err’ >> gvs[] >>
  simp[lookup_account_def, update_account_def, GSYM UPDATE_APPLY_ID] >>
  metis_tac[wf_accounts_storage_update]
QED

Triviality run_preserves_collect:
  run s = SOME (r, t) ∧ (∃d. s.msdomain = Collect d) ⇒
  ∃d. t.msdomain = Collect d
Proof
  strip_tac >> gvs[run_def] >>
  ‘(λp. ∃d. (SND p).msdomain = Collect d) (r,t)’ suffices_by simp[] >>
  irule (MP_CANON OWHILE_INV_IND) >>
  goal_assum (first_assum o mp_then Any mp_tac) >> simp[] >>
  Cases_on ‘x’ >> simp[] >> strip_tac >>
  qmatch_goalsub_rename_tac ‘SND (step u)’ >>
  Cases_on ‘step u’ >> simp[] >>
  metis_tac[step_preserves_collect]
QED

Triviality precompile_preserves_collect:
  handle (dispatch_precompiles addr) handle_step s = (r,t) ∧
  (∃d. s.msdomain = Collect d) ⇒
  ∃d'. t.msdomain = Collect d'
Proof
  strip_tac >>
  ‘computes_minimal_domain (handle (dispatch_precompiles addr) handle_step)’
    by (irule handle_computes_minimal_domain >>
        simp[handle_step_def, reraise_def]) >>
  pop_assum (mp_tac o REWRITE_RULE [computes_minimal_domain_def]) >>
  disch_then (qspecl_then [‘s’, ‘r’, ‘t’, ‘d’] mp_tac) >> simp[] >>
  strip_tac >>
  qpat_x_assum ‘∀d'. ∃d''. _’ (qspec_then ‘d’ mp_tac) >> simp[] >>
  strip_tac >> gvs[]
QED

(* At a precompile address the native dispatch leaves the accounts alone. *)
Triviality run_system_transaction_precompile_frame:
  fIN target precompile_addresses ∧
  (lookup_account target accounts).code ≠ [] ∧
  get_delegate (lookup_account target accounts).code = NONE ∧
  run_system_transaction checked (Collect d) chainId prevHashes blk accounts target data =
    SOME (ret, accounts', dom') ⇒
  accounts' = accounts ∧ ∃d'. dom' = Collect d'
Proof
  strip_tac >>
  qabbrev_tac ‘st = ^system_call_start d chainId prevHashes blk accounts target data’ >>
  ‘run_system_transaction checked (Collect d) chainId prevHashes blk accounts target data =
    (case SOME (handle (dispatch_precompiles target) handle_step st) of
     | SOME (INR e,t) =>
         if vfm_abort e ∨ (checked ∧ e ≠ NONE) then NONE else
           (case t.contexts of
            | [(c,_)] => SOME (c.returnData,
                (if e = NONE then
                   process_deletions t.rollback.toDelete t.rollback.accounts
                 else accounts), t.msdomain)
            | _ => NONE)
     | _ => NONE)’ by
    (qpat_x_assum ‘run_system_transaction _ _ _ _ _ _ _ _ = SOME _’ kall_tac >>
     simp[run_system_transaction_def, code_from_tx_def, domain_check_def,
          ignore_bind_def, bind_def, set_domain_def, return_def, NULL_EQ, Abbr‘st’]) >>
  gvs[] >>
  Cases_on ‘handle (dispatch_precompiles target) handle_step st’ >>
  rename1 ‘handle (dispatch_precompiles target) handle_step st = (res,fin)’ >>
  ‘∃c rb r. st.contexts = [(c,rb)] ∧ c.msgParams.outputTo = Memory r’ by
    simp[Abbr‘st’, initial_context_def, initial_msg_params_def,
         empty_return_destination_def] >>
  ‘fin.rollback = st.rollback’ by
    (drule_all root_precompile_rollback >>
     disch_then (qspec_then ‘target’ mp_tac) >> simp[]) >>
  ‘∃d'. fin.msdomain = Collect d'’ by
    (irule (GEN_ALL precompile_preserves_collect) >>
     qexistsl_tac [‘target’, ‘res’, ‘st’] >> simp[Abbr‘st’]) >>
  ‘st.rollback.toDelete = [] ∧ st.rollback.accounts = accounts’ by
    simp[Abbr‘st’, initial_rollback_def] >>
  Cases_on ‘res’ >> gvs[AllCaseEqs(), process_deletions_def] >>
  metis_tac[]
QED

Theorem run_canonical_system_transaction_frame:
  MEM (lookup_account target accounts).code
    [beacon_roots_code; history_storage_code; withdrawal_request_code;
     consolidation_request_code] ∧
  run_system_transaction checked (Collect d) chainId prevHashes blk accounts target data =
    SOME (ret, accounts', dom') ⇒
  accounts' = update_account target
    (lookup_account target accounts with storage := (lookup_account target accounts').storage)
    accounts ∧
  (wf_accounts accounts ⇒ wf_accounts accounts') ∧
  total_balance accounts' ≤ total_balance accounts ∧
  ∃d'. dom' = Collect d'
Proof
  strip_tac >> drule_then strip_assume_tac canonical_system_code_frame >>
  Cases_on ‘fIN target precompile_addresses’
  >- (drule_all run_system_transaction_precompile_frame >> strip_tac >>
      simp[lookup_account_def, update_account_def, GSYM UPDATE_APPLY_ID]) >>
  mp_tac run_system_transaction_storage_frame >> simp[] >>
  metis_tac[]
QED

Triviality initial_state_domain:
  initial_state dom static chainId ph blk accs tx = SOME s ⇒ s.msdomain = dom
Proof
  simp[initial_state_def, AllCaseEqs()] >>
  rpt strip_tac >> rpt (pairarg_tac >> gvs[]) >> gvs[AllCaseEqs()]
QED

Triviality post_transaction_accounting_domain:
  post_transaction_accounting blk tx exc a s = (r,a') ⇒ r.domain = s.msdomain
Proof
  simp[post_transaction_accounting_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  strip_tac >> gvs[]
QED

Theorem run_transaction_collect:
  run_transaction (Collect d) static chainId ph blk accs tx = SOME (r,accs') ⇒
  ∃d'. r.domain = Collect d'
Proof
  strip_tac >>
  Cases_on `authorization_and_delegation_charges chainId blk accs tx` >>
  gvs[run_transaction_def, run_create_def, AllCaseEqs()] >>
  drule initial_state_domain >> strip_tac >>
  drule post_transaction_accounting_domain >> strip_tac >> gvs[]
  >~ [‘handle (dispatch_precompiles _) handle_step _ = _’]
  >- (drule precompile_preserves_collect >> simp[]) >>
  drule run_preserves_collect >> simp[]
QED

Theorem process_withdrawals_collect_frame:
  process_withdrawals ws (accs, Collect d) = SOME (accs',dom') ⇒
  (∀a. (lookup_account a accs').nonce = (lookup_account a accs).nonce ∧
       (lookup_account a accs').code = (lookup_account a accs).code ∧
       (lookup_account a accs').storage = (lookup_account a accs).storage) ∧
  (wf_accounts accs ⇒ wf_accounts accs') ∧
  total_balance accs' =
    total_balance accs + SUM (MAP (λw. w.withdrawalAmount * 10 ** 9) ws) ∧
  ∃d'. dom' = Collect d'
Proof
  qid_spec_tac ‘d’ >> qid_spec_tac ‘accs’ >> Induct_on ‘ws’
  >- (simp[process_withdrawals_def] >> metis_tac[]) >>
  simp[process_withdrawals_def, process_withdrawal_def] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  gvs[total_balance_add_balance, GSYM ADD_ASSOC] >>
  conj_tac
  >- (gen_tac >> first_x_assum (qspec_then ‘a’ mp_tac) >>
      rw[lookup_account_def, update_account_def, APPLY_UPDATE_THM]) >>
  strip_tac >> qpat_x_assum ‘wf_accounts _ ⇒ wf_accounts _’ irule >>
  irule wf_accounts_update_account >>
  fs[wf_accounts_def, lookup_account_def, wf_account_state_def]
QED

Theorem blocks_withdrawn_take_suc:
  j < LENGTH bs ⇒
  blocks_withdrawn (TAKE (SUC j) bs) =
  blocks_withdrawn (TAKE j bs) +
  SUM (MAP (λw. w.withdrawalAmount * 10 ** 9) (EL j bs).withdrawals)
Proof
  simp[blocks_withdrawn_def, TAKE_SUC_BY_TAKE, MAP_SNOC, SUM_SNOC]
QED

Theorem run_blocks_to_tx_initial:
  run_blocks_to_tx dom chainId ph parent accs bs 0 0 = SOME (h,a,d) ⇒
  h = ph ∧
  ∃ab db beacon_result history_result.
    run_system_transaction F dom chainId ph (EL 0 bs) accs beacon_roots_address
      (word_to_bytes (EL 0 bs).parentBeaconBlockRoot T) =
        SOME (beacon_result, ab, db) ∧
    run_system_transaction F db chainId ph (EL 0 bs) ab history_storage_address
      (word_to_bytes parent.hash T) = SOME (history_result, a, d)
Proof
  simp[run_blocks_to_tx_def, vfmExecutionTheory.run_blocks_def,
       run_transactions_def] >>
  strip_tac >> gvs[AllCaseEqs(), EXISTS_PROD] >>
  metis_tac[]
QED

Theorem blocks_withdrawn_take_mono:
  j ≤ limit ∧ limit ≤ LENGTH bs ⇒
  blocks_withdrawn (TAKE j bs) ≤ blocks_withdrawn (TAKE limit bs)
Proof
  qid_spec_tac ‘j’ >> Induct_on ‘limit’ >> simp[] >>
  rpt strip_tac >>
  Cases_on ‘j = SUC limit’ >> simp[] >>
  ‘j ≤ limit ∧ limit < LENGTH bs’ by decide_tac >>
  drule blocks_withdrawn_take_suc >> strip_tac >>
  first_x_assum drule >> decide_tac
QED

Triviality run_blocks_to_tx_ind_same_block:
  (∀h a d. run_blocks_to_tx dom chainId ph parent accs bs j 0 = SOME (h,a,d) ⇒
           Q 0 h a d) ∧
  (∀k h a d r a'.
    k < LENGTH (EL j bs).transactions ∧
    run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h,a,d) ∧
    run_transaction d F chainId h (EL j bs) a (EL k (EL j bs).transactions) =
      SOME (r,a') ∧ Q k h a d ⇒ Q (SUC k) h a' r.domain) ⇒
  ∀k h a d. k ≤ LENGTH (EL j bs).transactions ∧
    run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h,a,d) ⇒
    Q k h a d
Proof
  strip_tac >> Induct_on ‘k’ >> simp[] >>
  rpt strip_tac >>
  ‘k < LENGTH (EL j bs).transactions ∧ k ≤ LENGTH (EL j bs).transactions’
    by decide_tac >>
  drule_all run_blocks_to_tx_next_tx >> strip_tac >>
  metis_tac[]
QED

(* Induct over successful positions, including the end of empty blocks. *)
Theorem run_blocks_to_tx_ind:
  (∀h a d. run_blocks_to_tx dom chainId ph parent accs bs 0 0 = SOME (h,a,d) ⇒
           P 0 0 h a d) ∧
  (∀j k h a d r a'.
    j < LENGTH bs ∧ k < LENGTH (EL j bs).transactions ∧
    run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h,a,d) ∧
    run_transaction d F chainId h (EL j bs) a (EL k (EL j bs).transactions) =
      SOME (r,a') ∧ P j k h a d ⇒ P j (SUC k) h a' r.domain) ∧
  (∀j h a d h' a' d'.
    SUC j < LENGTH bs ∧
    run_blocks_to_tx dom chainId ph parent accs bs j (LENGTH (EL j bs).transactions) =
      SOME (h,a,d) ∧
    run_blocks_to_tx dom chainId ph parent accs bs (SUC j) 0 = SOME (h',a',d') ∧
    P j (LENGTH (EL j bs).transactions) h a d ⇒ P (SUC j) 0 h' a' d') ⇒
  ∀j k h a d. j < LENGTH bs ∧ k ≤ LENGTH (EL j bs).transactions ∧
    run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h,a,d) ⇒
    P j k h a d
Proof
  strip_tac >> Induct_on ‘j’
  >- (Cases_on ‘0 < LENGTH bs’ >> asm_simp_tac bool_ss [] >>
      mp_tac (BETA_RULE
        (Q.INST [‘j’ |-> ‘0:num’, ‘Q’ |-> ‘P (0:num)’] run_blocks_to_tx_ind_same_block)) >>
      impl_tac
      >- (conj_tac >- first_assum ACCEPT_TAC >>
          qpat_x_assum ‘∀j k h a d r a'. _’ (qspec_then ‘0:num’ mp_tac) >>
          simp[]) >>
      simp[]) >>
  Cases_on ‘SUC j < LENGTH bs’ >> asm_simp_tac bool_ss [] >>
  mp_tac (BETA_RULE
    (Q.INST [‘j’ |-> ‘SUC j’, ‘Q’ |-> ‘P (SUC j)’] run_blocks_to_tx_ind_same_block)) >>
  impl_tac
  >- (conj_tac
      >- (rpt strip_tac >> drule_all run_blocks_to_tx_next_block >> strip_tac >>
          ‘j < LENGTH bs’ by decide_tac >>
          rename1 ‘run_blocks_to_tx _ _ _ _ _ _ (SUC j) 0 = SOME (next_h,next_a,next_d)’ >>
          rename1 ‘run_blocks_to_tx _ _ _ _ _ _ j (LENGTH _) = SOME (prev_h,prev_a,prev_d)’ >>
          qpat_assum ‘∀k h a d. j < LENGTH bs ∧ _ ⇒ _’
            (qspecl_then [‘LENGTH (EL j bs).transactions’, ‘prev_h’, ‘prev_a’, ‘prev_d’]
              mp_tac) >>
          simp[] >> strip_tac >>
          qpat_x_assum ‘∀j h a d h' a' d'. SUC j < LENGTH bs ∧ _ ⇒ _’
            (qspecl_then [‘j’, ‘prev_h’, ‘prev_a’, ‘prev_d’, ‘next_h’, ‘next_a’, ‘next_d’]
              mp_tac) >> simp[]) >>
      qpat_x_assum ‘∀j k h a d r a'. _’ (qspec_then ‘SUC j’ mp_tac) >>
      simp[]) >>
  simp[]
QED

Theorem system_code_ok_lookup:
  system_code_ok accs ∧ MEM a
    [beacon_roots_address; history_storage_address;
     withdrawal_request_contract; consolidation_request_contract] ⇒
  MEM (lookup_account a accs).code
    [beacon_roots_code; history_storage_code; withdrawal_request_code;
     consolidation_request_code]
Proof
  simp[system_code_ok_def] >> strip_tac >> gvs[]
QED

Theorem canonical_system_code_installed:
  MEM code [beacon_roots_code; history_storage_code; withdrawal_request_code;
            consolidation_request_code] ⇒
  code ≠ [] ∧ ¬is_delegation code
Proof
  strip_tac >> drule canonical_system_code_frame >>
  Cases_on ‘is_delegation code’ >> simp[get_delegate_def]
QED

Triviality builder_stop_no_call_or_delete[local]:
  ^no_call_or_delete (parse_code 0 FEMPTY [0w])
Proof
  EVAL_TAC >> rpt strip_tac >> Cases_on `0 = pc` >> gvs[is_call_def]
QED

Triviality builder_not_precompile[local]:
  ¬fIN builder_deposit_request_contract precompile_addresses ∧
  ¬fIN builder_exit_request_contract precompile_addresses
Proof
  EVAL_TAC >> wordsLib.WORD_DECIDE_TAC
QED

Triviality builder_address_distinct[local]:
  builder_deposit_request_contract ≠ beacon_roots_address ∧
  builder_deposit_request_contract ≠ history_storage_address ∧
  builder_deposit_request_contract ≠ withdrawal_request_contract ∧
  builder_deposit_request_contract ≠ consolidation_request_contract ∧
  builder_exit_request_contract ≠ beacon_roots_address ∧
  builder_exit_request_contract ≠ history_storage_address ∧
  builder_exit_request_contract ≠ withdrawal_request_contract ∧
  builder_exit_request_contract ≠ consolidation_request_contract ∧
  builder_deposit_request_contract ≠ builder_exit_request_contract
Proof
  EVAL_TAC >> wordsLib.WORD_DECIDE_TAC
QED

Triviality builder_system_transaction_invariant[local]:
  run_system_transaction checked (Collect d) chainId ph blk accs target data =
    SOME (ret,accs',dom') ∧
  system_code_ok accs ∧ wf_accounts accs ∧
  (lookup_account target accs).code = [0w] ∧
  ¬fIN target precompile_addresses ⇒
  system_code_ok accs' ∧ wf_accounts accs' ∧ total_balance accs' ≤ total_balance accs ∧
  (∃d'. dom' = Collect d') ∧
  (∀a. (lookup_account a accs').code = (lookup_account a accs).code ∧
       (a ≠ target ⇒ (lookup_account a accs').storage = (lookup_account a accs).storage))
Proof
  strip_tac >>
  ‘(lookup_account target accs).code ≠ []’ by fs[] >>
  ‘get_delegate (lookup_account target accs).code = NONE’ by
    simp[get_delegate_def, is_delegation_def] >>
  ‘^no_call_or_delete (parse_code 0 FEMPTY (lookup_account target accs).code)’ by
    (qpat_x_assum ‘(lookup_account target accs).code = [0w]’ SUBST_ALL_TAC >>
     ACCEPT_TAC builder_stop_no_call_or_delete) >>
  drule_all run_system_transaction_storage_frame >> strip_tac >>
  ‘∀a. (lookup_account a accs').code = (lookup_account a accs).code ∧
       (a ≠ target ⇒ (lookup_account a accs').storage = (lookup_account a accs).storage)’ by
    (qpat_assum ‘accs' = update_account _ _ _’ (fn eq =>
       PURE_ONCE_REWRITE_TAC [eq]) >>
     rw[lookup_account_def, update_account_def, APPLY_UPDATE_THM]) >>
  ‘system_code_ok accs'’ by
    (fs[system_code_ok_def] >> metis_tac[]) >>
  simp[] >> metis_tac[]
QED

Triviality canonical_system_transaction_invariant:
  run_system_transaction checked dom chainId ph blk accs target data =
    SOME (ret,accs',dom') ∧
  system_code_ok accs ∧ wf_accounts accs ∧ (∃d. dom = Collect d) ∧
  MEM target [beacon_roots_address; history_storage_address;
              withdrawal_request_contract; consolidation_request_contract;
              builder_deposit_request_contract; builder_exit_request_contract] ⇒
  system_code_ok accs' ∧ wf_accounts accs' ∧ total_balance accs' ≤ total_balance accs ∧
  (∃d'. dom' = Collect d') ∧
  (∀a. (lookup_account a accs').code = (lookup_account a accs).code ∧
       (a ≠ target ⇒ (lookup_account a accs').storage = (lookup_account a accs).storage))
Proof
  strip_tac >> qpat_x_assum ‘dom = Collect _’ SUBST_ALL_TAC >>
  Cases_on ‘MEM target [beacon_roots_address; history_storage_address;
                        withdrawal_request_contract; consolidation_request_contract]’
  >- (
    drule_all system_code_ok_lookup >> strip_tac >>
    drule_all run_canonical_system_transaction_frame >> strip_tac >>
    ‘∀a. (lookup_account a accs').code = (lookup_account a accs).code ∧
      (a ≠ target ⇒ (lookup_account a accs').storage = (lookup_account a accs).storage)’ by
      (qpat_assum ‘accs' = update_account _ _ _’ (fn eq =>
         PURE_ONCE_REWRITE_TAC [eq]) >>
       rw[lookup_account_def, update_account_def, APPLY_UPDATE_THM]) >>
    simp[system_code_ok_def] >> fs[system_code_ok_def]) >>
  ‘(lookup_account target accs).code = [0w] ∧ ¬fIN target precompile_addresses’ by
    fs[system_code_ok_def, builder_not_precompile] >>
  drule_all builder_system_transaction_invariant >> simp[]
QED

Triviality process_withdrawals_invariant:
  process_withdrawals ws (accs,Collect d) = SOME (accs',dom') ∧
  system_code_ok accs ∧ wf_accounts accs ⇒
  system_code_ok accs' ∧ wf_accounts accs' ∧
  total_balance accs' = total_balance accs + SUM (MAP (λw. w.withdrawalAmount * 10 ** 9) ws) ∧
  (∃d'. dom' = Collect d') ∧
  (∀a. (lookup_account a accs').code = (lookup_account a accs).code ∧
       (lookup_account a accs').storage = (lookup_account a accs).storage)
Proof
  strip_tac >> drule process_withdrawals_collect_frame >> strip_tac >>
  simp[system_code_ok_def] >> fs[system_code_ok_def]
QED

fun assume_conjuncts th = map_every assume_tac (CONJUNCTS th);

Theorem run_blocks_to_tx_initial_invariant:
  system_code_ok accs ∧ wf_accounts accs ∧ (∃d. dom = Collect d) ∧
  run_blocks_to_tx dom chainId ph parent accs bs 0 0 = SOME (h,a,d) ⇒
  system_code_ok a ∧ wf_accounts a ∧ total_balance a ≤ total_balance accs ∧
  (∃d'. d = Collect d')
Proof
  disch_then assume_conjuncts >> drule run_blocks_to_tx_initial >> strip_tac >>
  drule_all_then assume_conjuncts (SIMP_RULE (srw_ss()) []
    (Q.INST [‘target’ |-> ‘beacon_roots_address’] canonical_system_transaction_invariant)) >>
  drule_all_then assume_conjuncts (SIMP_RULE (srw_ss()) []
    (Q.INST [‘target’ |-> ‘history_storage_address’] canonical_system_transaction_invariant)) >>
  fs[] >> decide_tac
QED

(* Settlement and the next block's opening preserve all regular contracts'
   code and storage, and increase supply by at most the withdrawals. *)
Theorem run_blocks_to_tx_boundary_frame:
  system_code_ok a ∧ wf_accounts a ∧ (∃x. d = Collect x) ∧ SUC j < LENGTH bs ∧
  run_blocks_to_tx dom chainId ph parent accs bs j (LENGTH (EL j bs).transactions) =
    SOME (h,a,d) ∧
  run_blocks_to_tx dom chainId ph parent accs bs (SUC j) 0 = SOME (h',a',d') ⇒
  system_code_ok a' ∧ wf_accounts a' ∧ (∃x. d' = Collect x) ∧
  total_balance a' ≤
    total_balance a + SUM (MAP (λw. w.withdrawalAmount * 10 ** 9) (EL j bs).withdrawals) ∧
  (∀addr. ¬MEM addr [beacon_roots_address; history_storage_address;
                      withdrawal_request_contract; consolidation_request_contract;
                      builder_deposit_request_contract; builder_exit_request_contract] ⇒
   (lookup_account addr a').code = (lookup_account addr a).code ∧
   (lookup_account addr a').storage = (lookup_account addr a).storage)
Proof
  disch_then assume_conjuncts >> drule_all run_blocks_to_tx_next_block >> strip_tac >> gvs[] >>
  gvs[run_general_purpose_requests_def, general_purpose_requests_def, AllCaseEqs()] >>
  drule_all_then assume_conjuncts process_withdrawals_invariant >>
  drule_all_then assume_conjuncts (SIMP_RULE (srw_ss()) []
    (Q.INST [‘target’ |-> ‘withdrawal_request_contract’] canonical_system_transaction_invariant)) >>
  drule_all_then assume_conjuncts (SIMP_RULE (srw_ss()) []
    (Q.INST [‘target’ |-> ‘consolidation_request_contract’] canonical_system_transaction_invariant)) >>
  drule_all_then assume_conjuncts (SIMP_RULE (srw_ss()) []
    (Q.INST [‘target’ |-> ‘builder_deposit_request_contract’] canonical_system_transaction_invariant)) >>
  drule_all_then assume_conjuncts (SIMP_RULE (srw_ss()) []
    (Q.INST [‘target’ |-> ‘builder_exit_request_contract’] canonical_system_transaction_invariant)) >>
  drule_all_then assume_conjuncts (SIMP_RULE (srw_ss()) []
    (Q.INST [‘target’ |-> ‘beacon_roots_address’] canonical_system_transaction_invariant)) >>
  drule_all_then assume_conjuncts (SIMP_RULE (srw_ss()) []
    (Q.INST [‘target’ |-> ‘history_storage_address’] canonical_system_transaction_invariant)) >>
  fs[] >> decide_tac
QED

(* Bounds on the block fields and hash history supplied to a transaction. *)
Definition block_env_ok_def:
  block_env_ok (chainId : num) ph blk <=>
    chainId < 2 ** 256 /\ blk.timeStamp < 2 ** 256 /\
    0 < blk.number /\ blk.number < 2 ** 255 /\ MIN 256 blk.number <= LENGTH ph /\
    blk.gasLimit < 2 ** 256 /\ blk.baseFeePerGas < 2 ** 256 /\
    base_fee_per_blob_gas blk.excessBlobGas < 2 ** 256
End

Triviality block_number_from_parent:
  (!n. n <= j ==>
    (EL n bs).number = (if n = 0 then parent.number else (EL (n - 1) bs).number) + 1) ==>
  (EL j bs).number = parent.number + j + 1
Proof
  Induct_on `j`
  >- (strip_tac >> first_x_assum (qspec_then `0:num` mp_tac) >> simp[]) >>
  strip_tac >>
  `(EL j bs).number = parent.number + j + 1` by
    (qpat_x_assum `(_ ==> (EL j bs).number = _)` match_mp_tac >>
     rpt strip_tac >>
     first_x_assum match_mp_tac >> decide_tac) >>
  first_x_assum (qspec_then `SUC j` mp_tac) >> simp[SUC_SUB1] >> decide_tac
QED

(* With the start-of-chain hash coverage and consecutive block numbers,
   the hash list at every position covers the block's BLOCKHASH range. *)
Theorem blocks_block_env_ok:
  j < LENGTH bs /\ (chainId : num) < 2 ** 256 /\
  MIN 256 (parent.number + 1) <= LENGTH ph /\
  (!n. n <= j ==>
    (EL n bs).number = (if n = 0 then parent.number else (EL (n - 1) bs).number) + 1 /\
    (EL n bs).timeStamp < 2 ** 256 /\ (EL n bs).number < 2 ** 255 /\
    (EL n bs).gasLimit < 2 ** 256 /\ (EL n bs).baseFeePerGas < 2 ** 256 /\
    base_fee_per_blob_gas (EL n bs).excessBlobGas < 2 ** 256) ==>
  !n. n <= j ==>
    block_env_ok chainId (REVERSE (MAP (λb. b.hash) (TAKE n bs)) ++ ph) (EL n bs)
Proof
  rpt strip_tac >>
  `n <= LENGTH bs` by decide_tac >>
  `(EL n bs).number = parent.number + n + 1` by
    (irule block_number_from_parent >>
     rpt strip_tac >> rename1 `prev <= n` >>
     `prev <= j` by decide_tac >>
     first_x_assum (qspec_then `prev` mp_tac) >> simp[]) >>
  first_x_assum (qspec_then `n` mp_tac) >>
  simp[block_env_ok_def, LENGTH_TAKE] >>
  strip_tac >> simp[] >>
  fs[MIN_DEF] >> rw[] >> decide_tac
QED
