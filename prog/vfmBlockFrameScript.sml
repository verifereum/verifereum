(* Block-prefix preservation and withdrawal-aware balance bounds.
   run_blocks_to_tx_invariant preserves well-formed accounts, system code and
   Collect-shaped domains, bounding total balance by the initial balance plus
   prior withdrawals. run_blocks_to_tx_balance_bound reserves withdrawals up
   to a later valid block index below 2^256, under the stated initial bound
   and successful prefix execution hypotheses. *)

(* Account, domain and balance invariants across blocks. *)
Theory vfmBlockFrame
Ancestors
  arithmetic list
  vfmState vfmExecution vfmTotalBalance vfmConstants
  vfmBlockRun vfmTransactionFrame

fun assume_conjuncts th = map_every assume_tac (CONJUNCTS th);

Triviality run_transaction_system_code:
  system_code_ok accs /\ wf_accounts accs /\
  run_transaction dom F chainId ph blk accs tx = SOME (r,accs') ==>
  system_code_ok accs'
Proof
  strip_tac >>
  `!a. MEM a [beacon_roots_address; history_storage_address;
              withdrawal_request_contract; consolidation_request_contract;
              builder_deposit_request_contract; builder_exit_request_contract] ==>
       (lookup_account a accs').code = (lookup_account a accs).code` by
    (rpt strip_tac >>
     `(lookup_account a accs).code <> []` by
       (Cases_on `MEM a [beacon_roots_address; history_storage_address;
                           withdrawal_request_contract;
                           consolidation_request_contract]`
        >- (drule_all system_code_ok_lookup >> strip_tac >>
            drule canonical_system_code_installed >> simp[]) >>
        `a = builder_deposit_request_contract \/
         a = builder_exit_request_contract` by fs[] >>
        gvs[system_code_ok_def]) >>
     `~is_delegation (lookup_account a accs).code` by
       (Cases_on `MEM a [beacon_roots_address; history_storage_address;
                           withdrawal_request_contract;
                           consolidation_request_contract]`
        >- (drule_all system_code_ok_lookup >> strip_tac >>
            drule canonical_system_code_installed >> simp[]) >>
        `a = builder_deposit_request_contract \/
         a = builder_exit_request_contract` by fs[] >>
        gvs[system_code_ok_def, vfmContextTheory.is_delegation_def]) >>
     drule_all run_transaction_preserves_installed_code >> simp[]) >>
  fs[system_code_ok_def]
QED

Theorem run_blocks_to_tx_invariant:
  system_code_ok accs /\ wf_accounts accs /\ (?d. dom = Collect d) /\
  j < LENGTH bs /\ k <= LENGTH (EL j bs).transactions /\
  run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h,a,d) ==>
  system_code_ok a /\ wf_accounts a /\ (?x. d = Collect x) /\
  total_balance a <= total_balance accs + blocks_withdrawn (TAKE j bs)
Proof
  disch_then assume_conjuncts >>
  mp_tac (BETA_RULE (Q.INST [`P` |->
    `λj k h a d. system_code_ok a /\ wf_accounts a /\ (?x. d = Collect x) /\
      total_balance a <= total_balance accs + blocks_withdrawn (TAKE j bs)`]
    run_blocks_to_tx_ind)) >>
  impl_tac
  >- (rpt conj_tac
      >- (rpt gen_tac >> strip_tac >> drule_all run_blocks_to_tx_initial_invariant >>
          simp[blocks_withdrawn_def])
      >- (rpt strip_tac >> drule_all run_transaction_system_code >> strip_tac >>
          drule_all run_transaction_wf_accounts >> strip_tac >>
          drule run_transaction_total_balance >> strip_tac >>
          gvs[] >> drule run_transaction_collect >> strip_tac >>
          fs[] >> decide_tac) >>
      rpt gen_tac >> disch_then assume_conjuncts >>
      drule_all run_blocks_to_tx_boundary_frame >> strip_tac >>
      rename1 `SUC n < LENGTH bs` >>
      `n < LENGTH bs` by decide_tac >>
      drule blocks_withdrawn_take_suc >> strip_tac >> fs[] >> decide_tac) >>
  disch_then (qspecl_then [`j`, `k`, `h`, `a`, `d`] mp_tac) >>
  simp[]
QED

(* Reserve the remaining withdrawals before the last transaction's block. *)
Theorem run_blocks_to_tx_balance_bound:
  wf_accounts accs /\ system_code_ok accs /\ (?x. dom = Collect x) /\
  j <= limit /\ limit < LENGTH bs /\ k <= LENGTH (EL j bs).transactions /\
  run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h,a,d) /\
  total_balance accs + blocks_withdrawn (TAKE limit bs) < 2 ** 256 ==>
  total_balance a +
    (blocks_withdrawn (TAKE limit bs) - blocks_withdrawn (TAKE j bs)) < 2 ** 256
Proof
  disch_then assume_conjuncts >>
  `j < LENGTH bs /\ limit <= LENGTH bs` by decide_tac >>
  drule_all run_blocks_to_tx_invariant >> strip_tac >>
  drule_all blocks_withdrawn_take_mono >> strip_tac >> decide_tac
QED
