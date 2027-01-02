Theory vfmContext
Ancestors
  list rich_list finite_set
  secp256k1
  vfmTypes vfmBuffer vfmConstants vfmOperation vfmState vfmTransaction
  keccak

Datatype:
  transaction_parameters =
  <| origin         : address
   ; gasPrice       : num
   ; baseFeePerGas  : num
   ; baseFeePerBlobGas : num
   ; blockNumber    : num
   ; slotNumber     : num (* EIP-7843 *)
   ; blockTimeStamp : num
   ; blockCoinBase  : address
   ; blockGasLimit  : num
   ; prevRandao     : bytes32
   ; prevHashes     : bytes32 list
   ; blobHashes     : bytes32 list
   ; chainId        : num
   ; authRefund     : num
   (* EIP-8037: the transaction's state gas grant, what the top frame's
      reservoir is filled from and what settlement measures the state
      dimension against.  The frame's own state-gas meter is on the
      context, where EIP-8037 keeps it. *)
   ; stateGasReservoir : num
   |>
End

Datatype:
  storage_key = SK address bytes32
End

Datatype:
  access_sets =
  <| addresses   : address fset
   ; storageKeys : storage_key fset
   |>
End

Definition empty_access_sets_def:
  empty_access_sets : access_sets =
    <| addresses := fEMPTY; storageKeys := fEMPTY |>
End

Definition union_access_sets_def:
  union_access_sets (x: access_sets) (y: access_sets) =
    <| addresses := fUNION x.addresses y.addresses;
       storageKeys := fUNION x.storageKeys y.storageKeys |>
End

Datatype:
  memory_range =
  <| offset : num
   ; size   : num
   |>
End

Datatype:
  return_destination =
  | Memory memory_range
  | Code address
End

Theorem return_destination_CASE_rator =
  DatatypeSimps.mk_case_rator_thm_tyinfo
    (Option.valOf (TypeBase.read {Thy="vfmContext",Tyop="return_destination"}));

Definition empty_return_destination_def:
  empty_return_destination = Memory <| offset := 0; size := 0 |>
End

Type transient_storage = “:address -> storage”

Definition empty_transient_storage_def:
  empty_transient_storage (a: address) = empty_storage
End

Datatype:
  rollback_state =
  <| accounts  : evm_accounts
   ; tStorage  : transient_storage
   ; accesses  : access_sets
   ; toDelete  : address list
   |>
End

Datatype:
  message_parameters =
  <| caller    : address
   ; callee    : address
   ; code      : byte list
   ; parsed    : num |-> opname
   ; value     : num
   ; gasLimit  : num
   ; data      : buffer
   ; static    : bool
   ; outputTo  : return_destination
   (* EIP-8037: the frame the parent entered charged this frame's account
      creation to its own meter before the frame started, `new_account_charged`
      in EELS.  A failed frame never made that change, so the parent credits
      the charge back when it pops this frame. *)
   ; newAccountCharged : bool
   |>
End

(* EIP-8037: the frame's state gas meter, alongside its execution gas
   (`gasUsed` against `msgParams.gasLimit`, which the split at transaction
   entry makes the execution grant rather than the transaction's gas
   limit).  `stateGasLeft` is the reservoir the frame's state charges draw
   from first; `stateGasSpilled` is the execution gas that covered a state
   charge once the reservoir was empty and has not been credited back yet
   (EIP-8037's `state_gas_from_gas_left`); `stateGasBaseline` is the
   reservoir level a rollback refills to, moved down by a commit;
   `stateGasCommitted` is the spill a commit marked non-refillable. *)
Datatype:
  context =
  <| stack      : bytes32 list
   ; memory     : buffer
   ; pc         : num
   ; jumpDest   : num option
   ; returnData : byte list
   ; gasUsed    : num
   ; addRefund  : num
   ; subRefund  : num
   ; stateGasLeft      : num
   ; stateGasSpilled   : num
   ; stateGasBaseline  : num
   ; stateGasCommitted : num
   ; logs       : event list
   ; msgParams  : message_parameters
   |>
End

Datatype:
  domain =
  <| addresses:    address fset
   ; storageKeys:  storage_key fset
   ; fullStorages: address fset
   |>
End

Definition empty_domain_def:
  empty_domain = <|
    addresses := fEMPTY
  ; storageKeys := fEMPTY
  ; fullStorages := fEMPTY
  |>
End

Datatype:
  domain_mode =
    Enforce domain
  | Collect domain
End

Datatype:
  execution_state =
  <| contexts : (context # rollback_state) list
   ; txParams : transaction_parameters
   ; rollback : rollback_state
   (* CREATE resets an account here; frame rollback does not restore it. *)
   ; originalAccounts : evm_accounts
   ; msdomain : domain_mode
   ; touched : access_sets
   |>
End

Datatype:
  withdrawal = <|
    withdrawalIndex: num;
    validatorIndex: num;
    withdrawalAddress: address;
    withdrawalAmount: num
  |>
End

Datatype:
  block =
  <| baseFeePerGas         : num
   ; excessBlobGas         : num
   ; gasUsed               : num
   ; blobGasUsed           : num
   ; number                : num
   ; timeStamp             : num
   ; coinBase              : address
   ; gasLimit              : num
   ; prevRandao            : bytes32
   ; hash                  : bytes32
   ; rlpSize               : num (* length of the block's RLP encoding *)
   ; parentBeaconBlockRoot : bytes32
   ; requestsHash          : bytes32
   ; blockAccessListHash   : bytes32 (* EIP-7928 *)
   ; slotNumber            : num     (* EIP-7843 *)
   ; stateRoot             : bytes32
   ; withdrawalsRoot       : bytes32
   ; transactions          : transaction list
   ; withdrawals           : withdrawal list
   |>
End

Definition is_code_dest_def:
  is_code_dest (Code _ ) = T ∧
  is_code_dest _ = F
End

Definition parse_code_def:
  parse_code pc m code =
  if NULL code then m else
  let op = case parse_opcode code of
                NONE => Invalid
              | SOME op => op in
  let n = LENGTH $ opcode op in
  parse_code (pc + n) (m |+ (pc, op)) (DROP n code)
Termination
  WF_REL_TAC`measure (LENGTH o SND o SND)`
  \\ rw[LENGTH_DROP, LENGTH_NOT_NULL]
End

Definition address_for_create_def:
  address_for_create (address: address) nonce : address =
    let rlpSender = rlp_bytes $ word_to_bytes address T in
    let rlpNonce = rlp_bytes $ if nonce = 0n then [] else
                   MAP n2w $ REVERSE $ n2l 256 $ nonce in
    let rlpBytes = rlp_list $ rlpSender ++ rlpNonce in
    let hash = word_of_bytes T (0w:bytes32) $ Keccak_256_w64 $ rlpBytes in
    w2w hash
End

Definition callee_from_tx_to_def:
  callee_from_tx_to sender nonce NONE = address_for_create sender nonce ∧
  callee_from_tx_to sender nonce (SOME address) = address
End

Definition initial_msg_params_def:
  initial_msg_params callee code static rd charged t =
  <| caller    := t.from
   ; callee    := callee
   ; code      := code
   ; parsed    := parse_code 0 FEMPTY code
   ; value     := t.value
   ; data      := buffer_of_list (if t.to = NONE then [] else t.data)
   ; gasLimit  := t.gasLimit
   ; static    := static
   ; outputTo  := rd
   ; newAccountCharged := charged
   |>
End

Definition fake_exponential_def:
  fake_exponential f n d =
  (SND $ SND $
     WHILE (λ(a,i,r). 0 < a)
     (λ(a,i,r). ((a * n) DIV (d * i), i + 1, r + a))
     (f * d, 1, 0))
  DIV d
End

Definition base_fee_per_blob_gas_def:
  base_fee_per_blob_gas excessBlobGas =
    fake_exponential
      min_base_fee_per_blob_gas
      excessBlobGas
      blob_base_fee_update_fraction
End

Definition initial_tx_params_def:
  initial_tx_params c h b t ar sr =
  <| origin         := t.from
   ; gasPrice       := t.gasPrice
   ; baseFeePerGas  := b.baseFeePerGas
   ; baseFeePerBlobGas := base_fee_per_blob_gas b.excessBlobGas
   ; blockNumber    := b.number
   ; slotNumber     := b.slotNumber
   ; blockTimeStamp := b.timeStamp
   ; blockCoinBase  := b.coinBase
   ; blockGasLimit  := b.gasLimit
   ; prevRandao     := b.prevRandao
   ; prevHashes     := h
   ; blobHashes     := t.blobVersionedHashes
   ; chainId        := c
   ; authRefund     := ar
   ; stateGasReservoir := sr
   |>
End

(* EIP-8037: a frame starts with the state gas reservoir it was handed --
   the pool its state charges draw on -- as both the reservoir and the
   baseline a rollback refills it to. *)
Definition initial_context_def:
  initial_context callee code static rd charged sg t =
  <| stack      := []
   ; memory     := empty_buffer
   ; pc         := 0
   ; jumpDest   := NONE
   ; returnData := []
   ; gasUsed    := 0
   ; addRefund  := 0
   ; subRefund  := 0
   ; stateGasLeft      := sg
   ; stateGasSpilled   := 0
   ; stateGasBaseline  := sg
   ; stateGasCommitted := 0
   ; logs       := []
   ; msgParams  := initial_msg_params callee code static rd charged t
   |>
End

Theorem initial_context_simp[simp]:
  (initial_context fr c s rd ch sg t).stack = [] ∧
  (initial_context fr c s rd ch sg t).memory = empty_buffer ∧
  (initial_context fr c s rd ch sg t).pc = 0 ∧
  (initial_context fr c s rd ch sg t).jumpDest = NONE ∧
  (initial_context fr c s rd ch sg t).returnData = [] ∧
  (initial_context fr c s rd ch sg t).gasUsed = 0 ∧
  (initial_context fr c s rd ch sg t).addRefund = 0 ∧
  (initial_context fr c s rd ch sg t).subRefund = 0 ∧
  (initial_context fr c s rd ch sg t).stateGasLeft = sg ∧
  (initial_context fr c s rd ch sg t).stateGasSpilled = 0 ∧
  (initial_context fr c s rd ch sg t).stateGasBaseline = sg ∧
  (initial_context fr c s rd ch sg t).stateGasCommitted = 0 ∧
  (initial_context fr c s rd ch sg t).logs = [] ∧
  (initial_context fr c s rd ch sg t).msgParams  = initial_msg_params fr c s rd ch t
Proof
  rw[initial_context_def]
QED

Definition precompile_addresses_def:
  precompile_addresses : address fset =
  fset_ABS (0x100w :: GENLIST (n2w o SUC) 17)
End

(* Membership of a finite-set representative only depends on its elements. *)
Theorem MEM_fset_REP_ABS[compute]:
  MEM x (fset_REP (fset_ABS xs)) ⇔ MEM x xs
Proof
  simp[MEM_fset_REP, fIN_fset_ABS]
QED

val () = computeLib.add_persistent_funs ["list.MEM_APPEND"];

Definition delegation_prefix_def:
  delegation_prefix : byte list = [0xEFw; 0x01w; 0x00w]
End

Definition is_delegation_def:
  is_delegation (code : byte list) ⇔
    LENGTH code = 23 ∧ TAKE 3 code = delegation_prefix
End

Definition make_delegation_def:
  make_delegation (addr : address) : byte list =
    delegation_prefix ++ word_to_bytes addr T
End

Definition get_delegate_def:
  get_delegate (code : byte list) : address option =
    if is_delegation code
    then SOME (word_of_bytes T 0w (DROP 3 code))
    else NONE
End

(* EIP-8037: the leaves EIP-2780 prices for EIP-7702 are the sender's, which
   `TX_BASE` covers, and -- for a value-bearing or creating transaction -- the
   recipient's, which `TX_VALUE_COST` or the creation's own charge covers.  An
   authorization writing any other authority's leaf owes EIP-8038's
   `ACCOUNT_WRITE` for it, which is why the set travels with the fold. *)
Definition authorization_paid_writes_def:
  authorization_paid_writes tx callee : address fset =
  fINSERT tx.from
    (if IS_NONE tx.to ∨ 0 < tx.value
     then fINSERT callee fEMPTY else fEMPTY)
End

(* EIP-8037: EIP-7702's state-dependent authorization costs, in the order
   EELS's `set_delegation` charges them, as (isStateGas, amount) entries the
   top frame settles with `apply_authorization_charges`: `NEW_ACCOUNT` in
   state gas when the authority's leaf does not yet exist; `ACCOUNT_WRITE` in
   execution gas on the transaction's first write to it, once per authority;
   and `AUTH_BASE` in state gas when a net-new delegation indicator is
   written -- once per authority, and not when one is cleared. *)
Definition process_authorization_def:
  process_authorization chainId paid preAccs (auth: authorization)
                        (accs, accesses: access_sets, paidWrites: address fset,
                         delegationSet: address fset,
                         charges: (bool # num) list) =
    let authority = auth.authority in
    let delegate = auth.delegate in
    let authChainId = auth.authChainId in
    let authNonce = auth.authNonce in
    let authS = auth.authS in
    if 2 * authS > secp256k1N
    then (accs, accesses, paidWrites, delegationSet, charges) else
    if authority = 0w
    then (accs, accesses, paidWrites, delegationSet, charges) else
    if authChainId ≠ 0 ∧ authChainId ≠ chainId
    then (accs, accesses, paidWrites, delegationSet, charges) else
    if authNonce ≥ 2 ** 64 - 1
    then (accs, accesses, paidWrites, delegationSet, charges) else
    let newAccesses = accesses with addresses updated_by (λa. fINSERT authority a) in
    let acc = lookup_account authority accs in
    if ¬NULL acc.code ∧ ¬is_delegation acc.code
    then (accs, newAccesses, paidWrites, delegationSet, charges) else
    if acc.nonce ≠ authNonce
    then (accs, newAccesses, paidWrites, delegationSet, charges) else
    let setDelegation = (delegate ≠ 0w ∧ ¬fIN authority delegationSet ∧
          IS_NONE (get_delegate (lookup_account authority preAccs).code)) in
    let newCharges = (if account_empty acc then [(T, new_account_state_gas)] else []) ++
      (if fIN authority paidWrites then [] else [(F, account_write_cost)]) ++
      (if setDelegation then [(T, auth_base_state_gas)] else []) in
    let newCode = if delegate = 0w then [] else make_delegation delegate in
    let newAcc = acc with <| code := newCode; nonce := SUC acc.nonce |> in
    let newAccs = update_account authority newAcc accs in
    (* EIP-2780: the intrinsic charge for an authorization no longer includes
       the new-account cost, so an existing authority has nothing to refund.
       What a new one costs is state gas, charged at the top frame. *)
    (newAccs, newAccesses, fINSERT authority paidWrites,
     if delegate = 0w then delegationSet else fINSERT authority delegationSet,
     charges ++ newCharges)
End

Definition process_authorizations_def:
  process_authorizations chainId paid preAccs [] accs accesses paidWrites
                         delegationSet charges =
    (accs, accesses, paidWrites, delegationSet, charges) ∧
  process_authorizations chainId paid preAccs (auth::auths) accs accesses
                         paidWrites delegationSet charges =
    let (accs', accesses', paidWrites', delegationSet', charges') =
      process_authorization chainId paid preAccs auth (accs, accesses, paidWrites, delegationSet, charges) in
    process_authorizations chainId paid preAccs auths accs' accesses' paidWrites' delegationSet' charges'
End

Definition authorization_access_steps_def:
  authorization_access_steps chainId paid preAccs [] accs paidWrites
                             delegationSet = [] ∧
  authorization_access_steps chainId paid preAccs (auth::auths) accs
                             paidWrites delegationSet =
    let (accs', touched, paidWrites', delegationSet', charges) =
      process_authorization chainId paid preAccs auth
        (accs, empty_access_sets, paidWrites, delegationSet, []) in
    (touched, charges) ::
      authorization_access_steps chainId paid preAccs auths accs'
                                 paidWrites' delegationSet'
End

Definition transaction_settlement_touches_def:
  transaction_settlement_touches coinbase sender =
    empty_access_sets with addresses := fINSERT sender (fINSERT coinbase fEMPTY)
End

Definition initial_access_sets_def:
  initial_access_sets coinBase callee t : access_sets =
  <| addresses   :=
       fUNION (
         fINSERT t.from $ fINSERT callee $ fINSERT coinBase $
         fset_ABS $ MAP (λe. e.account) t.accessList
       ) precompile_addresses
   ; storageKeys := fBIGUNION $ fset_ABS $
                      (MAP (λe. fset_ABS $ MAP (SK e.account) e.keys)
                           t.accessList)
   |>
End

(* EIP-7976: the floor counts every calldata byte the same, as four
   tokens.  The execution-gas calldata cost still distinguishes bytes. *)
Definition call_data_tokens_def:
  call_data_tokens data = 4n * LENGTH data
End

(* EIP-7981: the data of the access list counts as floor tokens too, on
   top of what the entries themselves cost. *)
Definition access_list_floor_tokens_def:
  access_list_floor_tokens accessList =
  access_list_address_floor_tokens * LENGTH accessList +
  access_list_storage_key_floor_tokens *
    SUM (MAP (λx. LENGTH x.keys) accessList)
End

Definition access_list_data_cost_def:
  access_list_data_cost accessList =
  floor_call_data_cost * access_list_floor_tokens accessList
End

(* EIP-2780: the intrinsic base, decomposed.  The transaction's own bytes,
   its calldata and its access list are not part of it.  The floor charges
   this and nothing else of the execution cost, so it shares the definition
   rather than repeating which recipient and value charges apply. *)
Definition tx_intrinsic_base_def:
  tx_intrinsic_base isCreate isSelfTransfer (value:num) =
  base_cost +
  (if isCreate then create_cost
   else if isSelfTransfer then 0
   else cold_access_cost + (if value = 0 then 0 else tx_value_cost))
End

Theorem LENGTH_le_call_data_tokens:
  ∀l. LENGTH l ≤ call_data_tokens l
Proof
  Induct \\ rw[call_data_tokens_def] \\ gvs[call_data_tokens_def]
QED

Definition calldata_floor_cost_def:
  calldata_floor_cost accessList isCreate isSelfTransfer (value:num) data =
  tx_intrinsic_base isCreate isSelfTransfer value +
  floor_call_data_cost * call_data_tokens data +
  access_list_data_cost accessList
End

Definition intrinsic_cost_def:
  intrinsic_cost accessList authListLen p =
  let isCreate = is_code_dest p.outputTo in
  let data = if isCreate then p.code else buffer_to_list p.data in
    tx_intrinsic_base isCreate (p.callee = p.caller) p.value
    + SUM (MAP (λb. call_data_cost (b = 0w)) data)
    + (if isCreate
       then init_code_word_cost * (word_size $ LENGTH data)
       else 0)
    + access_list_address_cost * LENGTH accessList
    + access_list_storage_key_cost * SUM (MAP (λx. LENGTH x.keys) accessList)
    + access_list_data_cost accessList
    + execution_per_auth_base_cost * authListLen
End

Definition apply_intrinsic_cost_def:
  apply_intrinsic_cost accessList authListLen c =
  let p = c.msgParams in
  let k = intrinsic_cost accessList authListLen p in
  let l = p.gasLimit in
  if l < k then NONE else SOME $
  c with msgParams updated_by (λp.
    p with gasLimit updated_by (λl. l - k))
End

Definition initial_rollback_def:
  initial_rollback accounts accesses =
  <| accounts := accounts; accesses := accesses;
     tStorage := empty_transient_storage; toDelete := [] |>
End

Definition versioned_hash_correct_def:
  versioned_hash_correct (h: bytes32) ⇔
    get_byte 0w h T = versioned_hash_version_kzg
End

Definition pre_transaction_updates_def:
  pre_transaction_updates a blobBaseFee t =
  let floorCost = calldata_floor_cost t.accessList (IS_NONE t.to)
                                       (t.to = SOME t.from) t.value t.data in
  if (case t.maxFeePerBlobGas of SOME mf =>
           mf < blobBaseFee ∨
           NULL t.blobVersionedHashes ∨
           LENGTH t.blobVersionedHashes > max_blobs_per_tx
         | _ => F) then NONE else
  if ¬EVERY versioned_hash_correct t.blobVersionedHashes then NONE else
  (* EIP-8037 caps the transaction's two dimensions together; EIP-7825
     bounds the calldata floor, which is execution gas, on its own.  The
     intrinsic's own bound is checked once it is known, in `initial_state`. *)
  if t.gasLimit > tx_max_total_gas_limit then NONE else
  if t.gasLimit < floorCost ∨ tx_max_gas_limit < floorCost then NONE else
  if IS_NONE t.to ∧ LENGTH t.data > 2 * max_code_size then NONE else
  let sender = lookup_account t.from a in
  if sender.balance < max_total_cost t then NONE else
  if ¬NULL sender.code ∧ ¬is_delegation sender.code then NONE else
  let fee = t.gasLimit * t.gasPrice +
            total_blob_gas t * blobBaseFee in
  if sender.nonce ≠ t.nonce ∨ t.nonce ≥ 2 ** 64 - 1 then NONE else
  if sender.balance < fee + t.value then NONE else
  let updatedSender = sender with <|
    nonce := SUC sender.nonce;
    balance := sender.balance - fee
  |> in
  SOME $ update_account t.from updatedSender a
End

(* EIP-7702: the delegated code address is accessed after processing
   authorizations and before dispatch. The authorization charges keep
   their own list so existing specifications can refer to them alone. *)
Definition authorization_and_delegation_charges_def:
  authorization_and_delegation_charges chainId blk accounts tx =
  case pre_transaction_updates
         accounts (base_fee_per_blob_gas blk.excessBlobGas) tx
  of NONE => ([], []) | SOME startAccounts =>
    let callee = callee_from_tx_to tx.from tx.nonce tx.to in
    let paidWrites = authorization_paid_writes tx callee in
    let (postAuthAccounts, accesses, _, _, authCharges) =
      process_authorizations chainId paidWrites
        startAccounts tx.authorizationList startAccounts
        (initial_access_sets blk.coinBase callee tx) paidWrites fEMPTY [] in
    let delegate =
      OPTION_BIND tx.to
        (λaddr. get_delegate (lookup_account addr postAuthAccounts).code) in
    let delegationCharges =
      case delegate of NONE => [] | SOME addr =>
        [(F, if fIN addr accesses.addresses then warm_access_cost
             else cold_access_cost)]
    in (authCharges, delegationCharges)
End

Definition authorization_charges_def:
  authorization_charges chainId blk accounts tx =
    FST (authorization_and_delegation_charges chainId blk accounts tx)
End

Theorem pre_transaction_updates_data_length:
  pre_transaction_updates accs b t = SOME accs' ⇒
  LENGTH t.data ≤ 2 ** 24
Proof
  rw[pre_transaction_updates_def, CaseEq"bool", calldata_floor_cost_def]
  \\ qspec_then `t.data` assume_tac LENGTH_le_call_data_tokens
  \\ gvs[floor_call_data_cost_def]
QED

Definition code_from_tx_def:
  code_from_tx a (c: access_sets) t =
  case t.to of
    SOME addr =>
      let code = (lookup_account addr a).code in
      (case get_delegate code of
         NONE => (code, c)
       | SOME delegate =>
           ((lookup_account delegate a).code,
            c with addresses updated_by (λa. fINSERT delegate a)))
  | NONE => (t.data, c)
End

Definition initial_state_def:
  initial_state dom static chainId prevHashes blk accs tx =
  case pre_transaction_updates
         accs (base_fee_per_blob_gas blk.excessBlobGas) tx
  of NONE => NONE | SOME accounts =>
    let callee = callee_from_tx_to tx.from tx.nonce tx.to in
    let baseAccesses = initial_access_sets blk.coinBase callee tx in
    let paidWrites = authorization_paid_writes tx callee in
    (* The fold's charges are applied to the top frame by the caller, which
       owns the meter; the frame this builds only needs the accounts. *)
    let (postAuthAccounts, authorizationTouches, _, _, _) =
          process_authorizations chainId paidWrites accounts tx.authorizationList
            accounts empty_access_sets paidWrites fEMPTY [] in
    let entryTouches =
      union_access_sets authorizationTouches
        (transaction_settlement_touches blk.coinBase tx.from) in
    let entryTouches = entryTouches with addresses updated_by fINSERT callee in
    let (code, touched) = code_from_tx postAuthAccounts entryTouches tx in
    let accesses = union_access_sets baseAccesses touched in
    let rd = if IS_SOME tx.to then empty_return_destination else Code callee in
    let rb = initial_rollback postAuthAccounts accesses in
    (* The state gas reservoir is only known once the intrinsic is, below,
       so the frame is built with an empty one and filled in with it.  The
       top frame charges its own account creation (below, in `run_create`),
       so no parent ever credits it back and its flag is clear. *)
    let ctxt = initial_context callee code static rd F 0 tx in
    let authListLen = LENGTH tx.authorizationList in
    case apply_intrinsic_cost tx.accessList authListLen ctxt of NONE => NONE | SOME ctxt =>
    (* EIP-8037: what is left of the transaction's gas after its intrinsic
       splits into the execution grant, capped at `tx_max_gas_limit` less
       the intrinsic, and the state gas reservoir holding the rest.  The
       frame's `gasLimit` becomes the grant, so `GAS` and everything that
       reads the frame's execution budget keep their meaning. *)
    let intrinsic = tx.gasLimit - ctxt.msgParams.gasLimit in
    if tx_max_gas_limit < intrinsic then NONE else
    let evmGas = ctxt.msgParams.gasLimit in
    let executionGas = MIN (tx_max_gas_limit - intrinsic) evmGas in
    let reservoir = evmGas - executionGas in
    let ctxt = ctxt with <|
        msgParams updated_by (λp. p with gasLimit := executionGas);
        stateGasLeft := reservoir;
        stateGasBaseline := reservoir |>
    in
    (* EIP-7708: the top-level frame logs the transaction's own transfer,
       and a failed transaction takes the log down with it. *)
    let ctxt = ctxt with logs := transfer_log tx.from callee tx.value in
    SOME $
    <| contexts := [(ctxt, rb)]
     ; txParams := initial_tx_params chainId prevHashes blk tx 0 reservoir
     ; rollback := rb
     ; originalAccounts := postAuthAccounts
     ; msdomain := dom
     ; touched := touched
     |>
End
