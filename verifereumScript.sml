(* Dummy theory that depends on all the targets in the project,
   for ease of "building everything" *)
open HolKernel
  contractABITheory contractABIPropsTheory contractABISyntax
  vfmDomainCollectionTheory vfmTotalBalanceTheory vfmCalldataBoundTheory
  vfmReturndataBoundTheory vfmToDeleteTheory vfmDeletionQueueTheory
  vfmTestRunTheory vfmTestDefLib vfmTestResultLib vfmChainIdTheory
  recursiveLengthPrefixCanonicalTheory vfmTypedDecodeTheory
  vfmSettlementTheory vfmAccountingTheory vfmHistoryRingTheory
  vfmCreateCollisionTheory vfmDepositLogTheory vfmSystemTransactionTheory
  vfmAuthorizationDecodeTheory vfmAuthorizationTransactionTheory
  vfmSystemContractsTheory vfmBlockRunTheory vfmCodeFrameTheory
  vfmOriginalStateTheory vfmOriginalAccountsTheory
  vfmRunFrameTheory vfmContextLengthTheory vfmAccountFrameTheory vfmAccountDeletionTheory
  vfmProgTheory vfmProgCallTheory vfmTransactionFrameTheory vfmBlockFrameTheory

  (* Crypto clients pull in the arithmetic, map and precompile refinements. *)
  vfmBlsCallTheory vfmBlsMapCallTheory vfmEcrecoverCallTheory
  vfmKzgCallTheory vfmP256CallTheory vfmPairingCallTheory

  (* Independent mathematical results not required by executable clients. *)
  cryptoPairingNondegeneracyInstancesTheory cryptoPairingNormalizationTheory
  cryptoPairingWordInfinityTheory

  (* Concrete boundaries supplement, rather than replace, the refinements. *)
  cryptoBoundaryTheory cryptoPrecompileBoundaryTheory
  cryptoBlsApiBoundaryTheory cryptoBlsCompressedBoundaryTheory
  cryptoBlsMapBoundaryTheory cryptoBn254G2BoundaryTheory
  cryptoDegree12BoundaryTheory cryptoK1BoundaryTheory cryptoKzgBoundaryTheory
  cryptoP256BoundaryTheory cryptoPairingBoundaryTheory

val () = new_theory "verifereum";

val () = export_theory();
