(* Specialize the existing CALL step/SPEC rules using a primitive witness.
   Only kernel inference and rewriting are shared here: clients still supply
   their explicit mathematical witness, address/gas/output instantiation and
   availability/charge facts. No execution or separation-logic model is added. *)
structure vfmCryptoCallLib :> vfmCryptoCallLib = struct

  open HolKernel boolLib

  fun call_rule rewrites witness inst rule =
    let
      val premise = fst (dest_imp (concl witness))
      val behavior = MATCH_MP witness (ASSUME premise)
      val result = REWRITE_RULE (EQT_INTRO behavior :: rewrites)
        (Q.INST inst rule)
    in
      DISCH premise result
    end

end
