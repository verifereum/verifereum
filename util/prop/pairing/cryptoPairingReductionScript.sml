(* Generic cancellation after reduction of a cleared product identity.
   pairing_reduced_cleared_cancel proves red c = red a * red b when the
   five inputs are nonzero field elements, reduction preserves products and
   nonzeroness, removes signs, and gives equal reduced auxiliary factors. *)

Theory cryptoPairingReduction
Ancestors
  field ring list

(* Applying a multiplicative reduction to cleared reciprocity removes its
   parity sign and equal correction products.  Only units are cancelled. *)
val reduced_cancel_finish = let
  val f = ASSUME ``Field (r:'a ring)``;
  val ca = ASSUME ``(red:'a->'a) a IN (r:'a ring).carrier``;
  val cb = ASSUME ``(red:'a->'a) b IN (r:'a ring).carrier``;
  val cc = ASSUME ``(red:'a->'a) c IN (r:'a ring).carrier``;
  val cv = ASSUME ``(red:'a->'a) v IN (r:'a ring).carrier``;
  val cab = MP
    (SPECL [``(red:'a->'a) a``, ``(red:'a->'a) b``]
      (MATCH_MP field_mult_element f)) (CONJ ca cb);
  val nz = EQ_MP
    (SYM (SPECL [``r:'a ring``, ``(red:'a->'a) v``] field_nonzero_eq))
    (CONJ cv (ASSUME ``(red:'a->'a) v <> (r:'a ring).sum.id``));
  val comm = MP
    (SPECL [``(r:'a ring).prod.op ((red:'a->'a) a) (red b)``,
            ``(red:'a->'a) v``] (MATCH_MP field_mult_comm f)) (CONJ cab cv);
  val cancel = MP
    (SPECL [``(red:'a->'a) v``, ``(red:'a->'a) c``,
            ``(r:'a ring).prod.op ((red:'a->'a) a) (red b)``]
      (MATCH_MP field_mult_lcancel f)) (CONJ nz (CONJ cc cab));
  val eq = ASSUME
    ``(r:'a ring).prod.op (r.prod.op ((red:'a->'a) a) (red b)) (red v) =
      r.prod.op (red v) (red c)``;
in EQ_MP cancel (TRANS (SYM eq) comm) end;

Theorem pairing_reduced_cleared_cancel:
  !red:'a->'a. !negate.
  Field (r:'a ring) /\ EVERY (\z. z IN ring_nonzero r) [a;b;c;u;v] /\
  (!s t. s IN r.carrier /\ t IN r.carrier ==>
    red (r.prod.op s t) = r.prod.op (red s) (red t)) /\
  (!s. s IN r.carrier ==> red (r.sum.inv s) = red s) /\
  (!s. s IN ring_nonzero r ==> red s IN ring_nonzero r) /\
  red u = red v /\
  r.prod.op (r.prod.op a b) v =
    (if negate then r.sum.inv (r.prod.op u c) else r.prod.op u c) ==>
  red c = r.prod.op (red a) (red b)
Proof
  rpt gen_tac >> Cases_on `negate` >> simp[EVERY_DEF] >> rpt strip_tac >>
  qpat_x_assum `!s. s IN ring_nonzero r ==> red s IN ring_nonzero r`
    (fn th => MAP_EVERY (MP_TAC o (fn q => Q.SPEC q th))
      [`a`,`b`,`c`,`u`,`v`]) >>
  ASM_REWRITE_TAC [] >> rpt strip_tac >> fs[field_nonzero_eq] >>
  qpat_x_assum `r.prod.op (r.prod.op a b) v = _`
    (MP_TAC o AP_TERM ``red:'a->'a``) >>
  ASM_SIMP_TAC bool_ss [field_mult_element] >> strip_tac >>
  ACCEPT_TAC reduced_cancel_finish
QED
