(* Concrete full-twist BN254 G2 regressions for exceptional mixed addition.
   bn254_g2_boundary_valid validates the fixed point and expected multiple;
   bn254_g2_reachable_equal_add checks its independently certified [22699]
   value, exercising reachable equal inputs rather than subgroup-only data.
   bn254_g2_mixed_equal_boundary and bn254_g2_mixed_opposite_boundary check
   doubling and cancellation; bn254_g2_infinity_boundaries checks zero/one
   scalars and infinity. These are fixture-level executable equalities. *)

Theory cryptoBn254G2Boundary
Ancestors
  bn254
Libs
  cv_transLib

(* This valid full-twist point exercises a reachable equal mixed addition.
   The expected [22699] value is independently certified in
   bn254G2Correctness, rather than copied from the scalar routine. *)
Definition bn254_g2_boundary_point_def:
  bn254_g2_boundary_point =
    ((10371487702459791114668785335354722759972793056177555003659676550332462209103n,
      2911970461883801210442691944077719453627134895762362106261389878149000555279n),
     (6654565178047030640135374961329848623368792574506893177929498410197026242068n,
      19211522848111701363392840424572383733555831992457920315507501782336180521618n))
End

Definition bn254_g2_boundary_multiple_def:
  bn254_g2_boundary_multiple =
    ((9665990880751045743683018063005609611385403517412353789393286465546213317883n,
      20500159648700087159893993824145755864840271925971649795442817440290935869567n),
     (6799412670547982157917616551031804632836506825440665956766040217416023422615n,
      4384070147967509610368189890919461950965847371918789071676164551743004918384n))
End

Theorem bn254_g2_boundary_valid:
  bn254$validAffineF2 bn254_g2_boundary_point /\
  bn254$validAffineF2 bn254_g2_boundary_multiple
Proof
  simp[bn254_g2_boundary_point_def, bn254_g2_boundary_multiple_def] >>
  CONV_TAC cv_eval
QED

(* The accumulator equals the doubled base at the final set bit.  A mixed
   addition formula that silently maps equal inputs to infinity fails here. *)
Theorem bn254_g2_reachable_equal_add:
  bn254$mulAffineF2 bn254_g2_boundary_point 22699 =
    bn254_g2_boundary_multiple
Proof
  simp[bn254_g2_boundary_point_def, bn254_g2_boundary_multiple_def] >>
  CONV_TAC cv_eval
QED

Theorem bn254_g2_mixed_equal_boundary:
  bn254$toAffineF2
    (bn254$add6 (bn254$fromAffineF2 bn254_g2_boundary_point)
      bn254_g2_boundary_point) =
  bn254$mulAffineF2 bn254_g2_boundary_point 2
Proof
  simp[bn254_g2_boundary_point_def] >> CONV_TAC cv_eval
QED

Theorem bn254_g2_mixed_opposite_boundary:
  bn254$toAffineF2
    (bn254$add6 (bn254$fromAffineF2 bn254_g2_boundary_point)
      (FST bn254_g2_boundary_point,
       bn254$f2neg (SND bn254_g2_boundary_point))) =
  (bn254$f2zero,bn254$f2zero)
Proof
  simp[bn254_g2_boundary_point_def] >> CONV_TAC cv_eval
QED

Theorem bn254_g2_infinity_boundaries:
  bn254$mulAffineF2 (bn254$f2zero,bn254$f2zero) 0 =
    (bn254$f2zero,bn254$f2zero) /\
  bn254$mulAffineF2 (bn254$f2zero,bn254$f2zero) 1 =
    (bn254$f2zero,bn254$f2zero) /\
  bn254$mulAffineF2 (bn254$f2zero,bn254$f2zero) 22699 =
    (bn254$f2zero,bn254$f2zero) /\
  bn254$mulAffineF2 bn254_g2_boundary_point 0 =
    (bn254$f2zero,bn254$f2zero) /\
  bn254$mulAffineF2 bn254_g2_boundary_point 1 =
    bn254_g2_boundary_point
Proof
  simp[bn254_g2_boundary_point_def] >> CONV_TAC cv_eval
QED
