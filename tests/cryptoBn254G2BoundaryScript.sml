Theory cryptoBn254G2Boundary
Ancestors
  bn254
Libs
  cv_transLib

(* A valid full-twist point whose [22699] computation reaches equal mixed
   addition. The expected multiple was independently certified using curve
   group arithmetic, not copied from mulAffineF2. *)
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
  validAffineF2 bn254_g2_boundary_point /\
  validAffineF2 bn254_g2_boundary_multiple
Proof
  simp[bn254_g2_boundary_point_def,bn254_g2_boundary_multiple_def] >>
  CONV_TAC cv_eval
QED

Theorem bn254_g2_reachable_equal_add:
  mulAffineF2 bn254_g2_boundary_point 22699 = bn254_g2_boundary_multiple
Proof
  simp[bn254_g2_boundary_point_def,bn254_g2_boundary_multiple_def] >>
  CONV_TAC cv_eval
QED

Theorem bn254_g2_mixed_equal_boundary:
  toAffineF2 (add6 (fromAffineF2 bn254_g2_boundary_point)
    bn254_g2_boundary_point) = mulAffineF2 bn254_g2_boundary_point 2
Proof
  simp[bn254_g2_boundary_point_def] >> CONV_TAC cv_eval
QED

Theorem bn254_g2_mixed_opposite_boundary:
  toAffineF2 (add6 (fromAffineF2 bn254_g2_boundary_point)
    (FST bn254_g2_boundary_point,f2neg (SND bn254_g2_boundary_point))) =
    (f2zero,f2zero)
Proof
  simp[bn254_g2_boundary_point_def] >> CONV_TAC cv_eval
QED
