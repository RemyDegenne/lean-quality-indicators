@[expose] public section

namespace Combinatorics.LozengeTiling

open scoped BigOperators

theorem kasteleynMatrix_mul_inverseKasteleyn {D : LozengeDomain}
    (htil : D.IsTileable) (hcoh : D.IsBoundaryHeightCoherent) :
    D.kasteleynMatrix * D.inverseKasteleyn = 1 := by
  classical
  let e : D.whiteTriangles ≃ D.blueTriangles := (Classical.choice htil).1
  have hinv_def : D.inverseKasteleyn =
      (D.kasteleynMatrix.submatrix id e)⁻¹.submatrix e.symm id := by
    simp only [LozengeDomain.inverseKasteleyn, htil, hcoh, and_self, ↓reduceDIte]; rfl
  rw [hinv_def]
  set A := D.kasteleynMatrix.submatrix id e
  have hcard_pos : 0 < (Fintype.card (DimerCovering D) : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ htil)
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    have habs := abs_det_kasteleynMatrix_eq_card_dimerCovering hcoh e
    change |A.det| = _ at habs
    rw [h0, abs_zero] at habs
    linarith
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet_ne)
  ext w₁ w₂
  rw [Matrix.mul_apply, ← Equiv.sum_comp e]
  simpa [A, Matrix.submatrix_apply, Matrix.mul_apply] using congrFun (congrFun hAA w₁) w₂

end Combinatorics.LozengeTiling
end
