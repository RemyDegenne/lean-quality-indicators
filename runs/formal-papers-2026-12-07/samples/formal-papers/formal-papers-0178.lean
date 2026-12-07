public section

namespace Papers.arxiv_2604_23104

open Matrix PaperLib.Matrix

open scoped InnerProductSpace

section SingularValueGap

variable {ℓ n : Type*} [Fintype ℓ] [Fintype n] [DecidableEq n]

theorem abs_singularValues_toEuclideanLin_sub_le (B δB : Matrix ℓ n ℝ) (k : ℕ) :
    |(B + δB).toEuclideanLin.singularValues k - B.toEuclideanLin.singularValues k| ≤
      maxSingularValue δB := by
  have hsub : (B + δB).toEuclideanLin - B.toEuclideanLin = δB.toEuclideanLin := by
    rw [map_add, add_sub_cancel_left]
  calc |(B + δB).toEuclideanLin.singularValues k - B.toEuclideanLin.singularValues k|
      ≤ ‖LinearMap.toContinuousLinearMap ((B + δB).toEuclideanLin - B.toEuclideanLin)‖ :=
        LinearMap.abs_singularValues_sub_singularValues_le _ _ k
    _ = maxSingularValue δB := by rw [hsub, ← maxSingularValue_eq_opNorm]

end SingularValueGap
end Papers.arxiv_2604_23104
end
