public section

open Filter Set

open scoped Topology ContDiff RealInnerProductSpace Matrix

namespace Papers.arxiv_2106_08714

theorem symAdjointAux_def {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) :
    symAdjointAux R x p xbar = -((jacX R x p)ᵀ)⁻¹.toEuclideanLin xbar := by
  unfold symAdjointAux; rfl

end Papers.arxiv_2106_08714
end
