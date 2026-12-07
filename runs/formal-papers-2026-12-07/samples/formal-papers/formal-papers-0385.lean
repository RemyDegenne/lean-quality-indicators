public section

namespace Papers.arxiv_2605_11646

open Function InnerProductSpace Laplacian Matrix ParametricSurface Polynomial Set WithLp

open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

@[simp, grind =] theorem rotGraphParam_apply_one (u : ℝ → ℝ) (p : ℝ²) :
    rotGraphParam u p 1 = p 0 * Real.sin (p 1) := by rfl

end
end Papers.arxiv_2605_11646
end
