@[expose] public section

namespace FiniteElement.AnisotropicLagrange

open MeasureTheory Polynomial Set

section LagrangeBasisAndInterpolant

@[simp, grind =] theorem lagrangeInterp1D_eval_localNode (k : ℕ) {a b : ℝ} (hab : a ≠ b)
    (f : ℝ → ℝ) (s : Fin (k + 1)) :
    lagrangeInterp1D k a b f (localNode k a b s) = f (localNode k a b s) := by
  simp [lagrangeInterp1D_def, scaledBasis_eval_localNode k hab]

end LagrangeBasisAndInterpolant
end FiniteElement.AnisotropicLagrange
end
