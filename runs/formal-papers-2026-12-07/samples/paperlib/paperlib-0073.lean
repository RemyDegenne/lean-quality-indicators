@[expose] public section

noncomputable section

namespace NumericalAnalysis

open MeasureTheory Set

section CanonicalTensorSeparability

theorem exp_neg_mul_sq_dist_eq_outerProd {d : ℕ} {n : Fin d → ℕ}
    (grid : (q : Fin d) → Fin (n q) → ℝ) (c : Fin d → ℝ) (t : ℝ) :
    (fun i : (q : Fin d) → Fin (n q) ↦
        Real.exp (-(t ^ 2 * ∑ q : Fin d, (grid q (i q) - c q) ^ 2))) =
      Matrix.outerProd (fun q ↦ gaussianModeFactor t (c q) (grid q)) := by
  ext i
  simp only [Matrix.outerProd_apply, gaussianModeFactor_apply, ← Real.exp_sum,
    Finset.mul_sum, ← Finset.sum_neg_distrib]

end CanonicalTensorSeparability
end NumericalAnalysis
end
end
