public section

open Filter MeasureTheory Metric Set

open scoped ENNReal Topology

namespace Papers.arxiv_2309_13338

section PadicLiminfSets

variable (p : ℕ) [Fact (Nat.Prime p)]

theorem eventuallyPadicLiminfApproxSet_def (S : ℕ → ℕ) (τ : ℝ) :
    eventuallyPadicLiminfApproxSet p S τ =
      {x : ℤ_[p] | ∀ᶠ j in Filter.atTop, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ S j ∧
        dist (x : ℚ_[p]) ((a : ℚ_[p]) / ((p ^ S j - 1 : ℕ) : ℚ_[p])) <
          ((p : ℝ) ^ S j) ^ (-τ)} := by rfl

end PadicLiminfSets
end Papers.arxiv_2309_13338
end
