public section

namespace Papers.arxiv_2002_09849

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped BigOperators Matrix ComplexConjugate

@[simp, grind =]
theorem approxAvgRate_apply {K N : ℕ} (M : ℕ) (γ₀ α : ℝ) (d : Fin K → PlanePos)
    (z : Fin N → ℝ) (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (k : Fin K) :
    approxAvgRate M γ₀ α d z q a p k =
      (1 / (N : ℝ)) * ∑ n : Fin N, approxSlotRate M γ₀ α d z q a p k n := by rfl

end Papers.arxiv_2002_09849
end
