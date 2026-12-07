@[expose] public section

open scoped ContDiff ENNReal RealInnerProductSpace

namespace MeasureTheory

section RenormalizedWeakFormulation

section SolutionProps

variable {d : ℕ} {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma IsRenormalizedBoltzmannSolution.continuous_l1 (hf : IsRenormalizedBoltzmannSolution B f) :
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → |t - t₀| < δ →
      eLpNorm (fun p : _ × _ ↦ f t p.1 p.2 - f t₀ p.1 p.2) 1 volume < ENNReal.ofReal ε := hf.2.2.1

end SolutionProps
end RenormalizedWeakFormulation
end MeasureTheory
end
