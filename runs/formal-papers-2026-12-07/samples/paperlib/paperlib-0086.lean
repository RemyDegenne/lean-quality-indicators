public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal Matrix NNReal RealInnerProductSpace ComplexConjugate

namespace ProbabilityTheory

section StreamTractabilityAndConjecture

theorem isFourierHahnLevyEstimable_def (f : ℤ → ℂ) :
    IsFourierHahnLevyEstimable f ↔
      ∀ (C_M : ℝ) (k_M : ℕ), 0 < C_M → ∃ (C : ℝ) (k : ℕ), 0 < C ∧
        ∀ (n M : ℕ), (M : ℝ) ≤ C_M * (n + 2 : ℝ) ^ k_M →
          ∃ (τPos τNeg σPos σNeg : BallLevyTriplet 1),
            (∀ z : ℤ, |z| ≤ (M : ℤ) →
              f z = (levyCharExponent1D τPos z - levyCharExponent1D τNeg z) +
                Complex.I * (levyCharExponent1D σPos z - levyCharExponent1D σNeg z)) ∧
            (∀ x : Fin n → ℤ, (∀ v, |x v| ≤ (M : ℤ)) →
              ‖∑ v, levyCharExponent1D τPos (x v)‖ + ‖∑ v, levyCharExponent1D τNeg (x v)‖ +
                ‖∑ v, levyCharExponent1D σPos (x v)‖ + ‖∑ v, levyCharExponent1D σNeg (x v)‖ ≤
                C * (Real.log (n + 2)) ^ k * ‖∑ v, f (x v)‖) := by rfl

end StreamTractabilityAndConjecture
end ProbabilityTheory
end
end
