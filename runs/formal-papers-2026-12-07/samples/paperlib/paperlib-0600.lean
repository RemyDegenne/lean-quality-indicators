public section

open Filter Finset MeasureTheory Set

open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

variable {n : ℕ}

section ContAtomicHardy

variable {p : ℝ} {q : ℝ≥0∞} {s : ℕ}

theorem contAtomicHardyEPow_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (f : (Fin n → ℝ) → ℂ) :
    contAtomicHardyEPow n p q s f = ⨅ (lam : ℕ → ℂ) (Q : ℕ → Set (Fin n → ℝ))
      (a : ℕ → (Fin n → ℝ) → ℂ) (_ : IsContAtomicDecomp p q s f lam Q a),
      ∑' k : ℕ, ‖lam k‖ₑ ^ p := rfl

end ContAtomicHardy
end PaperLib.BozaCarroDiscreteHardy
end
