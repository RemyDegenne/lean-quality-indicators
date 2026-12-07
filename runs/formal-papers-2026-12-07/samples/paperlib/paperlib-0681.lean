public section

open MeasureTheory Set

open scoped ENNReal

namespace ProbabilityTheory

section LooCrossConformal

variable {X Y U : Type*} {m : ℕ}

variable (s : Y → U → ℝ) (A_loo : (Fin m → X × Y) → (X → U))
  (D : Fin (m + 1) → X × Y) (x_new : X)

theorem looCrossConformalRegion_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    looCrossConformalRegion s A_loo D x_new α = ∅ := by
  ext y; simp [not_lt_of_ge ((looCrossConformalPValue_le_one s A_loo D x_new y).trans hα)]

end LooCrossConformal
end ProbabilityTheory
end
