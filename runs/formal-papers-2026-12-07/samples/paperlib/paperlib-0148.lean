public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section InformationReconciliation

variable {X Y : Type*}

theorem reconciliationErrorProb_eq_sum [Fintype X] [DecidableEq X] [Fintype Y] {β : Type*}
    (P : PMF (X × Y)) {m : ℕ} (enc : (Fin m → X) → β)
    (dec : β → (Fin m → Y) → (Fin m → X)) :
    reconciliationErrorProb P enc dec = ∑ z : Fin m → X × Y,
      if dec (enc (fun i ↦ (z i).1)) (fun i ↦ (z i).2) ≠ (fun i ↦ (z i).1) then
        (PMF.pi (fun _ : Fin m ↦ P) z).toReal else 0 := by
  rw [reconciliationErrorProb_def]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h : dec (enc (fun i ↦ (z i).1)) (fun i ↦ (z i).2) ≠ (fun i ↦ (z i).1) <;>
    simp [Set.indicator, h]

end InformationReconciliation
end InformationTheory
end
end
