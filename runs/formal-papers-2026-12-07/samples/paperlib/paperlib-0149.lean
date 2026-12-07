public section

open scoped ENNReal

namespace PaperLib.Metric

section PseudoMetricSpace

variable {α : Type*} [PseudoMetricSpace α]

lemma hasAtMostFluctuationsAtDist_iff {x : ℕ → α} {ε : ℝ} {β : ℕ → ℕ} {N : ℕ} :
    HasAtMostFluctuationsAtDist x ε β N ↔
      ∀ (k : ℕ) (n : Fin (k + 1) → ℕ), StrictMono n →
        (∀ i : Fin k, β (n i.castSucc) ≤ n i.succ) →
        (∀ i : Fin k, ε ≤ dist (x (n i.castSucc)) (x (n i.succ))) → k ≤ N := Iff.rfl

end PseudoMetricSpace
end PaperLib.Metric
end
