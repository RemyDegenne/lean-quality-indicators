public section

open Filter Set Topology MeasureTheory

open scoped ENNReal NNReal InnerProductSpace BigOperators ContDiff

namespace PaperLib.MeasureTheory

noncomputable section

namespace IsRapidDecay

variable {f : ℝ → ℝ} {r s : ℕ}

theorem decay (hf : IsRapidDecay f r) {m : ℕ} (hm : m ≤ r) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, (1 + |x|) ^ N * |iteratedDeriv m f x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hf.2 m hm N; exact ⟨C, hC0, fun x ↦ by
    simpa only [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hC x⟩

end IsRapidDecay
end
end PaperLib.MeasureTheory
end
