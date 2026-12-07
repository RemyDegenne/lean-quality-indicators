@[expose] public section

noncomputable section

open Filter MeasureTheory Set

open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section PhaseTypeLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isEntrywiseNonneg_inv_smul_one_sub {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M)
    {s : ℝ} (hs : 0 ≤ s) : ((s • (1 : Matrix ι ι ℝ) - M)⁻¹).IsEntrywiseNonneg := by
  simpa [neg_sub] using (isPhaseTypeSubintensity_sub_smul_one hM hs).inv_neg_nonneg

end PhaseTypeLaw
end ProbabilityTheory
end
end
