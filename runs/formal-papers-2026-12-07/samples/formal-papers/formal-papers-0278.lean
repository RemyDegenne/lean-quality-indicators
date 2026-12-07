@[expose] public section

open MeasureTheory

open scoped Matrix BigOperators

namespace Papers.arxiv_2407_14947

section DualBoxSufficiency

variable {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype Kx] [Fintype M₁] [Fintype M₂]

theorem isStoFlexFeasibleNonneg_iff_exists_mem_Icc_meanDualObj_le
    {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ} {beta lam K : ℝ}
    (hK : 0 ≤ K) (hLK : ∀ b, coordLipBound M b ≤ K) (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsStoFlexFeasibleNonneg M dBar deltaD beta lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ γ : B → ℝ, (∀ b, γ b ∈ Set.Icc (-K) K) ∧
        Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam) dBar (phiNonneg M) γ ≤ beta := by
  rw [isStoFlexFeasibleNonneg_iff]
  refine and_congr_right fun hlam ↦ ⟨fun hle ↦ ?_, fun ⟨γ, _, hγle⟩ ↦ ?_⟩
  · obtain ⟨γ, hγMem, hγEq⟩ :=
      exists_mem_Icc_meanDualObj_eq_worstCaseExpectedViolationNonneg M hK hLK hlam.1 hdelta
    exact ⟨γ, hγMem, hγEq.trans_le hle⟩
  · rw [worstCaseExpectedViolationNonneg_def]
    exact (sSup_integral_le_meanDualObj_netLoadHyperbox hlam.1 hdelta
      (fun _ hP ↦ integrable_phiNonneg_of_mem_meanAmbiguitySet M hP)
      (exists_upper_phiNonneg_symBox M dBar deltaD lam) γ).trans hγle

end DualBoxSufficiency
end Papers.arxiv_2407_14947
end
