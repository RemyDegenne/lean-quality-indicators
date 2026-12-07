@[expose] public section

noncomputable section

open Filter MeasureTheory Set

open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section SubstitutionProcess

section ProcessMoments

variable {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω} {κ : ι → Type*}
  {ℱ : Filtration ℕ m0} {μ : Measure Ω} {p : ∀ i, PMF (κ i)}
  {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}

theorem ae_mem_support_branchStepPMF
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α) (t : ℕ) :
    ∀ᵐ ω ∂μ, α (t + 1) ω ∈ (branchStepPMF p offspring (α t ω)).support := by
  rw [ae_iff, show {ω | α (t + 1) ω ∉ (branchStepPMF p offspring (α t ω)).support} =
    ⋃ (n : ι → ℕ) (y ∈ (branchStepPMF p offspring n).supportᶜ),
      {ω | α t ω = n} ∩ {ω | α (t + 1) ω = y} by ext ω; simp [Set.mem_iUnion]]
  refine measure_iUnion_null fun n ↦
    (measure_biUnion_null_iff (Set.to_countable _)).mpr fun y hy ↦ ?_
  have hzero : branchStepPMF p offspring n y = 0 := by
    by_contra hne; exact hy ((branchStepPMF p offspring n).mem_support_iff y |>.mpr hne)
  simpa only [Set.univ_inter, hzero, mul_zero] using hproc.branch_law t Set.univ .univ n y

end ProcessMoments
end SubstitutionProcess
end ProbabilityTheory
end
end
