public section

open Filter Finset MeasureTheory Set

open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory

section ConditionalChungErdosAndQuantitative

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]

theorem mul_condSetProb_compl_biUnion_le_var_ae [DecidableEq ι] (hm : m ≤ m₀) {μ : Measure Ω}
    [IsFiniteMeasure μ] {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂) {A : ι → Set Ω}
    (hA : ∀ i ∈ s₁ ∪ s₂, MeasurableSet (A i)) {K : Ω → ℝ} (hKm : Measurable[m] K)
    (hK : ∀ ω, ∑ i ∈ s₁, (A i).indicator (1 : Ω → ℝ) ω ≤ K ω)
    (hKS : ∀ᵐ ω ∂μ, K ω ≤ ∑ i ∈ s₁ ∪ s₂, condSetProb m μ (A i) ω) :
    (fun ω ↦ ((∑ i ∈ s₁ ∪ s₂, condSetProb m μ (A i) ω) - K ω) ^ 2 *
      condSetProb m μ (⋃ i ∈ s₂, A i)ᶜ ω) ≤ᵐ[μ]
      fun ω ↦ (∑ i ∈ s₁ ∪ s₂, ∑ j ∈ s₁ ∪ s₂, condSetProb m μ (A i ∩ A j) ω) -
        (∑ i ∈ s₁ ∪ s₂, condSetProb m μ (A i) ω) ^ 2 := by
  filter_upwards [sq_max_sub_mul_condSetProb_compl_biUnion_le_var_ae (ι := ι) hm hdisj hA hKm hK,
    hKS] with ω hω hle
  rwa [max_eq_right (sub_nonneg.mpr hle)] at hω

end ConditionalChungErdosAndQuantitative
end ProbabilityTheory
end
