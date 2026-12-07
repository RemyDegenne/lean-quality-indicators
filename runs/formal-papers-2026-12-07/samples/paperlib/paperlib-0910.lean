public section

open Filter MeasureTheory Set Topology

open scoped BigOperators ENNReal NNReal Pointwise InnerProductSpace

namespace PaperLib.VilenkinGroup

section FourierStep

theorem fourierIntegral_isLocalConstSupport (p : ℕ) [Fact (1 < p)] {L K : ℤ} (hKL : K ≤ L)
    {f : VilenkinGroup p → ℂ} (hf : IsLocalConstSupport p L K f) :
    IsLocalConstSupport p (-K) (-L) (fourierIntegral p f) := by
  classical
  constructor
  · intro ξ hξ
    rw [fourierIntegral_isLocalConstSupport_eq p hKL hf ξ, Set.indicator_of_notMem hξ]
  · intro ξ η hη
    rw [fourierIntegral_isLocalConstSupport_eq p hKL hf (ξ + η),
      fourierIntegral_isLocalConstSupport_eq p hKL hf ξ]
    have hηL : η ∈ openSubgroup p (-L) := openSubgroup_antitone p (neg_le_neg hKL) hη
    have hmem : ξ + η ∈ openSubgroup p (-L) ↔ ξ ∈ openSubgroup p (-L) :=
      ⟨fun h ↦ by simpa using (openSubgroup p (-L)).sub_mem h hηL,
        fun h ↦ (openSubgroup p (-L)).add_mem h hηL⟩
    by_cases hξ : ξ ∈ openSubgroup p (-L)
    · rw [Set.indicator_of_mem (hmem.mpr hξ), Set.indicator_of_mem hξ]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 2
      exact pairing_eq_const_on_vadd_openSubgroup_left p (-K)
        (by simpa using cosetRep_mem_openSubgroup p K L a) ⟨η, hη, by simp [vadd_eq_add]⟩
    · rw [Set.indicator_of_notMem (hmem.not.mpr hξ), Set.indicator_of_notMem hξ]

end FourierStep
end PaperLib.VilenkinGroup
end
