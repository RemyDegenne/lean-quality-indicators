public section

open Set MeasureTheory Finset

open scoped MeasureTheory Pointwise

namespace ProbabilityTheory

section FiniteWeakDualityAndCoherence

variable {Ω ι : Type*} [Finite Ω] [Fintype ι] {mΩ : MeasurableSpace Ω} [DiscreteMeasurableSpace Ω]

theorem superhedgingPrice_add_const {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) (m : ℝ) :
    superhedgingPrice ℱ N S₀ S (H + fun _ ↦ m) = superhedgingPrice ℱ N S₀ S H + m := by
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf (superhedgingCosts_nonempty ℱ N S₀ S H) fun c hc ↦ ?_
    rw [sub_le_iff_le_add]
    exact csInf_le (bddBelow_superhedgingCosts hEMM (H + fun _ ↦ m))
      (mem_superhedgingCosts_add_const_iff.mpr (by rwa [add_sub_cancel_right]))
  · refine le_csInf (superhedgingCosts_nonempty ℱ N S₀ S (H + fun _ ↦ m)) fun c hc ↦ ?_
    have hcm : superhedgingPrice ℱ N S₀ S H ≤ c - m :=
      csInf_le (bddBelow_superhedgingCosts hEMM H) (mem_superhedgingCosts_add_const_iff.mp hc)
    linarith

end FiniteWeakDualityAndCoherence
end ProbabilityTheory
end
