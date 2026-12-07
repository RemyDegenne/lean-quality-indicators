public section

open Filter MeasureTheory Set

open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

section TransitionSemigroupDefs

theorem monotoneOn_mbpPGF {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) :
    MonotoneOn (mbpPGF a t) (Icc (0 : ℝ) 1) := by
  have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure ha t
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  have h1 : |s₁| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩
  have h2 : |s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩
  rw [mbpPGF_eq_tsum ha t h1, mbpPGF_eq_tsum ha t h2]
  have hsum1 := TauCeti.Probability.hasSum_pgf (mbpSingleMeasure a t) h1
  have hsum2 := TauCeti.Probability.hasSum_pgf (mbpSingleMeasure a t) h2
  simp_rw [mbpTransitionProb_def, mbpTransitionMeasure_one_ancestor]
  exact hsum1.summable.tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₁.1 hs₁₂ j) measureReal_nonneg)
    hsum2.summable

end TransitionSemigroupDefs
end ProbabilityTheory
end
