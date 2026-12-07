public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

open scoped Matrix

namespace PaperLib.Statistics

section SampleVariance

variable {ι ι' Ω : Type*} [Fintype ι] [Fintype ι']

lemma sampleVariance_add_const (x : ι → ℝ) (c : ℝ) :
    sampleVariance (fun i ↦ x i + c) = sampleVariance x := by
  rw [sampleVariance_eq_prob_sampleVariance, sampleVariance_eq_prob_sampleVariance]
  exact ProbabilityTheory.sampleVariance_add_const x c

end SampleVariance
end PaperLib.Statistics
end
end
