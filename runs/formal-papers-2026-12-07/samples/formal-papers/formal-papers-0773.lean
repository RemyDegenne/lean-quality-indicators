@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_11874

open Function MeasureTheory Set

open scoped Topology

section ErrorAnalysis

theorem continuousRelL2Error_def {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) (Ω : Set E) (u_H u_h : E → ℝ) :
    continuousRelL2Error μ Ω u_H u_h =
      Real.sqrt (∫ x in Ω, (u_H x - u_h x) ^ 2 ∂μ) / Real.sqrt (∫ x in Ω, (u_h x) ^ 2 ∂μ) := rfl

end ErrorAnalysis
end Papers.arxiv_2511_11874
end
end
