public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_09923

section InstantiatedTheorems

theorem witness_optEMAM_zero_noise_rate {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        ‖gradient witnessObj (optEMAMX witnessZeroStochGrad witnessX1
          (fun j ↦ witnessNoise T j ω) 1 (1 / 100000) (1 / 1000) 1 t)‖ ∂(witnessMeasure T) ≤
      optEMAMCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) 1 (5 / 2) *
          (2 + 3 * optEMAMCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) 1 (5 / 2)) *
          ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T) ^ 2) := by
  have : IsProbabilityMeasure (witnessMeasure T) := witnessMeasure_isProbabilityMeasure hT
  exact optEMAM_zero_noise_rate witnessObj_isLipschitzGrad witnessObj_isLowerBounded
    witnessZeroStochGrad_isStochGradOracle witnessX1 (witnessNoise_isAdaptedIIDNoise hT)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (witnessOptEMAM_zero_hasBoundedStochGrad witnessX1 1 (1 / 100000) (1 / 1000) 1)
    hT

end InstantiatedTheorems
end Papers.arxiv_2603_09923
end
end
