@[expose] public section

open Filter Finset Function Metric Set Topology

open scoped Pointwise

open ContinuousLinearMap (precomp)

open NormedSpace (inclusionInDoubleDual)

open TauCeti (fenchelConjugate subdifferential mem_subdifferential_iff
  mem_subdifferential_coe_iff)

open VariationalAnalysis (InGamma0 IsSupercoercive)

namespace Papers.arxiv_2608_27106

local notation "DP(" Z ")" => LinearMap.flip (topDualPairing ℝ Z)

local notation "SD(" Z ")" => StrongDual ℝ Z

local notation "Φ(" Z ")" => inclusionInDoubleDual ℝ Z

local notation "Conj(" Z ")" => fenchelConjugate (LinearMap.flip (topDualPairing ℝ Z))

local notation "Sub(" Z ")" => subdifferential (LinearMap.flip (topDualPairing ℝ Z))

section BanachMetricPotential

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

section MetricPotentialDefs

variable (K : X →L[ℝ] Y) (G : X → ℝ) (φ : X → EReal) (ψ : SD(Y) → EReal) (τ σ : ℝ)

theorem condatVuBanachDiv_def (w₁ w₂ : X × SD(Y)) : condatVuBanachDiv K G φ ψ τ σ w₁ w₂ =
    bregmanDiv DP(X × SD(Y)) (condatVuBanachB K G φ ψ τ σ)
      (condatVuBanachSubgrad K G φ ψ τ σ w₂) w₁ w₂ := rfl

end MetricPotentialDefs
end BanachMetricPotential
end Papers.arxiv_2608_27106
end
