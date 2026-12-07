public section

open Filter Finset Topology InnerProductSpace

open scoped ENNReal NNReal InnerProductSpace lp

namespace TauCeti

namespace OperatorIdealFamily

section BimoduleCLM

universe u v w z

variable {𝕜 : Type u} [RCLike 𝕜]
  {D : Type z} [NormedAddCommGroup D] [InnerProductSpace 𝕜 D] [CompleteSpace D]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {G : Type z} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

theorem schattenCompRightCLM_add (p : ℝ) (hp : 1 ≤ p) (R₁ R₂ : D →L[𝕜] E)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenCompRightCLM p hp (R₁ + R₂) A =
      schattenCompRightCLM p hp R₁ A + schattenCompRightCLM p hp R₂ A :=
  OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_add _ R₁ R₂)

end BimoduleCLM
end OperatorIdealFamily
end TauCeti
end
