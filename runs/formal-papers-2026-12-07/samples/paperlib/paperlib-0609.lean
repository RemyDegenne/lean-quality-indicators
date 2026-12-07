@[expose] public section

noncomputable section

open Filter Set Topology

open scoped ENNReal

namespace DiscreteConvolution

namespace WeightedSemigroupAlgebra

section BanachSpace

variable {𝕜 S : Type*} [NontriviallyNormedField 𝕜] [Mul S] {ω : S → ℝ}
  {hω : IsSemigroupWeight ω}

@[simp]
theorem linearEquiv_apply (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    linearEquiv 𝕜 ω hω a = a.ofConv :=
  rfl

end BanachSpace
end WeightedSemigroupAlgebra
end DiscreteConvolution
end
end
