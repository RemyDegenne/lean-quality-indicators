@[expose] public section

noncomputable section

open Filter Set Topology

open scoped InnerProductSpace

namespace Optimization

open TauCeti

section TikhonovMinProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem tikhonovGrad_tikhonovMin_eq_zero [CompleteSpace H] {L ε : ℝ} {f : H → ℝ} {g : H → H}
    (hε : 0 < ε) (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g) :
    g (tikhonovMin f ε) + ε • tikhonovMin f ε = 0 :=
  (hasLipschitzGrad_tikhonovQuadObj h hε.le).grad_eq_zero_of_isMin (isMinOn_tikhonovMin hε hf h)

end TikhonovMinProps
end Optimization
end
end
