public section

open scoped ComplexConjugate TensorProduct

namespace LinearMap.BilinForm

section CartanInvolution

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

namespace IsCartanInvolution

variable {g : LinearMap.BilinForm ℝ V} {θ : V →ₗ[ℝ] V}

theorem posDef_neg_restrict_negEigen (hθ : g.IsCartanInvolution θ) :
    ((-g.toQuadraticMap).restrict (negEigen θ)).PosDef := fun x hx ↦ by
  have hx0 : (x : V) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  simpa [LinearMap.BilinMap.toQuadraticMap_apply, mem_negEigen_iff.mp x.2] using
    hθ.posDef_compRight (x : V) hx0

end IsCartanInvolution
end CartanInvolution
end LinearMap.BilinForm
end
