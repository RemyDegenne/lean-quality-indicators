public section

noncomputable section

namespace FreeSurfaceFluid

open Filter InnerProductSpace Laplacian TauCeti.PDE

open scoped ContDiff Gradient RealInnerProductSpace Topology

section PlanarJacobian

theorem jacobian2D_eq_inner_perpGrad2D (ψ f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    jacobian2D ψ f r = ⟪TauCeti.PDE.perpGrad2D ψ r, gradient f r⟫_ℝ := by
  rw [jacobian2D_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, TauCeti.PDE.perpGrad2D_apply_zero,
    TauCeti.PDE.perpGrad2D_apply_one]
  ring

end PlanarJacobian
end FreeSurfaceFluid
end
end
