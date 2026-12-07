public section

open Set Filter

open scoped BigOperators InnerProductSpace Topology

namespace Optimization

section SlaterStrongDuality

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]

theorem exists_isGeomLagrangeMultiplier_of_slater_bddBelow
    {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    (hC : Convex ℝ C) (hf : ConvexOn ℝ C f) (hg : ∀ m, ConvexOn ℝ C (g m))
    (hslater : TauCeti.HasSlaterCondition C g)
    (hbdd : BddBelow (f '' TauCeti.ineqFeasibleSet C g)) :
    ∃ c : ι → ℝ,
      IsGeomLagrangeMultiplier C f g (sInf (f '' TauCeti.ineqFeasibleSet C g)) c :=
  exists_isGeomLagrangeMultiplier_of_slater hC hf hg hslater
    (isGLB_csInf (hslater.nonempty_ineqFeasibleSet.image f) hbdd)

end SlaterStrongDuality
end Optimization
end
