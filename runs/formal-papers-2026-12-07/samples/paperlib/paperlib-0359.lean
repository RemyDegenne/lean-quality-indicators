public section

noncomputable section

open Filter MeasureTheory Set

open scoped Topology NNReal ENNReal

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

section BasicAlgebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem duhamelBochner_congr_ae_Ioo (S : StronglyContinuousSemigroup X) (x₀ : X)
    {T t : ℝ} {f g : ℝ → X} (ht : t ≤ T) (hfg : f =ᵐ[volume.restrict (Set.Ioo 0 T)] g) :
    S.duhamelBochner x₀ f t = S.duhamelBochner x₀ g t := by
  refine S.duhamelBochner_congr_ae x₀ (hfg.filter_mono (ae_mono ?_))
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl

end BasicAlgebra
end StronglyContinuousSemigroup
end TauCeti.Semigroups
end
end
