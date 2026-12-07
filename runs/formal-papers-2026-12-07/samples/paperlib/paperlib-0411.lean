public section

noncomputable section

open MeasureTheory Filter TauCeti.Semigroups

open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.Semigroups

theorem mem_rightTranslation_domain_iff (x : UnitIntervalL2) :
    x ∈ rightTranslationSemigroup.toStronglyContinuousSemigroup.domain ↔
      ∃ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 1 ∧ f 1 = 0 ∧
        (∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), x θ = f θ) ∧
        MemLp (deriv f) 2 (volume.restrict (Set.Ioc 0 1)) := by
  rw [mem_rightTranslation_domain_iff_exists_rightPrimitiveL2]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ ⟨rightPrimitive g, absolutelyContinuousOnInterval_rightPrimitive g,
      rightPrimitive_one g, coeFn_rightPrimitiveL2 g,
      (Lp.memLp g).ae_eq (deriv_rightPrimitive_ae_eq g).symm⟩,
    fun ⟨f, hf, hf1, hxf, hdf⟩ ↦ ⟨hdf.toLp (deriv f), eq_rightPrimitiveL2_of_ac hf hf1 hxf hdf⟩⟩

end PaperLib.Semigroups
end
end
