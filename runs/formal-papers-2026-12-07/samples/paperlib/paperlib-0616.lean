public section

noncomputable section

open Filter MeasureTheory Set

open scoped Topology

namespace TauCeti.Semigroups

section InhomogeneousSolutions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem IsInhomogeneousMildSolution.add {A : X →ₗ.[ℝ] X} {f g : ℝ → X} {x y : X}
    {u v : ℝ → X} (hu : IsInhomogeneousMildSolution A f x u)
    (hv : IsInhomogeneousMildSolution A g y v) :
    IsInhomogeneousMildSolution A (f + g) (x + y) (u + v) := by
  have : CompleteSpace X := hu.completeSpace
  refine ⟨hu.completeSpace, hu.continuousOn_forcing.add hv.continuousOn_forcing,
    hu.continuousOn.add hv.continuousOn, by simp [hu.apply_zero, hv.apply_zero], fun t ht ↦ ?_⟩
  have hint_uv : ∫ s in Ioc 0 t, (u + v) s = (∫ s in Ioc 0 t, u s) + ∫ s in Ioc 0 t, v s :=
    integral_add (integrableOn_Ioc_of_continuousOn_Ici hu.continuousOn t)
      (integrableOn_Ioc_of_continuousOn_Ici hv.continuousOn t)
  have hint_fg : ∫ s in Ioc 0 t, (f + g) s = (∫ s in Ioc 0 t, f s) + ∫ s in Ioc 0 t, g s :=
    integral_add (integrableOn_Ioc_of_continuousOn_Ici hu.continuousOn_forcing t)
      (integrableOn_Ioc_of_continuousOn_Ici hv.continuousOn_forcing t)
  have hmem : (∫ s in Ioc 0 t, (u + v) s) ∈ A.domain :=
    hint_uv ▸ A.domain.add_mem (hu.integral_mem_domain ht) (hv.integral_mem_domain ht)
  have hmk : (⟨∫ s in Ioc 0 t, (u + v) s, hmem⟩ : A.domain) =
      ⟨∫ s in Ioc 0 t, u s, hu.integral_mem_domain ht⟩ +
        ⟨∫ s in Ioc 0 t, v s, hv.integral_mem_domain ht⟩ := Subtype.ext hint_uv
  refine ⟨hmem, ?_⟩
  rw [hmk, A.map_add, hu.map_integral_eq ht, hv.map_integral_eq ht, hint_fg, Pi.add_apply]; abel

end InhomogeneousSolutions
end TauCeti.Semigroups
end
end
