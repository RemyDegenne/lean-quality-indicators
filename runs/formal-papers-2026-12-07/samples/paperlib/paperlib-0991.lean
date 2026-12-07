@[expose] public section

noncomputable section

open Filter Function Metric Set Topology

open scoped ContinuousMap InnerProductSpace Pointwise

namespace TauCeti

open PaperLib.Geometry.Hyperbolic

namespace ClosedHypManifold

section HeegaardGenus

theorem IsIsometricTo.heegaardGenus_eq {M N : ClosedHypManifold 2} (h : M.IsIsometricTo N) :
    M.heegaardGenus = N.heegaardGenus := by
  classical
  obtain ⟨e⟩ := h.quotientHomeomorph
  by_cases hM : Nonempty (HeegaardSplitting M.Quotient)
  · obtain ⟨s⟩ := hM
    have hM' : Nonempty (HeegaardSplitting M.Quotient) := ⟨s⟩
    have hN : Nonempty (HeegaardSplitting N.Quotient) := ⟨s.transHomeomorph e⟩
    rw [@heegaardGenus_eq_of_nonempty M hM', @heegaardGenus_eq_of_nonempty N hN]
    exact @TauCeti.heegaardGenus_congr M.Quotient _ hM' N.Quotient _ hN e
  · have hN : ¬ Nonempty (HeegaardSplitting N.Quotient) := fun ⟨s⟩ ↦
      hM ⟨s.transHomeomorph e.symm⟩
    simp [heegaardGenus, hM, hN, h.rank_eq]

end HeegaardGenus
end ClosedHypManifold
end TauCeti
end
end
