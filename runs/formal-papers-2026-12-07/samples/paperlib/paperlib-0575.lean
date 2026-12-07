@[expose] public section

open scoped Finset

namespace Hypergraph

section LegitimateColorings

variable {U V C C' : Type*}

theorem isKLegitimateColorable_ncard_of_finite {H : Hypergraph V} (hV : V(H).Finite) :
    H.IsKLegitimateColorable H.order := by
  obtain ⟨c, hpre, hinj⟩ := exists_injOn_Iio_of_ncard_le hV (le_refl H.order)
  exact ⟨c, IsLegitimateColoring.of_injOn hinj, fun v hv ↦ hpre hv⟩

end LegitimateColorings
end Hypergraph
end
