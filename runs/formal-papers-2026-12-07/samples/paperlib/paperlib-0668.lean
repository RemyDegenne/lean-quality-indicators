public section

universe u

open scoped Cardinal

namespace PaperLib.TopologicalSpace

open Set _root_.TopologicalSpace

open scoped Topology

section WebSpace

@[grind =]
theorem isKappaWebSpace_iff {Y : Type u} [TopologicalSpace Y] {κ : WithTop Cardinal.{u}} :
    IsKappaWebSpace Y κ ↔
      ∀ (x : Y) (U : Set Y), U ∈ 𝓝 x →
        ∃ V ∈ 𝓝 x, ∀ A : Set Y, x ∈ A → A ⊆ V → (#A : WithTop Cardinal.{u}) < κ →
          (specLowerBounds A ∩ U).Nonempty :=
  ⟨fun h ↦ h.exists_nhds_specLowerBounds_inter_nonempty, fun h ↦ ⟨h⟩⟩

end WebSpace
end PaperLib.TopologicalSpace
end
