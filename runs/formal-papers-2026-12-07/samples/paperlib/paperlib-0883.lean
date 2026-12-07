@[expose] public section

section ArhangelskiiAndLocalAtTarget

open Filter Set TopologicalSpace Topology

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem TopologicalSpace.IsOpenCover.isHereditarilyQuotientMap_iff_restrictPreimage
    {U : ι → Opens Y} {f : X → Y} (hU : IsOpenCover U) (hf : Continuous f) :
    IsHereditarilyQuotientMap f ↔
      ∀ i, IsHereditarilyQuotientMap ((U i : Set Y).restrictPreimage f) := by
  refine ⟨fun h i ↦ h.restrictPreimage _, fun h ↦ ⟨hf, fun y ↦ ?_, fun y W hW hsub ↦ ?_⟩⟩
  · obtain ⟨i, hy⟩ := hU.exists_mem y
    obtain ⟨⟨x, _⟩, hx⟩ := (h i).surjective ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · obtain ⟨i, hy⟩ := hU.exists_mem y
    have hsub' : (U i : Set Y).restrictPreimage f ⁻¹' {⟨y, hy⟩} ⊆ Subtype.val ⁻¹' W :=
      fun x hx ↦ hsub (congrArg Subtype.val hx)
    have hnhds := (h i).2.2 ⟨y, hy⟩ (Subtype.val ⁻¹' W)
      (hW.preimage continuous_subtype_val) hsub'
    refine mem_of_superset ((U i).isOpen.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hnhds) ?_
    rintro _ ⟨⟨z, hz⟩, ⟨⟨x, hx⟩, hxW, hfx⟩, rfl⟩
    exact ⟨x, hxW, congrArg Subtype.val hfx⟩

end ArhangelskiiAndLocalAtTarget
end
