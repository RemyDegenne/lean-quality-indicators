public section

namespace PaperLib.Subgroup

open _root_.Subgroup

section HomogeneousAut

variable {G : Type*} [Group G] (H : _root_.Subgroup G)

scoped instance instNormalSubgroupOfCentralizer :
    (H.subgroupOf (centralizer (H : Set G))).Normal :=
  normal_subgroupOf_of_le_normalizer (centralizer_le_normalizer (H : Set G))

@[simp]
theorem coe_centralizerQuotientEquivHomogeneousInnerAutKer_mk (c : centralizer (H : Set G)) :
    (centralizerQuotientEquivHomogeneousInnerAutKer H (QuotientGroup.mk c) : homogeneousAut H) =
      QuotientGroup.mk ⟨c.1, centralizer_le_normalizer (H : Set G) c.2⟩ :=
  (rfl)

end HomogeneousAut
end PaperLib.Subgroup
end
