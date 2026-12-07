public section

namespace Papers.arxiv_2610_22247

open Set

open scoped Pointwise

scoped instance instDiscreteTopologyBot (α : Type*) : @DiscreteTopology α ⊥ :=
  discreteTopology_bot α

scoped instance instIsTopologicalGroupOpenSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : OpenSubgroup G) : IsTopologicalGroup H :=
  Topology.IsInducing.isTopologicalGroup (SubgroupClass.subtype H) ⟨rfl⟩

section ProfiniteGaloisDefs

theorem exists_openNormalSubgroup_le_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (H : OpenSubgroup G) :
    ∃ N : OpenNormalSubgroup G, N.toSubgroup ≤ H.toSubgroup := by
  have : Subgroup.FiniteIndex H.toSubgroup := H.finiteIndex_of_finite_quotient
  exact ⟨{ toSubgroup := H.toSubgroup.normalCore
           isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
             (H.toSubgroup.normalCore_isClosed H.isClosed) },
    H.toSubgroup.normalCore_le⟩

end ProfiniteGaloisDefs
end Papers.arxiv_2610_22247
end
