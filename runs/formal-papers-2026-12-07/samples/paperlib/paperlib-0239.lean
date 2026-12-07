public section

namespace PaperLib.Descriptive

section RothbergerBoundedGroup

open Set Filter

open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

@[to_additive ]
theorem IsRothbergerBounded.iUnion {X : ℕ → Set G} (hX : ∀ n, IsRothbergerBounded (X n)) :
    IsRothbergerBounded (⋃ n, X n) := by
  intro U hU
  let e := Nat.pairEquiv
  choose g hcov using fun k ↦ hX k (fun m ↦ U (e (k, m))) (fun m ↦ hU (e (k, m)))
  refine ⟨fun n ↦ g (e.symm n).1 (e.symm n).2, iUnion_subset fun k x hx ↦ ?_⟩
  obtain ⟨m, hxm⟩ := mem_iUnion.mp (hcov k hx)
  exact mem_iUnion.mpr ⟨e (k, m), by simpa using hxm⟩

end RothbergerBoundedGroup
end PaperLib.Descriptive
end
