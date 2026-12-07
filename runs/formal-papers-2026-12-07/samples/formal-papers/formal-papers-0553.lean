public section

namespace Papers.arxiv_2609_10063

open Finset

theorem multClass_four_subset_interiorGrid {m : ℕ} {U : Finset (Finset (ℤ × ℤ))}
    (hU : U ⊆ allCards m) : multClass m U 4 ⊆ interiorGrid m := fun _ hx ↦ by
  rw [mem_multClass] at hx
  exact mem_interiorGrid.mpr ⟨hx.1, fun hxb ↦ by
    have := coverMult_le_two_of_mem_boundaryGrid hU hxb; omega⟩

end Papers.arxiv_2609_10063
end
