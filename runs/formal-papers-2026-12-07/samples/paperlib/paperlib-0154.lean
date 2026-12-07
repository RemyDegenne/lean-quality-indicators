public section

namespace PaperLib.List

open _root_.List

section PrefixClosedTrees

variable {α : Type*}

theorem isPrefixClosedTree_iff_append_singleton {T : Finset (List α)} :
    IsPrefixClosedTree T ↔ ∀ ⦃σ : List α⦄ ⦃a : α⦄, σ ++ [a] ∈ T → σ ∈ T := by
  refine ⟨fun hT _ _ h ↦ hT.mem_of_append_singleton h, fun hstep x _ hxy hy ↦ ?_⟩
  rcases hxy with ⟨t, rfl⟩
  induction t using List.reverseRecOn with
  | nil => simpa using hy
  | append_singleton t a ih => exact ih (hstep (by simpa [append_assoc] using hy))

end PrefixClosedTrees
end PaperLib.List
end
