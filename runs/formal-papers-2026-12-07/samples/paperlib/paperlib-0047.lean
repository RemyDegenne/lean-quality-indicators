@[expose] public section

open Filter Function Set TopologicalSpace Topology

namespace TopologicalSpace

section Defs

universe u

variable {X : Type u} [TopologicalSpace X]

theorem baireZeroSet_zero_iff {s : Set X} :
    BaireZeroSet 0 s ↔ ∃ f : C(X, ℝ), s = f ⁻¹' {0} := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ ↦ BaireZeroSet.zero hf⟩
  cases h with
  | zero hs => exact ⟨_, hs⟩
  | pos hα => exact (lt_irrefl 0 hα).elim

end Defs
end TopologicalSpace
end
