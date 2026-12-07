public section

open scoped Finset

namespace SimpleGraph

section ChromaticAndPrecise

@[simp, grind =]
theorem pathGraphSuccSuccColoringEquiv_symm_apply (L : ℕ) {α : Type*}
    (p : Σ c : (pathGraph (L + 1)).Coloring α, {a : α // a ≠ c (Fin.last L)})
    (i : Fin (L + 2)) :
    (pathGraphSuccSuccColoringEquiv L α).symm p i = Fin.lastCases p.2.1 (fun j ↦ p.1 j) i := by
  rfl

end ChromaticAndPrecise
end SimpleGraph
end
