@[expose] public section

open Set

open scoped Graph Sym2

namespace Graph

section CutwidthSec

variable {α β α' β' : Type*}

@[simp, grind =] theorem mem_prefixCutSet_iff {G : Graph α β} {n : ℕ} (σ : Fin n ≃ V(G))
    (i : ℕ) (x : α) : x ∈ prefixCutSet σ i ↔ ∃ j : Fin n, j.val < i ∧ (σ j).1 = x := Iff.rfl

end CutwidthSec
end Graph
end
