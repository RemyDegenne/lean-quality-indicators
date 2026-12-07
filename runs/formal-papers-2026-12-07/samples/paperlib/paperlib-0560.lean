public section

open Filter Topology

namespace PaperLib.Real.BetaExpansion

section LexOrder

lemma lexLt_iff {α : Type*} [LT α] {c d : ℕ → α} :
    toLex c < toLex d ↔ ∃ n, (∀ i < n, c i = d i) ∧ c n < d n := Iff.rfl

end LexOrder
end PaperLib.Real.BetaExpansion
end
