public section

namespace Order

open Finset PowerSeries

section Upho

theorem IsUpho.existsUnique_isBot {P : Type*} [PartialOrder P] [Nonempty P] [IsUpho P] :
    ∃! b : P, IsBot b := by
  obtain ⟨b, hb⟩ := IsUpho.exists_isBot (P := P)
  exact ⟨b, hb, fun b' hb' ↦ le_antisymm (hb' b) (hb b')⟩

end Upho
end Order
end
