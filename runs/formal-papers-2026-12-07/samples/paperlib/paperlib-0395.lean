public section

open TauCeti _root_.Digraph

namespace PaperLib.Digraph

section ExistencePredicates

variable {V W κ : Type*}

theorem HasFlash.of_le {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {m l : ℕ}
    (hml : m ≤ l) (h : HasFlash D c l) : HasFlash D c m := by
  obtain ⟨s, t, w, rfl, hw⟩ := h; obtain ⟨u, w', hlen, ht⟩ := exists_prefix_arrowWalk c w hml
  exact ⟨s, u, w', hlen, hw.take ht⟩

end ExistencePredicates
end PaperLib.Digraph
end
