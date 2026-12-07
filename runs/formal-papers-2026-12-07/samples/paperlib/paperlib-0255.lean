@[expose] public section

open scoped Finset

namespace Hypergraph

section BergeGirth

variable {V W : Type*}

theorem two_le_egirth (H : Hypergraph V) : (2 : ℕ∞) ≤ H.egirth := by
  change ((2 : ℕ) : ℕ∞) ≤ H.egirth
  exact le_egirth.mpr fun _ _ hw ↦ hw.1

end BergeGirth
end Hypergraph
end
