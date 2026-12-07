public section

namespace Papers.arxiv_2009_13459

section ArenasAndGames

variable {V : Type*}

namespace SafetyGame

theorem coe_attrIterFinset [Fintype V] [DecidableEq V] (G : SafetyGame V)
    [DecidablePred (· ∈ G.arena.V₀)] [DecidablePred (· ∈ G.arena.V₁)]
    [DecidablePred (· ∈ G.bad)] [DecidableRel G.arena.edge] (k : ℕ) :
    (G.attrIterFinset k : Set V) = G.attrIter k := by
  induction k with
  | zero => simp [attrIterFinset, attrIter]
  | succ m ih =>
    ext v
    rw [Finset.mem_coe, attrIterFinset, attrStepFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    simp only [attrIter, attrStep₁, ← Finset.mem_coe, ih]
    constructor
    · rintro (hb | ⟨hv₀, hall⟩ | ⟨hv₁, u, hvu, hu⟩)
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr ⟨hv₀, fun u hvu ↦ hall u (mem_relImage_singleton.mp hvu)⟩)
      · exact Or.inr ⟨hv₁, u, mem_relImage_singleton.mpr hvu, hu⟩
    · rintro ((hb | ⟨hv₀, hall⟩) | ⟨hv₁, u, hvu, hu⟩)
      · exact Or.inl hb
      · exact Or.inr (Or.inl ⟨hv₀, fun u hvu ↦ hall (mem_relImage_singleton.mpr hvu)⟩)
      · exact Or.inr (Or.inr ⟨hv₁, u, mem_relImage_singleton.mp hvu, hu⟩)

end SafetyGame
end ArenasAndGames
end Papers.arxiv_2009_13459
end
