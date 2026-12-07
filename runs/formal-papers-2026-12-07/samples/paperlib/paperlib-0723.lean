@[expose] public section

open Finset Function Relation

namespace Digraph

section GreedyDegreesAndCriticality

variable {V : Type*}

theorem IsVertexDicritical.le_outDegree_add_one [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    {k : ℕ} (hcrit : D.IsVertexDicritical k) (v : V) : k ≤ D.outDegree v + 1 := by
  rcases k with _ | m
  · exact Nat.zero_le _
  · by_contra hlt
    have hout : D.outDegree v < m := by omega
    have hne : ({v}ᶜ : Set V) ≠ Set.univ := fun huniv ↦
      (Set.mem_compl_singleton_iff.mp (huniv.symm ▸ Set.mem_univ v)) rfl
    have hlt_c : (D.induce ({v}ᶜ : Set V)).echromaticNumber < (m + 1 : ℕ) := hcrit.2 hne
    have hcol_c : (D.induce ({v}ᶜ : Set V)).AcyclicColorable m := by
      by_contra hn
      have hge : ((m + 1 : ℕ) : ℕ∞) ≤ (D.induce ({v}ᶜ : Set V)).echromaticNumber :=
        le_echromaticNumber_iff_acyclicColorable.mpr fun r hr ↦
          Nat.cast_le.mpr (by by_contra hrm; exact hn (hr.mono (by omega)))
      exact not_lt_of_ge hge hlt_c
    have hcolD : D.AcyclicColorable m :=
      acyclicColorable_of_induce_compl_singleton hD hcol_c
        (.inl ⟨Set.toFinite _, outDegree_def D v ▸ hout⟩)
    have hle := hcolD.echromaticNumber_le
    rw [hcrit.1] at hle
    norm_cast at hle
    omega

end GreedyDegreesAndCriticality
end Digraph
end
