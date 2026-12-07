public section

namespace Papers.arxiv_2506_12921

section CorrectnessProof

variable {ι : Type*} [DecidableEq ι]

theorem dijkstraInv_step [Finite ι] {d : ℕ} {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {hd : 1 ≤ d} {σ₀ : SimplexOfDim W.complex (d - 1)} {s s' : DijkstraState W.complex d}
    {σ₁ : SimplexOfDim W.complex (d - 1)} (hinv : DijkstraInv W hd σ₀ s)
    (hstep : DijkstraStep W s s' σ₁) :
    DijkstraInv W hd σ₀ s' := by
  have hexact : s.dist σ₁ = weightedDist W hd σ₀ σ₁ := by
    refine le_antisymm ?_ (hinv.dist_le σ₁)
    have hfin : weightedDist W hd σ₀ σ₁ < ⊤ :=
      lt_of_le_of_lt (hinv.dist_le σ₁) hstep.dist_lt_top
    obtain ⟨p, hp⟩ := exists_shortest_dPath hfin
    obtain ⟨x, hx, hxp⟩ := dijkstraInv_cut hw hinv p.1.reverse hstep.not_visited
    rw [walkWeight_reverse, hp] at hxp
    exact (hstep.is_min x hx).trans hxp
  rw [hstep.next_eq]
  have hlower : ∀ σ, weightedDist W hd σ₀ σ ≤ relaxUnvisited W s.visited s.dist σ₁ σ := by
    intro σ
    by_cases hmem : σ ∈ s.visited
    · rw [relaxUnvisited_of_mem_visited W hmem]
      exact hinv.dist_le σ
    · by_cases hnb : IsNeighbor W.complex d σ₁ σ
      · rw [relaxUnvisited_of_unvisited_neighbor W hmem hnb]
        refine le_min (hinv.dist_le σ) ?_
        rw [hexact]
        exact weightedDist_le_add_neighbor hw hnb
      · rw [relaxUnvisited_of_not_neighbor W hnb]
        exact hinv.dist_le σ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stepState_dist]
    refine le_antisymm ((relaxUnvisited_le W s.visited s.dist σ₁ σ₀).trans hinv.source.le) ?_
    simpa only [weightedDist_self hw, WithTop.coe_zero] using hlower σ₀
  · intro σ
    rw [stepState_dist]
    exact hlower σ
  · intro σ hσ
    rw [stepState_visited] at hσ
    rw [stepState_dist]
    rcases Finset.mem_insert.mp hσ with rfl | hmem
    · rw [relaxUnvisited_self W hd, hexact]
    · rw [relaxUnvisited_of_mem_visited W hmem, hinv.eq_of_visited σ hmem]
  · intro a ha b hb hnb
    rw [stepState_visited] at ha hb
    rw [stepState_dist]
    have hb_not : b ∉ s.visited := fun h => hb (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · rw [relaxUnvisited_self W hd, relaxUnvisited_of_unvisited_neighbor W hb_not hnb]
      exact min_le_right _ _
    · rw [relaxUnvisited_of_mem_visited W hmem]
      exact (relaxUnvisited_le W s.visited s.dist σ₁ b).trans (hinv.relaxed a hmem b hb_not hnb)

end CorrectnessProof
end Papers.arxiv_2506_12921
end
