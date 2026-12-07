@[expose] public section

namespace Papers.arxiv_2603_17129

open scoped InnerProductSpace Kronecker Matrix

namespace GraphOrientation

section WeightedLaplacianAndDiffusiveCoupling

variable {V E : Type*} {G : SimpleGraph V}

theorem agentOutput_staticDiffusiveCoupling_eq_incident_sum [Fintype V] [Fintype E] {d : ℕ}
    (orient : GraphOrientation G E) (φ : V → EuclideanSpace ℝ (Fin d)) (w : E → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (NodeOutCoord V d)) (i : V) :
    agentOutput (orient.staticDiffusiveCoupling φ w ψ y) i =
      φ i - ∑ e : E, by
        classical
        exact if i = orient.src e then w e • ψ (agentOutput y i - agentOutput y (orient.tgt e))
          else if i = orient.tgt e then w e • ψ (agentOutput y i - agentOutput y (orient.src e))
          else 0 := by
  classical
  simp only [staticDiffusiveCoupling_def, agentOutput_colOutput]; congr 1
  have hterm : ∀ j : V,
      (if G.Adj i j then orient.neighborWeight w i j • ψ (agentOutput y i - agentOutput y j)
       else 0) = ∑ e : E, if s(orient.src e, orient.tgt e) = s(i, j) then
          w e • ψ (agentOutput y i - agentOutput y j) else 0 := fun j ↦ by
    by_cases hij : G.Adj i j
    · simp only [ite_true, hij, neighborWeight_def, Finset.sum_smul]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    · simp only [ite_false, hij]; symm; refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : s(orient.src e, orient.tgt e) ≠ s(i, j) := fun h ↦
        hij (G.mem_edgeSet.mp (h ▸ G.mem_edgeSet.mpr (orient.adj e)))
      simp [hne]
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases his : i = orient.src e
  · subst his; rw [Finset.sum_eq_single (orient.tgt e)]
    · simp
    · intro j _ hjt
      have hne : s(orient.src e, orient.tgt e) ≠ s(orient.src e, j) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun ⟨_, h2⟩ ↦ hjt h2.symm)
          (fun ⟨_, h2⟩ ↦ orient.src_ne_tgt e h2.symm)
      simp [hne]
    · intro ht; exact absurd (Finset.mem_univ (orient.tgt e)) ht
  · by_cases hit : i = orient.tgt e
    · subst hit; rw [Finset.sum_eq_single (orient.src e)]
      · simp [orient.tgt_ne_src e, Sym2.eq_swap]
      · intro j _ hjs
        have hne : s(orient.src e, orient.tgt e) ≠ s(orient.tgt e, j) := fun h ↦
          (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ orient.src_ne_tgt e h1)
            (fun ⟨h1, _⟩ ↦ hjs h1.symm)
        simp [hne]
      · intro hs; exact absurd (Finset.mem_univ (orient.src e)) hs
    · simp only [his, hit, ite_false]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : s(orient.src e, orient.tgt e) ≠ s(i, j) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ his h1.symm) (fun ⟨_, h2⟩ ↦ hit h2.symm)
      simp [hne]

end WeightedLaplacianAndDiffusiveCoupling
end GraphOrientation
end Papers.arxiv_2603_17129
end
