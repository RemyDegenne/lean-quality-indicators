namespace Papers.arxiv_2408_00899

open TauCeti

public section

namespace NatDelayedDigraph

variable {V : Type*} (G : NatDelayedDigraph V)

theorem cspBellmanFordRun_correct [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (s : V) (b : ℕ) (v : V) {ℓ : ℕ} (hℓ : ℓ ≤ b) :
    G.cspBellmanFordRun s b v ℓ = G.natCspDist s v ℓ := by
  have hinv : ∀ k : ℕ,
      let tab := (List.range k).foldl
        (fun t j ↦ (G.cspBFRelaxColumn j)^[Fintype.card V - 1] t) (cspBFInit s)
      (∀ w j, G.natCspDist s w j ≤ tab w j) ∧
      (∀ j, tab s j = 0) ∧
      (∀ w j, j < k → tab w j = G.natCspDist s w j) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun w j ↦ ?_, fun j ↦ by simp [cspBFInit], fun _ _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
      simp only [List.range_zero, List.foldl_nil, cspBFInit]
      split_ifs with hw
      · subst hw; simp
      · exact le_top
    | succ k ih =>
      obtain ⟨hsound0, hsrc0, hexact0⟩ := ih
      let tab0 := (List.range k).foldl
        (fun t j ↦ (G.cspBFRelaxColumn j)^[Fintype.card V - 1] t) (cspBFInit s)
      have hfold_eq : (List.range (k + 1)).foldl
          (fun t j ↦ (G.cspBFRelaxColumn j)^[Fintype.card V - 1] t) (cspBFInit s) =
          (G.cspBFRelaxColumn k)^[Fintype.card V - 1] tab0 := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [hfold_eq]
      have hiter_sound : ∀ m w j, G.natCspDist s w j ≤ ((G.cspBFRelaxColumn k)^[m] tab0) w j := by
        intro m
        induction m with
        | zero => exact hsound0
        | succ m ihm =>
          intro w j
          rw [Function.iterate_succ_apply']
          exact G.cspBFRelaxColumn_ge_natCspDist ihm w j
      have hiter_other : ∀ m w j, j ≠ k →
          ((G.cspBFRelaxColumn k)^[m] tab0) w j = tab0 w j := by
        intro m
        induction m with
        | zero => intro _ _ _; rfl
        | succ m ihm =>
          intro w j hj
          rw [Function.iterate_succ_apply', G.cspBFRelaxColumn_of_ne_col hj, ihm w j hj]
      have hiter_le : ∀ m w j, ((G.cspBFRelaxColumn k)^[m] tab0) w j ≤ tab0 w j := by
        intro m
        induction m with
        | zero => intro _ _; exact le_rfl
        | succ m ihm =>
          intro w j
          rw [Function.iterate_succ_apply']
          exact (G.cspBFRelaxColumn_le k _ w j).trans (ihm w j)
      have hiter_mono : ∀ m₁ m₂, m₁ ≤ m₂ → ∀ w j,
          ((G.cspBFRelaxColumn k)^[m₂] tab0) w j ≤ ((G.cspBFRelaxColumn k)^[m₁] tab0) w j := by
        intro m₁ m₂ hle
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
        clear hle
        induction r with
        | zero => intro _ _; exact le_rfl
        | succ r ihr =>
          intro w j
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
          exact (G.cspBFRelaxColumn_le k _ w j).trans (ihr w j)
      have hwalk_le : ∀ {w : V} (p : G.toWeightedDigraph.Walk s w),
          G.natWalkDelay p ≤ k →
          ((G.cspBFRelaxColumn k)^[p.length] tab0) w k ≤
            (G.toWeightedDigraph.walkWeight p : ENNReal) := by
        intro w p
        induction p using WeightedDigraph.Walk.induction with
        | nil =>
          intro _
          simp only [WeightedDigraph.Walk.length_nil, Function.iterate_zero, id_eq,
            WeightedDigraph.walkWeight_nil, ENNReal.coe_zero]
          exact (hsrc0 k).le
        | @cons u x q e ihq =>
          intro hpd
          rw [G.natWalkDelay_cons] at hpd
          rw [WeightedDigraph.Walk.length_cons, Function.iterate_succ_apply',
            G.toWeightedDigraph.walkWeight_cons, ENNReal.coe_add]
          have hdel : G.delay u x ≤ k := by omega
          have hstep :=
            G.cspBFRelaxColumn_apply_le e.down hdel ((G.cspBFRelaxColumn k)^[q.length] tab0)
          refine hstep.trans (add_le_add ?_ le_rfl)
          by_cases hz : G.delay u x = 0
          · rw [hz, Nat.sub_zero]
            exact ihq (by omega)
          · have hlt : k - G.delay u x < k := by omega
            rw [hiter_other q.length u (k - G.delay u x) (ne_of_lt hlt)]
            dsimp only [tab0]
            rw [hexact0 u (k - G.delay u x) hlt]
            exact G.natCspDist_le_walkWeight q (by omega)
      refine ⟨hiter_sound _, fun j ↦ le_antisymm ((hiter_le _ s j).trans (hsrc0 j).le) zero_le,
        fun w j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
      · rw [hiter_other _ w j (ne_of_lt hlt)]
        exact hexact0 w j hlt
      · apply le_antisymm _ (hiter_sound _ w j)
        refine G.le_natCspDist_of_forall fun p hpd ↦ ?_
        obtain ⟨q, hq, hqw, hqd⟩ := G.toDelayedDigraph.exists_isPath_walkWeight_walkDelay_le p
        have hqd' : G.natWalkDelay q ≤ j := by
          rw [← G.coe_natWalkDelay, ← G.coe_natWalkDelay] at hqd
          have : G.natWalkDelay q ≤ G.natWalkDelay p := by exact_mod_cast hqd
          omega
        have hqlen : q.length ≤ Fintype.card V - 1 := by
          have := G.toWeightedDigraph.isPath_length_lt_card hq
          omega
        calc ((G.cspBFRelaxColumn j)^[Fintype.card V - 1] tab0) w j
            ≤ ((G.cspBFRelaxColumn j)^[q.length] tab0) w j := hiter_mono _ _ hqlen w j
          _ ≤ (G.toWeightedDigraph.walkWeight q : ENNReal) := hwalk_le q hqd'
          _ ≤ (G.toWeightedDigraph.walkWeight p : ENNReal) := by exact_mod_cast hqw
  exact (hinv (b + 1)).2.2 v ℓ (Nat.lt_succ_of_le hℓ)

end NatDelayedDigraph
end
end Papers.arxiv_2408_00899
