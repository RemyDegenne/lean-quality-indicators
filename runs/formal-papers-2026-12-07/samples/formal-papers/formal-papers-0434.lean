@[expose] public section

namespace Papers.arxiv_1409_4163

open _root_.SimpleGraph

namespace SimpleGraph

open _root_.Papers.arxiv_1409_4163.Combinatorics

section SubgraphAndMaxDegree

scoped instance instDecidableRelProp22Counterexample7Adj :
    DecidableRel prop22Counterexample7.Adj :=
  fun i j ↦
    inferInstanceAs
      (Decidable
        ((i.1 < 3 ∧ 3 ≤ j.1 ∧ j.1 < 6) ∨ (j.1 < 3 ∧ 3 ≤ i.1 ∧ i.1 < 6) ∨
          (i.1 = 0 ∧ j.1 = 6) ∨ (j.1 = 0 ∧ i.1 = 6)))

theorem connected_prop22Counterexample7 : prop22Counterexample7.Connected := by
  have h0 : ∀ v : Fin 7, prop22Counterexample7.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.rfl
    · exact (Adj.reachable (by decide : prop22Counterexample7.Adj 0 3)).trans
        (Adj.reachable (by decide : prop22Counterexample7.Adj 3 1))
    · exact (Adj.reachable (by decide : prop22Counterexample7.Adj 0 3)).trans
        (Adj.reachable (by decide : prop22Counterexample7.Adj 3 2))
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

end SubgraphAndMaxDegree
end SimpleGraph
end Papers.arxiv_1409_4163
end
