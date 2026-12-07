namespace Papers.arxiv_2512_12047

open SimpleGraph

public section

@[simp]
lemma graphGa_adj (i j : Fin 5) :
    graphGa.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 3)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 3)) ∨ (i = 3 ∧ (j = 1 ∨ j = 2 ∨ j = 4)) ∨
      (i = 4 ∧ j = 3) := by
  change adjGaBool i j = true ↔ _
  revert i j
  decide

end
end Papers.arxiv_2512_12047
