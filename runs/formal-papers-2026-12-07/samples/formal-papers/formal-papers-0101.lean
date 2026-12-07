namespace Papers.arxiv_2406_03165

open Metric Set

public section

theorem n5PosOrder_complete :
    n5PosOrder.length = 10 ∧ n5PosOrder.Nodup ∧ ∀ p : PairIdx 5, p ∈ n5PosOrder := by
  rw [n5PosOrder_def]
  exact ⟨rfl, by decide, by decide⟩

end
end Papers.arxiv_2406_03165
