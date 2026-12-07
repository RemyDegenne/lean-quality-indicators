public section

open SimpleGraph

namespace Papers.arxiv_2210_15249

section LexProdCounterexample

lemma edist_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).edist i j = cycDist i j := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr (cycDist_le_walk_length (by omega) w))
  have h1 : (cycleGraph n).edist i j ≤ (j - i).val := by
    obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (j - i).val i
    have hEq : i + Fin.ofNat n (j - i).val = j := by
      have hfin : Fin.ofNat n (j - i).val = j - i := by ext; simp
      rw [hfin, add_sub_cancel]
    exact (edist_le (w.copy rfl hEq)).trans_eq (by simp [hw])
  have h2 : (cycleGraph n).edist i j ≤ (i - j).val := by
    obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (i - j).val j
    have hEq : j + Fin.ofNat n (i - j).val = i := by
      have hfin : Fin.ofNat n (i - j).val = i - j := by ext; simp
      rw [hfin, add_sub_cancel]
    exact (edist_le (w.copy rfl hEq).reverse).trans_eq (by simp [hw])
  exact le_min h1 h2

end LexProdCounterexample
end Papers.arxiv_2210_15249
end
