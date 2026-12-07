@[expose] public section

namespace Papers.arxiv_2410_18999

open Finset SimpleGraph

theorem isGraphical_const_of_le_pred_of_even_mul {n r : ℕ}
    (hr : r ≤ n - 1) (heven : Even (n * r)) :
    SimpleGraph.IsGraphical (fun _ : Fin n ↦ r) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⊥, fun u ↦ Fin.elim0 u⟩
  · exact isGraphical_const_of_lt_of_even_mul (by omega) heven

end Papers.arxiv_2410_18999
end
