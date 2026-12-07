public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

lemma occBefore_lt_of_lt {Φ : CNF3Reg} {j1 j2 : ℕ} (h12 : j1 < j2) (hj2 : j2 < Φ.clauses.length)
    {l : Literal ℕ} (hl1 : l ∈ Φ.clauses[j1]) : occBefore Φ j1 l < occBefore Φ j2 l := by
  have hsplit : Φ.clauses.take j2 =
      Φ.clauses.take j1 ++ Φ.clauses[j1] :: (Φ.clauses.drop (j1 + 1)).take (j2 - (j1 + 1)) := by
    have h1 : Φ.clauses.take j2 = Φ.clauses.take j1 ++ (Φ.clauses.drop j1).take (j2 - j1) := by
      have := List.take_add (l := Φ.clauses) (i := j1) (j := j2 - j1)
      rw [show j1 + (j2 - j1) = j2 by omega] at this
      exact this
    rw [h1, List.drop_eq_getElem_cons (by omega)]
    have hsub : j2 - j1 = (j2 - (j1 + 1)) + 1 := by omega
    rw [hsub, List.take_succ_cons]
  unfold occBefore
  rw [hsplit, List.flatten_append, List.flatten_cons, List.filter_append, List.filter_append,
    List.length_append, List.length_append]
  have hpos : 1 ≤ (Φ.clauses[j1].filter fun l' => l' == l).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hl1, beq_self_eq_true l⟩)
  omega

end Papers.arxiv_2403_02198
end
