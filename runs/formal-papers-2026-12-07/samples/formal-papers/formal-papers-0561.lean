public section

namespace Papers.arxiv_2403_05678

section MsbDigitsAndSubwords

lemma subwordCount_replicate_zero_append_of_head_ne_zero {w s : List ℕ} (hw : w ≠ [])
    (hhead : w.head hw ≠ 0) (k : ℕ) :
    subwordCount w (List.replicate k 0 ++ s) = subwordCount w s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, subwordCount_cons, ih]
    have hnot : ¬ (w <+: 0 :: (List.replicate k 0 ++ s)) := by
      rintro ⟨r, hr⟩
      cases w with
      | nil => exact hw rfl
      | cons a t =>
        simp only [List.cons_append, List.cons.injEq] at hr
        exact hhead (by simpa using hr.1)
    simp [hnot]

end MsbDigitsAndSubwords
end Papers.arxiv_2403_05678
end
