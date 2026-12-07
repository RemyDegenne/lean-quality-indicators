public section

namespace Papers.arxiv_2501_01583

open scoped InnerProductSpace BigOperators

section ThreeAnchorCorners

variable (L U : Fin 3 → ℝ) (n_p : Fin 3 → ℕ) (N : (i : Fin 3) → Fin (n_p i) → ℕ) (tofP : ℝ)

theorem ap1SliceMin_last [NeZero (n_p 0)] {s : Fin (n_p 0)} (hlast : s.val + 1 = n_p 0) :
    ap1SliceMin L U n_p N tofP s = max (L 0)
      ((tofP - (N 0 0 : ℝ) * L 0 - envConstC1 U n_p N) / ∑ k with 0 < k.val, (N 0 k : ℝ)) := by
  rw [ap1SliceMin_def, sum_gt_last_zero hlast, sub_zero]
  refine congrArg (max (L 0)) (congrArg (_ / ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl))
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := k.isLt; omega

end ThreeAnchorCorners
end Papers.arxiv_2501_01583
end
