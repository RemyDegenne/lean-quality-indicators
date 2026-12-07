public section

namespace Papers.arxiv_2402_15787

open Set

theorem hasSum_primTriangleVecSum_fst (t : ℕ) (α : ℝ) :
    HasSum (fun k : ℕ ↦ (primTriangleVecSum α ((t : ℝ) / ((k + 1 : ℕ) : ℝ))).1)
      (triangleVecSum t α).1 := by
  rw [congrArg Prod.fst (triangleVecSum_eq_sum_primTriangleVecSum t α)]
  refine hasSum_Icc_of_gt_zero t fun m hm ↦ ?_
  have hlt : (t : ℝ) / (m : ℝ) < 1 :=
    (div_lt_one (by exact_mod_cast (Nat.zero_le t).trans_lt hm)).mpr (by exact_mod_cast hm)
  rw [primTriangleVecSum_of_lt_one α hlt]

end Papers.arxiv_2402_15787
end
