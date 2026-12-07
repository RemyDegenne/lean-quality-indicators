public section

namespace PaperLib.Statistics

@[simp] theorem ubcsCodelength_initState (M K : ℕ) :
    ubcsCodelength K (ubcsInitState M) = (M : ℤ) := by
  have hlog : Real.logb 2 ((2 : ℝ) ^ M) = (M : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  simp [ubcsCodelength, hlog]

end PaperLib.Statistics
end
