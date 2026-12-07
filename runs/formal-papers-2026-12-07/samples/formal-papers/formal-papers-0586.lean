public section

namespace Papers.arxiv_2405_12435

open Finset

theorem one_add_lt_T112 {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 8) :
    1 + t < T112 t := by
  rw [T112_def, lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * t)]
  have hsq : Real.sqrt (1 - 2 * t - 3 * t ^ 2) < 1 - t - 2 * t ^ 2 := by
    rw [Real.sqrt_lt' (by nlinarith)]
    have : 0 < 4 * t ^ 3 * (1 + t) := by positivity
    nlinarith
  linarith

end Papers.arxiv_2405_12435
end
