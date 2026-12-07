public section

open MeasureTheory Metric Set

open scoped ENNReal

namespace PaperLib.Metric

section FiniteDimensionalCovering

theorem openCoveringNumber_closedBall_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (c : E) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    openCoveringNumber (closedBall c s) r ≤
      (Nat.floor (max 1 (4 * s / r) ^ Module.finrank ℝ E) : ℕ∞) := by
  by_cases hrs : r ≤ 4 * s
  · have hmax : max 1 (4 * s / r) = 4 * s / r := max_eq_right ((one_le_div hr).mpr hrs)
    rw [hmax]
    exact openCoveringNumber_closedBall_le_of_le c hs hr hrs
  · have hsr : s < r := by linarith
    have h1 : 1 ≤ max 1 (4 * s / r) ^ Module.finrank ℝ E := one_le_pow₀ (le_max_left _ _)
    have hfloor : 1 ≤ Nat.floor (max 1 (4 * s / r) ^ Module.finrank ℝ E) :=
      Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ max 1 (4 * s / r) ^ Module.finrank ℝ E by simpa using h1)
    exact (openCoveringNumber_closedBall_le_one_of_lt c hsr).trans
      (by simpa using (Nat.cast_le (α := ℕ∞)).mpr hfloor)

end FiniteDimensionalCovering
end PaperLib.Metric
end
