public section

open Filter Finset

open scoped BigOperators

namespace PaperLib.Asymptotics

open _root_.Asymptotics (IsGevreySeries isGevreySeries_iff)

theorem isGevreySeries_iff_pow_exp_mul_log {E : Type*} [SeminormedAddCommGroup E]
    {α : ℝ} (hα : 0 ≤ α) {c : ℕ → E} (hc0 : ‖c 0‖ ≤ 1) :
    IsGevreySeries α c ↔
      ∃ C > 0, ∀ n : ℕ, ‖c n‖ ≤ C ^ n * Real.exp (α * (n : ℝ) * Real.log (n : ℝ)) := by
  rw [isGevreySeries_iff_exp_mul_log hα]
  constructor
  · rintro ⟨C₀, _, A, hA, hb⟩
    refine ⟨max 1 C₀ * A, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)) hA, fun n ↦ ?_⟩
    cases n with
    | zero => simpa using hc0
    | succ n =>
      have hC_le : C₀ ≤ (max 1 C₀) ^ (n + 1) :=
        (le_max_right 1 C₀).trans (le_self_pow₀ (le_max_left 1 C₀) (Nat.succ_ne_zero n))
      calc ‖c (n + 1)‖
          ≤ C₀ * A ^ (n + 1) * Real.exp (α * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) :=
            hb (n + 1)
        _ ≤ (max 1 C₀) ^ (n + 1) * A ^ (n + 1) *
              Real.exp (α * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by gcongr
        _ = (max 1 C₀ * A) ^ (n + 1) *
              Real.exp (α * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by rw [mul_pow]
  · rintro ⟨C, hC, hb⟩
    exact ⟨1, zero_lt_one, C, hC, fun n ↦ by simpa using hb n⟩

end PaperLib.Asymptotics
end
