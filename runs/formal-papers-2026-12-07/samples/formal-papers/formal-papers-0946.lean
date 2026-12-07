public section

open Cslib.Algorithms.Lean

namespace Papers.arxiv_2402_19107

@[simp]
theorem rahmaniStepBy_ret_length {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (i₀ : ℕ) (h1 : 1 ≤ i₀) (hi : i₀ < a.length) :
    (rahmaniStepBy key a i₀ h1 hi).ret.length = a.length := by
  by_cases hle : key a[i₀ - 1] ≤ key a[i₀]
  · rw [rahmaniStepBy_of_le key a h1 hi hle]; rfl
  · by_cases hfirst : key a[i₀] ≤ key a[0]
    · rw [rahmaniStepBy_of_lt_le_first key a h1 hi hle hfirst]
      simp
    · rw [rahmaniStepBy_of_mid key a h1 hi hle hfirst]
      simp

end Papers.arxiv_2402_19107
end
