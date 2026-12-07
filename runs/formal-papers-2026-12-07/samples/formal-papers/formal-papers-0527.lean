public section

open scoped BigOperators

open Finset Cslib.BitString Polynomial

namespace Papers.arxiv_2608_19158

lemma cube_expect_sq_le_sq_expect_mul_expect_pow_four {α : Type*} [Fintype α]
    (Y : α → ℝ) (hY : ∀ a, 0 ≤ Y a) :
    (𝔼 a : α, Y a ^ 2) ^ 3 ≤ (𝔼 a : α, Y a) ^ 2 * 𝔼 a : α, Y a ^ 4 := by
  have hcs1 : (𝔼 a : α, Y a ^ 2) ^ 2 ≤ (𝔼 a : α, Y a) * (𝔼 a : α, Y a ^ 3) := by
    have h := Real.expect_mul_le_sqrt_mul_sqrt (Finset.univ : Finset α)
      (fun a ↦ Real.sqrt (Y a)) (fun a ↦ Y a * Real.sqrt (Y a))
    have hmul : ∀ a : α, Real.sqrt (Y a) * (Y a * Real.sqrt (Y a)) = Y a ^ 2 := fun a ↦ by
      have hs : Real.sqrt (Y a) * Real.sqrt (Y a) = Y a := Real.mul_self_sqrt (hY a)
      nlinarith
    have hsq1 : ∀ a : α, Real.sqrt (Y a) ^ 2 = Y a := fun a ↦ Real.sq_sqrt (hY a)
    have hsq2 : ∀ a : α, (Y a * Real.sqrt (Y a)) ^ 2 = Y a ^ 3 := fun a ↦ by
      rw [mul_pow, Real.sq_sqrt (hY a)]; ring
    simp_rw [hmul, hsq1, hsq2] at h
    have hnn : 0 ≤ 𝔼 a : α, Y a ^ 2 := Finset.expect_nonneg fun a _ ↦ sq_nonneg _
    have hsq := mul_le_mul h h hnn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [← sq, mul_mul_mul_comm, Real.mul_self_sqrt (Finset.expect_nonneg fun a _ ↦ hY a),
      Real.mul_self_sqrt (Finset.expect_nonneg fun a _ ↦ pow_nonneg (hY a) 3)] at hsq
    exact hsq
  have hcs2 : (𝔼 a : α, Y a ^ 3) ^ 2 ≤ (𝔼 a : α, Y a ^ 2) * (𝔼 a : α, Y a ^ 4) := by
    have h := Real.expect_mul_le_sqrt_mul_sqrt (Finset.univ : Finset α)
      (fun a ↦ Y a) (fun a ↦ Y a ^ 2)
    have hmul : ∀ a : α, Y a * Y a ^ 2 = Y a ^ 3 := fun a ↦ by ring
    have hsq2 : ∀ a : α, (Y a ^ 2) ^ 2 = Y a ^ 4 := fun a ↦ by ring
    simp_rw [hmul, hsq2] at h
    have hnn : 0 ≤ 𝔼 a : α, Y a ^ 3 := Finset.expect_nonneg fun a _ ↦ pow_nonneg (hY a) 3
    have hsq := mul_le_mul h h hnn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [← sq, mul_mul_mul_comm,
      Real.mul_self_sqrt (Finset.expect_nonneg fun a _ ↦ sq_nonneg _),
      Real.mul_self_sqrt (Finset.expect_nonneg fun a _ ↦ pow_nonneg (hY a) 4)] at hsq
    exact hsq
  set E1 := 𝔼 a : α, Y a
  set E2 := 𝔼 a : α, Y a ^ 2
  set E3 := 𝔼 a : α, Y a ^ 3
  set E4 := 𝔼 a : α, Y a ^ 4
  have hE1 : 0 ≤ E1 := Finset.expect_nonneg fun a _ ↦ hY a
  have hE2 : 0 ≤ E2 := Finset.expect_nonneg fun a _ ↦ sq_nonneg _
  have hE3 : 0 ≤ E3 := Finset.expect_nonneg fun a _ ↦ pow_nonneg (hY a) 3
  have hE4 : 0 ≤ E4 := Finset.expect_nonneg fun a _ ↦ pow_nonneg (hY a) 4
  by_cases hE2_zero : E2 = 0
  · rw [hE2_zero, zero_pow (by norm_num)]; positivity
  · have hE2_pos : 0 < E2 := lt_of_le_of_ne hE2 (Ne.symm hE2_zero)
    have h4 : E2 ^ 4 ≤ E1 ^ 2 * (E2 * E4) := by
      calc E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
        _ ≤ (E1 * E3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = E1 ^ 2 * E3 ^ 2 := mul_pow _ _ _
        _ ≤ E1 ^ 2 * (E2 * E4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    nlinarith

end Papers.arxiv_2608_19158
end
