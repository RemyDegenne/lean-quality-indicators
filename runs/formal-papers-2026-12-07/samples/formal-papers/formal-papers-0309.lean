public section

namespace Papers.arxiv_2412_11508

open TauCeti (qPochhammer qPochhammer_zero qPochhammer_one qPochhammer_succ
  qPochhammer_succ_left qPochhammer_add qPochhammerInf)

theorem C₀_eq_C₁_of_eight_mul_add_two_not_sum_two_sq {n : ℕ} (hn : 0 < n)
    (hsq : ∀ x y : ℕ, 8 * n + 2 ≠ x ^ 2 + y ^ 2) : C₀ n = C₁ n := by
  have hz := C'_eq_zero_of_eight_mul_add_two_not_sum_two_sq hn hsq
  rw [C'_def] at hz
  exact Int.ofNat.inj (sub_eq_zero.mp hz).symm

end Papers.arxiv_2412_11508
end
