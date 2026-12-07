public section

namespace Papers.arxiv_2411_08239

section Set5

theorem eigVecSet5_ne_zero (n : ℕ) (α : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0) (j : Fin n) :
    eigVecSet5 n α C j ≠ 0 := by
  intro h0; have hval := congr_fun h0 ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  rw [eigVecSet5_apply, Pi.zero_apply] at hval
  simp only [Nat.zero_mod, ↓reduceIte, mul_eq_zero, Complex.ofReal_eq_zero] at hval
  exact hval.elim hC (discreteSineMode_zero_ne_zero n j)

end Set5
end Papers.arxiv_2411_08239
end
