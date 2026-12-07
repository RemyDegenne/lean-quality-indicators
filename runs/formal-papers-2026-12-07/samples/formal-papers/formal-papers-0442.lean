@[expose] public section

noncomputable section

open AddChar ZMod

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2410_12387

namespace ZMod

section FewZeros

theorem exists_int_of_fourier_phiH0IntSet_eq_zero {p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r)
    {ξ : ℝ}
    (hsum : ∑ h ∈ phiH0IntSet p q r,
      Complex.exp (-(2 * Real.pi * Complex.I) *
        ((h : ℝ) * (ξ / ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℝ)))) = 0) :
    ∃ k : ℤ, ξ = (k : ℝ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [phiH0IntSet_def, Finset.sum_image (phiInt_injOn hcop_pq hcop_pr hcop_qr)] at hsum
  have hterm : ∀ (a b c : ℕ),
      Complex.exp (-(2 * Real.pi * Complex.I) *
        ((((q ^ 2 * r ^ 2 * a + p ^ 2 * r ^ 2 * b + p ^ 2 * q ^ 2 * c : ℕ) : ℤ) : ℝ) *
          (ξ / ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℝ)))) =
        Complex.exp (-(2 * Real.pi * Complex.I) * ((a : ℝ) * (ξ / (p ^ 2 : ℝ)))) *
          (Complex.exp (-(2 * Real.pi * Complex.I) * ((b : ℝ) * (ξ / (q ^ 2 : ℝ)))) *
            Complex.exp (-(2 * Real.pi * Complex.I) * ((c : ℝ) * (ξ / (r ^ 2 : ℝ))))) :=
      fun a b c ↦ by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
        push_cast; field_simp [hp0, hq0, hr0]; ring
  simp_rw [Finset.sum_product, hterm, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  rw [mul_eq_zero, mul_eq_zero] at hsum
  rcases hsum with h1 | h2 | h3
  · exact int_of_geom_sum_exp_eq_zero (NeZero.ne p) h1
  · exact int_of_geom_sum_exp_eq_zero (NeZero.ne q) h2
  · exact int_of_geom_sum_exp_eq_zero (NeZero.ne r) h3

end FewZeros
end ZMod
end Papers.arxiv_2410_12387
end
end
