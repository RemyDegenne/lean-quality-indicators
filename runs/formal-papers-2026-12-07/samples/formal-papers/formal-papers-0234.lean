open scoped BigOperators

open MeasureTheory Polynomial

namespace Papers.arxiv_2406_03972

section Truncation

public theorem jacobiAnger_truncation_bound {τ δ : ℝ} {R : ℕ}
    (hδ0 : 0 < δ) (hR1 : 1 ≤ R)
    (hR_ge : (Real.exp 1 / 2) * |τ| + Real.log (2 * simConst / δ) ≤ (R : ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) -
      ((((jacobiAngerEven R τ).eval x : ℝ) : ℂ) -
        Complex.I * (((jacobiAngerOdd R τ).eval x : ℝ) : ℂ))‖ ≤
      δ / (4 * (Real.exp 1 - 1)) := by
  let θ : ℝ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos, jacobiAnger_expansion τ θ, jacobiAnger_partial_sum R τ (Real.cos θ)]
  let f : ℕ → ℂ := fun k =>
    (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) *
      (((Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (Real.cos θ) : ℝ) : ℂ)
  have hf_norm : ∀ k : ℕ, ‖f k‖ ≤ |besselJ (k + 1) τ| := fun k => by
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Polynomial.Chebyshev.T_real_cos]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hf_sum : Summable f := Summable.of_norm_bounded (summable_besselJ_norm τ) hf_norm
  have hdiff : ((besselJ 0 τ : ℂ) + 2 * ∑' k : ℕ, f k) -
      ((besselJ 0 τ : ℂ) + 2 * ∑ k ∈ Finset.range R, f k) =
      2 * ∑' j : ℕ, f (j + R) := by
    have hsplit := hf_sum.sum_add_tsum_nat_add R
    linear_combination 2 * hsplit.symm
  rw [hdiff, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
  -- Bound each tail term `2 * ‖f (j + R)‖ ≤ (δ / 4) * e^{-1} * (e^{-1})^j`
  have hterm_le : ∀ j : ℕ,
      2 * ‖f (j + R)‖ ≤ (δ / 4) * Real.exp (-1) * (Real.exp (-1)) ^ j := fun j => by
    let k : ℕ := j + R + 1
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hJ := abs_besselJ_le k τ
    have hst := stirling_factorial_bound hk1
    have hst_pos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (1 / 13) *
        ((k : ℝ) / Real.exp 1) ^ k := by positivity
    have hJ_st : |besselJ k τ| ≤
        (simConst / 4) * ((Real.exp 1 / 2) * |τ| / (k : ℝ)) ^ k := by
      have hdiv : (|τ| / 2) ^ k / (k.factorial : ℝ) ≤
          (|τ| / 2) ^ k / (Real.sqrt (2 * Real.pi) * Real.exp (1 / 13) *
            ((k : ℝ) / Real.exp 1) ^ k) :=
        div_le_div_of_nonneg_left (by positivity) hst_pos hst
      refine hJ.trans (hdiv.trans_eq ?_)
      unfold simConst
      rw [div_pow, div_pow, div_pow, mul_pow, div_pow]
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hsp_ne : Real.sqrt (2 * Real.pi) * Real.exp (1 / 13) ≠ 0 := by positivity
      field_simp [he_ne, hk_ne, hsp_ne]
    -- `(x / k)^k ≤ exp(-(k - x))` for `x = (e / 2) * |τ| ≤ k`
    set y : ℝ := (Real.exp 1 / 2) * |τ|
    have hy_nn : 0 ≤ y := by positivity
    have hratio_le : y / (k : ℝ) ≤ Real.exp (-(((k : ℝ) - y) / (k : ℝ))) := by
      have h1 := Real.add_one_le_exp (-(((k : ℝ) - y) / (k : ℝ)))
      have h2 : -(((k : ℝ) - y) / (k : ℝ)) + 1 = y / (k : ℝ) := by
        field_simp [hk_pos.ne']; ring
      linarith
    have hpow_le : (y / (k : ℝ)) ^ k ≤ Real.exp (-((k : ℝ) - y)) := by
      calc
        (y / (k : ℝ)) ^ k ≤ (Real.exp (-(((k : ℝ) - y) / (k : ℝ)))) ^ k :=
          pow_le_pow_left₀ (by positivity) hratio_le k
        _ = Real.exp ((k : ℝ) * (-(((k : ℝ) - y) / (k : ℝ)))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (-((k : ℝ) - y)) := by congr 1; field_simp [hk_pos.ne']
    have hky : Real.log (2 * simConst / δ) + (j : ℝ) + 1 ≤ (k : ℝ) - y := by
      have hk_cast : (k : ℝ) = (j : ℝ) + (R : ℝ) + 1 := by dsimp only [k]; push_cast; ring
      linarith
    have hexp_le : Real.exp (-((k : ℝ) - y)) ≤
        (δ / (2 * simConst)) * Real.exp (-1) * (Real.exp (-1)) ^ j := by
      have hc_pos : 0 < simConst := lt_trans zero_lt_one simConst_gt_one
      calc
        Real.exp (-((k : ℝ) - y))
            ≤ Real.exp (-(Real.log (2 * simConst / δ) + (j : ℝ) + 1)) :=
              Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-Real.log (2 * simConst / δ)) * Real.exp (-1) *
              Real.exp ((j : ℝ) * (-1)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ = (δ / (2 * simConst)) * Real.exp (-1) * (Real.exp (-1)) ^ j := by
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, Real.exp_nat_mul]
    have hc_pos : 0 < simConst := lt_trans zero_lt_one simConst_gt_one
    calc
      2 * ‖f (j + R)‖ ≤ 2 * |besselJ k τ| :=
        mul_le_mul_of_nonneg_left (hf_norm (j + R)) zero_le_two
      _ ≤ 2 * ((simConst / 4) * (y / (k : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left hJ_st zero_le_two
      _ ≤ 2 * ((simConst / 4) * Real.exp (-((k : ℝ) - y))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow_le (by positivity)) zero_le_two
      _ ≤ 2 * ((simConst / 4) * ((δ / (2 * simConst)) * Real.exp (-1) * (Real.exp (-1)) ^ j)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_le (by positivity)) zero_le_two
      _ = (δ / 4) * Real.exp (-1) * (Real.exp (-1)) ^ j := by
        field_simp [hc_pos.ne']
  have hgeom_sum : Summable fun j : ℕ => (δ / 4) * Real.exp (-1) * (Real.exp (-1)) ^ j := by
    have hr : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _
  have htail_norm_sum : Summable fun j : ℕ => ‖f (j + R)‖ :=
    (summable_nat_add_iff R).mpr hf_sum.norm
  calc
    2 * ‖∑' j : ℕ, f (j + R)‖
        ≤ 2 * ∑' j : ℕ, ‖f (j + R)‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm htail_norm_sum) zero_le_two
    _ = ∑' j : ℕ, 2 * ‖f (j + R)‖ := tsum_mul_left.symm
    _ ≤ ∑' j : ℕ, (δ / 4) * Real.exp (-1) * (Real.exp (-1)) ^ j :=
          Summable.tsum_le_tsum hterm_le (htail_norm_sum.mul_left 2) hgeom_sum
    _ = (δ / 4) * Real.exp (-1) * (1 - Real.exp (-1))⁻¹ := by
          rw [tsum_mul_left,
            tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))]
    _ = δ / (4 * (Real.exp 1 - 1)) := by
          have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
          have h1 : 1 - Real.exp (-1) ≠ 0 := by
            have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0); linarith
          rw [Real.exp_neg]
          field_simp [(Real.exp_pos 1).ne', sub_ne_zero.mpr he1.ne', h1]

end Truncation
end Papers.arxiv_2406_03972
