@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2503_22258

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

section LipschitzGradWitness

theorem lipschitzWith_gradient_witnessLipschitzGradG {d : ℕ} :
    LipschitzWith 41 (gradient (witnessLipschitzGradG (d := d))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, (hasGradientAt_witnessLipschitzGradG x).gradient,
    (hasGradientAt_witnessLipschitzGradG y).gradient]
  let a : ℝ := 1 + ‖x‖ ^ 2
  let b : ℝ := 1 + ‖y‖ ^ 2
  have ha1 : 1 ≤ a := by dsimp [a]; linarith [sq_nonneg ‖x‖]
  have hb1 : 1 ≤ b := by dsimp [b]; linarith [sq_nonneg ‖y‖]
  let k : Euc(d) → Euc(d) := fun w ↦ (8 / (1 + ‖w‖ ^ 2) ^ 2) • w
  have hrew : (1 - 8 / a ^ 2) • x - (1 - 8 / b ^ 2) • y = (x - y) - (k x - k y) := by
    dsimp [k, a, b]; module
  have hksplit : k x - k y = (8 / a ^ 2) • (x - y) + (8 / a ^ 2 - 8 / b ^ 2) • y := by
    dsimp [k, a, b]; module
  have h1 : ‖(8 / a ^ 2) • (x - y)‖ ≤ 8 * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have ha_sq : 1 ≤ a ^ 2 := by nlinarith
    have hdiv : 8 / a ^ 2 ≤ 8 := div_le_self (by norm_num) ha_sq
    exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  have h2 : ‖(8 / a ^ 2 - 8 / b ^ 2) • y‖ ≤ 32 * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff : 8 / a ^ 2 - 8 / b ^ 2 =
        8 * (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) * (a + b) / (a ^ 2 * b ^ 2) := by
      dsimp [a, b]; field_simp; ring
    have habs_diff : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
    have hx_le_a : ‖x‖ ≤ a := by dsimp [a]; nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
    have hy_le_b : ‖y‖ ≤ b := by dsimp [b]; nlinarith [sq_nonneg (‖y‖ - 1 / 2)]
    have hy2_le_b : ‖y‖ ^ 2 ≤ b := by dsimp [b]; linarith
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have hb2 : 1 ≤ b ^ 2 := by nlinarith
    have ha2b : a ^ 2 * b ≤ a ^ 2 * b ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg a)
    have hab2 : a * b ^ 2 ≤ a ^ 2 * b ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg b)
    have hba2 : b ^ 2 ≤ a ^ 2 * b ^ 2 := by nlinarith [sq_nonneg b]
    have hba : a * b ≤ a ^ 2 * b ^ 2 := by nlinarith [mul_le_mul ha1 hb1 zero_le_one (by linarith)]
    have hnum : (‖y‖ + ‖x‖) * (a + b) * ‖y‖ ≤ 4 * (a ^ 2 * b ^ 2) := by
      have ht1 : ‖y‖ ^ 2 * a ≤ a ^ 2 * b ^ 2 :=
        (mul_le_mul_of_nonneg_right hy2_le_b (by linarith)).trans (by linarith [hba])
      have ht2 : ‖y‖ ^ 2 * b ≤ a ^ 2 * b ^ 2 :=
        (mul_le_mul_of_nonneg_right hy2_le_b (by linarith)).trans (by linarith [hba2])
      have hxy_le : ‖x‖ * ‖y‖ ≤ a * b :=
        mul_le_mul hx_le_a hy_le_b (norm_nonneg _) (by linarith)
      have ht3 : ‖x‖ * ‖y‖ * a ≤ a ^ 2 * b ^ 2 :=
        (mul_le_mul_of_nonneg_right hxy_le (by linarith)).trans (by linarith [ha2b])
      have ht4 : ‖x‖ * ‖y‖ * b ≤ a ^ 2 * b ^ 2 :=
        (mul_le_mul_of_nonneg_right hxy_le (by linarith)).trans (by linarith [hab2])
      nlinarith
    have hden_pos : 0 < a ^ 2 * b ^ 2 := by positivity
    rw [hdiff, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity : 0 ≤ ‖y‖ + ‖x‖),
      abs_of_nonneg (by positivity : 0 ≤ a + b)]
    calc 8 * |‖y‖ - ‖x‖| * (‖y‖ + ‖x‖) * (a + b) / (a ^ 2 * b ^ 2) * ‖y‖
        = 8 * |‖y‖ - ‖x‖| * ((‖y‖ + ‖x‖) * (a + b) * ‖y‖) / (a ^ 2 * b ^ 2) := by ring
      _ ≤ 8 * ‖x - y‖ * (4 * (a ^ 2 * b ^ 2)) / (a ^ 2 * b ^ 2) := by gcongr
      _ = 32 * ‖x - y‖ := by field_simp; ring
  have hk_bd : ‖k x - k y‖ ≤ 40 * ‖x - y‖ := by
    rw [hksplit]
    exact (norm_add_le _ _).trans (by linarith)
  rw [hrew]
  calc ‖(x - y) - (k x - k y)‖ ≤ ‖x - y‖ + ‖k x - k y‖ := norm_sub_le _ _
    _ ≤ ‖x - y‖ + 40 * ‖x - y‖ := add_le_add le_rfl hk_bd
    _ = 41 * ‖x - y‖ := by ring

end LipschitzGradWitness
end Papers.arxiv_2503_22258
end
end
