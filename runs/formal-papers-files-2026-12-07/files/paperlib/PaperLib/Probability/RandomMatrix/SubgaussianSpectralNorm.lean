module

public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Sub-Gaussian $\psi_2$-Orlicz Norms and Rectangular Matrix Operator-Norm Tails

Non-asymptotic bridges between the exponential-square Orlicz norm (`ProbabilityTheory.orliczPsiNorm`
at exponent $2$), centered sub-Gaussian moment-generating functions
(`ProbabilityTheory.HasSubgaussianMGF`), volumetric Euclidean $1/4$-nets, and Gaussian tail
bounds for the Euclidean $\ell^2 \to \ell^2$ operator norm of rectangular random matrices with
independent entries:

1. **Bounded random variables in $L^{\psi_2}$**: almost-everywhere norm-bounded random variables
   $\|X\| \le M$ belong to `MeasureTheory.MemOrlicz (ProbabilityTheory.expPowerYoung 2)` and satisfy
   `ProbabilityTheory.orliczPsiNorm 2 X P ≤ M / √(log 2) ≤ M / log 2`, with equality on constant
   random variables.
2. **Centered $\psi_2$-Orlicz to sub-Gaussian MGF**: any centered real random variable $X \in
   L^{\psi_2}(P)$ with $\|X\|_{\psi_2, P} \le K$ ($K \ge 0$) satisfies
   `ProbabilityTheory.HasSubgaussianMGF` with variance proxy $8 K^2$.
3. **Volumetric $1/4$-nets and rectangular sub-Gaussian spectral norm tails**: the closed unit ball
   of `EuclideanSpace ℝ ι` admits a $1/4$-net of size at most $9^{|\iota|}$, bilinear net bounds
   control `‖M‖` within factor $2$, and independent sub-Gaussian matrix entries satisfy
   $P(\|A\|_{2 \to 2} > 6 \sqrt{v}(\sqrt{|\iota|} + \sqrt{|\kappa|} + t)) \le 2 \exp(-t^2)$ and
   $P(\|A\|_{2 \to 2} > 18 K(\sqrt{|\iota|} + \sqrt{|\kappa|} + t)) \le 2 \exp(-t^2)$ for $t \ge 0$.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018),
  Proposition 2.5.2 and Theorem 4.4.5.

## Main declarations

* `ProbabilityTheory.eLuxemburgNorm_expPowerYoung_two_le_div_sqrt_log_two`,
  `ProbabilityTheory.memOrlicz_expPowerYoung_two_of_ae_norm_le`,
  `ProbabilityTheory.orliczPsiNorm_two_le_div_sqrt_log_two`,
  `ProbabilityTheory.orliczPsiNorm_two_le_div_log_two`,
  `ProbabilityTheory.orliczPsiNorm_two_const`.
* `ProbabilityTheory.hasSubgaussianMGF_of_memOrlicz_expPowerYoung_two`,
  `ProbabilityTheory.hasSubgaussianMGF_of_orliczPsiNorm_two`.
* `ProbabilityTheory.exists_quarter_net_closedBall_euclideanSpace`,
  `ProbabilityTheory.l2_opNorm_le_two_mul_of_quarter_net`,
  `ProbabilityTheory.measureReal_l2_opNorm_gt_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.measureReal_l2_opNorm_gt_le_of_orliczPsiNorm_two_le`,
  `ProbabilityTheory.measureReal_l2_opNorm_gt_le_of_ae_abs_le`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-! ### 1. Bounded Random Variables in $L^{\psi_2}$ -/

section BoundedPsiTwo

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E] {P : Measure Ω}

/-- An almost-everywhere bounded measurable random variable on a probability space has extended
$\psi_2$-Luxemburg norm at most $M / \sqrt{\log 2}$. -/
theorem eLuxemburgNorm_expPowerYoung_two_le_div_sqrt_log_two [IsProbabilityMeasure P]
    {X : Ω → E} {M : ℝ} (hX : AEStronglyMeasurable X P) (hM : 0 ≤ M)
    (hbdd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X P ≤
      ENNReal.ofReal (M / Real.sqrt (Real.log 2)) := by
  have hyoung := isYoungFunction_expPowerYoung (p := 2) (by norm_num)
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hae0 : ∀ᵐ ω ∂P, ‖X ω‖ = 0 := hbdd.mono fun _ hω ↦ le_antisymm hω (norm_nonneg _)
    rw [(MeasureTheory.eLuxemburgNorm_eq_zero_iff hyoung hX).2 hae0, zero_div, ENNReal.ofReal_zero]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsqrt : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 hlog2
    set cr : ℝ := M / Real.sqrt (Real.log 2)
    have hcr : 0 < cr := div_pos hM_pos hsqrt
    set c : ℝ≥0 := Real.toNNReal cr
    have hc_coe : (c : ℝ) = cr := Real.coe_toNNReal cr hcr.le
    have hc_pos : 0 < c := Real.toNNReal_pos.2 hcr
    rw [← hc_coe, ENNReal.ofReal_coe_nnreal,
      MeasureTheory.eLuxemburgNorm_le_coe_iff hyoung hX hc_pos]
    have hae_le : ∀ᵐ ω ∂P, expPowerYoung 2 (‖X ω‖₊ / c) ≤ 1 := hbdd.mono fun ω hω ↦ by
      rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, hc_coe, Real.rpow_two]
      have hdiv : ‖X ω‖ / cr ≤ Real.sqrt (Real.log 2) := by
        calc ‖X ω‖ / cr ≤ M / cr := div_le_div_of_nonneg_right hω hcr.le
          _ = Real.sqrt (Real.log 2) := by
            dsimp only [cr]; field_simp [hM_pos.ne', hsqrt.ne']
      have hsq : (‖X ω‖ / cr) ^ 2 ≤ Real.log 2 := by
        calc (‖X ω‖ / cr) ^ 2 ≤ (Real.sqrt (Real.log 2)) ^ 2 :=
              pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hcr.le) hdiv 2
          _ = Real.log 2 := Real.sq_sqrt hlog2.le
      have hexp : Real.exp ((‖X ω‖ / cr) ^ 2) - 1 ≤ 1 := by
        linarith [Real.exp_le_exp.2 hsq, Real.exp_log (zero_lt_two : (0 : ℝ) < 2)]
      exact (ENNReal.ofReal_le_ofReal hexp).trans_eq ENNReal.ofReal_one
    exact (lintegral_mono_ae hae_le).trans_eq (by simp)

/-- Every almost-everywhere bounded measurable random variable on a probability space belongs to
the exponential-square Orlicz space $L^{\psi_2}(P)$. -/
theorem memOrlicz_expPowerYoung_two_of_ae_norm_le [IsProbabilityMeasure P]
    {X : Ω → E} {M : ℝ} (hX : AEStronglyMeasurable X P) (hM : 0 ≤ M)
    (hbdd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M) :
    MeasureTheory.MemOrlicz (expPowerYoung 2) X P :=
  MeasureTheory.memOrlicz_iff.2
    ⟨hX, (eLuxemburgNorm_expPowerYoung_two_le_div_sqrt_log_two hX hM hbdd).trans_lt
      ENNReal.ofReal_lt_top⟩

/-- Sharp $\psi_2$-Orlicz norm bound $\|X\|_{\psi_2, P} \le M / \sqrt{\log 2}$ for an
almost-everywhere bounded measurable random variable $\|X\| \le M$ ($M \ge 0$). -/
theorem orliczPsiNorm_two_le_div_sqrt_log_two [IsProbabilityMeasure P]
    {X : Ω → E} {M : ℝ} (hX : AEStronglyMeasurable X P) (hM : 0 ≤ M)
    (hbdd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M) :
    orliczPsiNorm 2 X P ≤ M / Real.sqrt (Real.log 2) := by
  rw [orliczPsiNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLuxemburgNorm_expPowerYoung_two_le_div_sqrt_log_two hX hM hbdd)).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg hM (Real.sqrt_nonneg _)))

/-- Rationalized-denominator $\psi_2$-Orlicz norm bound $\|X\|_{\psi_2, P} \le M / \log 2$ for an
almost-everywhere bounded measurable random variable $\|X\| \le M$ ($M \ge 0$). -/
theorem orliczPsiNorm_two_le_div_log_two [IsProbabilityMeasure P]
    {X : Ω → E} {M : ℝ} (hX : AEStronglyMeasurable X P) (hM : 0 ≤ M)
    (hbdd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M) :
    orliczPsiNorm 2 X P ≤ M / Real.log 2 := by
  refine (orliczPsiNorm_two_le_div_sqrt_log_two hX hM hbdd).trans ?_
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_lt_one : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hsqrt_le : Real.log 2 ≤ Real.sqrt (Real.log 2) := by
    calc Real.log 2 = Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) :=
          (Real.mul_self_sqrt hlog_pos.le).symm
      _ ≤ 1 * Real.sqrt (Real.log 2) :=
          mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hlog_lt_one).trans_eq Real.sqrt_one)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt (Real.log 2) := one_mul _
  exact div_le_div_of_nonneg_left hM hlog_pos hsqrt_le

/-- Exact $\psi_2$-Orlicz norm of a constant random variable on a probability space:
$\|a\|_{\psi_2, P} = \|a\| / \sqrt{\log 2}$. -/
@[simp]
theorem orliczPsiNorm_two_const [IsProbabilityMeasure P] (a : E) :
    orliczPsiNorm 2 (fun _ : Ω ↦ a) P = ‖a‖ / Real.sqrt (Real.log 2) := by
  refine le_antisymm
    (orliczPsiNorm_two_le_div_sqrt_log_two aestronglyMeasurable_const (norm_nonneg a)
      (ae_of_all P fun _ ↦ le_rfl)) ?_
  rcases (norm_nonneg a).eq_or_lt with ha0 | ha_pos
  · rw [← ha0, zero_div]; exact orliczPsiNorm_nonneg 2 _ P
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsqrt : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 hlog2
    rw [orliczPsiNorm_eq_sInf]
    have hne : {c : ℝ | 0 < c ∧
        ∫⁻ _ : Ω, ENNReal.ofReal (Real.exp ((‖a‖ / c) ^ (2 : ℝ)) - 1) ∂P ≤ 1}.Nonempty := by
      refine ⟨‖a‖ / Real.sqrt (Real.log 2), div_pos ha_pos hsqrt, ?_⟩
      have hdiv : ‖a‖ / (‖a‖ / Real.sqrt (Real.log 2)) = Real.sqrt (Real.log 2) := by
        field_simp [ha_pos.ne', hsqrt.ne']
      rw [hdiv, Real.rpow_two, Real.sq_sqrt hlog2.le, Real.exp_log zero_lt_two]
      norm_num
    refine le_csInf hne fun c ⟨hc_pos, hint⟩ ↦ ?_
    simp only [lintegral_const, measure_univ, mul_one, Real.rpow_two] at hint
    have hexp_le : Real.exp ((‖a‖ / c) ^ 2) - 1 ≤ 1 := by
      rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one]
      simpa using hint
    have hsq_le : (‖a‖ / c) ^ 2 ≤ Real.log 2 := by
      rw [← Real.exp_le_exp, Real.exp_log zero_lt_two]; linarith
    have hdiv_le : ‖a‖ / c ≤ Real.sqrt (Real.log 2) := by
      simpa [Real.sqrt_sq (div_nonneg ha_pos.le hc_pos.le)] using Real.sqrt_le_sqrt hsq_le
    rwa [div_le_iff₀ hsqrt, mul_comm, ← div_le_iff₀ hc_pos]

end BoundedPsiTwo

/-! ### 2. Centered $\psi_2$-Orlicz Random Variables Have Sub-Gaussian MGF -/

section PsiTwoToMGF

private lemma exp_le_one_add_add_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp |u| := by
  rcases le_or_gt u 0 with hu | hu
  · set x : ℝ := -u
    have hx : 0 ≤ x := neg_nonneg.2 hu
    have hquad := Real.quadratic_le_exp_of_nonneg hx
    have hpos : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (1 - x)]
    have hmul : 1 ≤ (1 - x + x ^ 2 / 2) * Real.exp x := by
      have hx4 : 0 ≤ x ^ 4 / 4 := div_nonneg (pow_nonneg hx 4) (by norm_num)
      calc (1 : ℝ) ≤ 1 + x ^ 4 / 4 := by linarith
        _ = (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by ring
        _ ≤ (1 - x + x ^ 2 / 2) * Real.exp x := mul_le_mul_of_nonneg_left hquad hpos
    have hexp_u : Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg u)
      rw [one_mul, mul_assoc, ← Real.exp_add] at h1
      have hxu : x + u = 0 := neg_add_cancel u
      rw [hxu, Real.exp_zero, mul_one] at h1
      nlinarith [show x = -u from rfl]
    have h1le : (1 : ℝ) ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    nlinarith [sq_nonneg u, mul_le_mul_of_nonneg_left h1le (sq_nonneg u)]
  · rw [abs_of_pos hu]
    rcases le_or_gt 1 u with hu1 | hu1
    · have hnonpos : Real.exp u * (1 - u ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg u) (by nlinarith)
      nlinarith
    · have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have h2 : Real.exp u * (1 - u) ≤ 1 := by
        calc Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg u)
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 1 + u)
      nlinarith

private lemma sq_mul_exp_half_le_four_mul_exp_sq_sub_one {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 * Real.exp (y / 2) ≤ 4 * (Real.exp (y ^ 2) - 1) := by
  rcases le_or_gt y 1 with hy1 | hy1
  · have hexp_half : Real.exp (y / 2) ≤ 2 := by
      have hle : Real.exp (y / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
      have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
        rw [sq, ← Real.exp_add, add_halves]
        linarith [Real.exp_one_lt_d9]
      exact hle.trans ((pow_le_pow_iff_left₀ (Real.exp_nonneg _) zero_le_two two_ne_zero).1 hsq)
    have hsq_le : y ^ 2 ≤ Real.exp (y ^ 2) - 1 := by linarith [Real.add_one_le_exp (y ^ 2)]
    have hexp_nn : 0 ≤ Real.exp (y ^ 2) - 1 := by linarith [sq_nonneg y]
    nlinarith [mul_le_mul hsq_le hexp_half (Real.exp_nonneg _) hexp_nn]
  · have hy_half : y / 2 ≤ y ^ 2 / 2 := by nlinarith
    have hy_sq : y ^ 2 ≤ 2 * Real.exp (y ^ 2 / 2) := by linarith [Real.add_one_le_exp (y ^ 2 / 2)]
    have hprod : y ^ 2 * Real.exp (y / 2) ≤ 2 * Real.exp (y ^ 2) := by
      calc y ^ 2 * Real.exp (y / 2)
          ≤ (2 * Real.exp (y ^ 2 / 2)) * Real.exp (y ^ 2 / 2) :=
            mul_le_mul hy_sq (Real.exp_le_exp.2 hy_half) (Real.exp_nonneg _) (by positivity)
        _ = 2 * Real.exp (y ^ 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hexp_ge_two : 2 ≤ Real.exp (y ^ 2) := by
      have h1 : 1 ≤ y ^ 2 := by nlinarith
      linarith [Real.exp_one_gt_d9, Real.exp_le_exp.2 h1]
    linarith

/-- Any centered real-valued random variable $X \in L^{\psi_2}(P)$ on a probability space with
$\|X\|_{\psi_2, P} \le K$ ($K \ge 0$) has a sub-Gaussian moment-generating function with variance
proxy $8 K^2$. -/
theorem hasSubgaussianMGF_of_memOrlicz_expPowerYoung_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ}
    (hmem : MeasureTheory.MemOrlicz (expPowerYoung 2) X P) (hmean : ∫ ω, X ω ∂P = 0)
    (hK0 : 0 ≤ K) (hK : orliczPsiNorm 2 X P ≤ K) :
    HasSubgaussianMGF X ⟨8 * K ^ 2, by positivity⟩ P := by
  have hX_meas : AEStronglyMeasurable X P := hmem.aestronglyMeasurable
  have hyoung := isYoungFunction_expPowerYoung (p := 2) (by norm_num)
  rcases hK0.eq_or_lt with rfl | hK_pos
  · have hpsi0 : orliczPsiNorm 2 X P = 0 := le_antisymm hK (orliczPsiNorm_nonneg 2 X P)
    have helux0 : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X P = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 hpsi0 |>.resolve_right hmem.eLuxemburgNorm_lt_top.ne
    have hae0 : X =ᵐ[P] 0 :=
      (MeasureTheory.eLuxemburgNorm_eq_zero_iff_ae_eq_zero hyoung hX_meas).1 helux0
    have hzero : HasSubgaussianMGF X 0 P := HasSubgaussianMGF.zero.congr hae0.symm
    have h0eq : (⟨8 * (0 : ℝ) ^ 2, by positivity⟩ : ℝ≥0) = 0 := by ext; simp
    rwa [h0eq]
  · set c : ℝ≥0 := ⟨K, hK0⟩
    have hc_pos : 0 < c := hK_pos
    have helux_le : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X P ≤ (c : ℝ≥0∞) := by
      rw [← ENNReal.toReal_le_toReal hmem.eLuxemburgNorm_lt_top.ne ENNReal.coe_ne_top]
      exact hK
    have hmod_le := (MeasureTheory.eLuxemburgNorm_le_coe_iff hyoung hX_meas hc_pos).1 helux_le
    let φ : Ω → ℝ := fun ω ↦ Real.exp ((X ω / K) ^ 2) - 1
    have hφ_nn : ∀ ω, 0 ≤ φ ω := fun ω ↦ sub_nonneg.2 (Real.one_le_exp (sq_nonneg _))
    have hφ_meas : AEStronglyMeasurable φ P :=
      ((Real.continuous_exp.comp ((continuous_id.div_const K).pow 2)).sub
        continuous_const).comp_aestronglyMeasurable hX_meas
    have hφ_eq : ∀ ω, ENNReal.ofReal (φ ω) = expPowerYoung 2 (‖X ω‖₊ / c) := fun ω ↦ by
      rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
        show (c : ℝ) = K from rfl, Real.rpow_two]
      dsimp only [φ]
      rw [div_pow, div_pow, sq_abs]
    have hφ_lint : ∫⁻ ω, ENNReal.ofReal (φ ω) ∂P ≤ 1 := by
      simpa only [hφ_eq] using hmod_le
    have hφ_int : Integrable φ P := by
      refine ⟨hφ_meas, ?_⟩
      have henorm : ∀ ω, ‖φ ω‖ₑ = ENNReal.ofReal (φ ω) := fun ω ↦ by
        rw [Real.eNorm_eq_ofReal (hφ_nn ω)]
      simpa only [hasFiniteIntegral_iff_eNorm, henorm] using hφ_lint.trans_lt ENNReal.one_lt_top
    have hφ_int_le : ∫ ω, φ ω ∂P ≤ 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P hφ_nn) hφ_meas]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hφ_lint |>.trans_eq ENNReal.toReal_one
    have hexp_sq_eq : (fun ω ↦ Real.exp ((X ω / K) ^ 2)) = fun ω ↦ φ ω + 1 :=
      funext fun ω ↦ by simp [φ]
    have hexp_sq_int : Integrable (fun ω ↦ Real.exp ((X ω / K) ^ 2)) P := by
      rw [hexp_sq_eq]
      exact hφ_int.add (integrable_const (1 : ℝ))
    have hexp_sq_le : ∫ ω, Real.exp ((X ω / K) ^ 2) ∂P ≤ 2 := by
      rw [hexp_sq_eq, integral_add hφ_int (integrable_const 1), integral_const, probReal_univ,
        smul_eq_mul, mul_one]
      linarith
    have hX_int : Integrable X P := by
      refine (hexp_sq_int.const_mul K).mono' hX_meas (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 : |X ω| / K ≤ Real.exp ((X ω / K) ^ 2) := by
        have hsq : |X ω| / K ≤ 1 + (X ω / K) ^ 2 := by
          have h0 : 0 ≤ (|X ω| / K - 1 / 2) ^ 2 := sq_nonneg _
          have hdiv : (|X ω| / K) ^ 2 = (X ω / K) ^ 2 := by rw [div_pow, div_pow, sq_abs]
          linarith
        exact hsq.trans (by linarith [Real.add_one_le_exp ((X ω / K) ^ 2)])
      rwa [div_le_iff₀ hK_pos, mul_comm] at h1
    have hint_exp : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) P := fun t ↦ by
      refine (hexp_sq_int.const_mul (Real.exp (K ^ 2 * t ^ 2 / 4))).mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
          hX_meas)
        (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h0 : 0 ≤ (X ω / K - K * t / 2) ^ 2 := sq_nonneg _
      have hexpand : (X ω / K - K * t / 2) ^ 2 =
          (X ω / K) ^ 2 - t * X ω + K ^ 2 * t ^ 2 / 4 := by
        field_simp [hK_pos.ne']; ring
      linarith
    refine ⟨hint_exp, fun t ↦ ?_⟩
    change ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp ((8 * K ^ 2) * t ^ 2 / 2)
    have hrhs : (8 * K ^ 2) * t ^ 2 / 2 = 4 * K ^ 2 * t ^ 2 := by ring
    rw [hrhs]
    rcases le_or_gt (|t| * K) (1 / 2) with hsmall | hlarge
    · have hpt : ∀ ω, Real.exp (t * X ω) ≤ 1 + t * X ω + 4 * K ^ 2 * t ^ 2 * φ ω := fun ω ↦ by
        have h1 := exp_le_one_add_add_sq_mul_exp_abs (t * X ω)
        set y : ℝ := |X ω| / K
        have hy : 0 ≤ y := div_nonneg (abs_nonneg _) hK0
        have habs : |t * X ω| ≤ y / 2 := by
          rw [abs_mul]
          calc |t| * |X ω| = (|t| * K) * y := by dsimp only [y]; field_simp [hK_pos.ne']
            _ ≤ (1 / 2) * y := mul_le_mul_of_nonneg_right hsmall hy
            _ = y / 2 := by ring
        have hsq_eq : (t * X ω) ^ 2 = K ^ 2 * t ^ 2 * y ^ 2 := by
          dsimp only [y]; rw [div_pow, sq_abs]; field_simp [hK_pos.ne']
        have h2 : (t * X ω) ^ 2 * Real.exp |t * X ω| ≤ 4 * K ^ 2 * t ^ 2 * φ ω := by
          calc (t * X ω) ^ 2 * Real.exp |t * X ω|
              ≤ K ^ 2 * t ^ 2 * (y ^ 2 * Real.exp (y / 2)) := by
                rw [hsq_eq, mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 habs) (sq_nonneg y))
                  (by positivity)
            _ ≤ K ^ 2 * t ^ 2 * (4 * (Real.exp (y ^ 2) - 1)) :=
                mul_le_mul_of_nonneg_left (sq_mul_exp_half_le_four_mul_exp_sq_sub_one hy)
                  (by positivity)
            _ = 4 * K ^ 2 * t ^ 2 * φ ω := by
                dsimp only [y, φ]; rw [div_pow, sq_abs, ← div_pow]; ring
        linarith
      have h1_int : Integrable (fun ω ↦ 1 + t * X ω) P :=
        (integrable_const (1 : ℝ)).add (hX_int.const_mul t)
      have h2_int : Integrable (fun ω ↦ 4 * K ^ 2 * t ^ 2 * φ ω) P :=
        hφ_int.const_mul (4 * K ^ 2 * t ^ 2)
      calc ∫ ω, Real.exp (t * X ω) ∂P
          ≤ ∫ ω, ((1 + t * X ω) + 4 * K ^ 2 * t ^ 2 * φ ω) ∂P :=
            integral_mono (hint_exp t) (h1_int.add h2_int) hpt
        _ = 1 + t * (∫ ω, X ω ∂P) + 4 * K ^ 2 * t ^ 2 * (∫ ω, φ ω ∂P) := by
            rw [integral_add h1_int h2_int,
              integral_add (integrable_const (1 : ℝ)) (hX_int.const_mul t),
              integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
              integral_const_mul]
        _ ≤ 1 + 4 * K ^ 2 * t ^ 2 := by
            rw [hmean, mul_zero, add_zero]
            nlinarith [mul_le_mul_of_nonneg_left hφ_int_le (by positivity : 0 ≤ 4 * K ^ 2 * t ^ 2)]
        _ ≤ Real.exp (4 * K ^ 2 * t ^ 2) := by
            simpa [add_comm] using Real.add_one_le_exp (4 * K ^ 2 * t ^ 2)
    · have hKt : 1 / 4 < K ^ 2 * t ^ 2 := by
        have hsq : (1 / 2 : ℝ) ^ 2 < (|t| * K) ^ 2 :=
          pow_lt_pow_left₀ hlarge (by norm_num) two_ne_zero
        rw [mul_pow, sq_abs] at hsq; nlinarith
      have hpt : ∀ ω, Real.exp (t * X ω) ≤
          Real.exp (K ^ 2 * t ^ 2 / 4) * Real.exp ((X ω / K) ^ 2) := fun ω ↦ by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        have h0 : 0 ≤ (X ω / K - K * t / 2) ^ 2 := sq_nonneg _
        have hexpand : (X ω / K - K * t / 2) ^ 2 =
            (X ω / K) ^ 2 - t * X ω + K ^ 2 * t ^ 2 / 4 := by
          field_simp [hK_pos.ne']; ring
        linarith
      calc ∫ ω, Real.exp (t * X ω) ∂P
          ≤ ∫ ω, Real.exp (K ^ 2 * t ^ 2 / 4) * Real.exp ((X ω / K) ^ 2) ∂P :=
            integral_mono (hint_exp t) (hexp_sq_int.const_mul _) hpt
        _ = Real.exp (K ^ 2 * t ^ 2 / 4) * ∫ ω, Real.exp ((X ω / K) ^ 2) ∂P :=
            integral_const_mul _ _
        _ ≤ Real.exp (K ^ 2 * t ^ 2 / 4) * 2 :=
            mul_le_mul_of_nonneg_left hexp_sq_le (Real.exp_nonneg _)
        _ = Real.exp (K ^ 2 * t ^ 2 / 4 + Real.log 2) := by
            rw [Real.exp_add, Real.exp_log zero_lt_two]
        _ ≤ Real.exp (4 * K ^ 2 * t ^ 2) :=
            Real.exp_le_exp.2 (by linarith [Real.log_two_lt_d9])

/-- Self-contained specialization of `hasSubgaussianMGF_of_memOrlicz_expPowerYoung_two` at
$K = \|X\|_{\psi_2, P}$. -/
theorem hasSubgaussianMGF_of_orliczPsiNorm_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hmem : MeasureTheory.MemOrlicz (expPowerYoung 2) X P) (hmean : ∫ ω, X ω ∂P = 0) :
    HasSubgaussianMGF X ⟨8 * orliczPsiNorm 2 X P ^ 2, by positivity⟩ P :=
  hasSubgaussianMGF_of_memOrlicz_expPowerYoung_two hmem hmean (orliczPsiNorm_nonneg 2 X P) le_rfl

end PsiTwoToMGF

/-! ### 3. Volumetric $1/4$-Nets and Rectangular Sub-Gaussian Matrix Operator-Norm Tails -/

section QuarterNetAndMatrixTail

/-- Volumetric $1/4$-net on the closed unit ball of `EuclideanSpace ℝ ι` of cardinality at most
$9^{|\iota|}$. -/
theorem exists_quarter_net_closedBall_euclideanSpace (ι : Type*) [Fintype ι] :
    ∃ S : Finset (EuclideanSpace ℝ ι), S.card ≤ 9 ^ Fintype.card ι ∧
      (∀ x ∈ S, ‖x‖ ≤ 1) ∧
      ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 4 := by
  obtain ⟨S, hS_sub, hS_cov, hS_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (E := EuclideanSpace ℝ ι)
      (x := 0) (r := 1) (ε := (1 / 4 : ℝ≥0)) (by norm_num) subset_rfl
  have hcard : S.card ≤ 9 ^ Fintype.card ι := by
    rw [finrank_euclideanSpace] at hS_card
    have h9 : (1 + 2 * (1 : ℝ≥0) / ((1 / 4 : ℝ≥0) : ℝ)) = 9 := by norm_num
    rw [h9] at hS_card
    exact_mod_cast hS_card
  refine ⟨S, hcard, fun x hx ↦ mem_closedBall_zero_iff.1 (hS_sub hx), fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hS_cov.exists_norm_sub_le (mem_closedBall_zero_iff.2 hx)
  exact ⟨y, hy, by simpa using hxy⟩

/-- Deterministic bilinear $1/4$-net bound: if $|\langle x, M y \rangle| \le B$ ($B \ge 0$) on
$1/4$-nets of the closed unit balls of `EuclideanSpace ℝ ι` and `EuclideanSpace ℝ κ`, then the
Euclidean $\ell^2 \to \ell^2$ operator norm satisfies $\|M\|_{2 \to 2} \le 2 B$. -/
theorem l2_opNorm_le_two_mul_of_quarter_net {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) {S₁ : Finset (EuclideanSpace ℝ ι)} {S₂ : Finset (EuclideanSpace ℝ κ)}
    (hb₁ : ∀ x ∈ S₁, ‖x‖ ≤ 1)
    (hcov₁ : ∀ u : EuclideanSpace ℝ ι, ‖u‖ ≤ 1 → ∃ x ∈ S₁, ‖u - x‖ ≤ 1 / 4)
    (hcov₂ : ∀ w : EuclideanSpace ℝ κ, ‖w‖ ≤ 1 → ∃ y ∈ S₂, ‖w - y‖ ≤ 1 / 4)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hnet : ∀ x ∈ S₁, ∀ y ∈ S₂, |x.ofLp ⬝ᵥ (M *ᵥ y.ofLp)| ≤ B) :
    ‖M‖ ≤ 2 * B := by
  let T : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := κ)).trans LinearMap.toContinuousLinearMap M
  have hT_norm : ‖T‖ = ‖M‖ := (Matrix.l2_opNorm_def M).symm
  have hinner : ∀ (u : EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ κ),
      ⟪u, T w⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ w.ofLp) := fun u w ↦ by
    simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
  have hunit : ∀ w : EuclideanSpace ℝ κ, ‖w‖ = 1 → ‖T w‖ ≤ B + (1 / 2 : ℝ) * ‖T‖ := fun w hw ↦ by
    by_cases hTw : T w = 0
    · rw [hTw, norm_zero]; positivity
    · let u : EuclideanSpace ℝ ι := ‖T w‖⁻¹ • T w
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hTw)]
      have hu_inner : ⟪u, T w⟫_ℝ = ‖T w‖ := by
        dsimp only [u]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.2 hTw]
      obtain ⟨x, hxS, hux⟩ := hcov₁ u hu_norm.le
      obtain ⟨y, hyS, hwy⟩ := hcov₂ w hw.le
      have hdecomp : ⟪u, T w⟫_ℝ = ⟪x, T y⟫_ℝ + ⟪u - x, T w⟫_ℝ + ⟪x, T (w - y)⟫_ℝ := by
        rw [inner_sub_left, map_sub, inner_sub_right]; ring
      have h1 : |⟪u - x, T w⟫_ℝ| ≤ (1 / 4 : ℝ) * ‖T‖ := by
        calc |⟪u - x, T w⟫_ℝ| ≤ ‖u - x‖ * ‖T w‖ := abs_real_inner_le_norm _ _
          _ ≤ (1 / 4) * (‖T‖ * ‖w‖) :=
              mul_le_mul hux (T.le_opNorm w) (norm_nonneg _) (by norm_num)
          _ = (1 / 4 : ℝ) * ‖T‖ := by rw [hw, mul_one]
      have h2 : |⟪x, T (w - y)⟫_ℝ| ≤ (1 / 4 : ℝ) * ‖T‖ := by
        calc |⟪x, T (w - y)⟫_ℝ| ≤ ‖x‖ * ‖T (w - y)‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * (‖T‖ * ‖w - y‖) :=
              mul_le_mul (hb₁ x hxS) (T.le_opNorm (w - y)) (norm_nonneg _) zero_le_one
          _ ≤ 1 * (‖T‖ * (1 / 4)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hwy T.opNorm_nonneg) zero_le_one
          _ = (1 / 4 : ℝ) * ‖T‖ := by ring
      have hxy : |⟪x, T y⟫_ℝ| ≤ B := by rw [hinner]; exact hnet x hxS y hyS
      have hsum : |⟪u, T w⟫_ℝ| ≤ |⟪x, T y⟫_ℝ| + |⟪u - x, T w⟫_ℝ| + |⟪x, T (w - y)⟫_ℝ| := by
        rw [hdecomp]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [hu_inner, abs_of_nonneg (norm_nonneg _)] at hsum
      linarith
  have hT_le : ‖T‖ ≤ B + (1 / 2 : ℝ) * ‖T‖ :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) hunit
  rw [← hT_norm]; linarith

private lemma nine_pow_mul_exp_le (d m : ℕ) {t a b : ℝ}
    (ha : a ≤ 9 ^ d) (hb : b ≤ 9 ^ m) (hb0 : 0 ≤ b) (ht : 0 ≤ t) :
    a * b * Real.exp (-(4 * (Real.sqrt d + Real.sqrt m + t) ^ 2)) ≤ Real.exp (-t ^ 2) := by
  have h9 : (9 : ℝ) ≤ Real.exp 3 := by
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    exact (by norm_num : (9 : ℝ) ≤ 2.7 ^ 3).trans (pow_le_pow_left₀ (by norm_num) he 3)
  have hpow : ∀ k : ℕ, (9 : ℝ) ^ k ≤ Real.exp (3 * k) := fun k ↦ by
    calc (9 : ℝ) ^ k ≤ Real.exp 3 ^ k := pow_le_pow_left₀ (by norm_num) h9 k
      _ = Real.exp (3 * k) := by rw [← Real.exp_nat_mul]; ring_nf
  have hsq : (d : ℝ) + m + t ^ 2 ≤ (Real.sqrt d + Real.sqrt m + t) ^ 2 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d),
      Real.sq_sqrt (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
      mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (Real.sqrt_nonneg (m : ℝ)),
      mul_nonneg (Real.sqrt_nonneg (d : ℝ)) ht,
      mul_nonneg (Real.sqrt_nonneg (m : ℝ)) ht]
  calc a * b * Real.exp (-(4 * (Real.sqrt d + Real.sqrt m + t) ^ 2))
      ≤ Real.exp (3 * d) * Real.exp (3 * m) *
          Real.exp (-(4 * (Real.sqrt d + Real.sqrt m + t) ^ 2)) := by
        gcongr
        · exact ha.trans (hpow d)
        · exact hb.trans (hpow m)
    _ = Real.exp (3 * d + 3 * m - 4 * (Real.sqrt d + Real.sqrt m + t) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-t ^ 2) := by
        apply Real.exp_le_exp.2
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

private lemma hasSubgaussianMGF_bilinear_of_norm_le_one {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {P : Measure Ω} {A : Ω → Matrix ι κ ℝ}
    (hindep : iIndepFun (fun p : ι × κ ↦ fun ω ↦ A ω p.1 p.2) P)
    {v : ℝ≥0} (hsubG : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) v P)
    {x : EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    HasSubgaussianMGF (fun ω ↦ x.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)) v P := by
  let c : ι × κ → ℝ≥0 := fun p ↦ NNReal.mk ((x.ofLp p.1 * y.ofLp p.2) ^ 2) (sq_nonneg _) * v
  have hind : iIndepFun (fun (p : ι × κ) ω ↦ (x.ofLp p.1 * y.ofLp p.2) * A ω p.1 p.2) P :=
    hindep.comp (fun p a ↦ (x.ofLp p.1 * y.ofLp p.2) * a)
      (fun _ ↦ measurable_const.mul measurable_id)
  have hsub : ∀ p ∈ (Finset.univ : Finset (ι × κ)),
      HasSubgaussianMGF (fun ω ↦ (x.ofLp p.1 * y.ofLp p.2) * A ω p.1 p.2) (c p) P :=
    fun p _ ↦ by simpa only [c, NNReal.mk] using (hsubG p.1 p.2).const_mul _
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind hsub
  have heq : (fun ω ↦ ∑ p ∈ (Finset.univ : Finset (ι × κ)),
      (x.ofLp p.1 * y.ofLp p.2) * A ω p.1 p.2) = fun ω ↦ x.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp) := by
    funext ω
    simp only [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq] at hsum
  have hc_le : (∑ p : ι × κ, c p : ℝ≥0) ≤ v := by
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_sum, c, NNReal.coe_mul, NNReal.coe_mk]
    rw [← Finset.sum_mul]
    simp_rw [mul_pow, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
    have hx_sq : ∑ i, x.ofLp i ^ 2 ≤ 1 := by
      have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      rwa [EuclideanSpace.norm_sq_eq, ← Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]] at h1
    have hy_sq : ∑ j, y.ofLp j ^ 2 ≤ 1 := by
      have h1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      rwa [EuclideanSpace.norm_sq_eq, ← Finset.sum_congr rfl fun j _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]] at h1
    have hprod : (∑ i, x.ofLp i ^ 2) * (∑ j, y.ofLp j ^ 2) ≤ 1 := by
      nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (x.ofLp i),
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (y.ofLp j)]
    exact (mul_le_mul_of_nonneg_right hprod v.coe_nonneg).trans_eq (one_mul _)
  refine ⟨hsum.integrable_exp_mul, fun t ↦ (hsum.mgf_le t).trans ?_⟩
  refine Real.exp_le_exp.2 ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hc_le) (sq_nonneg t)) zero_le_two

/-- **Rectangular sub-Gaussian matrix operator-norm tail inequality (MGF variance proxy form)**:
for a random matrix $A : \Omega \to \mathbb{R}^{\iota \times \kappa}$ with mutually independent
entries each satisfying `HasSubgaussianMGF (fun ω ↦ A ω i j) v P`, for every $t \ge 0$,
$P(\|A\|_{2 \to 2} > 6 \sqrt{v}(\sqrt{|\iota|} + \sqrt{|\kappa|} + t)) \le 2 \exp(-t^2)$. -/
theorem measureReal_l2_opNorm_gt_le_of_hasSubgaussianMGF {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix ι κ ℝ}
    (hindep : iIndepFun (fun p : ι × κ ↦ fun ω ↦ A ω p.1 p.2) P)
    {v : ℝ≥0} (hsubG : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) v P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 6 * Real.sqrt v * (Real.sqrt (Fintype.card ι) + Real.sqrt (Fintype.card κ) + t) <
        ‖A ω‖} ≤ 2 * Real.exp (-t ^ 2) := by
  by_cases hv : v = 0
  · subst hv
    have hae : ∀ᵐ ω ∂P, A ω = 0 := by
      have hent : ∀ᵐ ω ∂P, ∀ i j, A ω i j = 0 :=
        ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (hsubG i j).ae_eq_zero_of_hasSubgaussianMGF_zero
      filter_upwards [hent] with ω hω; ext i j; exact hω i j
    have hnull : P {ω | 0 < ‖A ω‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with ω hω; simp [hω]
    simp only [NNReal.coe_zero, Real.sqrt_zero, mul_zero, zero_mul, Measure.real, hnull,
      ENNReal.toReal_zero]
    positivity
  · have hv_pos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
    obtain ⟨S₁, hcard₁, hb₁, hcov₁⟩ := exists_quarter_net_closedBall_euclideanSpace ι
    obtain ⟨S₂, hcard₂, hb₂, hcov₂⟩ := exists_quarter_net_closedBall_euclideanSpace κ
    let r : ℝ := Real.sqrt (Fintype.card ι) + Real.sqrt (Fintype.card κ) + t
    have hr : 0 ≤ r := by dsimp only [r]; positivity
    let u : ℝ := 2 * Real.sqrt (2 * (v : ℝ)) * r
    have hu : 0 ≤ u := by dsimp only [u]; positivity
    have h2u_le : 2 * u ≤ 6 * Real.sqrt v * r := by
      dsimp only [u]
      have hcoef : 4 * Real.sqrt (2 * (v : ℝ)) ≤ 6 * Real.sqrt v := by
        rw [Real.sqrt_mul zero_le_two, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have hsq : (4 * Real.sqrt 2) ^ 2 ≤ (6 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
        exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 hsq
      nlinarith
    have hsub_ev : {ω | 6 * Real.sqrt v * r < ‖A ω‖} ⊆
        ⋃ x ∈ S₁, ⋃ y ∈ S₂, {ω | u ≤ |x.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)|} := fun ω hω ↦ by
      by_contra hcon
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
      have hnorm : ‖A ω‖ ≤ 2 * u :=
        l2_opNorm_le_two_mul_of_quarter_net (A ω) hb₁ hcov₁ hcov₂ hu
          (fun x hx y hy ↦ (hcon x hx y hy).le)
      have : 6 * Real.sqrt v * r < ‖A ω‖ := hω
      linarith
    have htail : ∀ x ∈ S₁, ∀ y ∈ S₂,
        P.real {ω | u ≤ |x.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)|} ≤ 2 * Real.exp (-(4 * r ^ 2)) :=
      fun x hx y hy ↦ by
        have hZ := hasSubgaussianMGF_bilinear_of_norm_le_one hindep hsubG (hb₁ x hx) (hb₂ y hy)
        have hright := hZ.measure_ge_le hu
        have hleft := hZ.neg.measure_ge_le hu
        have hexp_eq : -u ^ 2 / (2 * (v : ℝ)) = -(4 * r ^ 2) := by
          dsimp only [u]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp [hv_pos.ne']; ring
        rw [hexp_eq] at hright hleft
        have hsplit : {ω | u ≤ |x.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)|} =
            {ω | u ≤ x.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)} ∪ {ω | u ≤ -(x.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp))} := by
          ext ω; simp [Set.mem_ofPred_eq, le_abs]
        rw [hsplit]
        exact (measureReal_union_le _ _).trans ((add_le_add hright hleft).trans_eq (by ring))
    have hcard_exp : (S₁.card : ℝ) * (S₂.card : ℝ) * Real.exp (-(4 * r ^ 2)) ≤
        Real.exp (-t ^ 2) :=
      nine_pow_mul_exp_le (Fintype.card ι) (Fintype.card κ)
        (by exact_mod_cast hcard₁) (by exact_mod_cast hcard₂) (Nat.cast_nonneg _) ht
    calc P.real {ω | 6 * Real.sqrt v * r < ‖A ω‖}
        ≤ P.real (⋃ x ∈ S₁, ⋃ y ∈ S₂, {ω | u ≤ |x.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)|}) :=
          measureReal_mono hsub_ev (measure_ne_top _ _)
      _ ≤ ∑ x ∈ S₁, P.real (⋃ y ∈ S₂, {ω | u ≤ |x.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)|}) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ x ∈ S₁, ∑ y ∈ S₂, P.real {ω | u ≤ |x.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)|} :=
          Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _x ∈ S₁, ∑ _y ∈ S₂, 2 * Real.exp (-(4 * r ^ 2)) :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ htail x hx y hy
      _ = 2 * ((S₁.card : ℝ) * (S₂.card : ℝ) * Real.exp (-(4 * r ^ 2))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * Real.exp (-t ^ 2) := mul_le_mul_of_nonneg_left hcard_exp zero_le_two

/-- **Rectangular sub-Gaussian matrix operator-norm tail inequality ($\psi_2$-Orlicz norm form)**:
for a random matrix $A : \Omega \to \mathbb{R}^{\iota \times \kappa}$ whose entries are mutually
independent, centered, in $L^{\psi_2}(P)$, and satisfy $\|A_{i, j}\|_{\psi_2, P} \le K$ ($K \ge 0$),
for every $t \ge 0$,
$P(\|A\|_{2 \to 2} > 18 K(\sqrt{|\iota|} + \sqrt{|\kappa|} + t)) \le 2 \exp(-t^2)$. -/
theorem measureReal_l2_opNorm_gt_le_of_orliczPsiNorm_two_le {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix ι κ ℝ}
    (hindep : iIndepFun (fun p : ι × κ ↦ fun ω ↦ A ω p.1 p.2) P)
    (hmem : ∀ i j, MeasureTheory.MemOrlicz (expPowerYoung 2) (fun ω ↦ A ω i j) P)
    (hmean : ∀ i j, ∫ ω, A ω i j ∂P = 0)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ i j, orliczPsiNorm 2 (fun ω ↦ A ω i j) P ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 18 * K * (Real.sqrt (Fintype.card ι) + Real.sqrt (Fintype.card κ) + t) < ‖A ω‖} ≤
      2 * Real.exp (-t ^ 2) := by
  let v : ℝ≥0 := ⟨8 * K ^ 2, by positivity⟩
  have hsubG : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) v P := fun i j ↦
    hasSubgaussianMGF_of_memOrlicz_expPowerYoung_two (hmem i j) (hmean i j) hK0 (hK i j)
  have h6v : 6 * Real.sqrt v ≤ 18 * K := by
    have hsq : (6 * Real.sqrt (8 * K ^ 2)) ^ 2 ≤ (18 * K) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg K]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have hr : 0 ≤ Real.sqrt (Fintype.card ι) + Real.sqrt (Fintype.card κ) + t := by positivity
  have hsub_ev :
      {ω | 18 * K * (Real.sqrt (Fintype.card ι) + Real.sqrt (Fintype.card κ) + t) < ‖A ω‖} ⊆
      {ω | 6 * Real.sqrt v *
        (Real.sqrt (Fintype.card ι) + Real.sqrt (Fintype.card κ) + t) < ‖A ω‖} :=
    fun ω hω ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right h6v hr) hω
  exact (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
    (measureReal_l2_opNorm_gt_le_of_hasSubgaussianMGF hindep hsubG ht)

/-- Specialization of `measureReal_l2_opNorm_gt_le_of_orliczPsiNorm_two_le` to independent
centered almost-everywhere bounded matrix entries $|A_{i, j}| \le M$ ($M \ge 0$). -/
theorem measureReal_l2_opNorm_gt_le_of_ae_abs_le {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix ι κ ℝ}
    (hindep : iIndepFun (fun p : ι × κ ↦ fun ω ↦ A ω p.1 p.2) P)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun ω ↦ A ω i j) P)
    (hmean : ∀ i j, ∫ ω, A ω i j ∂P = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ i j, ∀ᵐ ω ∂P, |A ω i j| ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 18 * (M / Real.log 2) *
        (Real.sqrt (Fintype.card ι) + Real.sqrt (Fintype.card κ) + t) < ‖A ω‖} ≤
      2 * Real.exp (-t ^ 2) := by
  have hbdd' : ∀ i j, ∀ᵐ ω ∂P, ‖A ω i j‖ ≤ M := fun i j ↦
    (hbdd i j).mono fun _ h ↦ by rwa [Real.norm_eq_abs]
  exact measureReal_l2_opNorm_gt_le_of_orliczPsiNorm_two_le hindep
    (fun i j ↦ memOrlicz_expPowerYoung_two_of_ae_norm_le (hmeas i j) hM (hbdd' i j)) hmean
    (div_nonneg hM (Real.log_pos one_lt_two).le)
    (fun i j ↦ orliczPsiNorm_two_le_div_log_two (hmeas i j) hM (hbdd' i j)) ht

end QuarterNetAndMatrixTail

end ProbabilityTheory
