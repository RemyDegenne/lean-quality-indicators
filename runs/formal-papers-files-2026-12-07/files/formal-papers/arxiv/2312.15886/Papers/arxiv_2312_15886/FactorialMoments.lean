module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Factorial Moments of the
   Geometric Distribution of Order k", arXiv:2312.15886, https://arxiv.org/abs/2312.15886.
   Original paper copyright (c) 2023 S. R. Mane, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Central
public import Papers.arxiv_2312_15886.CombinatorialFormulas

import Papers.arxiv_2312_15886.AuxiliaryPolynomial

/-!
# Factorial Moments of the Geometric Distribution of Order $k$

This module formalizes the factorial moments, mean, and variance of the geometric distribution of
order $k$ from S. R. Mane, *Factorial Moments of the Geometric Distribution of Order $k$*
(`arXiv:2312.15886`), covering:

1. Series representations of `ProbabilityTheory.factorialMoment` on `geomOrderMeasure k p` and
   arbitrary i.i.d. Bernoulli($p$) processes `firstSuccessRunTime X k`, together with the bridge to
   derivatives of `TauCeti.Probability.pgf` at $s = 1$.
2. The main factorial-moment identity `\eqref{eq:facmom_pmf}` (`r ≥ 1`, `1 ≤ k`, `0 < p < 1`)
   derived via the sum-over-roots expansion `geomOrderPMFReal_eq_sum_roots` and geometric binomial
   series for both `p ≠ k / (k + 1)` and the critical parameter `p = k / (k + 1)`, plus a sharp
   counterexample at `r = 0`.
3. Combinatorial factorial-moment formulas via Muselli's sum (`\eqref{eq:famcom_use_Muselli}`) and
   Mane's zero-free alternating sum (`\eqref{eq:famcom_use_me}`), positivity of all binomial
   coefficients in Mane's formula, and an explicit vanishing-term witness in Muselli's formula.
4. Closed-form evaluations of `geomOrderPMFReal k p (2 * k + 1)` and
   `geomOrderPMFReal k p (3 * k + 2)`, mean, second factorial moment, variance, the `k = 1`
   reduction, and concrete intended-domain numerical benchmarks on `bernoulliTrialsMeasure`.

## Main declarations

- **Series and PGF derivative bridges**:
  - `ProbabilityTheory.factorialMoment_firstSuccessRunTime_eq_geomOrderMeasure`,
    `ProbabilityTheory.factorialMoment_geomOrderMeasure_eq_tsum`,
    `ProbabilityTheory.factorialMoment_firstSuccessRunTime_eq_tsum`,
    `ProbabilityTheory.iteratedDeriv_pgf_one_firstSuccessRunTime`.
- **Main factorial-moment proposition (`\eqref{eq:facmom_pmf}`) and `r = 0` sharpness**:
  - `ProbabilityTheory.factorialMoment_geomOrderMeasure`,
    `ProbabilityTheory.factorialMoment_firstSuccessRunTime`,
    `ProbabilityTheory.factorialMoment_geomOrderMeasure_zero_ne`.
- **Combinatorial factorial-moment formulas**:
  - `ProbabilityTheory.factorialMoment_firstSuccessRunTime_eq_muselli`,
    `ProbabilityTheory.factorialMoment_firstSuccessRunTime_eq_muselliInt`,
    `ProbabilityTheory.factorialMoment_firstSuccessRunTime_eq_mane`,
    `ProbabilityTheory.mane_factorialMoment_choose_pos`,
    `ProbabilityTheory.muselli_factorialMoment_vanishing_witness`.
- **Mean, second factorial moment, variance, and `k = 1` specialization**:
  - `ProbabilityTheory.geomOrderPMFReal_two_mul_add_one`,
    `ProbabilityTheory.geomOrderPMFReal_three_mul_add_two`,
    `ProbabilityTheory.factorialMoment_firstSuccessRunTime_one`,
    `ProbabilityTheory.integral_firstSuccessRunTime`,
    `ProbabilityTheory.factorialMoment_firstSuccessRunTime_two`,
    `ProbabilityTheory.variance_firstSuccessRunTime`,
    `ProbabilityTheory.integral_firstSuccessRunTime_one`,
    `ProbabilityTheory.variance_firstSuccessRunTime_one`.
- **Intended-domain numerical benchmarks**:
  - `ProbabilityTheory.benchmark_order_two_half`,
    `ProbabilityTheory.benchmark_order_two_critical`,
    `ProbabilityTheory.benchmark_order_one_third`.

## Source correspondence

- `main.tex`:
  - Factorial moments as pgf derivatives and series (lines 164–170, 219–223):
    `iteratedDeriv_pgf_one_firstSuccessRunTime`, `factorialMoment_geomOrderMeasure_eq_tsum`,
    `factorialMoment_firstSuccessRunTime_eq_tsum`.
  - Proposition `\label{eq:facmom_pmf}`, proof `\label{eq:facmom_r_1}`, and critical-case remark
    (lines 206–248): `factorialMoment_geomOrderMeasure`, `factorialMoment_firstSuccessRunTime`,
    `factorialMoment_geomOrderMeasure_zero_ne`.
  - Muselli and Mane combinatorial factorial moments `\label{eq:famcom_use_Muselli}` and
    `\label{eq:famcom_use_me}` (lines 261–289): `factorialMoment_firstSuccessRunTime_eq_muselli`,
    `factorialMoment_firstSuccessRunTime_eq_muselliInt`,
    `factorialMoment_firstSuccessRunTime_eq_mane`, `mane_factorialMoment_choose_pos`,
    `muselli_factorialMoment_vanishing_witness`.
  - Remark on mean and variance (lines 290–306): `geomOrderPMFReal_two_mul_add_one`,
    `geomOrderPMFReal_three_mul_add_two`, `factorialMoment_firstSuccessRunTime_one`,
    `integral_firstSuccessRunTime`, `factorialMoment_firstSuccessRunTime_two`,
    `variance_firstSuccessRunTime`, `integral_firstSuccessRunTime_one`,
    `variance_firstSuccessRunTime_one`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory TauCeti.Probability
open scoped ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Series representations and PGF derivative bridge -/

section SeriesAndPGF

/-- For any i.i.d. Bernoulli(`p`) process (`0 ≤ p ≤ 1`), every falling-factorial moment of
`firstSuccessRunTime X k` equals the corresponding falling-factorial moment of
`geomOrderMeasure k p`. -/
theorem factorialMoment_firstSuccessRunTime_eq_geomOrderMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0, hp1⟩) μ) (k r : ℕ) :
    factorialMoment (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) r μ =
      factorialMoment (Nat.cast : ℕ → ℝ) r (geomOrderMeasure k p) := by
  have hlaw := hasLaw_firstSuccessRunTime hX_meas hX_indep hp0 hp1 hX_law k
  have h1 : ∫ ω, ((firstSuccessRunTime X k ω).descFactorial r : ℝ) ∂μ =
      ∫ n : ℕ, (n.descFactorial r : ℝ) ∂(geomOrderMeasure k p) := by
    simpa only [Function.comp_def] using
      hlaw.integral_comp (f := fun n : ℕ ↦ (n.descFactorial r : ℝ))
        Measurable.of_discrete.aestronglyMeasurable
  have h2 := factorialMoment_natCast (id : ℕ → ℕ) r (geomOrderMeasure k p)
  simp only [id_eq] at h2
  rw [factorialMoment_natCast (firstSuccessRunTime X k) r μ, h1, ← h2]

/-- For `1 ≤ k` and `0 < p < 1`, the `r`-th falling-factorial moment of `geomOrderMeasure k p`
equals the convergent series `∑' n : ℕ, (n.descFactorial r : ℝ) * geomOrderPMFReal k p n`. -/
theorem factorialMoment_geomOrderMeasure_eq_tsum {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (r : ℕ) :
    factorialMoment (Nat.cast : ℕ → ℝ) r (geomOrderMeasure k p) =
      ∑' n : ℕ, (n.descFactorial r : ℝ) * geomOrderPMFReal k p n := by
  obtain ⟨t, ht, hexp⟩ := exists_pos_integrable_exp_mul_geomOrderMeasure hk hp0 hp1
  have hdesc : Integrable (fun n : ℕ ↦ (n.descFactorial r : ℝ)) (geomOrderMeasure k p) :=
    integrable_descFactorial_of_integrable_exp_mul_natCast ht hexp r
  have hcast : factorialMoment (Nat.cast : ℕ → ℝ) r (geomOrderMeasure k p) =
      ∫ n : ℕ, (n.descFactorial r : ℝ) ∂(geomOrderMeasure k p) :=
    factorialMoment_natCast (id : ℕ → ℕ) r (geomOrderMeasure k p)
  rw [hcast, integral_countable hdesc]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul, mul_comm, geomOrderPMFReal_def]

/-- For `1 ≤ k`, `0 < p < 1`, and any i.i.d. Bernoulli(`p`) process, the `r`-th falling-factorial
moment of `firstSuccessRunTime X k` equals the convergent series
`∑' n : ℕ, (n.descFactorial r : ℝ) * geomOrderPMFReal k p n`. -/
theorem factorialMoment_firstSuccessRunTime_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    factorialMoment (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) r μ =
      ∑' n : ℕ, (n.descFactorial r : ℝ) * geomOrderPMFReal k p n := by
  rw [factorialMoment_firstSuccessRunTime_eq_geomOrderMeasure hX_meas hX_indep hp0.le hp1.le
    hX_law k r]
  exact factorialMoment_geomOrderMeasure_eq_tsum hk hp0 hp1 r

/-- For `1 ≤ k`, `0 < p < 1`, and any i.i.d. Bernoulli(`p`) process, the `r`-th derivative at `1`
of the probability generating function of `firstSuccessRunTime X k` equals its `r`-th
falling-factorial moment. -/
theorem iteratedDeriv_pgf_one_firstSuccessRunTime {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    iteratedDeriv r (pgf (firstSuccessRunTime X k) μ) 1 =
      factorialMoment (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) r μ := by
  have hpgf : pgf (firstSuccessRunTime X k) μ = pgf id (geomOrderMeasure k p) := by
    ext t
    exact TauCeti.Probability.HasLaw.pgf_eq
      (hasLaw_firstSuccessRunTime hX_meas hX_indep hp0.le hp1.le hX_law k) t
  obtain ⟨t, ht, hexp⟩ := exists_pos_integrable_exp_mul_geomOrderMeasure hk hp0 hp1
  rw [hpgf, TauCeti.Probability.iteratedDeriv_pgf_one ht hexp r,
    factorialMoment_firstSuccessRunTime_eq_geomOrderMeasure hX_meas hX_indep hp0.le hp1.le
      hX_law k r]
  exact (factorialMoment_natCast (id : ℕ → ℕ) r (geomOrderMeasure k p)).symm

end SeriesAndPGF

/-! ### 2. Main factorial-moment formula (`\eqref{eq:facmom_pmf}`) -/

section MainProposition

private lemma auxRoot_factorial_term_hasSum {k r : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (j : Fin k) :
    HasSum
      (fun n : ℕ ↦
        (n.descFactorial r : ℂ) *
          (geomOrderRootCoeff k p j * geomOrderAuxRoot k p j ^ ((n : ℤ) - k)))
      (((r.factorial : ℂ) / (((1 - p : ℝ) : ℂ) * (p : ℂ) ^ k) ^ (r + 1)) *
        (geomOrderRootCoeff k p j *
          geomOrderAuxRoot k p j ^ ((((r + 1) * k + r : ℕ) : ℤ) - k))) := by
  let z : ℂ := geomOrderAuxRoot k p j
  let c : ℂ := geomOrderRootCoeff k p j
  let qpk : ℂ := ((1 - p : ℝ) : ℂ) * (p : ℂ) ^ k
  have hnorm : ‖z‖ < 1 := norm_geomOrderAuxRoot_lt_one hk hp0 hp1 j
  have hz_ne : z ≠ 0 := geomOrderAuxRoot_ne_zero hk hp0 hp1 j
  have hroot : z ^ k * (1 - z) = qpk := geomOrderAuxRoot_pow_mul_one_sub hk hp0 hp1 j
  have hqpk_ne : qpk ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hp1.ne')) ?_
    exact pow_ne_zero k (Complex.ofReal_ne_zero.2 hp0.ne')
  have h1z_ne : 1 - z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hroot
    exact hqpk_ne hroot.symm
  have hbase :=
    (hasSum_descFactorial_mul_geometric_of_norm_lt_one r hnorm).mul_right (c * z ^ (-(k : ℤ)))
  have hterm :
      (fun n : ℕ ↦ (n.descFactorial r : ℂ) * z ^ n * (c * z ^ (-(k : ℤ)))) =
        fun n : ℕ ↦ (n.descFactorial r : ℂ) * (c * z ^ ((n : ℤ) - k)) := by
    ext n
    rw [mul_assoc, mul_left_comm (z ^ n) c, ← zpow_natCast z n, ← zpow_add₀ hz_ne,
      ← sub_eq_add_neg]
  have hrhs :
      ((r.factorial : ℂ) * z ^ r / (1 - z) ^ (r + 1)) * (c * z ^ (-(k : ℤ))) =
        ((r.factorial : ℂ) / qpk ^ (r + 1)) * (c * z ^ ((((r + 1) * k + r : ℕ) : ℤ) - k)) := by
    have hqpk_pow : qpk ^ (r + 1) = z ^ ((r + 1) * k) * (1 - z) ^ (r + 1) := by
      rw [← hroot, mul_pow, ← pow_mul, mul_comm k (r + 1)]
    have hz_exp :
        z ^ r * z ^ (-(k : ℤ)) * z ^ ((r + 1) * k) =
          z ^ ((((r + 1) * k + r : ℕ) : ℤ) - k) := by
      rw [← zpow_natCast z r, ← zpow_natCast z ((r + 1) * k), ← zpow_add₀ hz_ne,
        ← zpow_add₀ hz_ne]
      congr 1
      push_cast
      ring
    have hpow1z : (1 - z) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) h1z_ne
    have hpow_qpk : qpk ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hqpk_ne
    rw [hqpk_pow] at hpow_qpk ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hpow1z hpow_qpk]
    calc
      (r.factorial : ℂ) * z ^ r * (c * z ^ (-(k : ℤ))) * (z ^ ((r + 1) * k) * (1 - z) ^ (r + 1))
        = (r.factorial : ℂ) * c * (z ^ r * z ^ (-(k : ℤ)) * z ^ ((r + 1) * k)) *
            (1 - z) ^ (r + 1) := by ring
      _ = (r.factorial : ℂ) * c * z ^ ((((r + 1) * k + r : ℕ) : ℤ) - k) *
            (1 - z) ^ (r + 1) := by rw [hz_exp]
      _ = (r.factorial : ℂ) * (c * z ^ ((((r + 1) * k + r : ℕ) : ℤ) - k)) *
            (1 - z) ^ (r + 1) := by ring
  simpa only [hterm, hrhs] using hbase

/-- **Main Proposition (`\eqref{eq:facmom_pmf}`)**: for `1 ≤ k`, `0 < p < 1`, and `1 ≤ r`
(covering both `p ≠ k / (k + 1)` and the critical parameter `p = k / (k + 1)`), the `r`-th
falling-factorial moment of `geomOrderMeasure k p` equals
`r! * geomOrderPMFReal k p ((r + 1) * k + r) / ((1 - p) * p ^ k) ^ (r + 1)`. -/
theorem factorialMoment_geomOrderMeasure {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    factorialMoment (Nat.cast : ℕ → ℝ) r (geomOrderMeasure k p) =
      (r.factorial : ℝ) * geomOrderPMFReal k p ((r + 1) * k + r) /
        ((1 - p) * p ^ k) ^ (r + 1) := by
  have hsum_c :
      HasSum
        (fun n : ℕ ↦ ((n.descFactorial r : ℝ) * geomOrderPMFReal k p n : ℂ))
        ((((r.factorial : ℝ) * geomOrderPMFReal k p ((r + 1) * k + r) /
          ((1 - p) * p ^ k) ^ (r + 1) : ℝ) : ℂ)) := by
    have hsum_fin := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) ↦
      auxRoot_factorial_term_hasSum (r := r) hk hp0 hp1 j
    have hlhs :
        (fun n : ℕ ↦ ∑ j : Fin k,
          (n.descFactorial r : ℂ) *
            (geomOrderRootCoeff k p j * geomOrderAuxRoot k p j ^ ((n : ℤ) - k))) =
          fun n : ℕ ↦ ((n.descFactorial r : ℝ) * geomOrderPMFReal k p n : ℂ) := by
      ext n
      rw [← Finset.mul_sum]
      rcases eq_or_ne n 0 with rfl | hn0
      · have hdesc0 : (0 : ℕ).descFactorial r = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.2 hr
        simp [hdesc0]
      · have hpmf := geomOrderPMFReal_eq_sum_roots hk hp0 hp1 (Nat.one_le_iff_ne_zero.2 hn0)
        rw [← hpmf]
        push_cast
        rfl
    have hrhs :
        (∑ j : Fin k,
          (((r.factorial : ℂ) / (((1 - p : ℝ) : ℂ) * (p : ℂ) ^ k) ^ (r + 1)) *
            (geomOrderRootCoeff k p j *
              geomOrderAuxRoot k p j ^ ((((r + 1) * k + r : ℕ) : ℤ) - k)))) =
          ((((r.factorial : ℝ) * geomOrderPMFReal k p ((r + 1) * k + r) /
            ((1 - p) * p ^ k) ^ (r + 1) : ℝ) : ℂ)) := by
      rw [← Finset.mul_sum]
      have hn1 : 1 ≤ (r + 1) * k + r := by nlinarith
      rw [← geomOrderPMFReal_eq_sum_roots hk hp0 hp1 hn1]
      push_cast
      ring
    simpa only [hlhs, hrhs] using hsum_fin
  have hsum_r :
      HasSum (fun n : ℕ ↦ (n.descFactorial r : ℝ) * geomOrderPMFReal k p n)
        ((r.factorial : ℝ) * geomOrderPMFReal k p ((r + 1) * k + r) /
          ((1 - p) * p ^ k) ^ (r + 1)) := by
    have hre := Complex.reCLM.hasSum hsum_c
    simp only [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    exact hre
  rw [factorialMoment_geomOrderMeasure_eq_tsum hk hp0 hp1 r, hsum_r.tsum_eq]

/-- **Main Proposition (`\eqref{eq:facmom_pmf}`)** for any i.i.d. Bernoulli(`p`) process
`(Ω, μ, X)` with `1 ≤ k`, `0 < p < 1`, and `1 ≤ r` (covering both `p ≠ k / (k + 1)` and
`p = k / (k + 1)`):
`factorialMoment (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) r μ =`
`r! * geomOrderPMFReal k p ((r + 1) * k + r) / ((1 - p) * p ^ k) ^ (r + 1)`. -/
theorem factorialMoment_firstSuccessRunTime {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : 1 ≤ r) :
    factorialMoment (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) r μ =
      (r.factorial : ℝ) * geomOrderPMFReal k p ((r + 1) * k + r) /
        ((1 - p) * p ^ k) ^ (r + 1) := by
  rw [factorialMoment_firstSuccessRunTime_eq_geomOrderMeasure hX_meas hX_indep hp0.le hp1.le
    hX_law k r]
  exact factorialMoment_geomOrderMeasure hk hp0 hp1 hr

/-- Sharpness of `r ≥ 1` in `factorialMoment_geomOrderMeasure`: at `r = 0`, the zeroth factorial
moment equals `1`, whereas `0! * geomOrderPMFReal k p k / ((1 - p) * p ^ k) ^ 1 = 1 / (1 - p) ≠ 1`
for every `1 ≤ k` and `0 < p < 1`. -/
theorem factorialMoment_geomOrderMeasure_zero_ne {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    factorialMoment (Nat.cast : ℕ → ℝ) 0 (geomOrderMeasure k p) ≠
      ((0 : ℕ).factorial : ℝ) * geomOrderPMFReal k p ((0 + 1) * k + 0) /
        ((1 - p) * p ^ k) ^ (0 + 1) := by
  let _ := isProbabilityMeasure_geomOrderMeasure k hp0.le hp1.le
  rw [factorialMoment_zero_right_prob, zero_add, one_mul, add_zero, pow_one, Nat.factorial_zero,
    Nat.cast_one, one_mul, geomOrderPMFReal_self hk hp0.le hp1.le]
  have hpk : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
  have hq : 0 < 1 - p := sub_pos.2 hp1
  rw [show p ^ k / ((1 - p) * p ^ k) = 1 / (1 - p) by field_simp [hpk, hq.ne']]
  intro heq
  have h1 : 1 - p = 1 := by
    have hmul := congrArg (· * (1 - p)) heq
    simp only [one_mul, one_div, inv_mul_cancel₀ hq.ne'] at hmul
    exact hmul
  linarith

end MainProposition

/-! ### 3. Muselli and Mane combinatorial factorial-moment formulas -/

section CombinatorialFactorialMoments

private lemma mul_add_div_succ {k r : ℕ} : ((r + 1) * k + r + 1) / (k + 1) = r + 1 := by
  rw [show (r + 1) * k + r + 1 = (r + 1) * (k + 1) by ring,
    Nat.mul_div_left (r + 1) (Nat.succ_pos k)]

private lemma mul_add_div_self {k r : ℕ} : ((r + 1) * k + r) / (k + 1) = r := by
  rw [show (r + 1) * k + r = (k + 1) * r + k by ring,
    Nat.mul_add_div (Nat.succ_pos k) r k, Nat.div_eq_of_lt (Nat.lt_succ_self k), add_zero]

private lemma sub_mul_sub_one_eq {k r m : ℕ} (hm : m ≤ r + 1) :
    (r + 1) * k + r - m * k - 1 = (r + 1 - m) * k + r - 1 := by
  have hmk : m * k ≤ (r + 1) * k := Nat.mul_le_mul_right k hm
  rw [Nat.sub_mul]
  omega

/-- Muselli's combinatorial formula (`\eqref{eq:famcom_use_Muselli}`) for the `r`-th falling
factorial moment of `firstSuccessRunTime X k` for `1 ≤ k`, `0 < p < 1`, and `1 ≤ r`. -/
theorem factorialMoment_firstSuccessRunTime_eq_muselli {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : 1 ≤ r) :
    factorialMoment (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) r μ =
      (r.factorial : ℝ) / ((1 - p) * p ^ k) ^ (r + 1) *
        ∑ m ∈ Finset.Icc 1 (r + 1),
          (-1 : ℝ) ^ (m - 1) * p ^ (m * k) * (1 - p) ^ (m - 1) *
            ((if 2 ≤ m then (((r + 1 - m) * k + r - 1).choose (m - 2) : ℝ) else 0) +
              (1 - p) * (((r + 1 - m) * k + r - 1).choose (m - 1) : ℝ)) := by
  have hne : (r + 1) * k + r ≠ k := by nlinarith
  rw [factorialMoment_firstSuccessRunTime hX_meas hX_indep hp0 hp1 hX_law hk hr,
    mul_div_right_comm, geomOrderPMFReal_eq_muselliNat hk hp0 hp1.le hne, mul_add_div_succ]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [sub_mul_sub_one_eq (Finset.mem_Icc.1 hm).2]

/-- Integer-binomial Muselli representation of the `r`-th falling-factorial moment of
`firstSuccessRunTime X k` via `muselliOrderPMF intBinom`. -/
theorem factorialMoment_firstSuccessRunTime_eq_muselliInt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : 1 ≤ r) :
    factorialMoment (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) r μ =
      (r.factorial : ℝ) / ((1 - p) * p ^ k) ^ (r + 1) *
        muselliOrderPMF intBinom k p ((r + 1) * k + r) := by
  have hne : (r + 1) * k + r ≠ k := by nlinarith
  rw [factorialMoment_firstSuccessRunTime hX_meas hX_indep hp0 hp1 hX_law hk hr,
    mul_div_right_comm, geomOrderPMFReal_eq_muselliInt_of_ne hk hp0 hp1.le hne]

/-- Mane's zero-free combinatorial formula (`\eqref{eq:famcom_use_me}`) for the `r`-th falling
factorial moment of `firstSuccessRunTime X k` for `1 ≤ k`, `0 < p < 1`, and `1 ≤ r`. -/
theorem factorialMoment_firstSuccessRunTime_eq_mane {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : 1 ≤ r) :
    factorialMoment (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) r μ =
      (r.factorial : ℝ) / ((1 - p) * p ^ k) ^ (r + 1) *
        ((1 - p) * p ^ k -
          ∑ m ∈ Finset.Icc 2 (r + 1),
            (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) *
              (((r + 1 - m) * k + r - 1).choose (m - 2) : ℝ) -
          ∑ m ∈ Finset.Icc 2 r,
            (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m *
              (((r + 1 - m) * k + r - 1).choose (m - 1) : ℝ)) := by
  have hge : k + 1 ≤ (r + 1) * k + r := by nlinarith
  rw [factorialMoment_firstSuccessRunTime hX_meas hX_indep hp0 hp1 hX_law hk hr,
    mul_div_right_comm, geomOrderPMFReal_eq_maneOrderPMFSum hk hp0.le hp1.le hge,
    maneOrderPMFSum_def, mul_add_div_succ, mul_add_div_self]
  congr 1
  have hsum1 :
      ∑ m ∈ Finset.Icc 2 (r + 1),
          (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) *
            (((r + 1) * k + r - m * k - 1).choose (m - 2) : ℝ) =
        ∑ m ∈ Finset.Icc 2 (r + 1),
          (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) *
            (((r + 1 - m) * k + r - 1).choose (m - 2) : ℝ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [sub_mul_sub_one_eq (Finset.mem_Icc.1 hm).2]
  have hsum2 :
      ∑ m ∈ Finset.Icc 2 r,
          (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m *
            (((r + 1) * k + r - m * k - 1).choose (m - 1) : ℝ) =
        ∑ m ∈ Finset.Icc 2 r,
          (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m *
            (((r + 1 - m) * k + r - 1).choose (m - 1) : ℝ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [sub_mul_sub_one_eq ((Finset.mem_Icc.1 hm).2.trans (Nat.le_succ r))]
  rw [hsum1, hsum2]

/-- Every binomial coefficient in Mane's factorial-moment formula
`factorialMoment_firstSuccessRunTime_eq_mane` has denominator at most numerator and is strictly
positive for all `k` and `r` (in particular for `1 ≤ k` and `1 ≤ r`). -/
theorem mane_factorialMoment_choose_pos (k r : ℕ) :
    (∀ m ∈ Finset.Icc 2 (r + 1),
      m - 2 ≤ (r + 1 - m) * k + r - 1 ∧ 0 < ((r + 1 - m) * k + r - 1).choose (m - 2)) ∧
    (∀ m ∈ Finset.Icc 2 r,
      m - 1 ≤ (r + 1 - m) * k + r - 1 ∧ 0 < ((r + 1 - m) * k + r - 1).choose (m - 1)) := by
  have hpos := maneOrderPMFSum_choose_pos k ((r + 1) * k + r)
  rw [mul_add_div_succ, mul_add_div_self] at hpos
  constructor
  · intro m hm
    have h1 := hpos.1 m hm
    rw [sub_mul_sub_one_eq (Finset.mem_Icc.1 hm).2] at h1
    exact h1
  · intro m hm
    have h2 := hpos.2 m hm
    rw [sub_mul_sub_one_eq ((Finset.mem_Icc.1 hm).2.trans (Nat.le_succ r))] at h2
    exact h2

/-- Witness for the vanishing binomial coefficients in Muselli's factorial-moment formula
`\eqref{eq:famcom_use_Muselli}`: at `r = 1` and `m = 2 ∈ Finset.Icc 1 (r + 1)`, the second
binomial coefficient has numerator `0 < 1` and therefore evaluates to `0` for every `k : ℕ`. -/
theorem muselli_factorialMoment_vanishing_witness (k : ℕ) :
    let r : ℕ := 1
    let m : ℕ := 2
    m ∈ Finset.Icc 1 (r + 1) ∧
      (r + 1 - m) * k + r - 1 < m - 1 ∧
      ((r + 1 - m) * k + r - 1).choose (m - 1) = 0 := by
  simp

end CombinatorialFactorialMoments

/-! ### 4. Mean, second factorial moment, variance, and `k = 1` reduction -/

section MeanAndVariance

/-- Closed-form value `geomOrderPMFReal k p (2 * k + 1) = (1 - p) * p ^ k * (1 - p ^ k)` for
`1 ≤ k` and `0 < p < 1`. -/
theorem geomOrderPMFReal_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    geomOrderPMFReal k p (2 * k + 1) = (1 - p) * p ^ k * (1 - p ^ k) := by
  rw [geomOrderPMFReal_eq_maneOrderPMFSum hk hp0.le hp1.le (by omega), maneOrderPMFSum_def]
  have h1 : (2 * k + 1 + 1) / (k + 1) = 2 := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.mul_div_left 2 (Nat.succ_pos k)]
  have h2 : (2 * k + 1) / (k + 1) = 1 := by
    rw [show 2 * k + 1 = (k + 1) * 1 + k by ring, Nat.mul_add_div (Nat.succ_pos k) 1 k,
      Nat.div_eq_of_lt (Nat.lt_succ_self k), add_zero]
  rw [h1, h2, Finset.Icc_self, Finset.Icc_eq_empty (by omega), Finset.sum_singleton,
    Finset.sum_empty]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, sub_zero]
  rw [show p ^ (2 * k) = p ^ k * p ^ k by rw [← pow_add, two_mul]]
  ring

/-- Closed-form value of `geomOrderPMFReal k p (3 * k + 2)` for `1 ≤ k` and `0 < p < 1`. -/
theorem geomOrderPMFReal_three_mul_add_two {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    geomOrderPMFReal k p (3 * k + 2) =
      (1 - p) * p ^ k - (1 + ((k : ℝ) + 1) * (1 - p)) * (1 - p) * p ^ (2 * k) +
        (1 - p) ^ 2 * p ^ (3 * k) := by
  rw [geomOrderPMFReal_eq_maneOrderPMFSum hk hp0.le hp1.le (by omega), maneOrderPMFSum_def]
  have h1 : (3 * k + 2 + 1) / (k + 1) = 3 := by
    rw [show 3 * k + 2 + 1 = 3 * (k + 1) by ring, Nat.mul_div_left 3 (Nat.succ_pos k)]
  have h2 : (3 * k + 2) / (k + 1) = 2 := by
    rw [show 3 * k + 2 = (k + 1) * 2 + k by ring, Nat.mul_add_div (Nat.succ_pos k) 2 k,
      Nat.div_eq_of_lt (Nat.lt_succ_self k), add_zero]
  rw [h1, h2, show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by norm_num),
    Finset.Icc_self, Finset.sum_singleton]
  rw [show 3 * k + 2 - 2 * k - 1 = k + 1 by omega,
    show 3 * k + 2 - 3 * k - 1 = 1 by omega]
  norm_num [Nat.choose_one_right]
  ring

/-- First falling-factorial moment of `firstSuccessRunTime X k` for `1 ≤ k` and `0 < p < 1`:
`factorialMoment (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) 1 μ =`
`(1 - p ^ k) / ((1 - p) * p ^ k)`. -/
theorem factorialMoment_firstSuccessRunTime_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) :
    factorialMoment (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) 1 μ =
      (1 - p ^ k) / ((1 - p) * p ^ k) := by
  rw [factorialMoment_firstSuccessRunTime hX_meas hX_indep hp0 hp1 hX_law hk le_rfl,
    show (1 + 1) * k + 1 = 2 * k + 1 by ring,
    geomOrderPMFReal_two_mul_add_one hk hp0 hp1]
  have hq : 1 - p ≠ 0 := sub_ne_zero.2 hp1.ne'
  have hpk : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
  simp only [Nat.factorial_one, Nat.cast_one, one_mul]
  field_simp [hq, hpk]
  ring

/-- Mean of `firstSuccessRunTime X k` for `1 ≤ k` and `0 < p < 1`:
`∫ ω, (firstSuccessRunTime X k ω : ℝ) ∂μ = (1 - p ^ k) / ((1 - p) * p ^ k)`. -/
theorem integral_firstSuccessRunTime {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (firstSuccessRunTime X k ω : ℝ) ∂μ = (1 - p ^ k) / ((1 - p) * p ^ k) := by
  have h := factorialMoment_firstSuccessRunTime_one hX_meas hX_indep hp0 hp1 hX_law hk
  rwa [factorialMoment_one, moment_one] at h

/-- Second falling-factorial moment of `firstSuccessRunTime X k` for `1 ≤ k` and `0 < p < 1`. -/
theorem factorialMoment_firstSuccessRunTime_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) :
    factorialMoment (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) 2 μ =
      2 / ((1 - p) ^ 2 * p ^ (2 * k)) -
        2 * (1 + ((k : ℝ) + 1) * (1 - p)) / ((1 - p) ^ 2 * p ^ k) + 2 / (1 - p) := by
  rw [factorialMoment_firstSuccessRunTime hX_meas hX_indep hp0 hp1 hX_law hk (by norm_num),
    show (2 + 1) * k + 2 = 3 * k + 2 by ring,
    geomOrderPMFReal_three_mul_add_two hk hp0 hp1]
  have hq : 1 - p ≠ 0 := sub_ne_zero.2 hp1.ne'
  have hpk : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
  have hp2 : p ^ (2 * k) = (p ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
  have hp3 : p ^ (3 * k) = (p ^ k) ^ 3 := by rw [← pow_mul, mul_comm]
  rw [hp2, hp3]
  norm_num [Nat.factorial]
  field_simp [hq, hpk]

/-- Variance of `firstSuccessRunTime X k` for `1 ≤ k` and `0 < p < 1`:
`variance (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) μ =`
`1 / ((1 - p) * p ^ k) ^ 2 - (2 * (k : ℝ) + 1) / ((1 - p) * p ^ k) - p / (1 - p) ^ 2`. -/
theorem variance_firstSuccessRunTime {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) :
    variance (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) μ =
      1 / ((1 - p) * p ^ k) ^ 2 - (2 * (k : ℝ) + 1) / ((1 - p) * p ^ k) - p / (1 - p) ^ 2 := by
  have hLp := memLp_firstSuccessRunTime hX_meas hX_indep hp0 hp1 hX_law hk 2
  rw [variance_eq_factorialMoment_two_add_sub_sq (by simpa using hLp),
    factorialMoment_firstSuccessRunTime_two hX_meas hX_indep hp0 hp1 hX_law hk,
    moment_one, integral_firstSuccessRunTime hX_meas hX_indep hp0 hp1 hX_law hk]
  have hq : 1 - p ≠ 0 := sub_ne_zero.2 hp1.ne'
  have hpk : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
  have hp2 : p ^ (2 * k) = (p ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [hp2]
  field_simp [hq, hpk]
  ring

/-- For `k = 1` and `0 < p < 1`, the mean waiting time until the first success equals `1 / p`. -/
theorem integral_firstSuccessRunTime_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ) :
    ∫ ω, (firstSuccessRunTime X 1 ω : ℝ) ∂μ = 1 / p := by
  rw [integral_firstSuccessRunTime hX_meas hX_indep hp0 hp1 hX_law le_rfl, pow_one]
  have hq : 1 - p ≠ 0 := sub_ne_zero.2 hp1.ne'
  field_simp [hq, hp0.ne']

/-- For `k = 1` and `0 < p < 1`, the variance of the waiting time until the first success equals
`(1 - p) / p ^ 2`. -/
theorem variance_firstSuccessRunTime_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ) :
    variance (fun ω ↦ (firstSuccessRunTime X 1 ω : ℝ)) μ = (1 - p) / p ^ 2 := by
  rw [variance_firstSuccessRunTime hX_meas hX_indep hp0 hp1 hX_law le_rfl, pow_one, Nat.cast_one]
  have hq : 1 - p ≠ 0 := sub_ne_zero.2 hp1.ne'
  field_simp [hq, hp0.ne']
  ring

end MeanAndVariance

/-! ### 5. Joint intended-domain non-vacuity benchmarks -/

section Benchmarks

private lemma canonical_moments_eq {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ ω, (firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) k ω : ℝ)
        ∂(bernoulliTrialsMeasure p) = (1 - p ^ k) / ((1 - p) * p ^ k) ∧
      factorialMoment (fun ω ↦ (firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) k ω : ℝ)) 2
        (bernoulliTrialsMeasure p) =
        2 / ((1 - p) ^ 2 * p ^ (2 * k)) -
          2 * (1 + ((k : ℝ) + 1) * (1 - p)) / ((1 - p) ^ 2 * p ^ k) + 2 / (1 - p) ∧
      variance (fun ω ↦ (firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) k ω : ℝ))
        (bernoulliTrialsMeasure p) =
        1 / ((1 - p) * p ^ k) ^ 2 - (2 * (k : ℝ) + 1) / ((1 - p) * p ^ k) - p / (1 - p) ^ 2 := by
  let _ := isProbabilityMeasure_bernoulliTrialsMeasure hp0.le hp1.le
  refine ⟨?_, ?_, ?_⟩
  · exact integral_firstSuccessRunTime measurable_eval_bernoulliTrials
      (iIndepFun_eval_bernoulliTrialsMeasure hp0.le hp1.le) hp0 hp1
      (hasLaw_eval_bernoulliTrialsMeasure hp0.le hp1.le) hk
  · exact factorialMoment_firstSuccessRunTime_two measurable_eval_bernoulliTrials
      (iIndepFun_eval_bernoulliTrialsMeasure hp0.le hp1.le) hp0 hp1
      (hasLaw_eval_bernoulliTrialsMeasure hp0.le hp1.le) hk
  · exact variance_firstSuccessRunTime measurable_eval_bernoulliTrials
      (iIndepFun_eval_bernoulliTrialsMeasure hp0.le hp1.le) hp0 hp1
      (hasLaw_eval_bernoulliTrialsMeasure hp0.le hp1.le) hk

/-- Non-vacuity benchmark on `(ℕ → Bool, bernoulliTrialsMeasure (1 / 2))` for `k = 2`,
`p = 1 / 2 ≠ 2 / 3`, witnessing exact PMF values `1 / 4`, `3 / 32`, `13 / 256`, mean `6`,
second factorial moment `52`, and variance `22`. -/
theorem benchmark_order_two_half :
    IsProbabilityMeasure (bernoulliTrialsMeasure (1 / 2)) ∧
      ((1 / 2 : ℝ) ≠ (2 : ℕ) / ((2 : ℕ) + 1 : ℝ)) ∧
      geomOrderPMFReal 2 (1 / 2) 2 = 1 / 4 ∧
      geomOrderPMFReal 2 (1 / 2) 5 = 3 / 32 ∧
      geomOrderPMFReal 2 (1 / 2) 8 = 13 / 256 ∧
      ∫ ω, (firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) 2 ω : ℝ)
        ∂(bernoulliTrialsMeasure (1 / 2)) = 6 ∧
      factorialMoment (fun ω ↦ (firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) 2 ω : ℝ)) 2
        (bernoulliTrialsMeasure (1 / 2)) = 52 ∧
      variance (fun ω ↦ (firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) 2 ω : ℝ))
        (bernoulliTrialsMeasure (1 / 2)) = 22 := by
  have hm := canonical_moments_eq (k := 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨isProbabilityMeasure_bernoulliTrialsMeasure (by norm_num) (by norm_num),
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [geomOrderPMFReal_self (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num,
      geomOrderPMFReal_two_mul_add_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [show (8 : ℕ) = 3 * 2 + 2 by norm_num,
      geomOrderPMFReal_three_mul_add_two (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [hm.1]; norm_num
  · rw [hm.2.1]; norm_num
  · rw [hm.2.2]; norm_num

/-- Critical-parameter non-vacuity benchmark on `(ℕ → Bool, bernoulliTrialsMeasure (2 / 3))` for
`k = 2`, `p = 2 / 3 = k / (k + 1)`, witnessing mean `15 / 4`, second factorial moment `129 / 8`,
and variance `93 / 16`. -/
theorem benchmark_order_two_critical :
    IsProbabilityMeasure (bernoulliTrialsMeasure (2 / 3)) ∧
      ((2 / 3 : ℝ) = (2 : ℕ) / ((2 : ℕ) + 1 : ℝ)) ∧
      ∫ ω, (firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) 2 ω : ℝ)
        ∂(bernoulliTrialsMeasure (2 / 3)) = 15 / 4 ∧
      factorialMoment (fun ω ↦ (firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) 2 ω : ℝ)) 2
        (bernoulliTrialsMeasure (2 / 3)) = 129 / 8 ∧
      variance (fun ω ↦ (firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) 2 ω : ℝ))
        (bernoulliTrialsMeasure (2 / 3)) = 93 / 16 := by
  have hm := canonical_moments_eq (k := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (2 / 3 : ℝ) < 1)
  refine ⟨isProbabilityMeasure_bernoulliTrialsMeasure (by norm_num) (by norm_num),
    by norm_num, ?_, ?_, ?_⟩
  · rw [hm.1]; norm_num
  · rw [hm.2.1]; norm_num
  · rw [hm.2.2]; norm_num

/-- Order-`1` non-vacuity benchmark on `(ℕ → Bool, bernoulliTrialsMeasure (1 / 3))` for `k = 1`,
`p = 1 / 3`, witnessing mean `3`, second factorial moment `12`, and variance `6`. -/
theorem benchmark_order_one_third :
    IsProbabilityMeasure (bernoulliTrialsMeasure (1 / 3)) ∧
      ∫ ω, (firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) 1 ω : ℝ)
        ∂(bernoulliTrialsMeasure (1 / 3)) = 3 ∧
      factorialMoment (fun ω ↦ (firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) 1 ω : ℝ)) 2
        (bernoulliTrialsMeasure (1 / 3)) = 12 ∧
      variance (fun ω ↦ (firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) 1 ω : ℝ))
        (bernoulliTrialsMeasure (1 / 3)) = 6 := by
  have hm := canonical_moments_eq (k := 1) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1)
  refine ⟨isProbabilityMeasure_bernoulliTrialsMeasure (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · rw [hm.1]; norm_num
  · rw [hm.2.1]; norm_num
  · rw [hm.2.2]; norm_num

end Benchmarks

end ProbabilityTheory
