module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2601_20039.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Optimization for Non-Regular Confiner Lower Bounds (§6.1)

Formalization of the analytic optimization theorem and its supporting lemmas from §5.2 and §6.1 of
Vedat Levi Alev and Uriya A. First, *Hypergraph Samplers: Typical and Worst Case Behavior*
(`arXiv:2601.20039`):

1. Existence, uniqueness, and two-sided power bounds for the parameter `γ ∈ (0, 1)` solving
   `∑ i, u i * (1 - (1 - γ) ^ (x i)) = δ` (`existsUnique_gamma`, `gamma_bounds`).
2. Strict convexity of `t ↦ (1 + log (1 - t) / log (1 - γ)) * log t` on `[1 - (1 - γ)², 1]`
   (`strictConvexOn_log_mul_log`, `strictConvexOn_log_mul_log_Ico`).
3. The core Jensen lower bound and its equality characterization (`hard_optimization_core`,
   `hard_optimization_core_eq_iff_of_pos`).
4. Strict monotonicity of the auxiliary reduction function `optAux r δ` on `(0, 1 - √(1 - δ)]`
   (`optAux`, `strictMonoOn_auxOptFun`, `monotoneOn_auxOptFun`).
5. Constant-profile evaluation and the main optimization inequality `fKr k r δ ≤ optF u x r γ`
   with equality characterization (`optF`, `hard_optimization_const_eval`, `hard_optimization`,
   `hard_optimization_eq_iff_of_pos`).

## Main declarations

- `gamma_sum_mem_Ioo`, `existsUnique_gamma`, `gamma_bounds`
- `strictConvexOn_log_mul_log`, `strictConvexOn_log_mul_log_Ico`
- `hard_optimization_core`, `hard_optimization_core_eq_iff_of_pos`
- `optAux`, `optAux_def`, `strictMonoOn_auxOptFun`, `monotoneOn_auxOptFun`
- `optF`, `optF_def`, `hard_optimization_const_eval`, `hard_optimization`,
  `hard_optimization_eq_iff_of_pos`

## Source correspondence

`main.tex` (`arXiv:2601.20039`):
- Eq. (5.12) footnote (§5.2): `existsUnique_gamma`.
- Lemma 5.11 (§5.2): `gamma_bounds`.
- Lemma 6.2 (§6.1): `strictConvexOn_log_mul_log`, `strictConvexOn_log_mul_log_Ico`.
- Lemma 6.1 (§6.1): `hard_optimization_core`,
  `hard_optimization_core_eq_iff_of_pos`.
- Lemma 6.3 (§6.1): `optAux`, `strictMonoOn_auxOptFun`, `monotoneOn_auxOptFun`.
- Theorem 5.9 & Remark (i) (§5.2, §6.1): `optF`, `hard_optimization_const_eval`,
  `hard_optimization`, `hard_optimization_eq_iff_of_pos`.

## Formalization notes

In `arXiv:2601.20039`, Lemma 6.1 and Theorem 5.9
state equality iff `x₁ = ⋯ = xₘ` (resp. `x₁ = ⋯ = xₘ = d`) while allowing weights `uᵢ ∈ [0, 1]`.
When some `uᵢ = 0`, the corresponding `xᵢ` drops out of both the defining equation for `γ` and the
objective. The sharp characterization proved here restricts equality to the support `{i | 0 < u i}`
(and recovers the full equality when all weights are positive).
See `Papers/arxiv_2601_20039/README.md`.
-/

public section

namespace Papers.arxiv_2601_20039

open scoped Topology

noncomputable section

/-! ### Section 1: Existence, uniqueness, and bounds for `γ` -/

section GammaParameter

private lemma exists_pos_of_sum_eq_one {m : ℕ} {u : Fin m → ℝ}
    (hu_nonneg : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1) :
    ∃ i : Fin m, 0 < u i := by
  by_contra h
  push Not at h
  have hzero : ∀ i : Fin m, u i = 0 := fun i ↦ le_antisymm (h i) (hu_nonneg i)
  simp [hzero] at hu_sum

/-- If `u` is a probability weight vector, `x i > 0` for all `i`, and `γ ∈ (0, 1)`, then
`∑ i, u i * (1 - (1 - γ)^(x i)) ∈ (0, 1)`. -/
lemma gamma_sum_mem_Ioo {m : ℕ} {u x : Fin m → ℝ} {γ : ℝ}
    (hu_nonneg : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1)
    (hx : ∀ i, 0 < x i) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ i, u i * (1 - (1 - γ) ^ (x i)) ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_eq_one hu_nonneg hu_sum
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ.2
  have h1γ1 : 1 - γ < 1 := by linarith [hγ.1]
  have hterm_pos : ∀ i, 0 < 1 - (1 - γ) ^ (x i) := fun i ↦
    sub_pos.mpr (Real.rpow_lt_one h1γ0.le h1γ1 (hx i))
  have hterm_lt : ∀ i, 1 - (1 - γ) ^ (x i) < 1 := fun i ↦
    by linarith [Real.rpow_pos_of_pos h1γ0 (x i)]
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ) < u i₀ * (1 - (1 - γ) ^ (x i₀)) := mul_pos hi₀ (hterm_pos i₀)
      _ ≤ ∑ i, u i * (1 - (1 - γ) ^ (x i)) :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (hu_nonneg i) (hterm_pos i).le)
          (Finset.mem_univ i₀)
  · calc ∑ i, u i * (1 - (1 - γ) ^ (x i))
        < ∑ i, u i * 1 := Finset.sum_lt_sum
          (fun i _ ↦ mul_le_mul_of_nonneg_left (hterm_lt i).le (hu_nonneg i))
          ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hterm_lt i₀) hi₀⟩
      _ = 1 := by simpa using hu_sum

/-- Existence and uniqueness of `γ ∈ (0, 1)` solving `∑ i, u i * (1 - (1 - γ)^(x i)) = δ`
for probability weights `u`, positive exponents `x`, and `δ ∈ (0, 1)`. -/
theorem existsUnique_gamma {m : ℕ} {u x : Fin m → ℝ} {δ : ℝ}
    (hu_nonneg : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1)
    (hx : ∀ i, 0 < x i) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! γ, γ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∑ i, u i * (1 - (1 - γ) ^ (x i)) = δ := by
  let φ : ℝ → ℝ := fun t ↦ ∑ i, u i * (1 - (1 - t) ^ (x i))
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by
    have hterm : ∀ i, u i * (1 - (1 - (1 : ℝ)) ^ (x i)) = u i := fun i ↦ by
      rw [sub_self, Real.zero_rpow (hx i).ne', sub_zero, mul_one]
    simp only [φ, hterm, hu_sum]
  have hcont : Continuous φ := by
    have hterm : ∀ i : Fin m, Continuous fun t : ℝ ↦ u i * (1 - (1 - t) ^ (x i)) := fun i ↦
      continuous_const.mul (continuous_const.sub
        ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (hx i).le))
    change Continuous fun t ↦ ∑ i ∈ (Finset.univ : Finset (Fin m)), u i * (1 - (1 - t) ^ (x i))
    refine Finset.induction_on (Finset.univ : Finset (Fin m)) (by simpa using continuous_const)
      fun a s ha ih ↦ ?_
    convert (hterm a).add ih using 1
    ext t
    exact Finset.sum_insert ha
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_eq_one hu_nonneg hu_sum
  have hmono : StrictMonoOn φ (Set.Icc 0 1) := by
    intro a ha b hb hab
    have hlt : ∀ i, 1 - (1 - a) ^ (x i) < 1 - (1 - b) ^ (x i) := fun i ↦
      sub_lt_sub_left (Real.rpow_lt_rpow (sub_nonneg.mpr hb.2) (sub_lt_sub_left hab 1) (hx i)) 1
    exact Finset.sum_lt_sum
      (fun i _ ↦ mul_le_mul_of_nonneg_left (hlt i).le (hu_nonneg i))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hlt i₀) hi₀⟩
  have hmem : δ ∈ Set.Icc (φ 0) (φ 1) := by rw [hφ0, hφ1]; exact ⟨hδ.1.le, hδ.2.le⟩
  obtain ⟨γ, hγ_icc, hγ_eq⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
  have hγ_ioo : γ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hγ_icc.1 ?_, lt_of_le_of_ne hγ_icc.2 ?_⟩
    · rintro rfl; linarith [hφ0, hγ_eq, hδ.1]
    · rintro rfl; linarith [hφ1, hγ_eq, hδ.2]
  refine ⟨γ, ⟨hγ_ioo, hγ_eq⟩, fun γ' ⟨hγ'_ioo, hγ'_eq⟩ ↦ ?_⟩
  exact hmono.injOn ⟨hγ'_ioo.1.le, hγ'_ioo.2.le⟩ hγ_icc (hγ'_eq.trans hγ_eq.symm)

/-- Lemma `LM:gamma-bounds`: if `x i ≥ c > 0` for all `i` and `d = ∑ i, x i * u i`, then the
solution `γ ∈ (0, 1)` to `∑ i, u i * (1 - (1 - γ)^(x i)) = δ` satisfies
`1 - (1 - δ)^(1 / d) ≤ γ ≤ 1 - (1 - δ)^(1 / c)`. -/
theorem gamma_bounds {m : ℕ} {u x : Fin m → ℝ} {c d δ γ : ℝ}
    (hu_nonneg : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1)
    (hc : 0 < c) (hx : ∀ i, c ≤ x i) (hd : d = ∑ i, x i * u i)
    (hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : ∑ i, u i * (1 - (1 - γ) ^ (x i)) = δ) :
    1 - (1 - δ) ^ (1 / d) ≤ γ ∧ γ ≤ 1 - (1 - δ) ^ (1 / c) := by
  have hx_pos : ∀ i, 0 < x i := fun i ↦ hc.trans_le (hx i)
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := hγ ▸ gamma_sum_mem_Ioo hu_nonneg hu_sum hx_pos hγ_mem
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ_mem.2
  have h1γ1 : 1 - γ ≤ 1 := by linarith [hγ_mem.1]
  have h1δ0 : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hd_ge : c ≤ d := by
    rw [hd]
    calc c = ∑ i, c * u i := by rw [← Finset.mul_sum, hu_sum, mul_one]
      _ ≤ ∑ i, x i * u i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx i) (hu_nonneg i)
  have hd0 : 0 < d := hc.trans_le hd_ge
  constructor
  · have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (1 - γ) ^ t) := by
      refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, Real.rpow_def_of_pos h1γ0]
      have h := convexOn_exp.2 (Set.mem_univ (Real.log (1 - γ) * s))
        (Set.mem_univ (Real.log (1 - γ) * t)) ha hb hab
      simp only [smul_eq_mul] at h
      convert h using 2; ring
    have hjensen := hconv.map_sum_le (t := Finset.univ) (p := x) (fun i _ ↦ hu_nonneg i) hu_sum
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at hjensen
    have hsum_comm : ∑ i, u i * x i = d := by
      rw [hd]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hpow_sum : ∑ i, u i * (1 - γ) ^ (x i) = 1 - δ := by
      have hsub : ∑ i, u i * (1 - (1 - γ) ^ (x i)) =
          (∑ i, u i) - ∑ i, u i * (1 - γ) ^ (x i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith [hγ, hu_sum, hsub]
    rw [hsum_comm, hpow_sum] at hjensen
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg h1γ0.le d) hjensen (by positivity : 0 ≤ 1 / d)
    rw [← Real.rpow_mul h1γ0.le, mul_one_div_cancel hd0.ne', Real.rpow_one] at hle
    linarith
  · have hδ_ge : 1 - (1 - γ) ^ c ≤ δ := by
      rw [← hγ]
      calc 1 - (1 - γ) ^ c = ∑ i, u i * (1 - (1 - γ) ^ c) := by
            rw [← Finset.sum_mul, hu_sum, one_mul]
        _ ≤ ∑ i, u i * (1 - (1 - γ) ^ (x i)) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_ge h1γ0 h1γ1 (hx i)) 1)
              (hu_nonneg i)
    have hle := Real.rpow_le_rpow h1δ0.le (by linarith : 1 - δ ≤ (1 - γ) ^ c)
      (by positivity : 0 ≤ 1 / c)
    rw [← Real.rpow_mul h1γ0.le, mul_one_div_cancel hc.ne', Real.rpow_one] at hle
    linarith

end GammaParameter

/-! ### Section 2: Strict convexity of the logarithmic kernel (`LM:convexity-i`) -/

section StrictConvexity

private lemma continuousAt_log_one_sub_mul_log_one :
    ContinuousAt (fun t : ℝ ↦ Real.log (1 - t) * Real.log t) 1 := by
  rw [continuousAt_iff_punctured_nhds]
  have hval : Real.log (1 - (1 : ℝ)) * Real.log 1 = 0 := by simp
  rw [hval]
  have h1 : Filter.Tendsto (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) (𝓝[≠] 1) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    have h0 : (1 - (1 : ℝ)) * Real.log (1 - 1) = 0 := by simp
    simpa [h0] using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun t : ℝ ↦ -slope Real.log 1 t) (𝓝[≠] 1) (𝓝 (-1)) := by
    simpa using (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero)).neg
  have hprod : Filter.Tendsto
      (fun t : ℝ ↦ ((1 - t) * Real.log (1 - t)) * (-slope Real.log 1 t))
      (𝓝[≠] 1) (𝓝 (0 * (-1))) := h1.mul h2
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  simp only [slope_def_field, Real.log_one, sub_zero]
  field_simp [hne]
  ring

private lemma hasDerivAt_auxConvex (γ : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s ↦ -(Real.log (1 - s) + Real.log (1 - γ)) * Real.log s)
      (Real.log t / (1 - t) - (Real.log (1 - t) + Real.log (1 - γ)) / t) t := by
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
  have hleft : HasDerivAt (fun s : ℝ ↦ -(Real.log (1 - s) + Real.log (1 - γ)))
      (1 / (1 - t)) t := by
    convert ((hsub.log h1t).add_const (Real.log (1 - γ))).neg using 1
    ring
  convert hleft.mul (Real.hasDerivAt_log ht0.ne') using 1
  field_simp [ht0.ne', h1t]
  ring

private lemma hasDerivAt_auxConvex_deriv (γ : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s ↦ Real.log s / (1 - s) - (Real.log (1 - s) + Real.log (1 - γ)) / s)
      (Real.log t / (1 - t) ^ 2 + 2 / (t * (1 - t)) +
        (Real.log (1 - t) + Real.log (1 - γ)) / t ^ 2) t := by
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
  have hd1 := (Real.hasDerivAt_log ht0.ne').div hsub h1t
  have hd2 := ((hsub.log h1t).add_const (Real.log (1 - γ))).div (hasDerivAt_id' t) ht0.ne'
  convert hd1.sub hd2 using 1
  field_simp [ht0.ne', h1t]
  ring

private lemma auxConvex_deriv2_pos {γ t : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (1 - (1 - γ) ^ 2) 1) :
    0 < Real.log t / (1 - t) ^ 2 + 2 / (t * (1 - t)) +
      (Real.log (1 - t) + Real.log (1 - γ)) / t ^ 2 := by
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ.2
  have ha0 : 0 < 1 - (1 - γ) ^ 2 := by nlinarith [hγ.1, hγ.2]
  have ht0 : 0 < t := ha0.trans_le ht.1
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  have hstep1 : (1 / 2 : ℝ) * t * (1 - t) <
      t ^ 2 * Real.log t + 2 * t * (1 - t) + (1 - t) ^ 2 * Real.log (1 - t) := by
    have hlog_t : (-(1 - t) + (1 - t) ^ 2 / 2) / t < Real.log t := by
      simpa [sub_sub_cancel] using log_one_sub_gt h1t0 (by linarith)
    have hlog_1t : (-t + t ^ 2 / 2) / (1 - t) < Real.log (1 - t) :=
      log_one_sub_gt ht0 ht.2
    have hm1 : t * (-(1 - t) + (1 - t) ^ 2 / 2) < t ^ 2 * Real.log t := by
      have := mul_lt_mul_of_pos_left hlog_t (sq_pos_of_pos ht0)
      have heq : t ^ 2 * ((-(1 - t) + (1 - t) ^ 2 / 2) / t) =
          t * (-(1 - t) + (1 - t) ^ 2 / 2) := by field_simp [ht0.ne']
      linarith
    have hm2 : (1 - t) * (-t + t ^ 2 / 2) < (1 - t) ^ 2 * Real.log (1 - t) := by
      have := mul_lt_mul_of_pos_left hlog_1t (sq_pos_of_pos h1t0)
      have heq : (1 - t) ^ 2 * ((-t + t ^ 2 / 2) / (1 - t)) =
          (1 - t) * (-t + t ^ 2 / 2) := by field_simp [h1t0.ne']
      linarith
    nlinarith
  have hstep2 : -(1 - t) ^ 2 * Real.log (1 - γ) ≤ (1 / 2 : ℝ) * t * (1 - t) := by
    have hlogγ_neg : Real.log (1 - γ) < 0 := Real.log_neg h1γ0 (by linarith [hγ.1])
    have hlogγ_gt : (-γ + γ ^ 2 / 2) / (1 - γ) < Real.log (1 - γ) :=
      log_one_sub_gt hγ.1 hγ.2
    have hbase : 0 < (1 / 2 : ℝ) * (1 - (1 - γ) ^ 2) + (1 - γ) ^ 2 * Real.log (1 - γ) := by
      have hm := mul_lt_mul_of_pos_left hlogγ_gt (sq_pos_of_pos h1γ0)
      have heq : (1 - γ) ^ 2 * ((-γ + γ ^ 2 / 2) / (1 - γ)) =
          (1 - γ) * (-γ + γ ^ 2 / 2) := by field_simp [h1γ0.ne']
      nlinarith [hγ.1, hγ.2, sq_pos_of_pos hγ.1]
    have hlin : 0 ≤ (1 / 2 : ℝ) * t + (1 - t) * Real.log (1 - γ) := by
      have hcoef : 0 < 1 / 2 - Real.log (1 - γ) := by linarith
      have hdiff : ((1 / 2 : ℝ) * t + (1 - t) * Real.log (1 - γ)) -
          ((1 / 2 : ℝ) * (1 - (1 - γ) ^ 2) + (1 - γ) ^ 2 * Real.log (1 - γ)) =
          (1 / 2 - Real.log (1 - γ)) * (t - (1 - (1 - γ) ^ 2)) := by ring
      nlinarith [ht.1]
    nlinarith
  have hnum : 0 < t ^ 2 * Real.log t + 2 * t * (1 - t) +
      (1 - t) ^ 2 * Real.log (1 - t) + (1 - t) ^ 2 * Real.log (1 - γ) := by linarith
  have hden : 0 < t ^ 2 * (1 - t) ^ 2 := mul_pos (sq_pos_of_pos ht0) (sq_pos_of_pos h1t0)
  have hident : Real.log t / (1 - t) ^ 2 + 2 / (t * (1 - t)) +
      (Real.log (1 - t) + Real.log (1 - γ)) / t ^ 2 =
      (t ^ 2 * Real.log t + 2 * t * (1 - t) +
        (1 - t) ^ 2 * Real.log (1 - t) + (1 - t) ^ 2 * Real.log (1 - γ)) /
      (t ^ 2 * (1 - t) ^ 2) := by
    field_simp [ht0.ne', h1t0.ne']; ring
  rw [hident]
  exact div_pos hnum hden

/-- Lemma `LM:convexity-i`: for every `γ ∈ (0, 1)`, the function
`t ↦ (1 + log (1 - t) / log (1 - γ)) * log t` is strictly convex on `[1 - (1 - γ)², 1]`. -/
theorem strictConvexOn_log_mul_log {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConvexOn ℝ (Set.Icc (1 - (1 - γ) ^ 2) 1)
      (fun t ↦ (1 + Real.log (1 - t) / Real.log (1 - γ)) * Real.log t) := by
  let a : ℝ := 1 - (1 - γ) ^ 2
  let h : ℝ → ℝ := fun t ↦ -(Real.log (1 - t) + Real.log (1 - γ)) * Real.log t
  let h1 : ℝ → ℝ := fun t ↦ Real.log t / (1 - t) - (Real.log (1 - t) + Real.log (1 - γ)) / t
  have ha0 : 0 < a := by dsimp [a]; nlinarith [hγ.1, hγ.2]
  have hcont_h : ContinuousOn h (Set.Icc a 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have hdecomp : h = fun s ↦ -(Real.log (1 - s) * Real.log s) -
          Real.log (1 - γ) * Real.log s := by ext s; simp only [h]; ring
      rw [hdecomp]
      exact (continuousAt_log_one_sub_mul_log_one.neg.sub
        (continuousAt_const.mul (Real.continuousAt_log one_ne_zero))).continuousWithinAt
    · exact (hasDerivAt_auxConvex γ (ha0.trans_le ht.1) ht1).continuousAt.continuousWithinAt
  have hderiv2_pos : ∀ t ∈ interior (Set.Icc a 1), 0 < (deriv^[2] h) t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := ha0.trans ht.1
    have hev : deriv h =ᶠ[𝓝 t] h1 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hasDerivAt_auxConvex γ (ha0.trans hs.1) hs.2).deriv
    change 0 < deriv (deriv h) t
    rw [hev.deriv_eq, (hasDerivAt_auxConvex_deriv γ ht0 ht.2).deriv]
    exact auxConvex_deriv2_pos hγ ⟨ht.1.le, ht.2⟩
  have hconv_h : StrictConvexOn ℝ (Set.Icc a 1) h :=
    strictConvexOn_of_deriv2_pos (convex_Icc a 1) hcont_h hderiv2_pos
  have hlogγ_neg : Real.log (1 - γ) < 0 := Real.log_neg (sub_pos.mpr hγ.2) (by linarith [hγ.1])
  have hc_pos : 0 < (-Real.log (1 - γ))⁻¹ := inv_pos.mpr (neg_pos.mpr hlogγ_neg)
  have hscale : ∀ t, (1 + Real.log (1 - t) / Real.log (1 - γ)) * Real.log t =
      (-Real.log (1 - γ))⁻¹ * h t := fun t ↦ by
    dsimp [h]; field_simp [hlogγ_neg.ne]; ring
  refine ⟨hconv_h.1, fun x hx y hy hxy c₁ c₂ hc₁ hc₂ hc_sum ↦ ?_⟩
  simp only [hscale, smul_eq_mul]
  have hlt := hconv_h.2 hx hy hxy hc₁ hc₂ hc_sum
  simp only [smul_eq_mul] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt hc_pos
  linarith

/-- Restriction of Lemma `LM:convexity-i` to the half-open interval `[1 - (1 - γ)², 1)`. -/
theorem strictConvexOn_log_mul_log_Ico {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConvexOn ℝ (Set.Ico (1 - (1 - γ) ^ 2) 1)
      (fun t ↦ (1 + Real.log (1 - t) / Real.log (1 - γ)) * Real.log t) :=
  (strictConvexOn_log_mul_log hγ).subset Set.Ico_subset_Icc_self (convex_Ico _ _)

end StrictConvexity

/-! ### Section 3: Core Jensen lower bound (`LM:hard-optimization-core`) -/

section HardOptimizationCore

/-- Lemma `LM:hard-optimization-core`: for probability weights `u`, exponents `x i ≥ 3`, and
`γ ∈ (0, 1)` with `∑ i, u i * (1 - (1 - γ)^(x i)) = δ`, we have
`log (1 - δ) / log (1 - γ) * log ((δ - γ) / (1 - γ))` is at most
`∑ i, u i * x i * log (1 - (1 - γ)^(x i - 1))`,
with equality iff `x` is constant on the positive-weight support `{i | 0 < u i}`. -/
theorem hard_optimization_core {m : ℕ} {u x : Fin m → ℝ} {δ γ : ℝ}
    (hu_nonneg : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1)
    (hx : ∀ i, 3 ≤ x i) (hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : ∑ i, u i * (1 - (1 - γ) ^ (x i)) = δ) :
    Real.log (1 - δ) / Real.log (1 - γ) * Real.log ((δ - γ) / (1 - γ)) ≤
        ∑ i, u i * x i * Real.log (1 - (1 - γ) ^ (x i - 1)) ∧
      (∑ i, u i * x i * Real.log (1 - (1 - γ) ^ (x i - 1)) =
          Real.log (1 - δ) / Real.log (1 - γ) * Real.log ((δ - γ) / (1 - γ)) ↔
        ∃ c, ∀ i, 0 < u i → x i = c) := by
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by linarith [hx i]
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := hγ ▸ gamma_sum_mem_Ioo hu_nonneg hu_sum hx_pos hγ_mem
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ_mem.2
  have h1γ1 : 1 - γ < 1 := by linarith [hγ_mem.1]
  have h1δ0 : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hlogγ_neg : Real.log (1 - γ) < 0 := Real.log_neg h1γ0 h1γ1
  let c : Fin m → ℝ := fun i ↦ 1 - (1 - γ) ^ (x i - 1)
  let g : ℝ → ℝ := fun t ↦ (1 + Real.log (1 - t) / Real.log (1 - γ)) * Real.log t
  have hc_mem : ∀ i, c i ∈ Set.Icc (1 - (1 - γ) ^ 2) 1 := fun i ↦ by
    refine ⟨?_, ?_⟩
    · have hle : (1 - γ) ^ (x i - 1) ≤ (1 - γ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge h1γ0 h1γ1.le (by linarith [hx i])
      rw [Real.rpow_two] at hle
      dsimp [c]; linarith
    · dsimp [c]; linarith [Real.rpow_pos_of_pos h1γ0 (x i - 1)]
  have hx_of_c : ∀ i, x i = 1 + Real.log (1 - c i) / Real.log (1 - γ) := fun i ↦ by
    have h1c : 1 - c i = (1 - γ) ^ (x i - 1) := by dsimp [c]; ring
    rw [h1c, Real.log_rpow h1γ0, mul_div_cancel_right₀ _ hlogγ_neg.ne]
    ring
  have hc_avg : ∑ i, u i * c i = (δ - γ) / (1 - γ) := by
    have hterm : ∀ i, 1 - (1 - γ) ^ (x i) = γ + (1 - γ) * c i := fun i ↦ by
      have hrp : (1 - γ) ^ (x i) = (1 - γ) * (1 - γ) ^ (x i - 1) := by
        rw [← Real.rpow_one_add' h1γ0.le (by linarith [hx i] : 1 + (x i - 1) ≠ 0)]
        ring_nf
      dsimp [c]; linarith
    have hsum : δ = γ + (1 - γ) * ∑ i, u i * c i := by
      rw [← hγ]
      calc ∑ i, u i * (1 - (1 - γ) ^ (x i))
          = ∑ i, (u i * γ + (1 - γ) * (u i * c i)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]; ring
        _ = (∑ i, u i) * γ + (1 - γ) * ∑ i, u i * c i := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = γ + (1 - γ) * ∑ i, u i * c i := by rw [hu_sum, one_mul]
    field_simp [h1γ0.ne']
    linarith
  have hg_avg : g (∑ i, u i * c i) =
      Real.log (1 - δ) / Real.log (1 - γ) * Real.log ((δ - γ) / (1 - γ)) := by
    rw [hc_avg]
    dsimp [g]
    have hsub : 1 - (δ - γ) / (1 - γ) = (1 - δ) / (1 - γ) := by field_simp [h1γ0.ne']; ring
    rw [hsub, Real.log_div h1δ0.ne' h1γ0.ne']
    congr 1
    field_simp [hlogγ_neg.ne]
    ring
  have hg_sum : ∑ i, u i * g (c i) =
      ∑ i, u i * x i * Real.log (1 - (1 - γ) ^ (x i - 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [g]
    rw [← hx_of_c i]
    dsimp [c]; ring
  have hconv : StrictConvexOn ℝ (Set.Icc (1 - (1 - γ) ^ 2) 1) g :=
    strictConvexOn_log_mul_log hγ_mem
  have hle := hconv.convexOn.map_sum_le (t := Finset.univ) (fun i _ ↦ hu_nonneg i) hu_sum
    (fun i _ ↦ hc_mem i)
  have heq_iff := hconv.map_sum_eq_iff_of_nonneg (t := Finset.univ) (fun i _ ↦ hu_nonneg i) hu_sum
    (fun i _ ↦ hc_mem i)
  simp only [smul_eq_mul, hg_avg, hg_sum] at hle heq_iff
  refine ⟨hle, ?_⟩
  rw [eq_comm, heq_iff]
  constructor
  · intro hall
    obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_eq_one hu_nonneg hu_sum
    refine ⟨x i₀, fun i hi ↦ ?_⟩
    have hci : c i = c i₀ :=
      hall (Finset.mem_univ i) hi.ne' (Finset.mem_univ i₀) hi₀.ne'
    rw [hx_of_c i, hx_of_c i₀, hci]
  · rintro ⟨a, ha⟩ j _ hj k _ hk
    have hxj : x j = a := ha j (lt_of_le_of_ne (hu_nonneg j) (Ne.symm hj))
    have hxk : x k = a := ha k (lt_of_le_of_ne (hu_nonneg k) (Ne.symm hk))
    dsimp [c]; rw [hxj, hxk]

/-- Positive-weight equality characterization for Lemma `LM:hard-optimization-core`. -/
theorem hard_optimization_core_eq_iff_of_pos {m : ℕ} {u x : Fin m → ℝ} {δ γ : ℝ}
    (hu_pos : ∀ i, 0 < u i) (hu_sum : ∑ i, u i = 1)
    (hx : ∀ i, 3 ≤ x i) (hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : ∑ i, u i * (1 - (1 - γ) ^ (x i)) = δ) :
    ∑ i, u i * x i * Real.log (1 - (1 - γ) ^ (x i - 1)) =
        Real.log (1 - δ) / Real.log (1 - γ) * Real.log ((δ - γ) / (1 - γ)) ↔
      ∀ i j, x i = x j := by
  rw [(hard_optimization_core (fun i ↦ (hu_pos i).le) hu_sum hx hγ_mem hγ).2]
  constructor
  · rintro ⟨c, hc⟩ i j; rw [hc i (hu_pos i), hc j (hu_pos j)]
  · intro hall
    obtain ⟨i₀, _⟩ := exists_pos_of_sum_eq_one (fun i ↦ (hu_pos i).le) hu_sum
    exact ⟨x i₀, fun i _ ↦ hall i i₀⟩

end HardOptimizationCore

/-! ### Section 4: Monotonicity of the auxiliary function (`LM:increasing-i`) -/

section AuxiliaryMonotonicity

/-- The auxiliary single-variable function from Lemma `LM:increasing-i`:
`optAux r δ x = x + (1 - x) * (1 - δ)^((1 / r) * (log (δ - x) / log (1 - x) - 1))`. -/
def optAux (r δ x : ℝ) : ℝ :=
  x + (1 - x) * (1 - δ) ^ ((1 / r) * (Real.log (δ - x) / Real.log (1 - x) - 1))

lemma optAux_def (r δ x : ℝ) :
    optAux r δ x =
      x + (1 - x) * (1 - δ) ^ ((1 / r) * (Real.log (δ - x) / Real.log (1 - x) - 1)) := by rfl

private lemma hasDerivAt_optAux {r δ x : ℝ} (hr : 0 < r) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hx0 : 0 < x) (hxδ : x < δ) :
    HasDerivAt (optAux r δ)
      (1 + (1 - δ) ^ ((1 / r) * (Real.log (δ - x) / Real.log (1 - x) - 1)) *
        (-1 + (1 - x) * Real.log (1 - δ) / (r * Real.log (1 - x) ^ 2) *
          (Real.log (δ - x) / (1 - x) - Real.log (1 - x) / (δ - x)))) x := by
  have h1δ0 : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hδx0 : 0 < δ - x := sub_pos.mpr hxδ
  have h1x0 : 0 < 1 - x := by linarith [hδ.2]
  have h1x1 : 1 - x < 1 := by linarith
  have hlog1x : Real.log (1 - x) ≠ 0 := (Real.log_neg h1x0 h1x1).ne
  have hd_δx : HasDerivAt (fun t : ℝ ↦ δ - t) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub δ
  have hd_1x : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
  have hd_q : HasDerivAt (fun t : ℝ ↦ Real.log (δ - t) / Real.log (1 - t))
      ((-1 / (δ - x) * Real.log (1 - x) - Real.log (δ - x) * (-1 / (1 - x))) /
        Real.log (1 - x) ^ 2) x :=
    (hd_δx.log hδx0.ne').div (hd_1x.log h1x0.ne') hlog1x
  have hd_E : HasDerivAt
      (fun t : ℝ ↦ (1 / r) * (Real.log (δ - t) / Real.log (1 - t) - 1))
      ((1 / r) * ((-1 / (δ - x) * Real.log (1 - x) - Real.log (δ - x) * (-1 / (1 - x))) /
        Real.log (1 - x) ^ 2)) x :=
    (hd_q.sub_const 1).const_mul (1 / r)
  have hopt_eq : optAux r δ = fun t ↦
      t + (1 - t) * Real.exp (Real.log (1 - δ) *
        ((1 / r) * (Real.log (δ - t) / Real.log (1 - t) - 1))) := by
    ext t; simp only [optAux, Real.rpow_def_of_pos h1δ0]
  rw [hopt_eq]
  have hd_P := (hd_E.const_mul (Real.log (1 - δ))).exp
  have hd_all := (hasDerivAt_id' x).add (hd_1x.mul hd_P)
  convert hd_all using 1
  rw [Real.rpow_def_of_pos h1δ0]
  field_simp [hr.ne', hδx0.ne', h1x0.ne', hlog1x]
  ring

private lemma neg_log_add_mono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    -Real.log u + u ≤ -Real.log v + v := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := hu0.trans_le huv
  have hlog : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
  rw [Real.log_div hv0.ne' hu0.ne'] at hlog
  have hstep : v / u - 1 ≤ v - u := by
    have hnn : 0 ≤ v / u - 1 := sub_nonneg.mpr ((one_le_div hu0).mpr huv)
    have hmul : v / u - 1 ≤ u * (v / u - 1) := le_mul_of_one_le_left hnn hu
    have heq : u * (v / u - 1) = v - u := by field_simp [hu0.ne']
    linarith
  linarith

private lemma deriv_optAux_pos {r δ x : ℝ} (hr : 0 < r) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Ioc (0 : ℝ) (1 - Real.sqrt (1 - δ))) :
    0 < 1 + (1 - δ) ^ ((1 / r) * (Real.log (δ - x) / Real.log (1 - x) - 1)) *
      (-1 + (1 - x) * Real.log (1 - δ) / (r * Real.log (1 - x) ^ 2) *
        (Real.log (δ - x) / (1 - x) - Real.log (1 - x) / (δ - x))) := by
  set s : ℝ := Real.sqrt (1 - δ)
  set b : ℝ := 1 - s
  have h1δ0 : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hs0 : 0 < s := Real.sqrt_pos.mpr h1δ0
  have hsq : s ^ 2 = 1 - δ := Real.sq_sqrt h1δ0.le
  have hs1 : s < 1 := by nlinarith [hδ.1]
  have hb0 : 0 < b := sub_pos.mpr hs1
  have hbδ : b < δ := by nlinarith [hsq, hs0, hs1]
  have hxδ : x < δ := lt_of_le_of_lt hx.2 hbδ
  have hδx0 : 0 < δ - x := sub_pos.mpr hxδ
  have h1x0 : 0 < 1 - x := by linarith [hδ.2]
  have h1x1 : 1 - x < 1 := by linarith [hx.1]
  have hL1 : Real.log (1 - x) < 0 := Real.log_neg h1x0 h1x1
  have hLδ : Real.log (1 - δ) < 0 := Real.log_neg h1δ0 (by linarith [hδ.1])
  have hLdx_lt : Real.log (δ - x) < Real.log (1 - x) :=
    Real.log_lt_log hδx0 (by linarith [hδ.2])
  set E : ℝ := (1 / r) * (Real.log (δ - x) / Real.log (1 - x) - 1)
  set P : ℝ := (1 - δ) ^ E
  set A : ℝ := (1 - x) * Real.log (1 - δ) / (r * Real.log (1 - x) ^ 2) *
    (Real.log (δ - x) / (1 - x) - Real.log (1 - x) / (δ - x))
  have hP0 : 0 < P := Real.rpow_pos_of_pos h1δ0 E
  have hE0 : 0 < E := by
    have hq : 1 < Real.log (δ - x) / Real.log (1 - x) := (one_lt_div_of_neg hL1).mpr hLdx_lt
    exact mul_pos (one_div_pos.mpr hr) (sub_pos.mpr hq)
  -- Step 1: strict exponential bound `1 - P⁻¹ < log (1 - δ) * E`.
  have hstep1 : 1 - P⁻¹ < Real.log (1 - δ) * E := by
    have hy_pos : 0 < -(Real.log (1 - δ) * E) := neg_pos.mpr (mul_neg_of_neg_of_pos hLδ hE0)
    have hexp := Real.add_one_lt_exp hy_pos.ne'
    have hPinv : P⁻¹ = Real.exp (-(Real.log (1 - δ) * E)) := by
      rw [show P = Real.exp (Real.log (1 - δ) * E) from Real.rpow_def_of_pos h1δ0 E,
        Real.exp_neg]
    linarith
  -- Step 2: upper bound `-log ((1 - x) / (δ - x)) + (1 - x) / (δ - x) ≤ hδ_val`.
  set y : ℝ := (1 - x) / (δ - x)
  set hval : ℝ := Real.log b + 1 / b
  have hy_ge1 : 1 ≤ y := (one_le_div hδx0).mpr (by linarith [hδ.2])
  have hy_le : y ≤ 1 / b := by
    have hδb0 : 0 < δ - b := sub_pos.mpr hbδ
    have hratio : (1 - b) / (δ - b) = 1 / b := by
      have hδb_eq : δ - b = s * b := by dsimp [b]; nlinarith [hsq]
      rw [show 1 - b = s by dsimp [b]; ring, hδb_eq]
      field_simp [hs0.ne', hb0.ne']
    rw [← hratio]
    have h1 : y = 1 + (1 - δ) / (δ - x) := by dsimp [y]; field_simp [hδx0.ne']; ring
    have h2 : (1 - b) / (δ - b) = 1 + (1 - δ) / (δ - b) := by field_simp [hδb0.ne']; ring
    rw [h1, h2]
    gcongr
    linarith [hx.2]
  have hφ_le : -Real.log y + y ≤ hval := by
    have hmono := neg_log_add_mono hy_ge1 hy_le
    rwa [one_div, Real.log_inv, neg_neg, ← one_div] at hmono
  have hhval_ge1 : 1 ≤ hval := by
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hb0)
    rw [one_div, Real.log_inv, ← one_div] at h1
    dsimp [hval]; linarith
  -- Step 3: `(hval - 1) * x ≤ 1 - δ`, hence `δ - x ≤ 1 - hval * x ≤ (1 - x)^hval`.
  have hbernoulli : 1 - hval * x ≤ (1 - x) ^ hval := by
    have h := rpow_sub_rpow_le_mul_of_mem_Icc h1x0.le h1x1.le le_rfl (Or.inl hhval_ge1)
    rw [Real.one_rpow] at h
    linarith
  have hlin : δ - x ≤ 1 - hval * x := by
    have hlogb : b * Real.log b ≤ b * (b - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb0) hb0.le
    have hprod_b : (hval - 1) * b ≤ 1 - δ := by
      have hexp : (hval - 1) * b = b * Real.log b + 1 - b := by
        dsimp [hval]; field_simp [hb0.ne']
      have hsq_b : (1 - b) ^ 2 = 1 - δ := by dsimp [b]; simpa using hsq
      nlinarith
    have hprod_x : (hval - 1) * x ≤ (hval - 1) * b :=
      mul_le_mul_of_nonneg_left hx.2 (by linarith)
    linarith
  have hred2 : hval ≤ Real.log (δ - x) / Real.log (1 - x) := by
    have hpow : δ - x ≤ (1 - x) ^ hval := hlin.trans hbernoulli
    have hlog_le : Real.log (δ - x) ≤ hval * Real.log (1 - x) := by
      have := Real.log_le_log hδx0 hpow
      rwa [Real.log_rpow h1x0] at this
    exact (le_div_iff_of_neg hL1).mpr hlog_le
  -- Step 4: combine Steps 2 and 3 to obtain `log (1 - δ) * E ≤ A`, then `0 < 1 + P * (-1 + A)`.
  have hred1 : Real.log (δ - x) - Real.log (1 - x) + (1 - x) / (δ - x) ≤
      Real.log (δ - x) / Real.log (1 - x) := by
    have hlogy : -Real.log y = Real.log (δ - x) - Real.log (1 - x) := by
      dsimp [y]; rw [Real.log_div h1x0.ne' hδx0.ne']; ring
    linarith [hφ_le.trans hred2]
  have hstep2 : Real.log (1 - δ) * E ≤ A := by
    have hcoef_pos : 0 < Real.log (1 - δ) / (r * Real.log (1 - x)) :=
      div_pos_of_neg_of_neg hLδ (mul_neg_of_pos_of_neg hr hL1)
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : Real.log (δ - x) - Real.log (1 - x) ≤
        Real.log (δ - x) / Real.log (1 - x) - (1 - x) / (δ - x)) hcoef_pos.le
    have hL : Real.log (1 - δ) / (r * Real.log (1 - x)) *
        (Real.log (δ - x) - Real.log (1 - x)) = Real.log (1 - δ) * E := by
      dsimp [E]; field_simp [hr.ne', hL1.ne]
    have hR : Real.log (1 - δ) / (r * Real.log (1 - x)) *
        (Real.log (δ - x) / Real.log (1 - x) - (1 - x) / (δ - x)) = A := by
      dsimp [A]; field_simp [hr.ne', hL1.ne, h1x0.ne', hδx0.ne']
    linarith
  have hlt : 1 - P⁻¹ < A := hstep1.trans_le hstep2
  have hmulP := mul_lt_mul_of_pos_left (by linarith : -P⁻¹ < -1 + A) hP0
  rw [mul_neg, mul_inv_cancel₀ hP0.ne'] at hmulP
  linarith

/-- Strict monotonicity strengthening of Lemma `LM:increasing-i`: for every `r > 0` and
`δ ∈ (0, 1)`, `optAux r δ` is strictly increasing on `(0, 1 - √(1 - δ)]`. -/
theorem strictMonoOn_auxOptFun {r δ : ℝ} (hr : 0 < r) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (optAux r δ) (Set.Ioc 0 (1 - Real.sqrt (1 - δ))) := by
  have h1δ0 : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hs0 : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1δ0
  have hs1 : Real.sqrt (1 - δ) < 1 := by nlinarith [Real.sq_sqrt h1δ0.le, hδ.1]
  have hbδ : 1 - Real.sqrt (1 - δ) < δ := by nlinarith [Real.sq_sqrt h1δ0.le, hs0, hs1]
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) ?_ ?_
  · intro x hx
    exact (hasDerivAt_optAux hr hδ hx.1 (lt_of_le_of_lt hx.2 hbδ)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_optAux hr hδ hx.1 (hx.2.trans hbδ)).deriv]
    exact deriv_optAux_pos hr hδ ⟨hx.1, hx.2.le⟩

/-- Lemma `LM:increasing-i`: for every `r > 0` and `δ ∈ (0, 1)`, `optAux r δ` is monotone
increasing on `(0, 1 - √(1 - δ)]`. -/
theorem monotoneOn_auxOptFun {r δ : ℝ} (hr : 0 < r) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    MonotoneOn (optAux r δ) (Set.Ioc 0 (1 - Real.sqrt (1 - δ))) :=
  (strictMonoOn_auxOptFun hr hδ).monotoneOn

end AuxiliaryMonotonicity

/-! ### Section 5: Main analytic optimization theorem (`TH:hard-optimization`) -/

section MainOptimization

/-- The optimization objective
`F(x₁, ..., xₘ) = γ + (1 - γ) ∏ i, (1 - (1 - γ)^(x i - 1))^(u i x i / r)`
from Theorem `TH:hard-optimization`. -/
def optF {m : ℕ} (u x : Fin m → ℝ) (r γ : ℝ) : ℝ :=
  γ + (1 - γ) * ∏ i, (1 - (1 - γ) ^ (x i - 1)) ^ (u i * x i / r)

lemma optF_def {m : ℕ} (u x : Fin m → ℝ) (r γ : ℝ) :
    optF u x r γ = γ + (1 - γ) * ∏ i, (1 - (1 - γ) ^ (x i - 1)) ^ (u i * x i / r) := by rfl

/-- Remark (i) after Theorem `TH:hard-optimization`: on the constant profile `x i = d > 1` with
`r = d / k` and `γ = 1 - (1 - δ)^(1 / d)`, `optF` evaluates identically to `fKr k r δ`. -/
theorem hard_optimization_const_eval {m : ℕ} {u : Fin m → ℝ} {d k r δ γ : ℝ}
    (hu_sum : ∑ i, u i = 1) (hd : 1 < d) (hk : 0 < k) (hr : r = d / k)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ = 1 - (1 - δ) ^ (1 / d)) :
    optF u (fun _ ↦ d) r γ = fKr k r δ := by
  have hd0 : 0 < d := by linarith
  have h1δ0 : 0 < 1 - δ := sub_pos.mpr hδ.2
  have h1δ1 : 1 - δ < 1 := by linarith [hδ.1]
  have hrk : r * k = d := by rw [hr, div_mul_cancel₀ _ hk.ne']
  have h1γ : 1 - γ = (1 - δ) ^ (1 / d) := by linarith
  have hpow : (1 - γ) ^ (d - 1) = (1 - δ) ^ ((d - 1) / d) := by
    rw [h1γ, ← Real.rpow_mul h1δ0.le]
    congr 1; ring
  have hbase : 0 < 1 - (1 - γ) ^ (d - 1) := by
    rw [hpow]
    exact sub_pos.mpr (Real.rpow_lt_one h1δ0.le h1δ1 (div_pos (by linarith) hd0))
  have hexp_sum : ∑ i, u i * d / r = k := by
    calc ∑ i, u i * d / r = (∑ i, u i) * d / r := by rw [← Finset.sum_div, ← Finset.sum_mul]
      _ = d / r := by rw [hu_sum, one_mul]
      _ = k := by rw [hr, div_div_cancel₀ hd0.ne']
  rw [optF_def, ← Real.rpow_sum_of_pos hbase, hexp_sum, hpow, h1γ, hγ, f_kr_def, hrk]

private lemma optAux_eval_rpow {d k r δ : ℝ} (hd : 1 < d) (hk : 0 < k) (hr : r = d / k)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    optAux r δ (1 - (1 - δ) ^ (1 / d)) = fKr k r δ := by
  have hd0 : 0 < d := by linarith
  have h1δ0 : 0 < 1 - δ := sub_pos.mpr hδ.2
  have h1δ1 : 1 - δ < 1 := by linarith [hδ.1]
  have hLδ : Real.log (1 - δ) ≠ 0 := (Real.log_neg h1δ0 h1δ1).ne
  have hrk : r * k = d := by rw [hr, div_mul_cancel₀ _ hk.ne']
  have hr0 : r ≠ 0 := by rw [hr]; exact div_ne_zero hd0.ne' hk.ne'
  set a : ℝ := 1 - δ
  have ha_pow_pos : 0 < a ^ (1 / d) := Real.rpow_pos_of_pos h1δ0 _
  have hfac_pos : 0 < 1 - a ^ ((d - 1) / d) :=
    sub_pos.mpr (Real.rpow_lt_one h1δ0.le h1δ1 (div_pos (by linarith) hd0))
  have hdiff : δ - (1 - a ^ (1 / d)) = a ^ (1 / d) * (1 - a ^ ((d - 1) / d)) := by
    have hmul : a ^ (1 / d) * a ^ ((d - 1) / d) = a := by
      rw [← Real.rpow_add h1δ0, show 1 / d + (d - 1) / d = 1 by field_simp [hd0.ne']; ring,
        Real.rpow_one]
    dsimp [a] at hmul ⊢; linarith
  have h1sub : 1 - (1 - a ^ (1 / d)) = a ^ (1 / d) := by ring
  have hlog_ratio : (1 / r) * (Real.log (δ - (1 - a ^ (1 / d))) /
      Real.log (1 - (1 - a ^ (1 / d))) - 1) =
      k * Real.log (1 - a ^ ((d - 1) / d)) / Real.log a := by
    rw [hdiff, h1sub, Real.log_mul ha_pow_pos.ne' hfac_pos.ne', Real.log_rpow h1δ0]
    field_simp [hd0.ne', hr0, hLδ]
    rw [← hrk]; ring
  have hrpow : a ^ (k * Real.log (1 - a ^ ((d - 1) / d)) / Real.log a) =
      (1 - a ^ ((d - 1) / d)) ^ k := by
    rw [Real.rpow_def_of_pos h1δ0, Real.rpow_def_of_pos hfac_pos]
    congr 1
    field_simp [hLδ]
  rw [optAux_def, hlog_ratio, h1sub, hrpow, f_kr_def, hrk]

private lemma optF_eq_exp {m : ℕ} {u x : Fin m → ℝ} {r γ : ℝ}
    (hx : ∀ i, 1 < x i) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    optF u x r γ = γ + (1 - γ) *
      Real.exp ((1 / r) * ∑ i, u i * x i * Real.log (1 - (1 - γ) ^ (x i - 1))) := by
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ.2
  have h1γ1 : 1 - γ < 1 := by linarith [hγ.1]
  rw [optF_def]
  congr 2
  have hterm : ∀ i : Fin m, (1 - (1 - γ) ^ (x i - 1)) ^ (u i * x i / r) =
      Real.exp ((1 / r) * (u i * x i * Real.log (1 - (1 - γ) ^ (x i - 1)))) := fun i ↦ by
    have hpos : 0 < 1 - (1 - γ) ^ (x i - 1) :=
      sub_pos.mpr (Real.rpow_lt_one h1γ0.le h1γ1 (by linarith [hx i]))
    rw [Real.rpow_def_of_pos hpos]
    congr 1; ring
  simp_rw [hterm]
  rw [← Real.exp_sum, ← Finset.mul_sum]

private lemma exp_core_rhs_eq_optAux {r δ γ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hγδ : γ < δ) :
    γ + (1 - γ) * Real.exp ((1 / r) *
        (Real.log (1 - δ) / Real.log (1 - γ) * Real.log ((δ - γ) / (1 - γ)))) =
      optAux r δ γ := by
  have h1δ0 : 0 < 1 - δ := sub_pos.mpr hδ.2
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hδγ0 : 0 < δ - γ := sub_pos.mpr hγδ
  have hLγ : Real.log (1 - γ) ≠ 0 := (Real.log_neg h1γ0 (by linarith [hγ.1])).ne
  rw [optAux_def, Real.rpow_def_of_pos h1δ0, Real.log_div hδγ0.ne' h1γ0.ne']
  congr 3
  field_simp [hLγ]

/-- Theorem `TH:hard-optimization`: for probability weights `u`, exponents `x i ≥ 3`, `k > 0`,
`d = ∑ i, x i * u i`, `r = d / k`, and `γ ∈ (0, 1)` solving `∑ i, u i * (1 - (1 - γ)^(x i)) = δ`,
we have `fKr k r δ ≤ optF u x r γ`, with equality iff `x i = d` for every `i` with `0 < u i`. -/
theorem hard_optimization {m : ℕ} {u x : Fin m → ℝ} {k d r δ γ : ℝ}
    (hu_nonneg : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1)
    (hk : 0 < k) (hx : ∀ i, 3 ≤ x i)
    (hd : d = ∑ i, x i * u i) (hr : r = d / k)
    (hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : ∑ i, u i * (1 - (1 - γ) ^ (x i)) = δ) :
    fKr k r δ ≤ optF u x r γ ∧
      (optF u x r γ = fKr k r δ ↔ ∀ i, 0 < u i → x i = d) := by
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by linarith [hx i]
  have hx_gt1 : ∀ i, 1 < x i := fun i ↦ by linarith [hx i]
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := hγ ▸ gamma_sum_mem_Ioo hu_nonneg hu_sum hx_pos hγ_mem
  have h1δ0 : 0 < 1 - δ := sub_pos.mpr hδ.2
  have h1δ1 : 1 - δ < 1 := by linarith [hδ.1]
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ_mem.2
  have hd_ge3 : 3 ≤ d := by
    rw [hd]
    calc (3 : ℝ) = ∑ i, 3 * u i := by rw [← Finset.mul_sum, hu_sum, mul_one]
      _ ≤ ∑ i, x i * u i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx i) (hu_nonneg i)
  have hd1 : 1 < d := by linarith
  have hd0 : 0 < d := by linarith
  have hr0 : 0 < r := by rw [hr]; exact div_pos hd0 hk
  have hgb := gamma_bounds hu_nonneg hu_sum (by norm_num : (0 : ℝ) < 3) hx hd hγ_mem hγ
  have hγ_le_sqrt : γ ≤ 1 - Real.sqrt (1 - δ) := by
    have hpow : Real.sqrt (1 - δ) ≤ (1 - δ) ^ (1 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge h1δ0 h1δ1.le (by norm_num)
    linarith [hgb.2]
  have hγδ : γ < δ := by
    have hpow : (1 - δ) ^ (1 : ℝ) < (1 - δ) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt h1δ0 h1δ1 (by norm_num)
    rw [Real.rpow_one] at hpow
    linarith [hgb.2]
  have hx0_pos : 0 < 1 - (1 - δ) ^ (1 / d) :=
    sub_pos.mpr (Real.rpow_lt_one h1δ0.le h1δ1 (one_div_pos.mpr hd0))
  have hx0_le : 1 - (1 - δ) ^ (1 / d) ≤ 1 - Real.sqrt (1 - δ) := hgb.1.trans hγ_le_sqrt
  have hcore := hard_optimization_core hu_nonneg hu_sum hx hγ_mem hγ
  have hF_ge_aux : optAux r δ γ ≤ optF u x r γ := by
    rw [optF_eq_exp hx_gt1 hγ_mem, ← exp_core_rhs_eq_optAux hδ hγ_mem hγδ]
    gcongr
    exact hcore.1
  have haux_ge_fkr : fKr k r δ ≤ optAux r δ γ := by
    rw [← optAux_eval_rpow hd1 hk hr hδ]
    exact monotoneOn_auxOptFun hr0 hδ ⟨hx0_pos, hx0_le⟩ ⟨hγ_mem.1, hγ_le_sqrt⟩ hgb.1
  refine ⟨haux_ge_fkr.trans hF_ge_aux, ?_⟩
  constructor
  · intro heq
    have hF_eq_aux : optF u x r γ = optAux r δ γ := le_antisymm (by linarith) hF_ge_aux
    rw [optF_eq_exp hx_gt1 hγ_mem, ← exp_core_rhs_eq_optAux hδ hγ_mem hγδ] at hF_eq_aux
    have hf_eq : ∑ i, u i * x i * Real.log (1 - (1 - γ) ^ (x i - 1)) =
        Real.log (1 - δ) / Real.log (1 - γ) * Real.log ((δ - γ) / (1 - γ)) := by
      have h1 : Real.exp ((1 / r) * ∑ i, u i * x i * Real.log (1 - (1 - γ) ^ (x i - 1))) =
          Real.exp ((1 / r) *
            (Real.log (1 - δ) / Real.log (1 - γ) * Real.log ((δ - γ) / (1 - γ)))) :=
        mul_left_cancel₀ h1γ0.ne' (add_left_cancel hF_eq_aux)
      exact mul_left_cancel₀ (one_div_ne_zero hr0.ne') (Real.exp_injective h1)
    obtain ⟨c, hc⟩ := hcore.2.mp hf_eq
    have hdc : d = c := by
      rw [hd]
      calc ∑ i, x i * u i = ∑ i, c * u i := Finset.sum_congr rfl fun i _ ↦ by
            rcases eq_or_lt_of_le (hu_nonneg i) with hui | hui
            · simp [← hui]
            · rw [hc i hui]
        _ = c := by rw [← Finset.mul_sum, hu_sum, mul_one]
    exact fun i hi ↦ (hc i hi).trans hdc.symm
  · intro hall
    have hδ_eq : 1 - (1 - γ) ^ d = δ := by
      rw [← hγ]
      calc 1 - (1 - γ) ^ d = ∑ i, u i * (1 - (1 - γ) ^ d) := by
            rw [← Finset.sum_mul, hu_sum, one_mul]
        _ = ∑ i, u i * (1 - (1 - γ) ^ (x i)) := Finset.sum_congr rfl fun i _ ↦ by
            rcases eq_or_lt_of_le (hu_nonneg i) with hui | hui
            · simp [← hui]
            · rw [hall i hui]
    have hγ_eq : γ = 1 - (1 - δ) ^ (1 / d) := by
      have hpow : (1 - γ) ^ d = 1 - δ := by linarith
      have h1 : 1 - γ = (1 - δ) ^ (1 / d) := by
        rw [← hpow, ← Real.rpow_mul h1γ0.le, mul_one_div_cancel hd0.ne', Real.rpow_one]
      linarith
    have hF_eq : optF u x r γ = optF u (fun _ ↦ d) r γ := by
      rw [optF_def, optF_def]
      congr 2
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rcases eq_or_lt_of_le (hu_nonneg i) with hui | hui
      · simp [← hui]
      · rw [hall i hui]
    rw [hF_eq, hard_optimization_const_eval hu_sum hd1 hk hr hδ hγ_eq]

/-- Positive-weight equality characterization for Theorem `TH:hard-optimization`. -/
theorem hard_optimization_eq_iff_of_pos {m : ℕ} {u x : Fin m → ℝ} {k d r δ γ : ℝ}
    (hu_pos : ∀ i, 0 < u i) (hu_sum : ∑ i, u i = 1)
    (hk : 0 < k) (hx : ∀ i, 3 ≤ x i)
    (hd : d = ∑ i, x i * u i) (hr : r = d / k)
    (hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : ∑ i, u i * (1 - (1 - γ) ^ (x i)) = δ) :
    optF u x r γ = fKr k r δ ↔ ∀ i, x i = d := by
  rw [(hard_optimization (fun i ↦ (hu_pos i).le) hu_sum hk hx hd hr hγ_mem hγ).2]
  exact ⟨fun h i ↦ h i (hu_pos i), fun h i _ ↦ h i⟩

end MainOptimization

end

end Papers.arxiv_2601_20039
