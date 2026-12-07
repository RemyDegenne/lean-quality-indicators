/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.OnePhaseStefan.HeatKernelBounds
public import PaperLib.Analysis.PDE.OnePhaseStefan.SingleLayerPotential
public import PaperLib.Analysis.PDE.OnePhaseStefan.LayerRepresentation
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.PDE.OnePhaseStefan.InitialPotential
import PaperLib.Analysis.PDE.OnePhaseStefan.VolterraContraction
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Up-to-the-Boundary `C^{2,1}` Regularity for Smooth-Flux Stefan Layer Potentials

We establish up-to-the-boundary `C^{2,1}` regularity on jump-free open time intervals `(a, b)`
where the boundary heat flux is `C^1`, for any moving-boundary single-phase Stefan layer potential
whose free boundary curve `s` and interface density `v` are `C^1` on `(a, b)`.

## Main results

- `PaperLib.StefanProblem.fixedWall_curvePotential_c21_up_to_zero`: time differentiability and
  joint continuity up to the fixed wall `x = 0` for the fixed-wall single-layer heat potential
  with `C^1` flux on `(a, b)`.
- `PaperLib.StefanProblem.movingCurve_potentialXX_ibp`: integration-by-parts decomposition of the
  second spatial derivative `S_{xx}` of a moving-curve single-layer potential for `x < s(t)`.
- `PaperLib.StefanProblem.tendsto_movingCurve_potentialXX_lt`: existence and continuity of the
  joint left-sided boundary limit of `S_{xx}(x, t)` as `(x, t) → (s(t₀), t₀)` from `{x < s(t)}`.
- `PaperLib.StefanProblem.stefanLayerTemp_smooth_flux_regularity`: up-to-the-boundary `C^{2,1}`
  regularity on `{(x, t) | t ∈ (a, b), x ∈ [0, s(t)]}` for the unit-diffusivity Stefan layer
  temperature potential.
- `PaperLib.StefanProblem.scaled_stefanLayerTemp_smooth_flux_regularity`: general-diffusivity
  (`α > 0`) and melting-temperature-offset (`Tm : ℝ`) regularity wrapper matching the classical
  Stefan smooth-flux regularity interface.

## References

- J. R. Cannon, *The One-Dimensional Heat Equation*, Encyclopedia of Mathematics and its
  Applications, Vol. 23, Addison-Wesley, 1984.
- A. Fasano and M. Primicerio, *General free-boundary problems for the heat equation, I*,
  J. Math. Anal. Appl. **57** (1977), 694–723.
- D. Kinderlehrer and L. Nirenberg, *Regularity in free boundary problems*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **4** (1977), 373–391.
-/

public section

namespace PaperLib.StefanProblem

open Filter MeasureTheory Topology
open PaperLib.PDE

/-! ### Private auxiliary lemmas -/

private theorem indicator_Icc_aestronglyMeasurable_and_bdd {a₁ b₁ T : ℝ} {f : ℝ → ℝ}
    (hab₁ : a₁ < b₁) (hf : ContinuousOn f (Set.Icc a₁ b₁)) :
    AEStronglyMeasurable (Set.indicator (Set.Icc a₁ b₁) f) (volume.restrict (Set.Ioc 0 T)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Set.Icc 0 T, |Set.indicator (Set.Icc a₁ b₁) f τ| ≤ M := by
  have hmeas : AEStronglyMeasurable (Set.indicator (Set.Icc a₁ b₁) f)
      (volume.restrict (Set.Ioc 0 T)) :=
    ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
      (hf.aestronglyMeasurable measurableSet_Icc)).restrict
  obtain ⟨τm, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a₁, Set.left_mem_Icc.mpr hab₁.le⟩
    (continuous_abs.comp_continuousOn hf)
  refine ⟨hmeas, |f τm|, abs_nonneg _, fun τ _ ↦ ?_⟩
  by_cases hτ : τ ∈ Set.Icc a₁ b₁
  · rw [Set.indicator_of_mem hτ]
    exact hmax hτ
  · rw [Set.indicator_of_notMem hτ, abs_zero]
    exact abs_nonneg _

private theorem continuousOn_integral_causalHeatKernelXX_head {a₁ b₁ T M : ℝ} {γ μ : ℝ → ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁T : b₁ < T)
    (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Set.Ioc 0 T)))
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..a₁, causalHeatKernelXX (p.1 - γ τ) (p.2 - τ) * μ τ)
      (Set.univ ×ˢ Set.Ioo a₁ b₁) := by
  have : 0 ≤ M := (abs_nonneg _).trans (hμ_bdd 0 ⟨le_rfl, by linarith⟩)
  rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
  dsimp only at ht₀
  refine ContinuousAt.continuousWithinAt ?_
  set δ : ℝ := (t₀ - a₁) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr ht₀.1)
  have hnhds : {p : ℝ × ℝ | t₀ - δ < p.2} ∈ 𝓝 (x₀, t₀) :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds
      (show t₀ - δ < t₀ by dsimp only [δ]; linarith [ht₀.1])
  set C : ℝ := (1 / (2 * Real.sqrt Real.pi * δ * Real.sqrt δ)) * M
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hnhds] with p hp
    have hK_cont : ContinuousOn (fun τ ↦ causalHeatKernelXX (p.1 - γ τ) (p.2 - τ))
        (Set.Icc 0 a₁) := by
      intro τ hτ
      have hpos : 0 < p.2 - τ := by
        have : t₀ - δ = a₁ + δ := by dsimp [δ]; ring
        linarith [hp, hτ.2]
      have hcontK := (continuousAt_causalHeatKernel_of_pos (p.1 - γ τ) hpos).2.2
      have harg : ContinuousWithinAt (fun u ↦ (p.1 - γ u, p.2 - u)) (Set.Icc 0 a₁) τ :=
        (continuousWithinAt_const.sub
          (hγ.mono (Set.Icc_subset_Icc_right (by linarith)) τ hτ)).prodMk
          (continuousWithinAt_const.sub continuousWithinAt_id)
      exact hcontK.comp_continuousWithinAt (f := fun u ↦ (p.1 - γ u, p.2 - u)) harg
    have hK_meas : AEStronglyMeasurable (fun τ ↦ causalHeatKernelXX (p.1 - γ τ) (p.2 - τ))
        (volume.restrict (Set.Ioc 0 a₁)) :=
      (hK_cont.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
    have hμ_sub : AEStronglyMeasurable μ (volume.restrict (Set.Ioc 0 a₁)) :=
      hμ_meas.mono_set (Set.Ioc_subset_Ioc_right (by linarith))
    rw [Set.uIoc_of_le ha₁.le]
    exact hK_meas.mul hμ_sub
  · filter_upwards [hnhds] with p hp
    refine ae_of_all _ fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le ha₁.le] at hτ
    have hδ_le : δ ≤ p.2 - τ := by
      have : t₀ - δ = a₁ + δ := by dsimp [δ]; ring
      linarith [hp, hτ.2]
    have hpos : 0 < p.2 - τ := hδ.trans_le hδ_le
    rw [Real.norm_eq_abs, abs_mul]
    have hden : 2 * Real.sqrt Real.pi * δ * Real.sqrt δ ≤
        2 * Real.sqrt Real.pi * (p.2 - τ) * Real.sqrt (p.2 - τ) := by
      have hs := Real.sqrt_le_sqrt hδ_le
      have h2 : 2 * Real.sqrt Real.pi * δ ≤ 2 * Real.sqrt Real.pi * (p.2 - τ) :=
        mul_le_mul_of_nonneg_left hδ_le (by positivity)
      exact mul_le_mul h2 hs (by positivity) (by positivity)
    have hk : |causalHeatKernelXX (p.1 - γ τ) (p.2 - τ)| ≤
        1 / (2 * Real.sqrt Real.pi * δ * Real.sqrt δ) :=
      (abs_causalHeatKernelXX_le (p.1 - γ τ) hpos).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
    exact mul_le_mul hk (hμ_bdd τ ⟨hτ.1.le, by linarith [hτ.2]⟩) (abs_nonneg _) (by positivity)
  · refine ae_of_all _ fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le ha₁.le] at hτ
    have hpos : 0 < t₀ - τ := by linarith [ht₀.1, hτ.2]
    have hcontK := (continuousAt_causalHeatKernel_of_pos (x₀ - γ τ) hpos).2.2
    have harg : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 - γ τ, p.2 - τ)) (x₀, t₀) :=
      ((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.sub continuous_const)).continuousAt
    exact (hcontK.comp_of_eq harg rfl).mul continuousAt_const

private theorem hasDerivAt_integral_causalHeatKernel_head {a₁ T Mq : ℝ} {q : ℝ → ℝ}
    (ha₁ : 0 < a₁) (ha₁T : a₁ < T)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Set.Ioc 0 T)))
    (hq_bdd : ∀ τ ∈ Set.Icc 0 T, |q τ| ≤ Mq) (x : ℝ) {t : ℝ} (ht : a₁ < t) :
    HasDerivAt
      (fun τ ↦ ∫ u in (0 : ℝ)..a₁, causalHeatKernel x (τ - u) * q u)
      (∫ u in (0 : ℝ)..a₁, causalHeatKernelXX x (t - u) * q u) t := by
  have : 0 ≤ Mq := (abs_nonneg _).trans (hq_bdd 0 ⟨le_rfl, by linarith⟩)
  set δ : ℝ := (t - a₁) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr ht)
  set C : ℝ := (1 / (2 * Real.sqrt Real.pi * δ * Real.sqrt δ)) * Mq
  have hball : Metric.ball t δ ∈ 𝓝 t := Metric.ball_mem_nhds t hδ
  have hq_sub : AEStronglyMeasurable q (volume.restrict (Set.Ioc 0 a₁)) :=
    hq_meas.mono_set (Set.Ioc_subset_Ioc_right ha₁T.le)
  have hF_meas : ∀ᶠ τ in 𝓝 t,
      AEStronglyMeasurable (fun u ↦ causalHeatKernel x (τ - u) * q u)
        (volume.restrict (Set.uIoc 0 a₁)) := by
    filter_upwards [hball] with τ hτ
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have hK_cont : ContinuousOn (fun u ↦ causalHeatKernel x (τ - u)) (Set.Icc 0 a₁) := by
      intro u hu
      have hpos : 0 < τ - u := by
        have h1 : t - δ < τ := by linarith [(abs_lt.mp hτ).1]
        have h2 : t - δ = a₁ + δ := by dsimp [δ]; ring
        linarith [hu.2]
      have harg : ContinuousWithinAt (fun v ↦ (x, τ - v)) (Set.Icc 0 a₁) u :=
        continuousWithinAt_const.prodMk (continuousWithinAt_const.sub continuousWithinAt_id)
      exact (continuousAt_causalHeatKernel_of_pos x hpos).1.comp_continuousWithinAt
        (f := fun v ↦ (x, τ - v)) harg
    rw [Set.uIoc_of_le ha₁.le]
    exact ((hK_cont.aestronglyMeasurable measurableSet_Icc).mono_set
      Set.Ioc_subset_Icc_self).mul hq_sub
  have hF_int : IntervalIntegrable (fun u ↦ causalHeatKernel x (t - u) * q u) volume 0 a₁ := by
    have h0 := intervalIntegrable_curveKernel_mul (γ := fun _ ↦ 0) le_rfl ha₁.le ha₁T.le
      continuousOn_const hq_meas hq_bdd x t
    simpa only [sub_zero] using h0
  have hF'_meas : AEStronglyMeasurable (fun u ↦ causalHeatKernelXX x (t - u) * q u)
      (volume.restrict (Set.uIoc 0 a₁)) := by
    have hK_cont : ContinuousOn (fun u ↦ causalHeatKernelXX x (t - u)) (Set.Icc 0 a₁) := by
      intro u hu
      have hpos : 0 < t - u := by linarith [hu.2]
      have harg : ContinuousWithinAt (fun v ↦ (x, t - v)) (Set.Icc 0 a₁) u :=
        continuousWithinAt_const.prodMk (continuousWithinAt_const.sub continuousWithinAt_id)
      exact (continuousAt_causalHeatKernel_of_pos x hpos).2.2.comp_continuousWithinAt
        (f := fun v ↦ (x, t - v)) harg
    rw [Set.uIoc_of_le ha₁.le]
    exact ((hK_cont.aestronglyMeasurable measurableSet_Icc).mono_set
      Set.Ioc_subset_Icc_self).mul hq_sub
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun τ u ↦ causalHeatKernelXX x (τ - u) * q u) hball hF_meas hF_int
    hF'_meas (bound := fun _ ↦ C) ?_ intervalIntegrable_const ?_).2
  · refine ae_of_all _ fun u hu τ hτ ↦ ?_
    rw [Set.uIoc_of_le ha₁.le] at hu
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have hδ_le : δ ≤ τ - u := by
      have h1 : t - δ < τ := by linarith [(abs_lt.mp hτ).1]
      have h2 : t - δ = a₁ + δ := by dsimp [δ]; ring
      linarith [hu.2]
    have hpos : 0 < τ - u := hδ.trans_le hδ_le
    rw [Real.norm_eq_abs, abs_mul]
    have hden : 2 * Real.sqrt Real.pi * δ * Real.sqrt δ ≤
        2 * Real.sqrt Real.pi * (τ - u) * Real.sqrt (τ - u) := by
      have hs := Real.sqrt_le_sqrt hδ_le
      have h2 : 2 * Real.sqrt Real.pi * δ ≤ 2 * Real.sqrt Real.pi * (τ - u) :=
        mul_le_mul_of_nonneg_left hδ_le (by positivity)
      exact mul_le_mul h2 hs (by positivity) (by positivity)
    have hk : |causalHeatKernelXX x (τ - u)| ≤ 1 / (2 * Real.sqrt Real.pi * δ * Real.sqrt δ) :=
      (abs_causalHeatKernelXX_le x hpos).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
    exact mul_le_mul hk (hq_bdd u ⟨hu.1.le, hu.2.trans ha₁T.le⟩) (abs_nonneg _) (by positivity)
  · refine ae_of_all _ fun u hu τ hτ ↦ ?_
    rw [Set.uIoc_of_le ha₁.le] at hu
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have hpos : 0 < τ - u := by
      have h1 : t - δ < τ := by linarith [(abs_lt.mp hτ).1]
      have h2 : t - δ = a₁ + δ := by dsimp [δ]; ring
      linarith [hu.2]
    have hk := hasDerivAt_causalHeatKernel_t_pos x hpos
    have hsub : HasDerivAt (fun s ↦ s - u) 1 τ := (hasDerivAt_id' τ).sub_const u
    have h1 := hk.comp τ hsub
    have hcomp : HasDerivAt (fun s ↦ causalHeatKernel x (s - u))
        (causalHeatKernelXX x (τ - u)) τ :=
      h1.congr_deriv (mul_one _)
    exact hcomp.mul_const (q u)

private theorem hasDerivAt_fixedWall_tail {a b a₁ b₁ : ℝ} {q : ℝ → ℝ}
    (ha₁ : a < a₁) (hb₁ : b₁ < b) (hq_c1 : ContDiffOn ℝ 1 q (Set.Ioo a b))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo a₁ b₁) :
    HasDerivAt
      (fun τ ↦ ∫ u in a₁..τ, causalHeatKernel x (τ - u) * q u)
      (causalHeatKernel x (t - a₁) * q a₁ +
        ∫ u in a₁..t, causalHeatKernel x (t - u) * deriv q u) t := by
  have hq_diff : ∀ y ∈ Set.Ioo a b, HasDerivAt q (deriv q y) y := fun y hy ↦
    ((hq_c1.differentiableOn one_ne_zero y hy).differentiableAt
      (isOpen_Ioo.mem_nhds hy)).hasDerivAt
  have hq'_cont : ContinuousOn (deriv q) (Set.Ioo a b) := by
    have h1 := hq_c1.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl
    refine h1.congr fun y hy ↦ ?_
    exact (derivWithin_of_isOpen isOpen_Ioo hy).symm
  have hq_cont : ContinuousOn q (Set.Ioo a b) := hq_c1.continuousOn
  set h₀ : ℝ := min ((t - a₁) / 2) (min ((b₁ - t) / 2) ((a₁ - a) / 2))
  have hh₀ : 0 < h₀ := by
    dsimp [h₀]
    have h1 : 0 < (t - a₁) / 2 := half_pos (sub_pos.mpr ht.1)
    have h2 : 0 < (b₁ - t) / 2 := half_pos (sub_pos.mpr ht.2)
    have h3 : 0 < (a₁ - a) / 2 := half_pos (sub_pos.mpr ha₁)
    exact lt_min h1 (lt_min h2 h3)
  have hh₀_1 : h₀ ≤ (t - a₁) / 2 := min_le_left _ _
  have hh₀_2 : h₀ ≤ (b₁ - t) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hh₀_3 : h₀ ≤ (a₁ - a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set a₂ : ℝ := a₁ - h₀
  have hIcc_sub : Set.Icc a₂ b₁ ⊆ Set.Ioo a b := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hq'_cont2 : ContinuousOn (deriv q) (Set.Icc a₂ b₁) := hq'_cont.mono hIcc_sub
  have hq_cont2 : ContinuousOn q (Set.Icc a₂ b₁) := hq_cont.mono hIcc_sub
  obtain ⟨τL, _, hmax_q'⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a₁, by dsimp [a₂]; linarith, ht.1.le.trans ht.2.le⟩
    (continuous_abs.comp_continuousOn hq'_cont2)
  set Lq : ℝ := |deriv q τL|
  have hLq_nn : 0 ≤ Lq := abs_nonneg _
  have hq_lip : ∀ y₁ ∈ Set.Icc a₂ b₁, ∀ y₂ ∈ Set.Icc a₂ b₁, |q y₁ - q y₂| ≤ Lq * |y₁ - y₂| := by
    intro y₁ hy₁ y₂ hy₂
    have hmv := (convex_Icc a₂ b₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := q) (f' := deriv q) (C := Lq)
      (fun y hy ↦ (hq_diff y (hIcc_sub hy)).hasDerivWithinAt)
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hmax_q' hy) hy₂ hy₁
    simpa only [Real.norm_eq_abs] using hmv
  have hrew : ∀ τ, ∫ u in a₁..τ, causalHeatKernel x (τ - u) * q u =
      ∫ σ in (0 : ℝ)..(τ - a₁), causalHeatKernel x σ * q (τ - σ) := fun τ ↦ by
    have h := intervalIntegral.integral_comp_sub_left
      (fun σ ↦ causalHeatKernel x σ * q (τ - σ)) τ (a := a₁) (b := τ)
    simpa only [sub_self, sub_sub_cancel] using h
  have hrew_deriv : ∫ u in a₁..t, causalHeatKernel x (t - u) * deriv q u =
      ∫ σ in (0 : ℝ)..(t - a₁), causalHeatKernel x σ * deriv q (t - σ) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun σ ↦ causalHeatKernel x σ * deriv q (t - σ)) t (a := a₁) (b := t)
    simpa only [sub_self, sub_sub_cancel] using h
  have hint_ker_cont : ∀ c : ℝ, 0 < c → ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 c) →
      IntervalIntegrable (fun σ ↦ causalHeatKernel x σ * g σ) volume 0 c := by
    intro c hc g hg
    obtain ⟨σm, _, hmax_g⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr hc.le⟩
      (continuous_abs.comp_continuousOn hg)
    set Mg : ℝ := |g σm|
    have hdom : IntervalIntegrable
        (fun σ ↦ ((2 * Real.sqrt Real.pi)⁻¹ * Mg) * (Real.sqrt σ)⁻¹) volume 0 c := by
      have h0 := (intervalIntegrable_inv_sqrt_sub (b := c) (a := 0) hc.le).const_mul
        ((2 * Real.sqrt Real.pi)⁻¹ * Mg)
      have hcomp := IntervalIntegrable.comp_sub_left h0 c
      simpa only [sub_self, sub_zero, sub_sub_cancel] using hcomp.symm
    have hK_meas : AEStronglyMeasurable (fun σ ↦ causalHeatKernel x σ)
        (volume.restrict (Set.Ioc 0 c)) := by
      have hKc : ContinuousOn (fun σ ↦ causalHeatKernel x σ) (Set.Ioo 0 c) := fun σ hσ ↦
        ((continuousAt_causalHeatKernel_of_pos x hσ.1).1.comp_of_eq
          (continuous_const.prodMk continuous_id).continuousAt rfl).continuousWithinAt
      have h1 : AEStronglyMeasurable (fun σ ↦ causalHeatKernel x σ)
          (volume.restrict (Set.Ioo 0 c)) :=
        hKc.aestronglyMeasurable measurableSet_Ioo
      have h2 : volume.restrict (Set.Ioc 0 c) = volume.restrict (Set.Ioo 0 c) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      rw [h2]; exact h1
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 c)) :=
      (hg.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le] at hdom ⊢
    refine hdom.mono' (hK_meas.mul hg_meas)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (causalHeatKernel_pos x hσ.1)]
    have hk_le : causalHeatKernel x σ ≤ (2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt σ)⁻¹ := by
      refine (causalHeatKernel_le x hσ.1).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        mul_inv]
    calc
      causalHeatKernel x σ * |g σ| ≤
          ((2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt σ)⁻¹) * Mg :=
        mul_le_mul hk_le (hmax_g ⟨hσ.1.le, hσ.2⟩) (abs_nonneg _) (by positivity)
      _ = ((2 * Real.sqrt Real.pi)⁻¹ * Mg) * (Real.sqrt σ)⁻¹ := by ring
  rw [hasDerivAt_iff_tendsto_slope_zero, hrew_deriv]
  have hfirst_main : Tendsto
      (fun h : ℝ ↦ h⁻¹ * ∫ σ in (t - a₁)..(t + h - a₁), causalHeatKernel x σ * q a₁)
      (𝓝[≠] 0) (𝓝 (causalHeatKernel x (t - a₁) * q a₁)) := by
    have hK_cont_on : ContinuousOn (fun σ ↦ causalHeatKernel x σ * q a₁) (Set.Ioi (0 : ℝ)) :=
      fun σ hσ ↦
        (((continuousAt_causalHeatKernel_of_pos x hσ).1.comp_of_eq
          (continuous_const.prodMk continuous_id).continuousAt rfl).mul
          continuousAt_const).continuousWithinAt
    have hK_cont_at : ContinuousAt (fun σ ↦ causalHeatKernel x σ * q a₁) (t - a₁) :=
      hK_cont_on.continuousAt (isOpen_Ioi.mem_nhds (sub_pos.mpr ht.1))
    have hftc : HasDerivAt (fun τ ↦ ∫ σ in (t - a₁)..(τ - a₁), causalHeatKernel x σ * q a₁)
        (causalHeatKernel x (t - a₁) * q a₁) t := by
      have hsm : StronglyMeasurableAtFilter (fun σ ↦ causalHeatKernel x σ * q a₁)
          (𝓝 (t - a₁)) volume :=
        hK_cont_on.stronglyMeasurableAtFilter isOpen_Ioi (t - a₁) (sub_pos.mpr ht.1)
      have h1 : HasDerivAt (fun u ↦ ∫ σ in (t - a₁)..u, causalHeatKernel x σ * q a₁)
          (causalHeatKernel x (t - a₁) * q a₁) (t - a₁) :=
        intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hsm hK_cont_at
      have hsub : HasDerivAt (fun τ ↦ τ - a₁) 1 t := (hasDerivAt_id' t).sub_const a₁
      exact (h1.comp t hsub).congr_deriv (mul_one _)
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hftc
    refine hslope.congr' (Eventually.of_forall fun h ↦ ?_)
    simp only [smul_eq_mul, intervalIntegral.integral_same, sub_zero]
  have hfirst_err : Tendsto
      (fun h : ℝ ↦ h⁻¹ *
        ∫ σ in (t - a₁)..(t + h - a₁), causalHeatKernel x σ * (q (t + h - σ) - q a₁))
      (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set BK : ℝ := (Real.sqrt (4 * Real.pi * ((t - a₁) / 2)))⁻¹
    have hBK_nn : 0 ≤ BK := by positivity
    set δ₁ : ℝ := min h₀ (ε / (BK * Lq + 1))
    have hδ₁ : 0 < δ₁ := lt_min hh₀ (div_pos hε (by positivity))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ₁)]
      with h hne hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    have hh_lt : |h| < h₀ := hball.trans_le (min_le_left _ _)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv]
    have hbound : |∫ σ in (t - a₁)..(t + h - a₁),
        causalHeatKernel x σ * (q (t + h - σ) - q a₁)| ≤ (BK * Lq * |h|) * |h| := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := BK * Lq * |h|)
        (f := fun σ ↦ causalHeatKernel x σ * (q (t + h - σ) - q a₁))
        (a := t - a₁) (b := t + h - a₁) fun σ hσ ↦ ?_
      · rw [Real.norm_eq_abs] at h1
        have hsub : |(t + h - a₁) - (t - a₁)| = |h| := by ring_nf
        simpa only [hsub] using h1
      · have hσ_mem : σ ∈ Set.uIcc (t - a₁) (t + h - a₁) := Set.uIoc_subset_uIcc hσ
        have hσ_lo : (t - a₁) / 2 ≤ σ := by
          rcases Set.mem_uIcc.mp hσ_mem with ⟨h1, _⟩ | ⟨h1, _⟩
          · linarith [ht.1]
          · linarith [(abs_lt.mp hh_lt).1, hh₀_1]
        have hσ_pos : 0 < σ := (half_pos (sub_pos.mpr ht.1)).trans_le hσ_lo
        have harg_mem : t + h - σ ∈ Set.Icc a₂ b₁ := by
          rcases Set.mem_uIcc.mp hσ_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by dsimp [a₂]; linarith [(abs_lt.mp hh_lt).1],
              by linarith [(abs_lt.mp hh_lt).2, hh₀_2, ht.2]⟩
          · exact ⟨by dsimp [a₂]; linarith [(abs_lt.mp hh_lt).1],
              by linarith [(abs_lt.mp hh_lt).2, hh₀_2, ht.2]⟩
        have harg_dist : |(t + h - σ) - a₁| ≤ |h| := by
          rcases Set.mem_uIcc.mp hσ_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hnn : 0 ≤ (t + h - σ) - a₁ := by linarith
            rw [abs_of_nonneg hnn]
            have hle : (t + h - σ) - a₁ ≤ h := by linarith
            exact hle.trans (le_abs_self h)
          · have hnp : (t + h - σ) - a₁ ≤ 0 := by linarith
            rw [abs_of_nonpos hnp]
            have hle : -((t + h - σ) - a₁) ≤ -h := by linarith
            exact hle.trans (neg_le_abs h)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (causalHeatKernel_pos x hσ_pos)]
        have hta_half : 0 < (t - a₁) / 2 := half_pos (sub_pos.mpr ht.1)
        have hk_le : causalHeatKernel x σ ≤ BK := by
          refine (causalHeatKernel_le x hσ_pos).trans ?_
          exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hσ_lo (by positivity)))
        have hq_le : |q (t + h - σ) - q a₁| ≤ Lq * |h| :=
          (hq_lip _ harg_mem a₁ ⟨by dsimp [a₂]; linarith, ht.1.le.trans ht.2.le⟩).trans
            (mul_le_mul_of_nonneg_left harg_dist hLq_nn)
        calc
          causalHeatKernel x σ * |q (t + h - σ) - q a₁| ≤ BK * (Lq * |h|) :=
            mul_le_mul hk_le hq_le (abs_nonneg _) hBK_nn
          _ = BK * Lq * |h| := by ring
    have hne_abs : |h| ≠ 0 := abs_ne_zero.mpr hne
    calc
      |h|⁻¹ * |∫ σ in (t - a₁)..(t + h - a₁),
          causalHeatKernel x σ * (q (t + h - σ) - q a₁)| ≤
          |h|⁻¹ * ((BK * Lq * |h|) * |h|) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (abs_nonneg _))
      _ = BK * Lq * |h| := by field_simp [hne_abs]
      _ ≤ (BK * Lq + 1) * |h| := by nlinarith [abs_nonneg h]
      _ < (BK * Lq + 1) * (ε / (BK * Lq + 1)) :=
        mul_lt_mul_of_pos_left (hball.trans_le (min_le_right _ _)) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hsecond : Tendsto
      (fun h : ℝ ↦ ∫ σ in (0 : ℝ)..(t - a₁),
        causalHeatKernel x σ * ((q (t + h - σ) - q (t - σ)) / h))
      (𝓝[≠] 0) (𝓝 (∫ σ in (0 : ℝ)..(t - a₁), causalHeatKernel x σ * deriv q (t - σ))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hq'_cont2
    set ε' : ℝ := ε / (Real.sqrt (t - a₁) / Real.sqrt Real.pi + 1)
    have hε' : 0 < ε' := div_pos hε (by positivity)
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δu, hδu_pos, hδu⟩ := hunif ε' hε'
    set δ₂ : ℝ := min h₀ δu
    have hδ₂ : 0 < δ₂ := lt_min hh₀ hδu_pos
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ₂)]
      with h hne hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    have hh_lt : |h| < h₀ := hball.trans_le (min_le_left _ _)
    have hh_u : |h| < δu := hball.trans_le (min_le_right _ _)
    have hc_pos : 0 < t - a₁ := sub_pos.mpr ht.1
    have hint1 : IntervalIntegrable
        (fun σ ↦ causalHeatKernel x σ * ((q (t + h - σ) - q (t - σ)) / h)) volume 0 (t - a₁) := by
      refine hint_ker_cont (t - a₁) hc_pos _ ?_
      refine ((hq_cont2.comp (continuous_const.sub continuous_id).continuousOn ?_).sub
        (hq_cont2.comp (continuous_const.sub continuous_id).continuousOn ?_)).div_const h
      · intro σ hσ
        dsimp only [Pi.sub_apply, id_eq]
        exact ⟨by dsimp [a₂]; linarith [hσ.2, (abs_lt.mp hh_lt).1],
          by linarith [hσ.1, (abs_lt.mp hh_lt).2, hh₀_2, ht.2]⟩
      · intro σ hσ
        dsimp only [Pi.sub_apply, id_eq]
        exact ⟨by dsimp [a₂]; linarith [hσ.2], by linarith [hσ.1, ht.2]⟩
    have hint2 : IntervalIntegrable
        (fun σ ↦ causalHeatKernel x σ * deriv q (t - σ)) volume 0 (t - a₁) := by
      refine hint_ker_cont (t - a₁) hc_pos _ ?_
      exact hq'_cont2.comp (continuous_const.sub continuous_id).continuousOn fun σ hσ ↦
        ⟨by dsimp [a₂]; linarith [hσ.2], by linarith [hσ.1, ht.2]⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hint1 hint2]
    have hsub_eq : (fun σ ↦ causalHeatKernel x σ * ((q (t + h - σ) - q (t - σ)) / h) -
        causalHeatKernel x σ * deriv q (t - σ)) =
        fun σ ↦ causalHeatKernel x σ * ((q (t + h - σ) - q (t - σ)) / h - deriv q (t - σ)) := by
      ext σ; ring
    rw [hsub_eq, ← Real.norm_eq_abs]
    have hdom : IntervalIntegrable
        (fun σ ↦ ((2 * Real.sqrt Real.pi)⁻¹ * ε') * (Real.sqrt σ)⁻¹) volume 0 (t - a₁) := by
      have h0 := (intervalIntegrable_inv_sqrt_sub (b := t - a₁) (a := 0) hc_pos.le).const_mul
        ((2 * Real.sqrt Real.pi)⁻¹ * ε')
      have hcomp := IntervalIntegrable.comp_sub_left h0 (t - a₁)
      simpa only [sub_self, sub_zero, sub_sub_cancel] using hcomp.symm
    have hle := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun σ ↦ causalHeatKernel x σ * ((q (t + h - σ) - q (t - σ)) / h - deriv q (t - σ)))
      hc_pos.le (ae_of_all _ fun σ hσ ↦ ?_) hdom
    · have hint_dom : ∫ σ in (0 : ℝ)..(t - a₁),
          ((2 * Real.sqrt Real.pi)⁻¹ * ε') * (Real.sqrt σ)⁻¹ =
          ε' * (Real.sqrt (t - a₁) / Real.sqrt Real.pi) := by
        rw [intervalIntegral.integral_const_mul]
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun u ↦ (Real.sqrt u)⁻¹) (t - a₁) (a := 0) (b := t - a₁)
        simp only [sub_self, sub_zero] at hcomp
        rw [← hcomp, integral_inv_sqrt_sub (a := 0) (b := t - a₁) hc_pos.le, sub_zero]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
      calc
        ‖∫ σ in (0 : ℝ)..(t - a₁), causalHeatKernel x σ *
            ((q (t + h - σ) - q (t - σ)) / h - deriv q (t - σ))‖ ≤
            ε' * (Real.sqrt (t - a₁) / Real.sqrt Real.pi) := hle.trans_eq hint_dom
        _ < ε' * (Real.sqrt (t - a₁) / Real.sqrt Real.pi + 1) := by nlinarith
        _ = ε := div_mul_cancel₀ ε (by positivity)
    · have hσ_pos : 0 < σ := hσ.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (causalHeatKernel_pos x hσ_pos)]
      have hk_le : causalHeatKernel x σ ≤ (2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt σ)⁻¹ := by
        refine (causalHeatKernel_le x hσ_pos).trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          mul_inv]
      have hdiff_le : |(q (t + h - σ) - q (t - σ)) / h - deriv q (t - σ)| ≤ ε' := by
        set y₀ : ℝ := t - σ
        set y₁ : ℝ := t + h - σ
        have hy_sub : y₁ - y₀ = h := by dsimp [y₀, y₁]; ring
        have hseg_sub : Set.uIcc y₀ y₁ ⊆ Set.Icc a₂ b₁ := by
          intro y hy
          rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by dsimp [a₂, y₀]; linarith [hσ.2],
              by dsimp [y₁] at h2; linarith [hσ.1, (abs_lt.mp hh_lt).2, hh₀_2, ht.2]⟩
          · exact ⟨by dsimp [a₂, y₁] at h1 ⊢; linarith [hσ.2, (abs_lt.mp hh_lt).1],
              by dsimp [y₀] at h2; linarith [hσ.1, ht.2]⟩
        have hmv := (convex_uIcc y₀ y₁).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun y ↦ q y - deriv q y₀ * y)
          (f' := fun y ↦ deriv q y - deriv q y₀) (C := ε')
          (fun y hy ↦ (((hq_diff y (hIcc_sub (hseg_sub hy))).sub
            ((hasDerivAt_id' y).const_mul (deriv q y₀))).congr_deriv (by ring)).hasDerivWithinAt)
          (fun y hy ↦ by
            rw [Real.norm_eq_abs]
            have hdist_y : dist y y₀ < δu := by
              rw [Real.dist_eq]
              have hle_h : |y - y₀| ≤ |h| := by
                rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [abs_of_nonneg (by linarith)]
                  have : y - y₀ ≤ h := by linarith [hy_sub]
                  exact this.trans (le_abs_self h)
                · rw [abs_of_nonpos (by linarith)]
                  have : -(y - y₀) ≤ -h := by linarith [hy_sub]
                  exact this.trans (neg_le_abs h)
              exact hle_h.trans_lt hh_u
            exact (hδu y (hseg_sub hy) y₀ (hseg_sub Set.left_mem_uIcc) hdist_y).le)
          Set.left_mem_uIcc Set.right_mem_uIcc
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hy_sub] at hmv
        have halg : (q y₁ - deriv q y₀ * y₁) - (q y₀ - deriv q y₀ * y₀) =
            (q y₁ - q y₀) - deriv q y₀ * h := by
          rw [← hy_sub]; ring
        rw [halg] at hmv
        have hdiv : (q y₁ - q y₀) / h - deriv q y₀ = ((q y₁ - q y₀) - deriv q y₀ * h) / h := by
          have hh_ne : h ≠ 0 := hne
          field_simp [hh_ne]
        rw [hdiv, abs_div]
        exact (div_le_iff₀ (abs_pos.mpr hne)).mpr hmv
      calc
        causalHeatKernel x σ * |(q (t + h - σ) - q (t - σ)) / h - deriv q (t - σ)| ≤
            ((2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt σ)⁻¹) * ε' :=
          mul_le_mul hk_le hdiff_le (abs_nonneg _) (by positivity)
        _ = ((2 * Real.sqrt Real.pi)⁻¹ * ε') * (Real.sqrt σ)⁻¹ := by ring
  have hsum := ((hfirst_main.add hfirst_err).add hsecond)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hh₀)]
    with h hne hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
  simp only [smul_eq_mul, hrew]
  have hpos_h : 0 < t + h - a₁ := by linarith [(abs_lt.mp hball).1, hh₀_1, ht.1]
  have hpos_0 : 0 < t - a₁ := sub_pos.mpr ht.1
  have hq_shift_cont : ContinuousOn (fun σ ↦ q (t + h - σ)) (Set.Icc 0 (max (t - a₁) (t +
    h - a₁))) :=
    hq_cont2.comp (continuous_const.sub continuous_id).continuousOn fun σ hσ ↦ by
      have hσ_le : σ ≤ max (t - a₁) (t + h - a₁) := hσ.2
      exact ⟨by dsimp [a₂]; rcases max_cases (t - a₁) (t + h - a₁) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
          linarith [(abs_lt.mp hball).1, hσ_le],
        by linarith [hσ.1, (abs_lt.mp hball).2, hh₀_2, ht.2]⟩
  have hmax_pos : 0 < max (t - a₁) (t + h - a₁) := lt_of_lt_of_le hpos_0 (le_max_left _ _)
  have hint_full : IntervalIntegrable (fun σ ↦ causalHeatKernel x σ * q (t + h - σ))
      volume 0 (max (t - a₁) (t + h - a₁)) :=
    hint_ker_cont _ hmax_pos _ hq_shift_cont
  have hint_a : IntervalIntegrable (fun σ ↦ causalHeatKernel x σ * q (t + h - σ))
      volume 0 (t - a₁) :=
    hint_full.mono_set (Set.uIcc_subset_uIcc_left
      (by rw [Set.uIcc_of_le hmax_pos.le]; exact ⟨hpos_0.le, le_max_left _ _⟩))
  have hint_b : IntervalIntegrable (fun σ ↦ causalHeatKernel x σ * q (t + h - σ))
      volume (t - a₁) (t + h - a₁) := by
    refine hint_full.mono_set ?_
    rw [Set.uIcc_of_le hmax_pos.le]
    exact Set.uIcc_subset_Icc ⟨hpos_0.le, le_max_left _ _⟩ ⟨hpos_h.le, le_max_right _ _⟩
  have hint_const : IntervalIntegrable (fun σ ↦ causalHeatKernel x σ * q a₁)
      volume (t - a₁) (t + h - a₁) := by
    have h0 := hint_ker_cont _ hmax_pos (fun _ ↦ q a₁) continuousOn_const
    refine h0.mono_set ?_
    rw [Set.uIcc_of_le hmax_pos.le]
    exact Set.uIcc_subset_Icc ⟨hpos_0.le, le_max_left _ _⟩ ⟨hpos_h.le, le_max_right _ _⟩
  have hint_t : IntervalIntegrable (fun σ ↦ causalHeatKernel x σ * q (t - σ))
      volume 0 (t - a₁) :=
    hint_ker_cont _ hpos_0 _ (hq_cont2.comp (continuous_const.sub continuous_id).continuousOn
      fun σ hσ ↦ ⟨by dsimp [a₂]; linarith [hσ.2], by linarith [hσ.1, ht.2]⟩)
  have hsplit : ∫ σ in (0 : ℝ)..(t + h - a₁), causalHeatKernel x σ * q (t + h - σ) =
      (∫ σ in (0 : ℝ)..(t - a₁), causalHeatKernel x σ * q (t + h - σ)) +
      (∫ σ in (t - a₁)..(t + h - a₁), causalHeatKernel x σ * q (t + h - σ)) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_a hint_b).symm
  have hsplit_first : ∫ σ in (t - a₁)..(t + h - a₁), causalHeatKernel x σ * q (t + h - σ) =
      (∫ σ in (t - a₁)..(t + h - a₁), causalHeatKernel x σ * q a₁) +
      (∫ σ in (t - a₁)..(t + h - a₁), causalHeatKernel x σ * (q (t + h - σ) - q a₁)) := by
    have hsub_fun : (fun σ ↦ causalHeatKernel x σ * (q (t + h - σ) - q a₁)) =
        fun σ ↦ causalHeatKernel x σ * q (t + h - σ) - causalHeatKernel x σ * q a₁ := by
      ext σ; ring
    rw [hsub_fun, ← intervalIntegral.integral_add hint_const (hint_b.sub hint_const)]
    refine intervalIntegral.integral_congr fun σ _ ↦ by ring
  have hsplit_second :
      h⁻¹ * ((∫ σ in (0 : ℝ)..(t - a₁), causalHeatKernel x σ * q (t + h - σ)) -
        (∫ σ in (0 : ℝ)..(t - a₁), causalHeatKernel x σ * q (t - σ))) =
      ∫ σ in (0 : ℝ)..(t - a₁), causalHeatKernel x σ * ((q (t + h - σ) - q (t - σ)) / h) := by
    rw [← intervalIntegral.integral_sub hint_a hint_t, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ by field_simp [hne]
  rw [hsplit, hsplit_first]
  linarith [hsplit_second]

private theorem hasDerivAt_causalHeatKernel_comp {g h : ℝ → ℝ} {g' h' τ : ℝ}
    (hg : HasDerivAt g g' τ) (hh : HasDerivAt h h' τ) (hpos : 0 < h τ) :
    HasDerivAt (fun u ↦ causalHeatKernel (g u) (h u))
      (causalHeatKernelX (g τ) (h τ) * g' + causalHeatKernelXX (g τ) (h τ) * h') τ := by
  have hev : (fun u ↦ causalHeatKernel (g u) (h u)) =ᶠ[𝓝 τ]
      fun u ↦ (Real.sqrt (4 * Real.pi * h u))⁻¹ * Real.exp (-(g u) ^ 2 / (4 * h u)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hpos |>
      hh.continuousAt.preimage_mem_nhds] with u hu
    exact causalHeatKernel_of_pos (g u) hu
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have : 0 < 4 * Real.pi := by positivity
  have h4h : 0 < 4 * h τ := by positivity
  have h4πh : 0 < 4 * Real.pi * h τ := by positivity
  have hd_inner : HasDerivAt (fun u ↦ 4 * Real.pi * h u) (4 * Real.pi * h') τ :=
    hh.const_mul (4 * Real.pi)
  have hd_sqrt : HasDerivAt (fun u ↦ Real.sqrt (4 * Real.pi * h u))
      (4 * Real.pi * h' / (2 * Real.sqrt (4 * Real.pi * h τ))) τ :=
    hd_inner.sqrt h4πh.ne'
  have hd_inv : HasDerivAt (fun u ↦ (Real.sqrt (4 * Real.pi * h u))⁻¹)
      (-(4 * Real.pi * h' / (2 * Real.sqrt (4 * Real.pi * h τ))) /
        (Real.sqrt (4 * Real.pi * h τ)) ^ 2) τ :=
    hd_sqrt.inv (Real.sqrt_pos.mpr h4πh).ne'
  have hd_num : HasDerivAt (fun u ↦ -(g u) ^ 2) (-(2 * g τ * g')) τ :=
    ((hg.pow 2).neg).congr_deriv (by ring)
  have hd_den : HasDerivAt (fun u ↦ 4 * h u) (4 * h') τ := hh.const_mul 4
  have hd_frac : HasDerivAt (fun u ↦ -(g u) ^ 2 / (4 * h u))
      ((-(2 * g τ * g') * (4 * h τ) - -(g τ) ^ 2 * (4 * h')) / (4 * h τ) ^ 2) τ :=
    hd_num.div hd_den h4h.ne'
  have hd_exp : HasDerivAt (fun u ↦ Real.exp (-(g u) ^ 2 / (4 * h u)))
      (Real.exp (-(g τ) ^ 2 / (4 * h τ)) *
        ((-(2 * g τ * g') * (4 * h τ) - -(g τ) ^ 2 * (4 * h')) / (4 * h τ) ^ 2)) τ :=
    hd_frac.exp
  refine (hd_inv.mul hd_exp).congr_deriv ?_
  rw [causalHeatKernelX_of_pos _ hpos, causalHeatKernelXX_of_pos _ hpos,
    causalHeatKernel_of_pos _ hpos, Real.sq_sqrt h4πh.le]
  have hs_ne : Real.sqrt (4 * Real.pi * h τ) ≠ 0 := (Real.sqrt_pos.mpr h4πh).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hs_ne, hpos.ne', hpi_ne]
  ring

private theorem aestronglyMeasurable_comp_div_pos {α T : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 T))) :
    AEStronglyMeasurable (fun σ ↦ f (σ / α)) (volume.restrict (Set.Ioc 0 (α * T))) := by
  have hpre : (fun σ : ℝ ↦ α⁻¹ * σ) ⁻¹' Set.Ioc 0 T = Set.Ioc 0 (α * T) := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by nlinarith [inv_pos.mpr hα], ?_⟩
      have := mul_le_mul_of_nonneg_left h2 hα.le
      rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this
    · rintro ⟨h1, h2⟩
      refine ⟨mul_pos (inv_pos.mpr hα) h1, ?_⟩
      have := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hα).le
      rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at this
  have hmeas_mul : Measurable (fun σ : ℝ ↦ α⁻¹ * σ) := measurable_const.mul measurable_id
  have hqmp_r : QuasiMeasurePreserving (fun σ : ℝ ↦ α⁻¹ * σ)
      (volume.restrict (Set.Ioc 0 (α * T))) (volume.restrict (Set.Ioc 0 T)) := by
    refine ⟨hmeas_mul.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
    rw [Measure.map_apply hmeas_mul hs, Measure.restrict_apply (hmeas_mul hs), ← hpre,
      ← Set.preimage_inter, Real.volume_preimage_mul_left (inv_ne_zero hα.ne')]
    rw [Measure.restrict_apply hs] at hzero
    rw [hzero, mul_zero]
  have hcomp := hf.comp_quasiMeasurePreserving hqmp_r
  refine hcomp.congr (ae_of_all _ fun σ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [div_eq_inv_mul]

/-! ### Main results -/

/-- Time differentiability and joint continuity up to the fixed wall `x = 0` for the fixed-wall
single-layer heat potential with bounded measurable density `q` that is `C^1` on `(a, b)`. -/
theorem fixedWall_curvePotential_c21_up_to_zero {a b T Mq : ℝ} {q : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hbT : b < T)
    (hq_meas : MeasureTheory.AEStronglyMeasurable q (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    (hq_bdd : ∀ τ ∈ Set.Icc 0 T, |q τ| ≤ Mq)
    (hq_c1 : ContDiffOn ℝ 1 q (Set.Ioo a b)) :
    ∃ Qt : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry Qt) (Set.univ ×ˢ Set.Ioo a b) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Ioo a b,
        HasDerivAt
          (fun τ ↦ 2 * PaperLib.PDE.curvePotential T
            (fun _ ↦ 0) q x τ)
          (Qt x t) t) ∧
      (∀ x > 0, ∀ t ∈ Set.Ioo a b,
        Qt x t = 2 * PaperLib.PDE.curvePotentialXX T
          (fun _ ↦ 0) q x t) := by
  have hT_nn : 0 ≤ T := by linarith
  have hlocal : ∀ a₁ b₁ : ℝ, a < a₁ → a₁ < b₁ → b₁ < b →
      ∃ Qloc : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry Qloc) (Set.univ ×ˢ Set.Ioo a₁ b₁) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ioo a₁ b₁,
          HasDerivAt (fun τ ↦ 2 * curvePotential T (fun _ ↦ 0) q x τ) (Qloc x t) t) := by
    intro a₁ b₁ ha₁ hab₁ hb₁
    have ha₁_pos : 0 < a₁ := ha.trans ha₁
    have hb₁T : b₁ < T := hb₁.trans hbT
    have hq'_cont : ContinuousOn (deriv q) (Set.Icc a₁ b₁) := by
      have h1 := hq_c1.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl
      have hsub : Set.Icc a₁ b₁ ⊆ Set.Ioo a b := fun y hy ↦ ⟨ha₁.trans_le hy.1, hy.2.trans_lt hb₁⟩
      refine (h1.mono hsub).congr fun y hy ↦ ?_
      exact (derivWithin_of_isOpen isOpen_Ioo (hsub hy)).symm
    set μ : ℝ → ℝ := Set.indicator (Set.Icc a₁ b₁) (deriv q)
    obtain ⟨hμ_meas, Mμ, _, hμ_bdd⟩ :=
      indicator_Icc_aestronglyMeasurable_and_bdd hab₁ hq'_cont
    refine ⟨fun x t ↦
      2 * (∫ u in (0 : ℝ)..a₁, causalHeatKernelXX x (t - u) * q u) +
      2 * (causalHeatKernel x (t - a₁) * q a₁) +
      2 * curvePotential T (fun _ ↦ 0) μ x t, ?_, ?_⟩
    · have hc1 : ContinuousOn
          (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..a₁, causalHeatKernelXX p.1 (p.2 - u) * q u)
          (Set.univ ×ˢ Set.Ioo a₁ b₁) := by
        simpa only [sub_zero] using
          continuousOn_integral_causalHeatKernelXX_head ha₁_pos hab₁ hb₁T
            (γ := fun _ ↦ 0) continuousOn_const hq_meas hq_bdd
      have hc2 : ContinuousOn
          (fun p : ℝ × ℝ ↦ causalHeatKernel p.1 (p.2 - a₁) * q a₁)
          (Set.univ ×ˢ Set.Ioo a₁ b₁) := by
        rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
        refine ContinuousAt.continuousWithinAt ?_
        have hpos : 0 < t₀ - a₁ := sub_pos.mpr ht₀.1
        have hK := (continuousAt_causalHeatKernel_of_pos x₀ hpos).1
        have harg : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, p.2 - a₁)) (x₀, t₀) :=
          (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousAt
        exact (hK.comp_of_eq harg rfl).mul continuousAt_const
      have hc3 : ContinuousOn
          (fun p : ℝ × ℝ ↦ curvePotential T (fun _ ↦ 0) μ p.1 p.2)
          (Set.univ ×ˢ Set.Ioo a₁ b₁) :=
        (continuousOn_curvePotential hT_nn continuousOn_const hμ_meas hμ_bdd).mono
          fun p hp ↦ show p.2 ≤ T by linarith [hp.2.2, hb₁T]
      exact ((continuousOn_const.mul hc1).add (continuousOn_const.mul hc2)).add
        (continuousOn_const.mul hc3)
    · intro x t ht
      have hev : (fun τ ↦ curvePotential T (fun _ ↦ 0) q x τ) =ᶠ[𝓝 t]
          fun τ ↦ (∫ u in (0 : ℝ)..a₁, causalHeatKernel x (τ - u) * q u) +
            (∫ u in a₁..τ, causalHeatKernel x (τ - u) * q u) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        have hτ_mem : τ ∈ Set.Icc 0 T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        rw [curvePotential_eq_integral_t continuousOn_const hq_meas hq_bdd x hτ_mem]
        have h1 := intervalIntegrable_curveKernel_mul (γ := fun _ ↦ 0) le_rfl ha₁_pos.le
          (hab₁.trans hb₁T).le continuousOn_const hq_meas hq_bdd x τ
        have h2 := intervalIntegrable_curveKernel_mul (γ := fun _ ↦ 0) ha₁_pos.le hτ.1.le
          (hτ.2.le.trans hb₁T.le) continuousOn_const hq_meas hq_bdd x τ
        simpa only [sub_zero] using (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
      have hd1 := hasDerivAt_integral_causalHeatKernel_head ha₁_pos (hab₁.trans hb₁T) hq_meas
        hq_bdd x ht.1
      have hd2 := hasDerivAt_fixedWall_tail ha₁ hb₁ hq_c1 x ht
      have hμ_eq : curvePotential T (fun _ ↦ 0) μ x t =
          ∫ u in a₁..t, causalHeatKernel x (t - u) * deriv q u := by
        rw [curvePotential_eq_integral_t continuousOn_const hμ_meas hμ_bdd x
          ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        have hi1 := intervalIntegrable_curveKernel_mul (γ := fun _ ↦ 0) le_rfl ha₁_pos.le
          (hab₁.trans hb₁T).le continuousOn_const hμ_meas hμ_bdd x t
        have hi2 := intervalIntegrable_curveKernel_mul (γ := fun _ ↦ 0) ha₁_pos.le ht.1.le
          (ht.2.le.trans hb₁T.le) continuousOn_const hμ_meas hμ_bdd x t
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hzero : ∫ u in (0 : ℝ)..a₁, causalHeatKernel (x - 0) (t - u) * μ u = 0 := by
          rw [intervalIntegral.integral_of_le ha₁_pos.le]
          have hset : ∫ u in Set.Ioo (0 : ℝ) a₁, causalHeatKernel (x - 0) (t - u) * μ u = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
            have hnot : u ∉ Set.Icc a₁ b₁ := fun h ↦ not_lt_of_ge h.1 hu.2
            simp only [μ, Set.indicator_of_notMem hnot, mul_zero]
          rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hset
        rw [hzero, zero_add]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le ht.1.le] at hu
        have hmem : u ∈ Set.Icc a₁ b₁ := ⟨hu.1, hu.2.trans ht.2.le⟩
        simp only [sub_zero, Set.indicator_of_mem hmem]
      have hd_sum := ((hd1.add hd2).congr_of_eventuallyEq hev).const_mul 2
      refine hd_sum.congr_deriv ?_
      dsimp only
      rw [hμ_eq]
      ring
  let Qt : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun τ ↦ 2 * curvePotential T (fun _ ↦ 0) q x τ) t
  have hderiv : ∀ x : ℝ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun τ ↦ 2 * curvePotential T (fun _ ↦ 0) q x τ) (Qt x t) t := by
    intro x t ht
    obtain ⟨Qloc, _, hd⟩ := hlocal ((a + t) / 2) ((t + b) / 2)
      (by linarith [ht.1]) (by linarith [ht.1, ht.2]) (by linarith [ht.2])
    have hdt := hd x t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [Qt, hdt.deriv] using hdt
  refine ⟨Qt, ?_, hderiv, ?_⟩
  · rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
    obtain ⟨Qloc, hcont, hd⟩ := hlocal ((a + t₀) / 2) ((t₀ + b) / 2)
      (by linarith [ht₀.1]) (by linarith [ht₀.1, ht₀.2]) (by linarith [ht₀.2])
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo ((a + t₀) / 2) ((t₀ + b) / 2)) :=
      isOpen_univ.prod isOpen_Ioo
    have hmem : (x₀, t₀) ∈ Set.univ ×ˢ Set.Ioo ((a + t₀) / 2) ((t₀ + b) / 2) :=
      ⟨Set.mem_univ _, by linarith [ht₀.1], by linarith [ht₀.2]⟩
    have hca : ContinuousAt (Function.uncurry Qloc) (x₀, t₀) :=
      hcont.continuousAt (hopen.mem_nhds hmem)
    have heq : Function.uncurry Qt =ᶠ[𝓝 (x₀, t₀)] Function.uncurry Qloc := by
      filter_upwards [hopen.mem_nhds hmem] with p hp
      exact (hd p.1 p.2 hp.2).deriv
    exact (hca.congr heq.symm).continuousWithinAt
  · intro x hx t ht
    have hoff := (offCurve_c21_curvePotential (x₀ := x) (t₀ := t) (γ := fun _ ↦ 0)
      continuousOn_const hq_meas hq_bdd
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith : x ≠ 0)).2.2.2.const_mul 2
    exact (hderiv x t ht).unique hoff

/-- Integration-by-parts identity for the second spatial derivative `curvePotentialXX` along a
Lipschitz curve `s` that is `C^1` on `(a, b)` with density `v` that is `C^1` on `(a, b)`, at any
point `(x, t)` with `t ∈ (a₁, b₁) ⊂ (a, b)` and `x < s(t)`. -/
theorem movingCurve_potentialXX_ibp {a b a₁ b₁ T L Mv : ℝ} {s s' v v' : ℝ → ℝ}
    (ha : 0 < a) (ha₁ : a < a₁) (ha₁b₁ : a₁ < b₁) (hb₁ : b₁ < b) (hbT : b < T)
    (hs_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |s t₁ - s t₂| ≤ L * |t₁ - t₂|)
    (hs'_cont : ContinuousOn s' (Set.Ioo a b))
    (hs_deriv : ∀ τ ∈ Set.Ioo a b, HasDerivAt s (s' τ) τ)
    (hv_meas : MeasureTheory.AEStronglyMeasurable v (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    (hv_bdd : ∀ τ ∈ Set.Icc 0 T, |v τ| ≤ Mv)
    (hv'_cont : ContinuousOn v' (Set.Ioo a b))
    (hv_deriv : ∀ τ ∈ Set.Ioo a b, HasDerivAt v (v' τ) τ)
    {t x : ℝ} (ht : t ∈ Set.Ioo a₁ b₁) (hx : x < s t) :
    PaperLib.PDE.curvePotentialXX T s v x t =
      (∫ τ in (0 : ℝ)..a₁,
        PaperLib.PDE.causalHeatKernelXX (x - s τ) (t - τ) * v τ) +
      PaperLib.PDE.causalHeatKernel (x - s a₁) (t - a₁) * v a₁ +
      (∫ τ in a₁..t,
        PaperLib.PDE.causalHeatKernel (x - s τ) (t - τ) * v' τ) -
      (∫ τ in a₁..t,
        PaperLib.PDE.causalHeatKernelX (x - s τ) (t - τ) *
          (s' τ * v τ)) := by
  have hs_cont : ContinuousOn s (Set.Icc 0 T) := continuousOn_of_lipschitz_Icc hs_lip
  have hv_cont_ab : ContinuousOn v (Set.Ioo a b) := fun τ hτ ↦
    (hv_deriv τ hτ).continuousAt.continuousWithinAt
  have hIcc_sub_ab : Set.Icc a₁ t ⊆ Set.Ioo a b := fun τ hτ ↦
    ⟨ha₁.trans_le hτ.1, hτ.2.trans_lt (ht.2.trans hb₁)⟩
  have hIcc_sub_0T : Set.Icc a₁ t ⊆ Set.Icc 0 T := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
  have hker_cont :
      ContinuousOn (fun τ ↦ causalHeatKernel (x - s τ) (t - τ)) (Set.Icc a₁ t) ∧
      ContinuousOn (fun τ ↦ causalHeatKernelX (x - s τ) (t - τ)) (Set.Icc a₁ t) ∧
      ContinuousOn (fun τ ↦ causalHeatKernelXX (x - s τ) (t - τ)) (Set.Icc a₁ t) := by
    have harg : ∀ τ ∈ Set.Icc a₁ t,
        ContinuousWithinAt (fun u ↦ (x - s u, t - u)) (Set.Icc a₁ t) τ := fun τ hτ ↦
      (continuousWithinAt_const.sub (hs_cont.mono hIcc_sub_0T τ hτ)).prodMk
        (continuousWithinAt_const.sub continuousWithinAt_id)
    have hpt : ∀ τ ∈ Set.Icc a₁ t,
        ContinuousAt (fun p : ℝ × ℝ ↦ causalHeatKernel p.1 p.2) (x - s τ, t - τ) ∧
        ContinuousAt (fun p : ℝ × ℝ ↦ causalHeatKernelX p.1 p.2) (x - s τ, t - τ) ∧
        ContinuousAt (fun p : ℝ × ℝ ↦ causalHeatKernelXX p.1 p.2) (x - s τ, t - τ) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.2 with hτt | hlt
      · rw [hτt]
        exact continuousAt_causalHeatKernel_offDiag (sub_ne_zero.mpr hx.ne) (t - t)
      · exact continuousAt_causalHeatKernel_of_pos (x - s τ) (sub_pos.mpr hlt)
    exact ⟨fun τ hτ ↦ (hpt τ hτ).1.comp_continuousWithinAt
        (f := fun u ↦ (x - s u, t - u)) (harg τ hτ),
      fun τ hτ ↦ (hpt τ hτ).2.1.comp_continuousWithinAt
        (f := fun u ↦ (x - s u, t - u)) (harg τ hτ),
      fun τ hτ ↦ (hpt τ hτ).2.2.comp_continuousWithinAt
        (f := fun u ↦ (x - s u, t - u)) (harg τ hτ)⟩
  have hv_cont : ContinuousOn v (Set.Icc a₁ t) := hv_cont_ab.mono hIcc_sub_ab
  have hv'_cont_sub : ContinuousOn v' (Set.Icc a₁ t) := hv'_cont.mono hIcc_sub_ab
  have hs'_cont_sub : ContinuousOn s' (Set.Icc a₁ t) := hs'_cont.mono hIcc_sub_ab
  have hint_0a₁ : IntervalIntegrable
      (fun τ ↦ causalHeatKernelXX (x - s τ) (t - τ) * v τ) volume 0 a₁ := by
    have hK_cont : ContinuousOn (fun τ ↦ causalHeatKernelXX (x - s τ) (t - τ)) (Set.Icc 0 a₁) := by
      intro τ hτ
      have hpos : 0 < t - τ := by linarith [ht.1, hτ.2]
      have harg : ContinuousWithinAt (fun u ↦ (x - s u, t - u)) (Set.Icc 0 a₁) τ :=
        (continuousWithinAt_const.sub
          (hs_cont.mono (Set.Icc_subset_Icc_right (by linarith)) τ hτ)).prodMk
          (continuousWithinAt_const.sub continuousWithinAt_id)
      exact (continuousAt_causalHeatKernel_of_pos (x - s τ) hpos).2.2.comp_continuousWithinAt
        (f := fun u ↦ (x - s u, t - u)) harg
    have hmeas : AEStronglyMeasurable
        (fun τ ↦ causalHeatKernelXX (x - s τ) (t - τ) * v τ)
        (volume.restrict (Set.Ioc 0 a₁)) :=
      ((hK_cont.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self).mul
        (hv_meas.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
    set C : ℝ := (1 / (2 * Real.sqrt Real.pi * (t - a₁) * Real.sqrt (t - a₁))) * Mv
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' hmeas
      (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_)
    have hta_pos : 0 < t - a₁ := sub_pos.mpr ht.1
    have hta : t - a₁ ≤ t - τ := by linarith [hτ.2]
    have hpos : 0 < t - τ := hta_pos.trans_le hta
    rw [Real.norm_eq_abs, abs_mul]
    have hden : 2 * Real.sqrt Real.pi * (t - a₁) * Real.sqrt (t - a₁) ≤
        2 * Real.sqrt Real.pi * (t - τ) * Real.sqrt (t - τ) := by
      have hs := Real.sqrt_le_sqrt hta
      have h2 : 2 * Real.sqrt Real.pi * (t - a₁) ≤ 2 * Real.sqrt Real.pi * (t - τ) :=
        mul_le_mul_of_nonneg_left hta (by positivity)
      exact mul_le_mul h2 hs (by positivity) (by positivity)
    have hk := (abs_causalHeatKernelXX_le (x - s τ) hpos).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
    exact mul_le_mul hk (hv_bdd τ ⟨hτ.1.le, by linarith [hτ.2]⟩) (abs_nonneg _) (by positivity)
  have hint_XX : IntervalIntegrable
      (fun τ ↦ causalHeatKernelXX (x - s τ) (t - τ) * v τ) volume a₁ t :=
    (hker_cont.2.2.mul hv_cont).intervalIntegrable_of_Icc ht.1.le
  have hint_X : IntervalIntegrable
      (fun τ ↦ causalHeatKernelX (x - s τ) (t - τ) * (s' τ * v τ)) volume a₁ t :=
    (hker_cont.2.1.mul (hs'_cont_sub.mul hv_cont)).intervalIntegrable_of_Icc ht.1.le
  have hint_K : IntervalIntegrable
      (fun τ ↦ causalHeatKernel (x - s τ) (t - τ) * v' τ) volume a₁ t :=
    (hker_cont.1.mul hv'_cont_sub).intervalIntegrable_of_Icc ht.1.le
  have hint_tT : IntervalIntegrable
      (fun τ ↦ causalHeatKernelXX (x - s τ) (t - τ) * v τ) volume t T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [ht.2])]
    refine integrableOn_zero.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioc
    rw [causalHeatKernelXX_of_nonpos _ (by linarith [hτ.1]), zero_mul]
  have htail_zero : ∫ τ in t..T, causalHeatKernelXX (x - s τ) (t - τ) * v τ = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [ht.2])]
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    rw [causalHeatKernelXX_of_nonpos _ (by linarith [hτ.1]), zero_mul]
  have hsplit_full : curvePotentialXX T s v x t =
      (∫ τ in (0 : ℝ)..a₁, causalHeatKernelXX (x - s τ) (t - τ) * v τ) +
      (∫ τ in a₁..t, causalHeatKernelXX (x - s τ) (t - τ) * v τ) := by
    rw [curvePotentialXX_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_0a₁.trans hint_XX) hint_tT,
      htail_zero, add_zero, ← intervalIntegral.integral_add_adjacent_intervals hint_0a₁ hint_XX]
  let Φ : ℝ → ℝ := fun τ ↦ -(causalHeatKernel (x - s τ) (t - τ) * v τ)
  let Φ' : ℝ → ℝ := fun τ ↦
    causalHeatKernelXX (x - s τ) (t - τ) * v τ +
    causalHeatKernelX (x - s τ) (t - τ) * (s' τ * v τ) -
    causalHeatKernel (x - s τ) (t - τ) * v' τ
  have hΦ_cont : ContinuousOn Φ (Set.Icc a₁ t) := (hker_cont.1.mul hv_cont).neg
  have hΦ_deriv : ∀ τ ∈ Set.Ioo a₁ t, HasDerivAt Φ (Φ' τ) τ := by
    intro τ hτ
    have hτ_ab : τ ∈ Set.Ioo a b := hIcc_sub_ab ⟨hτ.1.le, hτ.2.le⟩
    have hg : HasDerivAt (fun u ↦ x - s u) (-s' τ) τ := (hs_deriv τ hτ_ab).const_sub x
    have hh : HasDerivAt (fun u ↦ t - u) (-1) τ := (hasDerivAt_id τ).const_sub t
    have hK := hasDerivAt_causalHeatKernel_comp hg hh (sub_pos.mpr hτ.2)
    have hprod := (hK.mul (hv_deriv τ hτ_ab)).neg
    refine hprod.congr_deriv ?_
    dsimp only [Φ']
    ring
  have hftc : ∫ τ in a₁..t, Φ' τ = Φ t - Φ a₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hΦ_cont hΦ_deriv
      ((hint_XX.add hint_X).sub hint_K)
  have hΦt : Φ t = 0 := by
    dsimp only [Φ]
    rw [sub_self, causalHeatKernel_of_nonpos _ le_rfl, zero_mul, neg_zero]
  have hftc_split : ∫ τ in a₁..t, Φ' τ =
      (∫ τ in a₁..t, causalHeatKernelXX (x - s τ) (t - τ) * v τ) +
      (∫ τ in a₁..t, causalHeatKernelX (x - s τ) (t - τ) * (s' τ * v τ)) -
      (∫ τ in a₁..t, causalHeatKernel (x - s τ) (t - τ) * v' τ) := by
    dsimp only [Φ']
    rw [intervalIntegral.integral_sub (hint_XX.add hint_X) hint_K,
      intervalIntegral.integral_add hint_XX hint_X]
  rw [hsplit_full]
  dsimp only [Φ] at hftc hΦt
  linarith [hftc, hΦt, hftc_split]

/-- Existence and continuity of the joint left-sided boundary limit of `curvePotentialXX` as
`(x, t) → (s(t₀), t₀)` from `{t ∈ (a, b), x < s(t)}`. -/
theorem tendsto_movingCurve_potentialXX_lt {a b T L Mv : ℝ} {s s' v v' : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hbT : b < T)
    (hs_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |s t₁ - s t₂| ≤ L * |t₁ - t₂|)
    (hs'_cont : ContinuousOn s' (Set.Ioo a b))
    (hs_deriv : ∀ τ ∈ Set.Ioo a b, HasDerivAt s (s' τ) τ)
    (hv_meas : MeasureTheory.AEStronglyMeasurable v (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    (hv_bdd : ∀ τ ∈ Set.Icc 0 T, |v τ| ≤ Mv)
    (hv'_cont : ContinuousOn v' (Set.Ioo a b))
    (hv_deriv : ∀ τ ∈ Set.Ioo a b, HasDerivAt v (v' τ) τ) :
    ∃ L_S : ℝ → ℝ,
      ContinuousOn L_S (Set.Ioo a b) ∧
      ∀ t₀ ∈ Set.Ioo a b,
        Filter.Tendsto
          (fun p : ℝ × ℝ ↦
            PaperLib.PDE.curvePotentialXX T s v p.1 p.2)
          (nhdsWithin (s t₀, t₀) {p : ℝ × ℝ | p.2 ∈ Set.Ioo a b ∧ p.1 < s p.2})
          (nhds (L_S t₀)) := by
  have hT_nn : 0 ≤ T := by linarith
  have hs_cont : ContinuousOn s (Set.Icc 0 T) := continuousOn_of_lipschitz_Icc hs_lip
  have hv_cont_ab : ContinuousOn v (Set.Ioo a b) := fun τ hτ ↦
    (hv_deriv τ hτ).continuousAt.continuousWithinAt
  set D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Set.Ioo a b ∧ p.1 < s p.2}
  have hlocal : ∀ a₁ b₁ : ℝ, a < a₁ → a₁ < b₁ → b₁ < b →
      ∃ Lloc : ℝ → ℝ,
        ContinuousOn Lloc (Set.Ioo a₁ b₁) ∧
        ∀ t₀ ∈ Set.Ioo a₁ b₁,
          Tendsto (fun p : ℝ × ℝ ↦ curvePotentialXX T s v p.1 p.2)
            (𝓝[D] (s t₀, t₀)) (𝓝 (Lloc t₀)) := by
    intro a₁ b₁ ha₁ hab₁ hb₁
    have ha₁_pos : 0 < a₁ := ha.trans ha₁
    have hb₁T : b₁ < T := hb₁.trans hbT
    have hIcc_sub : Set.Icc a₁ b₁ ⊆ Set.Ioo a b := fun τ hτ ↦
      ⟨ha₁.trans_le hτ.1, hτ.2.trans_lt hb₁⟩
    set μ₁ : ℝ → ℝ := Set.indicator (Set.Icc a₁ b₁) v'
    set μ₂ : ℝ → ℝ := Set.indicator (Set.Icc a₁ b₁) (s' * v)
    obtain ⟨hμ₁_meas, M₁, _, hμ₁_bdd⟩ :=
      indicator_Icc_aestronglyMeasurable_and_bdd hab₁ (hv'_cont.mono hIcc_sub)
    obtain ⟨hμ₂_meas, M₂, _, hμ₂_bdd⟩ :=
      indicator_Icc_aestronglyMeasurable_and_bdd hab₁
        ((hs'_cont.mono hIcc_sub).mul (hv_cont_ab.mono hIcc_sub))
    let term1 : ℝ → ℝ → ℝ := fun x t ↦
      ∫ τ in (0 : ℝ)..a₁, causalHeatKernelXX (x - s τ) (t - τ) * v τ
    let term2 : ℝ → ℝ → ℝ := fun x t ↦ causalHeatKernel (x - s a₁) (t - a₁) * v a₁
    let Lloc : ℝ → ℝ := fun t₀ ↦
      term1 (s t₀) t₀ + term2 (s t₀) t₀ + curvePotential T s μ₁ (s t₀) t₀ -
        ((1 / 2) * (s' t₀ * v t₀) + curvePotentialX T s μ₂ (s t₀) t₀)
    have hterm1_cont : ContinuousOn (Function.uncurry term1) (Set.univ ×ˢ Set.Ioo a₁ b₁) :=
      continuousOn_integral_causalHeatKernelXX_head ha₁_pos hab₁ hb₁T hs_cont hv_meas hv_bdd
    have hterm2_cont : ContinuousOn (Function.uncurry term2) (Set.univ ×ˢ Set.Ioo a₁ b₁) := by
      rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
      refine ContinuousAt.continuousWithinAt ?_
      have hK := (continuousAt_causalHeatKernel_of_pos (x₀ - s a₁) (sub_pos.mpr ht₀.1)).1
      have harg : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 - s a₁, p.2 - a₁)) (x₀, t₀) :=
        ((continuous_fst.sub continuous_const).prodMk
          (continuous_snd.sub continuous_const)).continuousAt
      exact (hK.comp_of_eq harg rfl).mul continuousAt_const
    have hpot1_cont : ContinuousOn (fun p : ℝ × ℝ ↦ curvePotential T s μ₁ p.1 p.2)
        (Set.univ ×ˢ Set.Ioo a₁ b₁) :=
      (continuousOn_curvePotential hT_nn hs_cont hμ₁_meas hμ₁_bdd).mono
        fun p hp ↦ show p.2 ≤ T by linarith [hp.2.2, hb₁T]
    refine ⟨Lloc, ?_, ?_⟩
    · have hgraph : ContinuousOn (fun t : ℝ ↦ (s t, t)) (Set.Ioo a₁ b₁) :=
        (hs_cont.mono (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)).prodMk
          continuousOn_id
      have hmaps : Set.MapsTo (fun t : ℝ ↦ (s t, t)) (Set.Ioo a₁ b₁)
          (Set.univ ×ˢ Set.Ioo a₁ b₁) := fun t ht ↦ ⟨Set.mem_univ _, ht⟩
      have hc1 := hterm1_cont.comp hgraph hmaps
      have hc2 := hterm2_cont.comp hgraph hmaps
      have hc3 := hpot1_cont.comp hgraph hmaps
      have hIoo_sub : Set.Ioo a₁ b₁ ⊆ Set.Ioo a b :=
        fun t ht ↦ ⟨ha₁.trans ht.1, ht.2.trans hb₁⟩
      have hc4 : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * (s' t * v t)) (Set.Ioo a₁ b₁) :=
        continuousOn_const.mul ((hs'_cont.mono hIoo_sub).mul (hv_cont_ab.mono hIoo_sub))
      have hc5 : ContinuousOn (fun t ↦ curvePotentialX T s μ₂ (s t) t) (Set.Ioo a₁ b₁) :=
        (continuousOn_onCurve_curvePotentialX hT_nn hs_lip hμ₂_meas hμ₂_bdd).mono
          fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ((hc1.add hc2).add hc3).sub (hc4.add hc5)
    · intro t₀ ht₀
      have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo a₁ b₁) := isOpen_univ.prod isOpen_Ioo
      have hmem0 : (s t₀, t₀) ∈ Set.univ ×ˢ Set.Ioo a₁ b₁ := ⟨Set.mem_univ _, ht₀⟩
      have ht1 : Tendsto (Function.uncurry term1) (𝓝[D] (s t₀, t₀)) (𝓝 (term1 (s t₀) t₀)) :=
        (hterm1_cont.continuousAt (hopen.mem_nhds hmem0)).tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (Function.uncurry term2) (𝓝[D] (s t₀, t₀)) (𝓝 (term2 (s t₀) t₀)) :=
        (hterm2_cont.continuousAt (hopen.mem_nhds hmem0)).tendsto.mono_left nhdsWithin_le_nhds
      have ht3 : Tendsto (fun p : ℝ × ℝ ↦ curvePotential T s μ₁ p.1 p.2)
          (𝓝[D] (s t₀, t₀)) (𝓝 (curvePotential T s μ₁ (s t₀) t₀)) :=
        (hpot1_cont.continuousAt (hopen.mem_nhds hmem0)).tendsto.mono_left nhdsWithin_le_nhds
      have hμ₂_cont_at : ContinuousWithinAt μ₂ (Set.Icc 0 T) t₀ := by
        have hc : ContinuousAt (s' * v) t₀ :=
          ((hs'_cont.mul hv_cont_ab).continuousAt
            (isOpen_Ioo.mem_nhds ⟨ha₁.trans ht₀.1, ht₀.2.trans hb₁⟩))
        have hev : μ₂ =ᶠ[𝓝 t₀] (s' * v) := by
          filter_upwards [isOpen_Ioo.mem_nhds ht₀] with τ hτ
          have hmem : τ ∈ Set.Icc a₁ b₁ := ⟨hτ.1.le, hτ.2.le⟩
          exact Set.indicator_of_mem hmem (s' * v)
        exact (hc.congr hev.symm).continuousWithinAt
      have ht4 : Tendsto (fun p : ℝ × ℝ ↦ curvePotentialX T s μ₂ p.1 p.2)
          (𝓝[D] (s t₀, t₀)) (𝓝 ((1 / 2) * (s' t₀ * v t₀) + curvePotentialX T s μ₂ (s t₀) t₀)) := by
        have hsub : D ⊆ {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ p.1 < s p.2} := fun p hp ↦
          ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
        have hraw := (tendsto_curvePotentialX_lt hs_lip hμ₂_meas hμ₂_bdd
          ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ hμ₂_cont_at).mono_left
          (nhdsWithin_mono _ hsub)
        have hmem0_Icc : t₀ ∈ Set.Icc a₁ b₁ := ⟨ht₀.1.le, ht₀.2.le⟩
        have hval : (Set.Icc a₁ b₁).indicator (s' * v) t₀ = s' t₀ * v t₀ :=
          Set.indicator_of_mem hmem0_Icc (s' * v)
        rwa [hval] at hraw
      have hcomb := ((ht1.add ht2).add ht3).sub ht4
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds hmem0)]
        with p hpD hp_loc
      have hp_ibp := movingCurve_potentialXX_ibp ha ha₁ hab₁ hb₁ hbT hs_lip hs'_cont hs_deriv
        hv_meas hv_bdd hv'_cont hv_deriv hp_loc.2 hpD.2
      have hμ₁_eq : curvePotential T s μ₁ p.1 p.2 =
          ∫ τ in a₁..p.2, causalHeatKernel (p.1 - s τ) (p.2 - τ) * v' τ := by
        rw [curvePotential_eq_integral_t hs_cont hμ₁_meas hμ₁_bdd p.1
          ⟨by linarith [hp_loc.2.1], by linarith [hp_loc.2.2]⟩]
        have hi1 := intervalIntegrable_curveKernel_mul le_rfl ha₁_pos.le
          (hab₁.trans hb₁T).le hs_cont hμ₁_meas hμ₁_bdd p.1 p.2
        have hi2 := intervalIntegrable_curveKernel_mul ha₁_pos.le hp_loc.2.1.le
          (hp_loc.2.2.le.trans hb₁T.le) hs_cont hμ₁_meas hμ₁_bdd p.1 p.2
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hzero : ∫ τ in (0 : ℝ)..a₁, causalHeatKernel (p.1 - s τ) (p.2 - τ) * μ₁ τ = 0 := by
          rw [intervalIntegral.integral_of_le ha₁_pos.le]
          have hset : ∫ τ in Set.Ioo (0 : ℝ) a₁,
              causalHeatKernel (p.1 - s τ) (p.2 - τ) * μ₁ τ = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
            have hnot : τ ∉ Set.Icc a₁ b₁ := fun h ↦ not_lt_of_ge h.1 hτ.2
            simp only [μ₁, Set.indicator_of_notMem hnot, mul_zero]
          rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hset
        rw [hzero, zero_add]
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hp_loc.2.1.le] at hτ
        have hmem : τ ∈ Set.Icc a₁ b₁ := ⟨hτ.1, hτ.2.trans hp_loc.2.2.le⟩
        simp only [Set.indicator_of_mem hmem]
      have hμ₂_eq : curvePotentialX T s μ₂ p.1 p.2 =
          ∫ τ in a₁..p.2, causalHeatKernelX (p.1 - s τ) (p.2 - τ) * (s' τ * v τ) := by
        have hp2_Icc : p.2 ∈ Set.Icc 0 T := ⟨by linarith [hp_loc.2.1], by linarith [hp_loc.2.2]⟩
        rw [curvePotentialX_eq_integral_t hs_lip hμ₂_meas hμ₂_bdd p.1 hp2_Icc]
        have hi1 := intervalIntegrable_curveKernelX_mul le_rfl ha₁_pos.le
          (hab₁.trans hb₁T).le hs_lip hμ₂_meas hμ₂_bdd p.1 hp2_Icc
        have hi2 := intervalIntegrable_curveKernelX_mul ha₁_pos.le hp_loc.2.1.le
          (hp_loc.2.2.le.trans hb₁T.le) hs_lip hμ₂_meas hμ₂_bdd p.1 hp2_Icc
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hzero : ∫ τ in (0 : ℝ)..a₁, causalHeatKernelX (p.1 - s τ) (p.2 - τ) * μ₂ τ = 0 := by
          rw [intervalIntegral.integral_of_le ha₁_pos.le]
          have hset : ∫ τ in Set.Ioo (0 : ℝ) a₁,
              causalHeatKernelX (p.1 - s τ) (p.2 - τ) * μ₂ τ = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
            have hnot : τ ∉ Set.Icc a₁ b₁ := fun h ↦ not_lt_of_ge h.1 hτ.2
            simp only [μ₂, Set.indicator_of_notMem hnot, mul_zero]
          rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hset
        rw [hzero, zero_add]
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hp_loc.2.1.le] at hτ
        have hmem : τ ∈ Set.Icc a₁ b₁ := ⟨hτ.1, hτ.2.trans hp_loc.2.2.le⟩
        simp only [Set.indicator_of_mem hmem, Pi.mul_apply]
      dsimp only [Function.uncurry, term1, term2]
      rw [hp_ibp, hμ₁_eq, hμ₂_eq]
  have hneBot : ∀ t₀ ∈ Set.Ioo a b, (𝓝[D] (s t₀, t₀)).NeBot := by
    intro t₀ ht₀
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨(s t₀ - ε / 2, t₀), ⟨ht₀, by linarith⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    have h1 : |s t₀ - (s t₀ - ε / 2)| = ε / 2 := by
      rw [show s t₀ - (s t₀ - ε / 2) = ε / 2 by ring, abs_of_pos (half_pos hε)]
    rw [h1, max_eq_left (half_pos hε).le]
    exact half_lt_self hε
  let L_S : ℝ → ℝ := fun t₀ ↦
    limUnder (𝓝[D] (s t₀, t₀)) (fun p : ℝ × ℝ ↦ curvePotentialXX T s v p.1 p.2)
  have htend : ∀ t₀ ∈ Set.Ioo a b,
      Tendsto (fun p : ℝ × ℝ ↦ curvePotentialXX T s v p.1 p.2)
        (𝓝[D] (s t₀, t₀)) (𝓝 (L_S t₀)) := by
    intro t₀ ht₀
    obtain ⟨Lloc, _, hlim⟩ := hlocal ((a + t₀) / 2) ((t₀ + b) / 2)
      (by linarith [ht₀.1]) (by linarith [ht₀.1, ht₀.2]) (by linarith [ht₀.2])
    have h := hlim t₀ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    have := hneBot t₀ ht₀
    simpa only [L_S, h.limUnder_eq] using h
  refine ⟨L_S, ?_, htend⟩
  intro t₀ ht₀
  obtain ⟨Lloc, hcont, hlim⟩ := hlocal ((a + t₀) / 2) ((t₀ + b) / 2)
    (by linarith [ht₀.1]) (by linarith [ht₀.1, ht₀.2]) (by linarith [ht₀.2])
  have hmem : t₀ ∈ Set.Ioo ((a + t₀) / 2) ((t₀ + b) / 2) :=
    ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hca : ContinuousAt Lloc t₀ := hcont.continuousAt (isOpen_Ioo.mem_nhds hmem)
  have heq : L_S =ᶠ[𝓝 t₀] Lloc := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
    have ht_ab : t ∈ Set.Ioo a b := ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₀.2]⟩
    have := hneBot t ht_ab
    exact (hlim t ht).limUnder_eq
  exact (hca.congr heq.symm).continuousWithinAt

/-- Up-to-the-boundary `C^{2,1}` regularity for the unit-diffusivity Stefan layer temperature
potential `stefanLayerTemp T s₀ u₀ q s v` on `{(x, t) | t ∈ (a, b), x ∈ [0, s(t)]}`. -/
theorem stefanLayerTemp_smooth_flux_regularity {a b T s₀ δ Mq L Mv : ℝ}
    {u₀ q s s' v v' : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hbT : b < T)
    (hs₀ : 0 < s₀) (hu₀_cont : ContinuousOn u₀ (Set.Icc 0 s₀)) (hu₀_bc : u₀ s₀ = 0)
    (hq_meas : MeasureTheory.AEStronglyMeasurable q (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    (hq_bdd : ∀ τ ∈ Set.Icc 0 T, |q τ| ≤ Mq)
    (hq_c1 : ContDiffOn ℝ 1 q (Set.Ioo a b))
    (hδ : 0 < δ)
    (hs_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |s t₁ - s t₂| ≤ L * |t₁ - t₂|)
    (hs_lo : ∀ τ ∈ Set.Icc 0 T, δ ≤ s τ)
    (hs'_cont : ContinuousOn s' (Set.Ioo a b))
    (hs_deriv : ∀ τ ∈ Set.Ioo a b, HasDerivAt s (s' τ) τ)
    (hv_meas : MeasureTheory.AEStronglyMeasurable v (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    (hv_bdd : ∀ τ ∈ Set.Icc 0 T, |v τ| ≤ Mv)
    (hv'_cont : ContinuousOn v' (Set.Ioo a b))
    (hv_deriv : ∀ τ ∈ Set.Ioo a b, HasDerivAt v (v' τ) τ)
    (hux_cont : ∀ t ∈ Set.Ioo a b,
      ContinuousOn
        (derivWithin
          (fun y ↦ PaperLib.PDE.stefanLayerTemp
            T s₀ u₀ q s v y t)
          (Set.Icc 0 (s t)))
        (Set.Icc 0 (s t))) :
    ∃ uxx : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry uxx)
        {p : ℝ × ℝ | p.2 ∈ Set.Ioo a b ∧ p.1 ∈ Set.Icc 0 (s p.2)} ∧
      (∀ t ∈ Set.Ioo a b, ∀ x ∈ Set.Icc 0 (s t),
        HasDerivWithinAt
          (derivWithin
            (fun y ↦ PaperLib.PDE.stefanLayerTemp
              T s₀ u₀ q s v y t)
            (Set.Icc 0 (s t)))
          (uxx x t) (Set.Icc 0 (s t)) x) ∧
      (∀ t ∈ Set.Ioo a b, ∀ x ∈ Set.Ico 0 (s t),
        HasDerivAt
          (fun τ ↦ PaperLib.PDE.stefanLayerTemp
            T s₀ u₀ q s v x τ)
          (uxx x t) t) := by
  have hs_cont : ContinuousOn s (Set.Icc 0 T) := continuousOn_of_lipschitz_Icc hs_lip
  have hneg_s_cont : ContinuousOn (fun τ ↦ -s τ) (Set.Icc 0 T) := hs_cont.neg
  obtain ⟨Qt, hQt_cont, hQt_deriv, hQt_eq⟩ :=
    fixedWall_curvePotential_c21_up_to_zero ha hab hbT hq_meas hq_bdd hq_c1
  obtain ⟨L_S, hLS_cont, hLS_tend⟩ :=
    tendsto_movingCurve_potentialXX_lt ha hab hbT hs_lip hs'_cont hs_deriv
      hv_meas hv_bdd hv'_cont hv_deriv
  set D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Set.Ioo a b ∧ p.1 ∈ Set.Icc 0 (s p.2)}
  let S_ext : ℝ → ℝ → ℝ := fun x t ↦
    if x < s t then curvePotentialXX T s v x t else L_S t
  let uxx : ℝ → ℝ → ℝ := fun x t ↦
    initPotentialXX s₀ u₀ x t + Qt x t + S_ext x t + curvePotentialXX T (fun τ ↦ -s τ) v x t
  have huxx_cont : ContinuousOn (Function.uncurry uxx) D := by
    rintro ⟨x₀, t₀⟩ ⟨ht₀, hx₀⟩
    have ht₀_pos : 0 < t₀ := ha.trans ht₀.1
    have ht₀_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀_pos.le, by linarith [ht₀.2]⟩
    have hs_t₀_ge : δ ≤ s t₀ := hs_lo t₀ ht₀_Icc
    have hc1 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ initPotentialXX s₀ u₀ p.1 p.2) D (x₀, t₀) :=
      (continuousAt_initPotential_derivs_pos hs₀.le hu₀_cont hu₀_bc x₀ ht₀_pos).2.continuousWithinAt
    have hc2 : ContinuousWithinAt (Function.uncurry Qt) D (x₀, t₀) :=
      (hQt_cont (x₀, t₀) ⟨Set.mem_univ _, ht₀⟩).mono fun p hp ↦ ⟨Set.mem_univ _, hp.1⟩
    have hc4 : ContinuousWithinAt
        (fun p : ℝ × ℝ ↦ curvePotentialXX T (fun τ ↦ -s τ) v p.1 p.2) D (x₀, t₀) :=
      (offCurve_c21_curvePotential hneg_s_cont hv_meas hv_bdd ht₀_Icc
        (by linarith [hx₀.1])).1.2.continuousWithinAt
    have hc3 : ContinuousWithinAt (Function.uncurry S_ext) D (x₀, t₀) := by
      dsimp only at ht₀ hx₀
      rcases lt_or_eq_of_le hx₀.2 with hlt | heq
      · have hs_ca : ContinuousAt s t₀ := (hs_deriv t₀ ht₀).continuousAt
        have hcont_sub : ContinuousAt (fun p : ℝ × ℝ ↦ s p.2 - p.1) (x₀, t₀) :=
          (hs_ca.comp_of_eq continuous_snd.continuousAt rfl).sub continuous_fst.continuousAt
        have hopen_lt : {p : ℝ × ℝ | p.1 < s p.2} ∈ 𝓝 (x₀, t₀) := by
          convert hcont_sub.preimage_mem_nhds (Ioi_mem_nhds (sub_pos.mpr hlt)) using 1
          ext p
          simp [sub_pos]
        have hca_S : ContinuousAt (fun p : ℝ × ℝ ↦ curvePotentialXX T s v p.1 p.2) (x₀, t₀) :=
          (offCurve_c21_curvePotential (x₀ := x₀) (t₀ := t₀) hs_cont hv_meas hv_bdd ht₀_Icc
            hlt.ne).1.2
        have hev : Function.uncurry S_ext =ᶠ[𝓝 (x₀, t₀)]
            fun p : ℝ × ℝ ↦ curvePotentialXX T s v p.1 p.2 := by
          filter_upwards [hopen_lt] with p hp
          exact ite_eq_left_iff.mpr fun h ↦ (h hp).elim
        exact (hca_S.congr hev.symm).continuousWithinAt
      · subst heq
        rw [ContinuousWithinAt]
        have hval : Function.uncurry S_ext (s t₀, t₀) = L_S t₀ := by
          dsimp only [Function.uncurry, S_ext]
          exact ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim
        rw [hval]
        set Dlt : Set (ℝ × ℝ) := {p ∈ D | p.1 < s p.2}
        set Deq : Set (ℝ × ℝ) := {p ∈ D | p.1 = s p.2}
        have hD_eq : D = Dlt ∪ Deq := by
          ext p
          simp only [Dlt, Deq, Set.mem_union]
          constructor
          · intro hp
            rcases lt_or_eq_of_le hp.2.2 with h | h
            · exact Or.inl ⟨hp, h⟩
            · exact Or.inr ⟨hp, h⟩
          · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        rw [hD_eq, nhdsWithin_union, tendsto_sup]
        refine ⟨?_, ?_⟩
        · have hsub : Dlt ⊆ {p : ℝ × ℝ | p.2 ∈ Set.Ioo a b ∧ p.1 < s p.2} :=
            fun p ⟨hp, hlt⟩ ↦ ⟨hp.1, hlt⟩
          have hlim := (hLS_tend t₀ ht₀).mono_left (nhdsWithin_mono _ hsub)
          refine hlim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with p hp
          dsimp only [Function.uncurry, S_ext]
          exact (ite_eq_left_iff.mpr fun h ↦ (h hp.2).elim).symm
        · have hca_L : ContinuousAt (fun p : ℝ × ℝ ↦ L_S p.2) (s t₀, t₀) :=
            (hLS_cont.continuousAt (isOpen_Ioo.mem_nhds ht₀)).comp_of_eq
              continuous_snd.continuousAt rfl
          refine (hca_L.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with p hp
          dsimp only [Function.uncurry, S_ext]
          rw [hp.2]
          exact (ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim).symm
    exact ((hc1.add hc2).add hc3).add hc4
  refine ⟨uxx, huxx_cont, ?_, ?_⟩
  · intro t ht x hx
    have ht_pos : 0 < t := ha.trans ht.1
    have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht_pos.le, by linarith [ht.2]⟩
    have hs_pos : 0 < s t := hδ.trans_le (hs_lo t ht_Icc)
    let g : ℝ → ℝ := derivWithin (fun y ↦ stefanLayerTemp T s₀ u₀ q s v y t) (Set.Icc 0 (s t))
    have hg_ioo : ∀ y ∈ Set.Ioo 0 (s t),
        g y = stefanLayerTempX T s₀ u₀ q s v y t := by
      intro y hy
      have hd1 := (hasDerivAt_initPotential_pos hs₀.le hu₀_cont hu₀_bc y ht_pos).1
      have hd2 := (offCurve_c21_curvePotential (x₀ := y) (t₀ := t) (γ := fun _ ↦ 0)
        continuousOn_const hq_meas hq_bdd ht_Icc hy.1.ne').2.1.const_mul 2
      have hd3 := (offCurve_c21_curvePotential (x₀ := y) (t₀ := t)
        hs_cont hv_meas hv_bdd ht_Icc hy.2.ne).2.1
      have hd4 := (offCurve_c21_curvePotential (x₀ := y) (t₀ := t)
        hneg_s_cont hv_meas hv_bdd ht_Icc (by linarith [hy.1, hs_pos])).2.1
      have hd_tot : HasDerivAt (fun z ↦ stefanLayerTemp T s₀ u₀ q s v z t)
          (stefanLayerTempX T s₀ u₀ q s v y t) y := by
        have hsum := ((hd1.add hd2).add hd3).add hd4
        exact (hsum.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
          stefanLayerTemp_def T s₀ u₀ q s v z t)).congr_deriv
          (stefanLayerTempX_def T s₀ u₀ q s v y t).symm
      have hdw : derivWithin (fun z ↦ stefanLayerTemp T s₀ u₀ q s v z t) (Set.Icc 0 (s t)) y =
          deriv (fun z ↦ stefanLayerTemp T s₀ u₀ q s v z t) y :=
        derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
      rw [show g y = derivWithin (fun z ↦ stefanLayerTemp T s₀ u₀ q s v z t) (Set.Icc 0 (s t)) y
        from rfl, hdw, hd_tot.deriv]
    have hg_deriv_ioo : ∀ y ∈ Set.Ioo 0 (s t), HasDerivAt g (uxx y t) y := by
      intro y hy
      have hd1 := (hasDerivAt_initPotential_pos hs₀.le hu₀_cont hu₀_bc y ht_pos).2.1
      have hd2 := (offCurve_c21_curvePotential (x₀ := y) (t₀ := t) (γ := fun _ ↦ 0)
        continuousOn_const hq_meas hq_bdd ht_Icc hy.1.ne').2.2.1.const_mul 2
      have hd3 := (offCurve_c21_curvePotential (x₀ := y) (t₀ := t)
        hs_cont hv_meas hv_bdd ht_Icc hy.2.ne).2.2.1
      have hd4 := (offCurve_c21_curvePotential (x₀ := y) (t₀ := t)
        hneg_s_cont hv_meas hv_bdd ht_Icc (by linarith [hy.1, hs_pos])).2.2.1
      have hd_X : HasDerivAt (fun z ↦ stefanLayerTempX T s₀ u₀ q s v z t)
          (stefanLayerTempXX T s₀ u₀ q s v y t) y := by
        have hsum := ((hd1.add hd2).add hd3).add hd4
        exact (hsum.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
          stefanLayerTempX_def T s₀ u₀ q s v z t)).congr_deriv
          (stefanLayerTempXX_def T s₀ u₀ q s v y t).symm
      have hev : g =ᶠ[𝓝 y] fun z ↦ stefanLayerTempX T s₀ u₀ q s v z t := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact hg_ioo z hz
      have huxx_eq : stefanLayerTempXX T s₀ u₀ q s v y t = uxx y t := by
        rw [stefanLayerTempXX_def]
        dsimp only [uxx, S_ext]
        rw [hQt_eq y hy.1 t ht, ite_eq_left_iff.mpr fun h ↦ (h hy.2).elim]
      rw [← huxx_eq]
      exact hd_X.congr_of_eventuallyEq hev
    have huxx_slice : ContinuousOn (fun y ↦ uxx y t) (Set.Icc 0 (s t)) :=
      huxx_cont.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨ht, hy⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have hlim : Tendsto (fun y ↦ uxx y t) (𝓝[>] (0 : ℝ)) (𝓝 (uxx 0 t)) := by
        have h1 := huxx_slice 0 (Set.left_mem_Icc.mpr hs_pos.le)
        have hnhds : Set.Icc (0 : ℝ) (s t) ∈ 𝓝[>] (0 : ℝ) := by
          refine mem_nhdsWithin.mpr ⟨Set.Iio (s t), isOpen_Iio, hs_pos, fun y ⟨hy1, hy2⟩ ↦
            ⟨hy2.le, hy1.le⟩⟩
        exact h1.tendsto.mono_left (nhdsWithin_le_iff.mpr hnhds)
      exact hasDerivWithinAt_Icc_left_of_tendsto_deriv hs_pos (hux_cont t ht) hg_deriv_ioo hlim
    · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · have hlim : Tendsto (fun y ↦ uxx y t) (𝓝[<] (s t)) (𝓝 (uxx (s t) t)) := by
          have h1 := huxx_slice (s t) (Set.right_mem_Icc.mpr hs_pos.le)
          have hnhds : Set.Icc (0 : ℝ) (s t) ∈ 𝓝[<] (s t) := by
            refine mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, hs_pos, fun y ⟨hy1, hy2⟩ ↦
              ⟨hy1.le, hy2.le⟩⟩
          exact h1.tendsto.mono_left (nhdsWithin_le_iff.mpr hnhds)
        exact hasDerivWithinAt_Icc_right_of_tendsto_deriv hs_pos (hux_cont t ht) hg_deriv_ioo hlim
      · exact (hg_deriv_ioo x ⟨hx_pos, hx_lt⟩).hasDerivWithinAt
  · intro t ht x hx
    have ht_pos : 0 < t := ha.trans ht.1
    have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht_pos.le, by linarith [ht.2]⟩
    have hs_pos : 0 < s t := hδ.trans_le (hs_lo t ht_Icc)
    have hd1 := (hasDerivAt_initPotential_pos hs₀.le hu₀_cont hu₀_bc x ht_pos).2.2
    have hd2 := hQt_deriv x t ht
    have hd3 := (offCurve_c21_curvePotential (x₀ := x) (t₀ := t)
      hs_cont hv_meas hv_bdd ht_Icc hx.2.ne).2.2.2
    have hd4 := (offCurve_c21_curvePotential (x₀ := x) (t₀ := t)
      hneg_s_cont hv_meas hv_bdd ht_Icc (by linarith [hx.1, hs_pos])).2.2.2
    have hsum := ((hd1.add hd2).add hd3).add hd4
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
      stefanLayerTemp_def T s₀ u₀ q s v x τ)).congr_deriv ?_
    dsimp only [uxx, S_ext]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hx.2).elim]

/-- General-diffusivity (`α > 0`) and melting-temperature-offset (`Tm : ℝ`) wrapper establishing
all five smooth-flux regularity conditions on `{(x, t) | t ∈ (a, b), x ∈ [0, s(t)]}` for the
rescaled Stefan layer potential. -/
theorem scaled_stefanLayerTemp_smooth_flux_regularity (Tm : ℝ) {a b T α s₀ δ Mq L Mv : ℝ}
    {u₀ q s s' v v' : ℝ → ℝ}
    (hα : 0 < α)
    (ha : 0 < a) (hab : a < b) (hbT : b < T)
    (hs₀ : 0 < s₀) (hu₀_cont : ContinuousOn u₀ (Set.Icc 0 s₀)) (hu₀_bc : u₀ s₀ = 0)
    (hq_meas : MeasureTheory.AEStronglyMeasurable q (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    (hq_bdd : ∀ τ ∈ Set.Icc 0 T, |q τ| ≤ Mq)
    (hq_c1 : ContDiffOn ℝ 1 q (Set.Ioo a b))
    (hδ : 0 < δ)
    (hs_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |s t₁ - s t₂| ≤ L * |t₁ - t₂|)
    (hs_lo : ∀ τ ∈ Set.Icc 0 T, δ ≤ s τ)
    (hs'_cont : ContinuousOn s' (Set.Ioo a b))
    (hs_deriv : ∀ τ ∈ Set.Ioo a b, HasDerivAt s (s' τ) τ)
    (hv_meas : MeasureTheory.AEStronglyMeasurable v (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    (hv_bdd : ∀ τ ∈ Set.Icc 0 T, |v τ| ≤ Mv)
    (hv'_cont : ContinuousOn v' (Set.Ioo a b))
    (hv_deriv : ∀ τ ∈ Set.Ioo a b, HasDerivAt v (v' τ) τ)
    (hux_cont : ∀ t ∈ Set.Ioo a b,
      ContinuousOn
        (derivWithin
          (fun y ↦ Tm + PaperLib.PDE.stefanLayerTemp
            (α * T) s₀ u₀ (fun σ ↦ q (σ / α)) (fun σ ↦ s (σ / α)) (fun σ ↦ v (σ / α))
            y (α * t))
          (Set.Icc 0 (s t)))
        (Set.Icc 0 (s t))) :
    ∃ Txx Tt : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry Txx)
        {p : ℝ × ℝ | p.2 ∈ Set.Ioo a b ∧ p.1 ∈ Set.Icc 0 (s p.2)} ∧
      ContinuousOn (Function.uncurry Tt)
        {p : ℝ × ℝ | p.2 ∈ Set.Ioo a b ∧ p.1 ∈ Set.Icc 0 (s p.2)} ∧
      (∀ t ∈ Set.Ioo a b, ∀ x ∈ Set.Icc 0 (s t),
        HasDerivWithinAt
          (derivWithin
            (fun y ↦ Tm + PaperLib.PDE.stefanLayerTemp
              (α * T) s₀ u₀ (fun σ ↦ q (σ / α)) (fun σ ↦ s (σ / α)) (fun σ ↦ v (σ / α))
              y (α * t))
            (Set.Icc 0 (s t)))
          (Txx x t) (Set.Icc 0 (s t)) x) ∧
      (∀ t ∈ Set.Ioo a b, ∀ x ∈ Set.Ico 0 (s t),
        HasDerivAt
          (fun τ ↦ Tm + PaperLib.PDE.stefanLayerTemp
            (α * T) s₀ u₀ (fun σ ↦ q (σ / α)) (fun σ ↦ s (σ / α)) (fun σ ↦ v (σ / α))
            x (α * τ))
          (Tt x t) t) ∧
      (∀ t ∈ Set.Ioo a b, ∀ x ∈ Set.Icc 0 (s t), Tt x t = α * Txx x t) := by
  let q1 : ℝ → ℝ := fun σ ↦ q (σ / α)
  let s1 : ℝ → ℝ := fun σ ↦ s (σ / α)
  let s1' : ℝ → ℝ := fun σ ↦ s' (σ / α) * α⁻¹
  let v1 : ℝ → ℝ := fun σ ↦ v (σ / α)
  let v1' : ℝ → ℝ := fun σ ↦ v' (σ / α) * α⁻¹
  have hdiv_Icc : ∀ {σ : ℝ}, σ ∈ Set.Icc 0 (α * T) → σ / α ∈ Set.Icc 0 T := fun {σ} hσ ↦
    ⟨div_nonneg hσ.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hdiv_Ioo : ∀ {σ : ℝ}, σ ∈ Set.Ioo (α * a) (α * b) → σ / α ∈ Set.Ioo a b := fun {σ} hσ ↦
    ⟨(lt_div_iff₀ hα).mpr (by linarith [hσ.1]), (div_lt_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hq1_c1 : ContDiffOn ℝ 1 q1 (Set.Ioo (α * a) (α * b)) :=
    hq_c1.comp (contDiff_id.div_const α).contDiffOn fun _ hσ ↦ hdiv_Ioo hσ
  have hs1_lip : ∀ σ₁ ∈ Set.Icc 0 (α * T), ∀ σ₂ ∈ Set.Icc 0 (α * T),
      |s1 σ₁ - s1 σ₂| ≤ (L / α) * |σ₁ - σ₂| := by
    intro σ₁ h₁ σ₂ h₂
    have h := hs_lip (σ₁ / α) (hdiv_Icc h₁) (σ₂ / α) (hdiv_Icc h₂)
    rw [← sub_div, abs_div, abs_of_pos hα] at h
    calc
      |s1 σ₁ - s1 σ₂| ≤ L * (|σ₁ - σ₂| / α) := h
      _ = (L / α) * |σ₁ - σ₂| := by ring
  have hs1'_cont : ContinuousOn s1' (Set.Ioo (α * a) (α * b)) :=
    (hs'_cont.comp (continuous_id.div_const α).continuousOn fun _ hσ ↦ hdiv_Ioo hσ).mul
      continuousOn_const
  have hs1_deriv : ∀ σ ∈ Set.Ioo (α * a) (α * b), HasDerivAt s1 (s1' σ) σ := fun σ hσ ↦
    (hs_deriv (σ / α) (hdiv_Ioo hσ)).comp σ
      (((hasDerivAt_id' σ).div_const α).congr_deriv (one_div α))
  have hv1'_cont : ContinuousOn v1' (Set.Ioo (α * a) (α * b)) :=
    (hv'_cont.comp (continuous_id.div_const α).continuousOn fun _ hσ ↦ hdiv_Ioo hσ).mul
      continuousOn_const
  have hv1_deriv : ∀ σ ∈ Set.Ioo (α * a) (α * b), HasDerivAt v1 (v1' σ) σ := fun σ hσ ↦
    (hv_deriv (σ / α) (hdiv_Ioo hσ)).comp σ
      (((hasDerivAt_id' σ).div_const α).congr_deriv (one_div α))
  have hdw_const : ∀ (t : ℝ) (f : ℝ → ℝ),
      derivWithin (fun y ↦ Tm + f y) (Set.Icc 0 (s t)) = derivWithin f (Set.Icc 0 (s t)) :=
    fun _ _ ↦ funext fun _ ↦ derivWithin_const_add Tm
  have hux1_cont : ∀ σ ∈ Set.Ioo (α * a) (α * b),
      ContinuousOn
        (derivWithin (fun y ↦ stefanLayerTemp (α * T) s₀ u₀ q1 s1 v1 y σ) (Set.Icc 0 (s1 σ)))
        (Set.Icc 0 (s1 σ)) := by
    intro σ hσ
    have h0 := hux_cont (σ / α) (hdiv_Ioo hσ)
    rwa [mul_div_cancel₀ σ hα.ne', hdw_const] at h0
  obtain ⟨uxx, huxx_cont, huxx_sp, huxx_tm⟩ :=
    stefanLayerTemp_smooth_flux_regularity
      (mul_pos hα ha) (mul_lt_mul_of_pos_left hab hα) (mul_lt_mul_of_pos_left hbT hα)
      hs₀ hu₀_cont hu₀_bc
      (aestronglyMeasurable_comp_div_pos hα hq_meas) (fun σ hσ ↦ hq_bdd _ (hdiv_Icc hσ)) hq1_c1
      hδ hs1_lip (fun σ hσ ↦ hs_lo _ (hdiv_Icc hσ)) hs1'_cont hs1_deriv
      (aestronglyMeasurable_comp_div_pos hα hv_meas) (fun σ hσ ↦ hv_bdd _ (hdiv_Icc hσ))
      hv1'_cont hv1_deriv hux1_cont
  have hTxx_cont : ContinuousOn (Function.uncurry fun x t ↦ uxx x (α * t))
      {p : ℝ × ℝ | p.2 ∈ Set.Ioo a b ∧ p.1 ∈ Set.Icc 0 (s p.2)} := by
    refine huxx_cont.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn fun p hp ↦ ?_
    refine ⟨⟨mul_lt_mul_of_pos_left hp.1.1 hα, mul_lt_mul_of_pos_left hp.1.2 hα⟩, ?_⟩
    dsimp only [s1, Pi.mul_apply]
    rw [mul_div_cancel_left₀ p.2 hα.ne']
    exact hp.2
  have hs1_mul : ∀ t : ℝ, s1 (α * t) = s t := fun t ↦ by
    dsimp only [s1]; rw [mul_div_cancel_left₀ t hα.ne']
  refine ⟨fun x t ↦ uxx x (α * t), fun x t ↦ α * uxx x (α * t), hTxx_cont,
    continuousOn_const.mul hTxx_cont, ?_, ?_, fun _ _ _ _ ↦ rfl⟩
  · intro t ht x hx
    have hσ : α * t ∈ Set.Ioo (α * a) (α * b) :=
      ⟨mul_lt_mul_of_pos_left ht.1 hα, mul_lt_mul_of_pos_left ht.2 hα⟩
    have hsp := huxx_sp (α * t) hσ x (by rwa [hs1_mul])
    rw [hs1_mul] at hsp
    rwa [hdw_const]
  · intro t ht x hx
    have hσ : α * t ∈ Set.Ioo (α * a) (α * b) :=
      ⟨mul_lt_mul_of_pos_left ht.1 hα, mul_lt_mul_of_pos_left ht.2 hα⟩
    have htm := huxx_tm (α * t) hσ x (by rwa [hs1_mul])
    have hlin : HasDerivAt (fun τ ↦ α * τ) α t :=
      ((hasDerivAt_id' t).const_mul α).congr_deriv (mul_one α)
    exact ((htm.comp t hlin).const_add Tm).congr_deriv (by ring)

end PaperLib.StefanProblem
