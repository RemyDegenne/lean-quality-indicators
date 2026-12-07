/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.KelloggWarschawski.ChordHerglotz
public import PaperLib.Analysis.Fourier.HolderApprox.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interior Kellogg–Warschawski Theorem: $C^{1,\alpha}$ Base Case

This module deduces the $C^{1,\alpha}$ base case ($k = 1$) of the interior Kellogg–Warschawski
theorem from the exact Herglotz representation of $\log f'$
(`Complex.chord_quotient_herglotz_ident`) and Privalov boundary regularity
(`Complex.interiorHerglotzBdry_higher_holder`).

## Main declarations

* `Complex.hasDerivAt_comp_exp_of_continuousOn_deriv`: angular derivative formula on $\mathbb{T}$.
* `Complex.kelloggWarschawski_interior_derivExt`: $C^{0,\alpha}$ nonvanishing boundary extension
  of $f'$ on `Metric.closedBall 0 1` and `Fourier.IsCircleCkHolder 1 α f`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped Real

namespace Complex

private lemma exp_I_mul_mem_sphere_kw (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_I_mul_kw (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_exp_I_mul_kw :
    Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma hasDerivAt_exp_I_mul_kw (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
  simpa [mul_comm] using h1.cexp


private lemma exists_exp_I_eq_kw {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) = ζ := by
  rw [mem_sphere_zero_iff_norm] at hζ
  refine ⟨Complex.arg ζ, ?_⟩
  rw [mul_comm]
  have h := Complex.norm_mul_exp_arg_mul_I ζ
  rwa [hζ, Complex.ofReal_one, one_mul] at h

/-- Passing `r ↑ 1` in the fundamental theorem of calculus on circles shows that if `f` is
holomorphic on `ball 0 1`, continuous on `closedBall 0 1`, and `deriv f` extends continuously to
`F` on `closedBall 0 1`, then `θ ↦ f (exp (I * θ))` has derivative
`I * exp (I * θ) * F (exp (I * θ))`. -/
theorem hasDerivAt_comp_exp_of_continuousOn_deriv {f F : ℂ → ℂ}
    (hfc : ContinuousOn f (closedBall (0 : ℂ) 1))
    (hfd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hFc : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hFeq : ∀ z ∈ ball (0 : ℂ) 1, F z = deriv f z) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (Complex.exp (Complex.I * (t : ℂ))))
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ)) *
        F (Complex.exp (Complex.I * (θ : ℂ)))) θ := by
  let g : ℝ → ℂ := fun t ↦
    Complex.I * Complex.exp (Complex.I * (t : ℂ)) * F (Complex.exp (Complex.I * (t : ℂ)))
  have hg_cont : Continuous g :=
    (continuous_const.mul continuous_exp_I_mul_kw).mul
      ((hFc.mono sphere_subset_closedBall).comp_continuous continuous_exp_I_mul_kw
        exp_I_mul_mem_sphere_kw)
  have hftc_eq : ∀ t : ℝ, f (Complex.exp (Complex.I * (t : ℂ))) - f 1 = ∫ u in (0 : ℝ)..t, g u := by
    intro t
    let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
      dsimp [r]; have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hr_lt1 : ∀ n : ℕ, r n < 1 := fun n ↦ by
      dsimp [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have hr_tendsto : Tendsto r atTop (nhds 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n ↦ ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
      simpa [r] using tendsto_const_nhds.sub h0
    have hftc_n : ∀ n : ℕ,
        f ((r n : ℂ) * Complex.exp (Complex.I * (t : ℂ))) - f (r n : ℂ) =
          ∫ u in (0 : ℝ)..t,
            Complex.I * ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ))) *
              F ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ))) := fun n ↦ by
      have hmem : ∀ u : ℝ,
          (r n : ℂ) * Complex.exp (Complex.I * (u : ℂ)) ∈ ball (0 : ℂ) 1 := fun u ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le,
          norm_exp_I_mul_kw, mul_one]
        exact hr_lt1 n
      have hderiv : ∀ u : ℝ,
          HasDerivAt (fun s : ℝ ↦ f ((r n : ℂ) * Complex.exp (Complex.I * (s : ℂ))))
            (Complex.I * ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ))) *
              F ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ)))) u := fun u ↦ by
        have hf_at := (hfd.differentiableAt (isOpen_ball.mem_nhds (hmem u))).hasDerivAt
        have hinner := (hasDerivAt_exp_I_mul_kw u).const_mul (r n : ℂ)
        have hcomp := hf_at.scomp u hinner
        rw [← hFeq _ (hmem u)] at hcomp
        have hcomp' : HasDerivAt (fun s : ℝ ↦ f ((r n : ℂ) * Complex.exp (Complex.I * (s : ℂ))))
            (((r n : ℂ) * (Complex.I * Complex.exp (Complex.I * (u : ℂ)))) *
              F ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ)))) u := by
          simpa [Function.comp_def, smul_eq_mul] using hcomp
        convert hcomp' using 1; ring
      have hint : IntervalIntegrable (fun u : ℝ ↦
          Complex.I * ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ))) *
            F ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ)))) volume 0 t := by
        refine ((continuous_const.mul (continuous_const.mul continuous_exp_I_mul_kw)).mul
          ?_).intervalIntegrable _ _
        exact hFc.comp_continuous (continuous_const.mul continuous_exp_I_mul_kw)
          (fun u ↦ ball_subset_closedBall (hmem u))
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint
      simpa using this.symm
    -- LHS tends to `f (exp (I * t)) - f 1`, and RHS tends to `∫ u in 0..t, g u` by uniform cont.
    have hLHS : Tendsto (fun n ↦ f ((r n : ℂ) * Complex.exp (Complex.I * (t : ℂ))) - f (r n : ℂ))
        atTop (nhds (f (Complex.exp (Complex.I * (t : ℂ))) - f 1)) := by
      have ht1 : Tendsto (fun n ↦ f ((r n : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
          atTop (nhds (f (Complex.exp (Complex.I * (t : ℂ))))) :=
        (hfc _ (sphere_subset_closedBall (exp_I_mul_mem_sphere_kw t))).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by
              simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tendsto).mul
                (tendsto_const_nhds (x := Complex.exp (Complex.I * (t : ℂ)))))
            (Filter.Eventually.of_forall fun n ↦ by
              rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hr_pos n).le, norm_exp_I_mul_kw, mul_one]
              exact (hr_lt1 n).le))
      have ht0 : Tendsto (fun n ↦ f (r n : ℂ)) atTop (nhds (f 1)) :=
        (hfc 1 (by simp)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by
              have hof : Tendsto (fun n ↦ (r n : ℂ)) atTop (nhds ((1 : ℝ) : ℂ)) :=
                Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tendsto
              simpa using hof)
            (Filter.Eventually.of_forall fun n ↦ by
              rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]
              exact (hr_lt1 n).le))
      exact ht1.sub ht0
    have hRHS : Tendsto (fun n ↦ ∫ u in (0 : ℝ)..t,
        Complex.I * ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ))) *
          F ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ))))
        atTop (nhds (∫ u in (0 : ℝ)..t, g u)) := by
      -- Uniform continuity of `w ↦ I * w * F w` on `closedBall 0 1`!
      have hG_cont : ContinuousOn (fun w : ℂ ↦ Complex.I * w * F w) (closedBall (0 : ℂ) 1) :=
        (continuousOn_const.mul continuousOn_id).mul hFc
      have hunif := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hG_cont
      rw [Metric.uniformContinuousOn_iff] at hunif
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨η, hη_pos, hη⟩ := hunif (δ / (2 * (|t| + 1))) (by positivity)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp hr_tendsto).1 (1 - η) (by linarith))
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hmem_n : ∀ u : ℝ,
          (r n : ℂ) * Complex.exp (Complex.I * (u : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
        intro u
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hr_pos n).le, norm_exp_I_mul_kw, mul_one]
        exact (hr_lt1 n).le
      have hint_n : IntervalIntegrable (fun u : ℝ ↦
          Complex.I * ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ))) *
            F ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ)))) volume 0 t :=
        ((continuous_const.mul (continuous_const.mul continuous_exp_I_mul_kw)).mul
          (hFc.comp_continuous (continuous_const.mul continuous_exp_I_mul_kw)
            hmem_n)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hint_n (hg_cont.intervalIntegrable _ _)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (C := δ / (2 * (|t| + 1))) (f := fun u : ℝ ↦
          Complex.I * ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ))) *
            F ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ))) - g u) fun u _ ↦ by
          have hd : dist ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ)))
              (Complex.exp (Complex.I * (u : ℂ))) < η := by
            rw [dist_eq_norm, show (r n : ℂ) * Complex.exp (Complex.I * (u : ℂ)) -
                Complex.exp (Complex.I * (u : ℂ)) =
              ((r n - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (u : ℂ)) by push_cast; ring,
              norm_mul, Complex.norm_real, norm_exp_I_mul_kw, mul_one, Real.norm_eq_abs,
              abs_of_neg (by linarith [hr_lt1 n])]
            linarith [hN n hn]
          have hdist := hη _ (hmem_n u) _
            (sphere_subset_closedBall (exp_I_mul_mem_sphere_kw u)) hd
          rw [dist_eq_norm] at hdist
          exact hdist.le
      rw [sub_zero] at hle
      have hmul_lt : δ / (2 * (|t| + 1)) * |t| < δ := by
        have h1 : |t| < 2 * (|t| + 1) := by linarith [abs_nonneg t]
        calc δ / (2 * (|t| + 1)) * |t| < δ / (2 * (|t| + 1)) * (2 * (|t| + 1)) :=
              mul_lt_mul_of_pos_left h1 (by positivity)
          _ = δ := div_mul_cancel₀ _ (by positivity)
      exact hle.trans_lt hmul_lt
    have hRHS_eq : (fun n ↦ ∫ u in (0 : ℝ)..t,
        Complex.I * ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ))) *
          F ((r n : ℂ) * Complex.exp (Complex.I * (u : ℂ)))) =
        fun n ↦ f ((r n : ℂ) * Complex.exp (Complex.I * (t : ℂ))) - f (r n : ℂ) :=
      funext fun n ↦ (hftc_n n).symm
    rw [hRHS_eq] at hRHS
    exact tendsto_nhds_unique hLHS hRHS
  have hfun : (fun t : ℝ ↦ f (Complex.exp (Complex.I * (t : ℂ)))) =
      fun t : ℝ ↦ f 1 + ∫ u in (0 : ℝ)..t, g u := by
    ext t; linear_combination hftc_eq t
  rw [hfun]
  simpa using (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 θ)
    (hg_cont.stronglyMeasurableAtFilter volume (nhds θ)) hg_cont.continuousAt).const_add (f 1)

/-- **Interior Kellogg–Warschawski theorem (`k = 1`, derivative extension).**
For any `C^{1,α}` Jordan domain `D ⊆ ℂ` (`0 < α < 1`) and any Carathéodory-extended Riemann map
`f : closedBall 0 1 → closure D`, there exists a continuous function `F : ℂ → ℂ` on
`Metric.closedBall 0 1` agreeing with `deriv f` on `Metric.ball 0 1` such that:
1. `0 < c ≤ ‖F z‖ ≤ C` uniformly on `Metric.closedBall 0 1`,
2. `F` is `α`-Hölder on `Metric.sphere 0 1`,
3. `f` satisfies `Fourier.IsCircleCkHolder 1 α f` with angular derivative
   `θ ↦ I * exp (I * θ) * F (exp (I * θ))`. -/
theorem kelloggWarschawski_interior_derivExt {α : ℝ} {D : Set ℂ} {f : ℂ → ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain 1 α D)
    (hfc : ContinuousOn f (closedBall (0 : ℂ) 1)) (hfd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfbij : BijOn f (ball (0 : ℂ) 1) D) (hf_inj : InjOn f (closedBall (0 : ℂ) 1)) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, F z = deriv f z) ∧
      (∃ c > 0, ∃ C > 0, ∀ z ∈ closedBall (0 : ℂ) 1, c ≤ ‖F z‖ ∧ ‖F z‖ ≤ C) ∧
      (∃ H ≥ 0, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖F ζ - F η‖ ≤ H * ‖ζ - η‖ ^ α) ∧
      Fourier.IsCircleCkHolder 1 α f := by
  obtain ⟨hJ, γ, hper, hcd, hreg, ⟨Hγ, hHγ0, hHγ⟩, hinj, hrange⟩ := hD
  have hHγ' : ∃ Hγ ≥ 0, ∀ t₁ t₂ : ℝ, ‖deriv γ t₁ - deriv γ t₂‖ ≤ Hγ * |t₁ - t₂| ^ α :=
    ⟨Hγ, hHγ0, by simpa [iteratedDeriv_one] using hHγ⟩
  obtain ⟨s, ε, hε, hs_γ, hs_per, hs_bilip, hs_mono⟩ :=
    exists_bilipschitz_boundary_lift hα0 hα1.le
      ⟨hJ, γ, hper, hcd, hreg, ⟨Hγ, hHγ0, hHγ⟩, hinj, hrange⟩
      hfc hfd hfbij hf_inj hper hcd hreg hinj hrange
  obtain ⟨L, v, _, hLexp, _, ⟨Hv, hHv0, hHv⟩, hLH⟩ :=
    chord_quotient_herglotz_ident hα0 hα1
      ⟨hJ, γ, hper, hcd, hreg, ⟨Hγ, hHγ0, hHγ⟩, hinj, hrange⟩
      hfc hfd hfbij hf_inj hper hcd hreg hHγ' hε hs_γ hs_per hs_bilip hs_mono
  -- Define `L_ext z := I * interiorHerglotzExt (fun ζ ↦ (v ζ : ℂ)) z + (L 0).re`
  let vc : ℂ → ℂ := fun ζ ↦ (v ζ : ℂ)
  have hvc_holder : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖vc ζ - vc η‖ ≤ Hv * ‖ζ - η‖ ^ α := fun ζ hζ η hη ↦ by
    dsimp [vc]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hHv ζ hζ η hη
  let L_ext : ℂ → ℂ := fun z ↦ Complex.I * interiorHerglotzExt vc z + ((L 0).re : ℂ)
  have hLext_c : ContinuousOn L_ext (closedBall (0 : ℂ) 1) :=
    (continuousOn_const.mul
      (continuousOn_interiorHerglotzExt hα0 hα1 hvc_holder)).add continuousOn_const
  let F : ℂ → ℂ := fun z ↦ Complex.exp (L_ext z)
  have hFc : ContinuousOn F (closedBall (0 : ℂ) 1) :=
    Complex.continuous_exp.comp_continuousOn hLext_c
  have hFeq : ∀ z ∈ ball (0 : ℂ) 1, F z = deriv f z := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    dsimp [F, L_ext]
    rw [interiorHerglotzExt_of_norm_lt_one vc hz1, ← hLH z hz, hLexp z hz]
  -- Bounds `0 < c ≤ ‖F z‖ ≤ C` on `closedBall 0 1` by compactness and `exp ≠ 0`.
  have hF_bnds : ∃ c > 0, ∃ C > 0, ∀ z ∈ closedBall (0 : ℂ) 1, c ≤ ‖F z‖ ∧ ‖F z‖ ≤ C := by
    obtain ⟨z_min, hz_min, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
      (nonempty_closedBall.mpr zero_le_one) hFc.norm
    obtain ⟨z_max, hz_max, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      (nonempty_closedBall.mpr zero_le_one) hFc.norm
    refine ⟨‖F z_min‖, norm_pos_iff.mpr (Complex.exp_ne_zero _), ‖F z_max‖,
      norm_pos_iff.mpr (Complex.exp_ne_zero _), fun z hz ↦ ⟨hmin hz, hmax hz⟩⟩
  -- `α`-Hölder regularity of `F` on `sphere 0 1` from `interiorHerglotzBdry_higher_holder 0`!
  have hF_holder : ∃ H ≥ 0, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖F ζ - F η‖ ≤ H * ‖ζ - η‖ ^ α := by
    obtain ⟨CH, hCH_pos, hpr⟩ := interiorHerglotzBdry_higher_holder 0 hα0 hα1
    have hvc_c : ContinuousOn vc (sphere (0 : ℂ) 1) := by
      rw [Metric.continuousOn_iff]
      intro ζ hζ δ hδ
      refine ⟨(δ / (Hv + 1)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _,
        fun η hη hd ↦ ?_⟩
      rw [dist_eq_norm] at hd ⊢
      have h1 : ‖η - ζ‖ ^ α < δ / (Hv + 1) := by
        calc ‖η - ζ‖ ^ α < ((δ / (Hv + 1)) ^ (1 / α)) ^ α :=
              Real.rpow_lt_rpow (norm_nonneg _) hd hα0
          _ = δ / (Hv + 1) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
      have h2 : ‖vc η - vc ζ‖ ≤ (Hv + 1) * ‖η - ζ‖ ^ α :=
        (hvc_holder η hη ζ hζ).trans (mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg (norm_nonneg _) _))
      have h3 : (Hv + 1) * ‖η - ζ‖ ^ α < (Hv + 1) * (δ / (Hv + 1)) :=
        mul_lt_mul_of_pos_left h1 (by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at h3; linarith
    have hvc_cont : Continuous (fun θ : ℝ ↦ vc (Complex.exp (Complex.I * (θ : ℂ)))) :=
      hvc_c.comp_continuous continuous_exp_I_mul_kw exp_I_mul_mem_sphere_kw
    obtain ⟨ζ₁, _, hmax_vc⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨1, by simp⟩ hvc_c.norm
    have hpr_app := hpr vc (fun _ ↦ ‖vc ζ₁‖) Hv (contDiff_zero.mpr hvc_cont)
      (fun s hs ζ hζ ↦ by
        have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
        subst hs0; simpa using hmax_vc hζ)
      (by simpa using hvc_holder)
    set HL : ℝ := CH * ((∑ j ∈ Finset.range 1, ‖vc ζ₁‖) + Hv)
    have hHL_nonneg : 0 ≤ HL := by dsimp [HL]; positivity
    have hLext_holder : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
        ‖L_ext ζ - L_ext η‖ ≤ HL * ‖ζ - η‖ ^ α := fun ζ hζ η hη ↦ by
      have h1 : L_ext ζ - L_ext η =
          Complex.I * (interiorHerglotzBdry vc ζ - interiorHerglotzBdry vc η) := by
        dsimp [L_ext]
        rw [interiorHerglotzExt_of_one_le_norm vc (mem_sphere_zero_iff_norm.mp hζ).ge,
            interiorHerglotzExt_of_one_le_norm vc (mem_sphere_zero_iff_norm.mp hη).ge]
        ring
      rw [h1, norm_mul, Complex.norm_I, one_mul]
      simpa [HL] using hpr_app.2.2 ζ hζ η hη
    -- `exp` is Lipschitz on the bounded image `L_ext '' sphere 0 1`!
    obtain ⟨ζ₂, _, hmax_L⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨1, by simp⟩
      (hLext_c.mono sphere_subset_closedBall).norm
    let ML : ℝ := ‖L_ext ζ₂‖ + 1
    refine ⟨Real.exp ML * HL, by positivity, fun ζ hζ η hη ↦ ?_⟩
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := Complex.exp)
      (s := closedBall (0 : ℂ) ML) (C := Real.exp ML)
      (fun w _ ↦ Complex.differentiable_exp w)
      (fun w hw ↦ by
        rw [Complex.deriv_exp, Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm w).trans
          (mem_closedBall_zero_iff.mp hw))))
      (convex_closedBall 0 ML)
      (mem_closedBall_zero_iff.mpr ((hmax_L hη).trans (by dsimp [ML]; linarith)))
      (mem_closedBall_zero_iff.mpr ((hmax_L hζ).trans (by dsimp [ML]; linarith)))
    calc ‖F ζ - F η‖ ≤ Real.exp ML * ‖L_ext ζ - L_ext η‖ := hmv
      _ ≤ Real.exp ML * (HL * ‖ζ - η‖ ^ α) := mul_le_mul_of_nonneg_left (hLext_holder ζ hζ η hη)
          (Real.exp_nonneg _)
      _ = Real.exp ML * HL * ‖ζ - η‖ ^ α := by ring
  -- `Fourier.IsCircleCkHolder 1 α f`!
  have hf_c1a : Fourier.IsCircleCkHolder 1 α f := by
    have hderiv_all : ∀ θ : ℝ,
        HasDerivAt (fun t : ℝ ↦ f (Complex.exp (Complex.I * (t : ℂ))))
          (Complex.I * Complex.exp (Complex.I * (θ : ℂ)) *
            F (Complex.exp (Complex.I * (θ : ℂ)))) θ :=
      hasDerivAt_comp_exp_of_continuousOn_deriv hfc hfd hFc hFeq
    have hderiv_eq : deriv (fun t : ℝ ↦ f (Complex.exp (Complex.I * (t : ℂ)))) =
        fun θ : ℝ ↦ Complex.I * Complex.exp (Complex.I * (θ : ℂ)) *
          F (Complex.exp (Complex.I * (θ : ℂ))) := funext fun θ ↦ (hderiv_all θ).deriv
    have hcd1 : ContDiff ℝ 1 (fun t : ℝ ↦ f (Complex.exp (Complex.I * (t : ℂ)))) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun θ ↦ (hderiv_all θ).differentiableAt, ?_⟩
      rw [hderiv_eq]
      exact (continuous_const.mul continuous_exp_I_mul_kw).mul
        ((hFc.mono sphere_subset_closedBall).comp_continuous continuous_exp_I_mul_kw
          exp_I_mul_mem_sphere_kw)
    refine ⟨hcd1, ?_⟩
    obtain ⟨cF, _, CF, hCF_pos, hCF⟩ := hF_bnds
    obtain ⟨HF, hHF0, hHF⟩ := hF_holder
    refine ⟨HF + CF * (2 : ℝ) ^ (1 - α), by positivity, fun ζ hζ η hη ↦ ?_⟩
    obtain ⟨θ, rfl⟩ := exists_exp_I_eq_kw hζ
    obtain ⟨φ, rfl⟩ := exists_exp_I_eq_kw hη
    simp only [Function.iterate_one, Fourier.circleAngularDeriv_exp_I, hderiv_eq]
    set e1 := Complex.exp (Complex.I * (θ : ℂ))
    set e2 := Complex.exp (Complex.I * (φ : ℂ))
    have hre : Complex.I * e1 * F e1 - Complex.I * e2 * F e2 =
        Complex.I * e1 * (F e1 - F e2) + Complex.I * (e1 - e2) * F e2 := by ring
    rw [hre]
    have htri := norm_add_le (Complex.I * e1 * (F e1 - F e2)) (Complex.I * (e1 - e2) * F e2)
    have h1 : ‖Complex.I * e1 * (F e1 - F e2)‖ ≤ HF * ‖e1 - e2‖ ^ α := by
      rw [norm_mul, norm_mul, Complex.norm_I, norm_exp_I_mul_kw, one_mul, one_mul]
      exact hHF e1 (exp_I_mul_mem_sphere_kw θ) e2 (exp_I_mul_mem_sphere_kw φ)
    have h2 : ‖Complex.I * (e1 - e2) * F e2‖ ≤ CF * (2 : ℝ) ^ (1 - α) * ‖e1 - e2‖ ^ α := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      have hFe2 : ‖F e2‖ ≤ CF :=
        (hCF e2 (sphere_subset_closedBall (exp_I_mul_mem_sphere_kw φ))).2
      have he12 : ‖e1 - e2‖ ≤ (2 : ℝ) ^ (1 - α) * ‖e1 - e2‖ ^ α := by
        rcases eq_or_ne e1 e2 with h | hne
        · rw [h, sub_self, norm_zero, Real.zero_rpow hα0.ne', mul_zero]
        · have hpos : 0 < ‖e1 - e2‖ := norm_sub_pos_iff.mpr hne
          have hle2 : ‖e1 - e2‖ ≤ 2 :=
            (norm_sub_le e1 e2).trans (by rw [norm_exp_I_mul_kw, norm_exp_I_mul_kw]; norm_num)
          calc ‖e1 - e2‖ = ‖e1 - e2‖ ^ (1 - α) * ‖e1 - e2‖ ^ α := by
                rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
            _ ≤ (2 : ℝ) ^ (1 - α) * ‖e1 - e2‖ ^ α :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hle2 (by linarith))
                  (Real.rpow_nonneg hpos.le _)
      calc ‖e1 - e2‖ * ‖F e2‖ ≤ ((2 : ℝ) ^ (1 - α) * ‖e1 - e2‖ ^ α) * CF :=
            mul_le_mul he12 hFe2 (norm_nonneg _) (by positivity)
        _ = CF * (2 : ℝ) ^ (1 - α) * ‖e1 - e2‖ ^ α := by ring
    calc ‖Complex.I * e1 * (F e1 - F e2) + Complex.I * (e1 - e2) * F e2‖
        ≤ HF * ‖e1 - e2‖ ^ α + CF * (2 : ℝ) ^ (1 - α) * ‖e1 - e2‖ ^ α :=
            htri.trans (add_le_add h1 h2)
      _ = (HF + CF * (2 : ℝ) ^ (1 - α)) * ‖e1 - e2‖ ^ α := by ring
  exact ⟨F, hFc, hFeq, hF_bnds, hF_holder, hf_c1a⟩

end Complex

