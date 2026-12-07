/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.EuclideanWave
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Kirchhoff Representation, Uniqueness, and Light-Cone Domain of Dependence in 3D

For a three-dimensional real inner product space `E` (`Module.finrank ℝ E = 3`) and a real Banach
space `F`, every classical `C^2` solution `u : ℝ × E → F` of the homogeneous wave equation
`∂_t² u - Δ_x u = 0` reduces via spherical means `M(τ, r) = r • M_{u(t₀ + τ, ·)}(r, x)` and the
three-dimensional Darboux identity (`PaperLib.Analysis.Wave.SphericalMean`) to an odd `C^2`
solution of the one-dimensional wave equation `∂_τ² M = ∂_r² M`.

Integrating along characteristic lines establishes d'Alembert's one-dimensional representation,
its radial derivative identity at the origin for odd solutions, and Kirchhoff's exact spherical
means representation `u(t, x) = kirchhoffWaveOp (u(t₀, ·)) (∂_t u(t₀, ·)) t₀ t x` without assuming
higher `C^3` regularity or energy decay at spatial infinity. From this representation we deduce:

1. **One-Dimensional d'Alembert & Odd Radial-Origin Identities
   (`eq_dalembert_of_waveEq_1d`, `deriv_zero_eq_of_odd_waveEq_1d`)**: exact characteristic
   representation for Banach-space-valued `C^2` solutions of `∂_τ² M = ∂_r² M`.
2. **Exact Kirchhoff Representation (`eq_kirchhoffWaveOp_of_waveEq`)**: every `C^2` solution of
   `∂_t² u - Δ_x u = 0` in dimension `3` equals `TauCeti.kirchhoffWaveOp` of its Cauchy data at
   any initial time `t₀`.
3. **Classical `C^2` Uniqueness (`eq_zero_of_waveEq_of_init_eq_zero`, `eq_of_waveEq_of_init_eq`)**:
   a `C^2` solution is uniquely determined everywhere on `ℝ × E` by its position and velocity at
   `t₀`.
4. **Light-Cone Domain of Dependence & Compact-Support Propagation
   (`eq_zero_in_lightCone_of_waveEq`, `eq_zero_outside_lightCone_of_waveEq`,
   `hasCompactSupport_slice_of_waveEq`)**: local vanishing in backward light cones, vanishing
   outside forward/backward light cones of bounded-support Cauchy data, and preservation of
   spatial compact support across all times `t : ℝ`, proved strictly under standard Lean axioms.
5. **Non-Vacuity & Sharpness Witnesses (`kirchhoffUniqueness_quadratic_witness`,
   `kirchhoffUniqueness_velocity_sharpness`)**: concrete `C^2` witnesses on
   `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `HyperbolicWave.eq_dalembert_of_waveEq_1d`
* `HyperbolicWave.deriv_zero_eq_of_odd_waveEq_1d`
* `HyperbolicWave.eq_kirchhoffWaveOp_of_waveEq`
* `HyperbolicWave.eq_zero_of_waveEq_of_init_eq_zero`
* `HyperbolicWave.eq_of_waveEq_of_init_eq`
* `HyperbolicWave.eq_zero_in_lightCone_of_waveEq`
* `HyperbolicWave.eq_zero_outside_lightCone_of_waveEq`
* `HyperbolicWave.hasCompactSupport_slice_of_waveEq`
* `HyperbolicWave.kirchhoffUniqueness_quadratic_witness`
* `HyperbolicWave.kirchhoffUniqueness_velocity_sharpness`

## Source correspondence

* L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS, 2010), §2.4.1 & §2.4.2, Thm. 2.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed. (Princeton Univ. Press,
  1995), Ch. 5, §5A.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff

namespace HyperbolicWave

/-! ### One-dimensional d'Alembert representation and odd radial derivative at zero -/

section OneDimDAlembert

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma hasDerivAt_fst_slice {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {G : ℝ × E' → F} (hG : ContDiff ℝ 1 G) (τ : ℝ) (y : E') :
    HasDerivAt (fun s ↦ G (s, y)) (fderiv ℝ G (τ, y) (1, 0)) τ :=
  (hG.differentiable one_ne_zero (τ, y)).hasFDerivAt.comp_hasDerivAt τ
    ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ y))

private lemma hasDerivAt_snd_slice {G : ℝ × ℝ → F} (hG : ContDiff ℝ 1 G) (τ r : ℝ) :
    HasDerivAt (fun ρ ↦ G (τ, ρ)) (fderiv ℝ G (τ, r) (0, 1)) r :=
  (hG.differentiable one_ne_zero (τ, r)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r τ).prodMk (hasDerivAt_id r))

private lemma hasDerivAt_fderiv_along {M : ℝ × ℝ → F} (hM : ContDiff ℝ 2 M)
    {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : ℝ} (hγ : HasDerivAt γ v s) (w : ℝ × ℝ) :
    HasDerivAt (fun t ↦ fderiv ℝ M (γ t) w)
      (fderiv ℝ (fderiv ℝ M) (γ s) v w) s := by
  have hD : ContDiff ℝ 1 (fderiv ℝ M) := hM.fderiv_right (by norm_num)
  exact (((ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp (γ s)
    (hD.differentiable one_ne_zero (γ s)).hasFDerivAt).comp_hasDerivAt s hγ)

private lemma fderiv_snd_diag_eq_of_waveEq_1d {M : ℝ × ℝ → F} (hM : ContDiff ℝ 2 M)
    (hwave : ∀ τ r, deriv (deriv (fun s ↦ M (s, r))) τ =
      deriv (deriv (fun ρ ↦ M (τ, ρ))) r)
    (p : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ M) p (1, 0) (1, 0) = fderiv ℝ (fderiv ℝ M) p (0, 1) (0, 1) := by
  have hM1 : ContDiff ℝ 1 M := hM.of_le (by norm_num)
  have hd1 : deriv (fun s ↦ M (s, p.2)) = fun s ↦ fderiv ℝ M (s, p.2) (1, 0) :=
    funext fun s ↦ (hasDerivAt_fst_slice hM1 s p.2).deriv
  have hd2 : deriv (fun ρ ↦ M (p.1, ρ)) = fun ρ ↦ fderiv ℝ M (p.1, ρ) (0, 1) :=
    funext fun ρ ↦ (hasDerivAt_snd_slice hM1 p.1 ρ).deriv
  have hτ : deriv (deriv (fun s ↦ M (s, p.2))) p.1 =
      fderiv ℝ (fderiv ℝ M) p (1, 0) (1, 0) := by
    rw [hd1]
    exact (hasDerivAt_fderiv_along hM
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) (1, 0)).deriv
  have hr : deriv (deriv (fun ρ ↦ M (p.1, ρ))) p.2 =
      fderiv ℝ (fderiv ℝ M) p (0, 1) (0, 1) := by
    rw [hd2]
    exact (hasDerivAt_fderiv_along hM
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) (0, 1)).deriv
  rw [← hτ, ← hr, hwave p.1 p.2]

private lemma char_sum_eq_init_of_waveEq_1d {M : ℝ × ℝ → F} (hM : ContDiff ℝ 2 M)
    (hwave : ∀ τ r, deriv (deriv (fun s ↦ M (s, r))) τ =
      deriv (deriv (fun ρ ↦ M (τ, ρ))) r)
    (τ r : ℝ) :
    fderiv ℝ M (τ, r) (1, 0) + fderiv ℝ M (τ, r) (0, 1) =
      fderiv ℝ M (0, r + τ) (1, 0) + fderiv ℝ M (0, r + τ) (0, 1) := by
  let γ : ℝ → ℝ × ℝ := fun s ↦ (s, r + τ - s)
  let g : ℝ → F := fun s ↦ fderiv ℝ M (γ s) (1, 0) + fderiv ℝ M (γ s) (0, 1)
  have hg_deriv : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hγ : HasDerivAt γ (1, -1) s :=
      (hasDerivAt_id s).prodMk (((hasDerivAt_const s (r + τ)).sub (hasDerivAt_id s)).congr_deriv
        (by ring))
    have hsum := (hasDerivAt_fderiv_along hM hγ (1, 0)).add
      (hasDerivAt_fderiv_along hM hγ (0, 1))
    refine hsum.congr_deriv ?_
    have hv : ((1 : ℝ), (-1 : ℝ)) = (1, 0) - (0, 1) := by ext <;> norm_num
    have hdiag := fderiv_snd_diag_eq_of_waveEq_1d hM hwave (γ s)
    have hsymm : fderiv ℝ (fderiv ℝ M) (γ s) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ M) (γ s) (0, 1) (1, 0) :=
      hM.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    rw [hv, map_sub, sub_apply, sub_apply, hdiag, hsymm]
    abel
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv) τ 0
  simpa [g, γ] using hconst

private lemma char_sub_eq_init_of_waveEq_1d {M : ℝ × ℝ → F} (hM : ContDiff ℝ 2 M)
    (hwave : ∀ τ r, deriv (deriv (fun s ↦ M (s, r))) τ =
      deriv (deriv (fun ρ ↦ M (τ, ρ))) r)
    (τ r : ℝ) :
    fderiv ℝ M (τ, r) (1, 0) - fderiv ℝ M (τ, r) (0, 1) =
      fderiv ℝ M (0, r - τ) (1, 0) - fderiv ℝ M (0, r - τ) (0, 1) := by
  let γ : ℝ → ℝ × ℝ := fun s ↦ (s, r - τ + s)
  let g : ℝ → F := fun s ↦ fderiv ℝ M (γ s) (1, 0) - fderiv ℝ M (γ s) (0, 1)
  have hg_deriv : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hγ : HasDerivAt γ (1, 1) s :=
      (hasDerivAt_id s).prodMk (((hasDerivAt_const s (r - τ)).add (hasDerivAt_id s)).congr_deriv
        (by ring))
    have hsub := (hasDerivAt_fderiv_along hM hγ (1, 0)).sub
      (hasDerivAt_fderiv_along hM hγ (0, 1))
    refine hsub.congr_deriv ?_
    have hv : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> norm_num
    have hdiag := fderiv_snd_diag_eq_of_waveEq_1d hM hwave (γ s)
    have hsymm : fderiv ℝ (fderiv ℝ M) (γ s) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ M) (γ s) (0, 1) (1, 0) :=
      hM.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    rw [hv, map_add, add_apply, add_apply, hdiag, hsymm]
    abel
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv) τ 0
  simpa [g, γ] using hconst

private lemma two_smul_eq_dalembert_of_waveEq_1d [CompleteSpace F] {M : ℝ × ℝ → F}
    (hM : ContDiff ℝ 2 M)
    (hwave : ∀ τ r, deriv (deriv (fun s ↦ M (s, r))) τ =
      deriv (deriv (fun ρ ↦ M (τ, ρ))) r)
    (τ r : ℝ) :
    (2 : ℝ) • M (τ, r) = M (0, r + τ) + M (0, r - τ) +
      ∫ ξ in (r - τ)..(r + τ), deriv (fun s ↦ M (s, ξ)) 0 := by
  have hM1 : ContDiff ℝ 1 M := hM.of_le (by norm_num)
  let ψ : ℝ → F := fun ξ ↦ deriv (fun s ↦ M (s, ξ)) 0
  have hψ_eq : ∀ ξ, ψ ξ = fderiv ℝ M (0, ξ) (1, 0) :=
    fun ξ ↦ (hasDerivAt_fst_slice hM1 0 ξ).deriv
  have hD : ContDiff ℝ 1 (fderiv ℝ M) := hM.fderiv_right (by norm_num)
  have hψ_cont : Continuous ψ := by
    rw [funext hψ_eq]
    exact ((ContinuousLinearMap.apply ℝ F (1, 0)).continuous.comp hD.continuous).comp
      (continuous_const.prodMk continuous_id)
  let h : ℝ → F := fun s ↦ (2 : ℝ) • M (s, r) -
    (M (0, r + s) + M (0, r - s) + ∫ ξ in (r - s)..(r + s), ψ ξ)
  have hint_split : ∀ s, ∫ ξ in (r - s)..(r + s), ψ ξ =
      (∫ ξ in r..(r + s), ψ ξ) - ∫ ξ in r..(r - s), ψ ξ := fun s ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable (r - s) r) (hψ_cont.intervalIntegrable r (r + s)),
      intervalIntegral.integral_symm r (r - s)]
    abel
  have hh_deriv : ∀ s, HasDerivAt h 0 s := fun s ↦ by
    have hL : HasDerivAt (fun t ↦ (2 : ℝ) • M (t, r)) ((2 : ℝ) • fderiv ℝ M (s, r) (1, 0)) s :=
      (hasDerivAt_fst_slice hM1 s r).const_smul (2 : ℝ)
    have hadd_s : HasDerivAt (fun t ↦ r + t) 1 s := by
      have hd := (hasDerivAt_const s r).add (hasDerivAt_id s)
      exact hd.congr_deriv (zero_add 1)
    have hsub_s : HasDerivAt (fun t ↦ r - t) (-1) s := by
      have hd := (hasDerivAt_const s r).sub (hasDerivAt_id s)
      exact hd.congr_deriv (zero_sub 1)
    have hM_plus : HasDerivAt (fun t ↦ M (0, r + t)) (fderiv ℝ M (0, r + s) (0, 1)) s := by
      have hd : HasDerivAt (fun t ↦ M (0, r + t)) ((1 : ℝ) • fderiv ℝ M (0, r + s) (0, 1)) s :=
        (hasDerivAt_snd_slice hM1 0 (r + s)).scomp s hadd_s
      exact hd.congr_deriv (one_smul ℝ _)
    have hM_minus : HasDerivAt (fun t ↦ M (0, r - t)) (-fderiv ℝ M (0, r - s) (0, 1)) s := by
      have hd : HasDerivAt (fun t ↦ M (0, r - t)) ((-1 : ℝ) • fderiv ℝ M (0, r - s) (0, 1)) s :=
        (hasDerivAt_snd_slice hM1 0 (r - s)).scomp s hsub_s
      exact hd.congr_deriv (neg_one_smul ℝ _)
    have hI_plus : HasDerivAt (fun t ↦ ∫ ξ in r..(r + t), ψ ξ) (ψ (r + s)) s := by
      have hftc := intervalIntegral.integral_hasDerivAt_right
        (hψ_cont.intervalIntegrable r (r + s))
        (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 (r + s))) hψ_cont.continuousAt
      have hd : HasDerivAt (fun t ↦ ∫ ξ in r..(r + t), ψ ξ) ((1 : ℝ) • ψ (r + s)) s :=
        hftc.scomp s hadd_s
      exact hd.congr_deriv (one_smul ℝ _)
    have hI_minus : HasDerivAt (fun t ↦ ∫ ξ in r..(r - t), ψ ξ) (-ψ (r - s)) s := by
      have hftc := intervalIntegral.integral_hasDerivAt_right
        (hψ_cont.intervalIntegrable r (r - s))
        (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 (r - s))) hψ_cont.continuousAt
      have hd : HasDerivAt (fun t ↦ ∫ ξ in r..(r - t), ψ ξ) ((-1 : ℝ) • ψ (r - s)) s :=
        hftc.scomp s hsub_s
      exact hd.congr_deriv (neg_one_smul ℝ _)
    have hI : HasDerivAt (fun t ↦ ∫ ξ in (r - t)..(r + t), ψ ξ)
        (ψ (r + s) - -ψ (r - s)) s := by
      rw [funext hint_split]
      exact hI_plus.sub hI_minus
    refine (hL.sub ((hM_plus.add hM_minus).add hI)).congr_deriv ?_
    rw [hψ_eq (r + s), hψ_eq (r - s)]
    have hc1 := char_sum_eq_init_of_waveEq_1d hM hwave s r
    have hc2 := char_sub_eq_init_of_waveEq_1d hM hwave s r
    have htwo : (2 : ℝ) • fderiv ℝ M (s, r) (1, 0) =
        (fderiv ℝ M (s, r) (1, 0) + fderiv ℝ M (s, r) (0, 1)) +
        (fderiv ℝ M (s, r) (1, 0) - fderiv ℝ M (s, r) (0, 1)) := by
      rw [two_smul]; abel
    rw [htwo, hc1, hc2]
    abel
  have h0 : h τ = h 0 := is_const_of_deriv_eq_zero (fun s ↦ (hh_deriv s).differentiableAt)
    (fun s ↦ (hh_deriv s).deriv) τ 0
  have hh0 : h 0 = 0 := by simp [h, two_smul]
  exact sub_eq_zero.mp (h0.trans hh0)

/-- **One-dimensional d'Alembert representation.** Every `C^2` solution `M : ℝ × ℝ → F` of the
one-dimensional wave equation `∂_τ² M = ∂_r² M` with values in a Banach space `F` is given for all
`τ, r : ℝ` by half the sum of its initial values at `r ± τ` plus half the integral of its initial
velocity over `[r - τ, r + τ]`. -/
theorem eq_dalembert_of_waveEq_1d [CompleteSpace F] {M : ℝ × ℝ → F} (hM : ContDiff ℝ 2 M)
    (hwave : ∀ τ r, deriv (deriv (fun s ↦ M (s, r))) τ =
      deriv (deriv (fun ρ ↦ M (τ, ρ))) r)
    (τ r : ℝ) :
    M (τ, r) = (2⁻¹ : ℝ) • (M (0, r + τ) + M (0, r - τ) +
      ∫ ξ in (r - τ)..(r + τ), deriv (fun s ↦ M (s, ξ)) 0) := by
  rw [← two_smul_eq_dalembert_of_waveEq_1d hM hwave τ r, smul_smul]
  norm_num

/-- **Radial derivative at the origin for odd 1D waves.** If `M : ℝ × ℝ → F` is `C^2`, solves
`∂_τ² M = ∂_r² M`, and is odd in the spatial variable (`M(τ, -r) = -M(τ, r)`), then for every
`τ : ℝ`, `∂_r M(τ, 0) = ∂_r M(0, τ) + ∂_τ M(0, τ)`. -/
theorem deriv_zero_eq_of_odd_waveEq_1d [CompleteSpace F] {M : ℝ × ℝ → F} (hM : ContDiff ℝ 2 M)
    (hwave : ∀ τ r, deriv (deriv (fun s ↦ M (s, r))) τ =
      deriv (deriv (fun ρ ↦ M (τ, ρ))) r)
    (hodd : ∀ τ r, M (τ, -r) = -M (τ, r)) (τ : ℝ) :
    deriv (fun r ↦ M (τ, r)) 0 =
      deriv (fun s ↦ M (0, s)) τ + deriv (fun s ↦ M (s, τ)) 0 := by
  have hM1 : ContDiff ℝ 1 M := hM.of_le (by norm_num)
  let φ : ℝ → F := fun s ↦ M (0, s)
  let ψ : ℝ → F := fun ξ ↦ deriv (fun s ↦ M (s, ξ)) 0
  have hφ_diff : DifferentiableAt ℝ φ τ :=
    (hasDerivAt_snd_slice hM1 0 τ).differentiableAt
  have hψ_eq : ∀ ξ, ψ ξ = fderiv ℝ M (0, ξ) (1, 0) :=
    fun ξ ↦ (hasDerivAt_fst_slice hM1 0 ξ).deriv
  have hD : ContDiff ℝ 1 (fderiv ℝ M) := hM.fderiv_right (by norm_num)
  have hψ_cont : Continuous ψ := by
    rw [funext hψ_eq]
    exact ((ContinuousLinearMap.apply ℝ F (1, 0)).continuous.comp hD.continuous).comp
      (continuous_const.prodMk continuous_id)
  have hψ_odd : ψ (-τ) = -ψ τ := by
    simp only [ψ]
    rw [show (fun s ↦ M (s, -τ)) = -(fun s ↦ M (s, τ)) from funext fun s ↦ hodd s τ,
      deriv.neg]
  have hL : HasDerivAt (fun r ↦ (2 : ℝ) • M (τ, r))
      ((2 : ℝ) • deriv (fun r ↦ M (τ, r)) 0) 0 :=
    ((hasDerivAt_snd_slice hM1 τ 0).differentiableAt.hasDerivAt).const_smul (2 : ℝ)
  have hφ1 : HasDerivAt (fun r ↦ φ (r + τ)) (deriv φ τ) 0 := by
    have h1 : HasDerivAt φ (deriv φ (0 + τ)) (0 + τ) := by simpa using hφ_diff.hasDerivAt
    have hadd0 : HasDerivAt (fun r : ℝ ↦ r + τ) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const τ
    have hd : HasDerivAt (fun r ↦ φ (r + τ)) (1 • deriv φ (0 + τ)) 0 := by
      simpa [Function.comp_def] using (h1.hasFDerivAt.comp_hasDerivAt 0 hadd0).congr_deriv (by
        simp [ContinuousLinearMap.toSpanSingleton_apply])
    simpa [one_smul] using hd
  have hφ2 : HasDerivAt (fun r ↦ M (0, r - τ)) (deriv φ τ) 0 := by
    have heq : (fun r ↦ M (0, r - τ)) = fun r ↦ -φ (τ - r) := funext fun r ↦ by
      simpa [φ, neg_sub] using hodd 0 (τ - r)
    rw [heq]
    have h1 : HasDerivAt φ (deriv φ (τ - 0)) (τ - 0) := by simpa using hφ_diff.hasDerivAt
    have hsub : HasDerivAt (fun r : ℝ ↦ τ - r) (-1) 0 :=
      ((hasDerivAt_const (0 : ℝ) τ).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (zero_sub 1)
    have hd : HasDerivAt (fun r ↦ φ (τ - r)) (-deriv φ (τ - 0)) 0 := by
      simpa [Function.comp_def] using (h1.hasFDerivAt.comp_hasDerivAt 0 hsub).congr_deriv (by
        simp [ContinuousLinearMap.toSpanSingleton_apply])
    have hd' : HasDerivAt (fun r ↦ -φ (τ - r)) (-(-deriv φ (τ - 0))) 0 := hd.neg
    simpa using hd'
  have hint_split : ∀ r, ∫ ξ in (r - τ)..(r + τ), ψ ξ =
      (∫ ξ in 0..(r + τ), ψ ξ) - ∫ ξ in 0..(r - τ), ψ ξ := fun r ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable (r - τ) 0) (hψ_cont.intervalIntegrable 0 (r + τ)),
      intervalIntegral.integral_symm 0 (r - τ)]
    abel
  have hI1 : HasDerivAt (fun r ↦ ∫ ξ in 0..(r + τ), ψ ξ) (ψ τ) 0 := by
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hψ_cont.intervalIntegrable 0 (0 + τ))
      (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 (0 + τ))) hψ_cont.continuousAt
    have hadd0 : HasDerivAt (fun r : ℝ ↦ r + τ) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const τ
    have hd : HasDerivAt (fun r ↦ ∫ ξ in 0..(r + τ), ψ ξ) (1 • ψ (0 + τ)) 0 := by
      simpa [Function.comp_def] using (hftc.hasFDerivAt.comp_hasDerivAt 0 hadd0).congr_deriv (by
        simp [ContinuousLinearMap.toSpanSingleton_apply])
    simpa [one_smul] using hd
  have hI2 : HasDerivAt (fun r ↦ ∫ ξ in 0..(r - τ), ψ ξ) (ψ (-τ)) 0 := by
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hψ_cont.intervalIntegrable 0 (0 - τ))
      (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 (0 - τ))) hψ_cont.continuousAt
    have hsub0 : HasDerivAt (fun r : ℝ ↦ r - τ) 1 0 := (hasDerivAt_id (0 : ℝ)).sub_const τ
    have hd : HasDerivAt (fun r ↦ ∫ ξ in 0..(r - τ), ψ ξ) (1 • ψ (0 - τ)) 0 := by
      simpa [Function.comp_def] using (hftc.hasFDerivAt.comp_hasDerivAt 0 hsub0).congr_deriv (by
        simp [ContinuousLinearMap.toSpanSingleton_apply])
    simpa [one_smul] using hd
  have hI : HasDerivAt (fun r ↦ ∫ ξ in (r - τ)..(r + τ), ψ ξ) ((2 : ℝ) • ψ τ) 0 := by
    rw [funext hint_split]
    refine (hI1.sub hI2).congr_deriv ?_
    rw [hψ_odd, sub_neg_eq_add, two_smul]
  have hR : HasDerivAt
      (fun r ↦ M (0, r + τ) + M (0, r - τ) + ∫ ξ in (r - τ)..(r + τ), ψ ξ)
      ((2 : ℝ) • (deriv φ τ + ψ τ)) 0 := by
    refine ((hφ1.add hφ2).add hI).congr_deriv ?_
    rw [two_smul, two_smul]
    abel
  have hRL : HasDerivAt (fun r ↦ (2 : ℝ) • M (τ, r))
      ((2 : ℝ) • (deriv φ τ + ψ τ)) 0 := by
    rwa [← funext (two_smul_eq_dalembert_of_waveEq_1d hM hwave τ)] at hR
  exact (smul_right_inj (two_ne_zero : (2 : ℝ) ≠ 0)).mp (hL.unique hRL)

end OneDimDAlembert

/-! ### Exact 3D Kirchhoff representation, uniqueness, and light-cone propagation -/

section ThreeDimWave

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private lemma contDiff_spacetime_sphericalMean {k : ℕ∞} {v : ℝ × E → F}
    (hv : ContDiff ℝ k v) (x : E) :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ TauCeti.sphericalMean (fun y ↦ v (p.1, y)) p.2 x) := by
  have hF : ContDiffOn ℝ k (fun q : (ℝ × ℝ) × E ↦ v (q.1.1, x + q.1.2 • q.2)) univ :=
    (hv.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_const.add ((contDiff_snd.comp contDiff_fst).smul contDiff_snd)))).contDiffOn
  have hint := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := k)
    (μ := (volume : Measure E).toSphere) (g := fun _ ↦ (1 : ℝ))
    (ι := (Subtype.val : sphere (0 : E) 1 → E)) (integrable_const (1 : ℝ))
    continuous_subtype_val isOpen_univ hF (U := univ) (fun _ _ _ ↦ mem_univ _)
  convert (contDiff_const (c := ((volume : Measure E).toSphere.real univ)⁻¹)).smul
    (contDiffOn_univ.mp hint) using 1
  funext p
  simp [TauCeti.sphericalMean_eq_integral]

omit [CompleteSpace F] in
private lemma hasDerivAt_time_sphericalMean {w : ℝ × E → F} (hw : ContDiff ℝ 1 w)
    (τ r : ℝ) (x : E) :
    HasDerivAt (fun s ↦ TauCeti.sphericalMean (fun y ↦ w (s, y)) r x)
      (TauCeti.sphericalMean (fun y ↦ deriv (fun s ↦ w (s, y)) τ) r x) τ := by
  have hW : ContDiffOn ℝ 1 (fun q : ℝ × E ↦ w (q.1, x + r • q.2)) univ :=
    (hw.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_const.smul contDiff_snd))))
      |>.contDiffOn
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
    (μ := (volume : Measure E).toSphere) (g := fun _ ↦ (1 : ℝ))
    (ι := (Subtype.val : sphere (0 : E) 1 → E)) (integrable_const (1 : ℝ))
    continuous_subtype_val isOpen_univ hW (x₀ := τ) (fun _ ↦ mem_univ _)
  have hderiv : HasDerivAt (fun s ↦ TauCeti.sphericalMean (fun y ↦ w (s, y)) r x)
      ((((volume : Measure E).toSphere.real univ)⁻¹ •
        ∫ θ : sphere (0 : E) 1, (1 : ℝ) •
          fderiv ℝ (fun s ↦ w (s, x + r • (θ : E))) τ ∂(volume : Measure E).toSphere) 1) τ := by
    convert (hfd.const_smul ((volume : Measure E).toSphere.real univ)⁻¹).hasDerivAt using 1
    funext s
    simp [TauCeti.sphericalMean_eq_integral]
  refine hderiv.congr_deriv ?_
  rw [TauCeti.sphericalMean_eq_integral]
  simp only [smul_apply, one_smul]
  congr 1
  have hDcont : ContinuousOn
      (fun q : ℝ × E ↦ fderiv ℝ (fun s ↦ w (s, x + r • q.2)) q.1) univ :=
    (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hW) isOpen_univ).continuousOn
  have hint : Integrable
      (fun θ : sphere (0 : E) 1 ↦ fderiv ℝ (fun s ↦ w (s, x + r • (θ : E))) τ)
      (volume : Measure E).toSphere := by
    simpa only [one_smul] using TauCeti.integrable_smul_of_continuousOn
      (μ := (volume : Measure E).toSphere) (g := fun _ ↦ (1 : ℝ)) (ι := Subtype.val)
      (integrable_const (1 : ℝ)) continuous_subtype_val hDcont (x := τ) (fun _ ↦ mem_univ _)
  rw [ContinuousLinearMap.integral_apply hint (1 : ℝ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hslice := hasDerivAt_fst_slice hw τ (x + r • (θ : E))
  have h1 : fderiv ℝ (fun s ↦ w (s, x + r • (θ : E))) τ 1 =
      deriv (fun s ↦ w (s, x + r • (θ : E))) τ := by
    rw [hslice.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      hslice.deriv]
  exact h1

omit [CompleteSpace F] in
private lemma deriv_deriv_time_sphericalMean {v : ℝ × E → F} (hv : ContDiff ℝ 2 v)
    (τ r : ℝ) (x : E) :
    deriv (deriv (fun s ↦ TauCeti.sphericalMean (fun y ↦ v (s, y)) r x)) τ =
      TauCeti.sphericalMean (fun y ↦ deriv (deriv (fun s ↦ v (s, y))) τ) r x := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  let w : ℝ × E → F := fun q ↦ deriv (fun s ↦ v (s, q.2)) q.1
  have hw_eq : w = fun q ↦ fderiv ℝ v q (1, 0) :=
    funext fun q ↦ (hasDerivAt_fst_slice hv1 q.1 q.2).deriv
  have hw1 : ContDiff ℝ 1 w := by
    rw [hw_eq]
    exact (hv.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hd1 : deriv (fun s ↦ TauCeti.sphericalMean (fun y ↦ v (s, y)) r x) =
      fun s ↦ TauCeti.sphericalMean (fun y ↦ w (s, y)) r x :=
    funext fun s ↦ (hasDerivAt_time_sphericalMean hv1 s r x).deriv
  rw [hd1, (hasDerivAt_time_sphericalMean hw1 τ r x).deriv]

/-- **Exact Kirchhoff representation for `C^2` solutions in dimension `3`.** Every `C^2` solution
`u : ℝ × E → F` of the homogeneous wave equation `∂_t² u - Δ_x u = 0` on a three-dimensional real
inner product space `E` with values in a Banach space `F` equals `TauCeti.kirchhoffWaveOp` applied
to its Cauchy data `(u(t₀, ·), ∂_t u(t₀, ·))` at any initial time `t₀ : ℝ`. -/
theorem eq_kirchhoffWaveOp_of_waveEq (hdim : Module.finrank ℝ E = 3)
    {u : ℝ × E → F} (hu : ContDiff ℝ 2 u)
    (hwave : ∀ t x, deriv (deriv (fun s ↦ u (s, x))) t -
      Δ (fun y ↦ u (t, y)) x = 0)
    (t₀ t : ℝ) (x : E) :
    u (t, x) = TauCeti.kirchhoffWaveOp (fun y ↦ u (t₀, y))
      (fun y ↦ deriv (fun s ↦ u (s, y)) t₀) t₀ t x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let v : ℝ × E → F := fun q ↦ u (t₀ + q.1, q.2)
  have hv : ContDiff ℝ 2 v :=
    hu.comp (((contDiff_const.add contDiff_fst)).prodMk contDiff_snd)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  let M : ℝ × ℝ → F := fun p ↦ p.2 • TauCeti.sphericalMean (fun y ↦ v (p.1, y)) p.2 x
  have hM : ContDiff ℝ 2 M :=
    contDiff_snd.smul (contDiff_spacetime_sphericalMean hv x)
  have hM_odd : ∀ τ r, M (τ, -r) = -M (τ, r) := fun τ r ↦ by
    simp [M, TauCeti.sphericalMean_neg_radius]
  have hv_wave : ∀ τ y, deriv (deriv (fun s ↦ v (s, y))) τ = Δ (fun z ↦ v (τ, z)) y :=
    fun τ y ↦ by
      have hd1 : deriv (fun s ↦ v (s, y)) = fun s ↦ deriv (fun s' ↦ u (s', y)) (t₀ + s) :=
        funext fun s ↦ by
          simpa [v, Function.comp_def, add_comm t₀] using
            deriv_comp_add_const (f := fun s' ↦ u (s', y)) t₀ s
      have hd2 : deriv (deriv (fun s ↦ v (s, y))) τ =
          deriv (deriv (fun s' ↦ u (s', y))) (t₀ + τ) := by
        rw [hd1]
        simpa [Function.comp_def, add_comm t₀] using
          deriv_comp_add_const (f := deriv (fun s' ↦ u (s', y))) t₀ τ
      rw [hd2]
      exact sub_eq_zero.mp (hwave (t₀ + τ) y)
  have hM_wave : ∀ τ r, deriv (deriv (fun s ↦ M (s, r))) τ =
      deriv (deriv (fun ρ ↦ M (τ, ρ))) r := fun τ r ↦ by
    have hslice2 : ContDiff ℝ 2 (fun y ↦ v (τ, y)) :=
      hv.comp (contDiff_const.prodMk contDiff_id)
    have hsmul1 : deriv (fun s ↦ M (s, r)) =
        fun s ↦ r • deriv (fun s' ↦ TauCeti.sphericalMean (fun y ↦ v (s', y)) r x) s :=
      funext fun s ↦
        ((hasDerivAt_time_sphericalMean hv1 s r x).const_smul r).deriv.trans
          (by rw [(hasDerivAt_time_sphericalMean hv1 s r x).deriv])
    have hw_diff : DifferentiableAt ℝ
        (deriv (fun s' ↦ TauCeti.sphericalMean (fun y ↦ v (s', y)) r x)) τ := by
      have hM_slice : ContDiff ℝ 2
          (fun s' ↦ TauCeti.sphericalMean (fun y ↦ v (s', y)) r x) :=
        (contDiff_spacetime_sphericalMean hv x).comp (contDiff_id.prodMk contDiff_const)
      exact hM_slice.deriv'.differentiable one_ne_zero τ
    have hL : deriv (deriv (fun s ↦ M (s, r))) τ =
        r • TauCeti.sphericalMean (Δ (fun z ↦ v (τ, z))) r x := by
      have hd_smul : deriv (fun s ↦ r • deriv (fun s' ↦
          TauCeti.sphericalMean (fun y ↦ v (s', y)) r x) s) τ =
          r • deriv (deriv (fun s' ↦ TauCeti.sphericalMean (fun y ↦ v (s', y)) r x)) τ :=
        (hw_diff.hasDerivAt.const_smul r).deriv
      rw [hsmul1, hd_smul, deriv_deriv_time_sphericalMean hv τ r x, funext (hv_wave τ)]
    have ⟨hR1, hR2⟩ := TauCeti.deriv_deriv_mul_sphericalMean_three hdim hslice2 x r
    rw [hL, ← hR2, ← hR1]
  let τ : ℝ := t - t₀
  have hident := deriv_zero_eq_of_odd_waveEq_1d hM hM_wave hM_odd τ
  have hslice_τ : ContDiff ℝ 1 (fun y ↦ v (τ, y)) :=
    hv1.comp (contDiff_const.prodMk contDiff_id)
  have hlhs : deriv (fun r ↦ M (τ, r)) 0 = u (t, x) := by
    have hd_raw := (hasDerivAt_id (0 : ℝ)).smul (TauCeti.hasDerivAt_sphericalMean hslice_τ 0 x)
    have hd : HasDerivAt (fun r ↦ M (τ, r))
        ((0 : ℝ) • TauCeti.radialDerivSphericalMean (fun y ↦ v (τ, y)) 0 x +
          (1 : ℝ) • TauCeti.sphericalMean (fun y ↦ v (τ, y)) 0 x) 0 := hd_raw
    rw [hd.deriv, one_smul, zero_smul, zero_add, TauCeti.sphericalMean_zero_radius]
    simp [v, τ]
  have hv0 : (fun y ↦ v (0, y)) = fun y ↦ u (t₀, y) := funext fun y ↦ by simp [v]
  have hdv0 : (fun y ↦ deriv (fun s ↦ v (s, y)) 0) =
      fun y ↦ deriv (fun s ↦ u (s, y)) t₀ := funext fun y ↦ by
    simpa [v, Function.comp_def, add_comm t₀] using
      deriv_comp_add_const (f := fun s ↦ u (s, y)) t₀ 0
  have hrhs2 : deriv (fun s ↦ M (s, τ)) 0 =
      τ • TauCeti.sphericalMean (fun y ↦ deriv (fun s ↦ u (s, y)) t₀) τ x := by
    have hsm := ((hasDerivAt_time_sphericalMean hv1 0 τ x).const_smul τ).deriv
    have hM_eq : (fun s ↦ M (s, τ)) = fun s ↦ τ • TauCeti.sphericalMean (fun y ↦ v (s, y)) τ x :=
      rfl
    rw [hM_eq, ← hdv0]
    exact hsm
  rw [hlhs, hrhs2] at hident
  rw [hident, TauCeti.kirchhoffWaveOp_shift, TauCeti.kirchhoffWaveOp_def]
  simp [M, hv0, τ]

/-- **Classical `C^2` uniqueness (zero Cauchy data) in dimension `3`.** If a `C^2` solution
`u : ℝ × E → F` of `∂_t² u - Δ_x u = 0` has `u(t₀, y) = 0` and `∂_t u(t₀, y) = 0` for all `y : E`,
then `u(t, x) = 0` for all `t : ℝ` and `x : E`. -/
theorem eq_zero_of_waveEq_of_init_eq_zero (hdim : Module.finrank ℝ E = 3)
    {u : ℝ × E → F} (hu : ContDiff ℝ 2 u)
    (hwave : ∀ t x, deriv (deriv (fun s ↦ u (s, x))) t -
      Δ (fun y ↦ u (t, y)) x = 0)
    {t₀ : ℝ} (hu₀ : ∀ y, u (t₀, y) = 0)
    (hdu₀ : ∀ y, deriv (fun s ↦ u (s, y)) t₀ = 0) (t : ℝ) (x : E) :
    u (t, x) = 0 := by
  rw [eq_kirchhoffWaveOp_of_waveEq hdim hu hwave t₀ t x,
    show (fun y ↦ u (t₀, y)) = 0 from funext hu₀,
    show (fun y ↦ deriv (fun s ↦ u (s, y)) t₀) = 0 from funext hdu₀,
    TauCeti.kirchhoffWaveOp_zero]

/-- **Classical `C^2` uniqueness for the 3D Cauchy problem.** Two `C^2` solutions `u₁, u₂` of
`∂_t² u - Δ_x u = 0` in dimension `3` with identical position and velocity at time `t₀` coincide
everywhere on `ℝ × E`. -/
theorem eq_of_waveEq_of_init_eq (hdim : Module.finrank ℝ E = 3)
    {u₁ u₂ : ℝ × E → F} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hwave₁ : ∀ t x, deriv (deriv (fun s ↦ u₁ (s, x))) t -
      Δ (fun y ↦ u₁ (t, y)) x = 0)
    (hwave₂ : ∀ t x, deriv (deriv (fun s ↦ u₂ (s, x))) t -
      Δ (fun y ↦ u₂ (t, y)) x = 0)
    {t₀ : ℝ} (hu₀ : ∀ y, u₁ (t₀, y) = u₂ (t₀, y))
    (hdu₀ : ∀ y, deriv (fun s ↦ u₁ (s, y)) t₀ = deriv (fun s ↦ u₂ (s, y)) t₀)
    (t : ℝ) (x : E) :
    u₁ (t, x) = u₂ (t, x) := by
  rw [eq_kirchhoffWaveOp_of_waveEq hdim hu₁ hwave₁ t₀ t x,
    eq_kirchhoffWaveOp_of_waveEq hdim hu₂ hwave₂ t₀ t x,
    funext hu₀, funext hdu₀]

/-- **Backward light-cone domain of dependence in dimension `3`.** If `u(t₀, ·)` and `∂_t u(t₀, ·)`
vanish on the open ball `Metric.ball x₀ R`, then any `C^2` solution `u` of `∂_t² u - Δ_x u = 0`
vanishes at every spacetime point `(t, x)` inside the double light cone `‖x - x₀‖ + |t - t₀| < R`.
-/
theorem eq_zero_in_lightCone_of_waveEq (hdim : Module.finrank ℝ E = 3)
    {u : ℝ × E → F} (hu : ContDiff ℝ 2 u)
    (hwave : ∀ t x, deriv (deriv (fun s ↦ u (s, x))) t -
      Δ (fun y ↦ u (t, y)) x = 0)
    {t₀ R : ℝ} {x₀ : E}
    (hu₀ : ∀ y ∈ Metric.ball x₀ R, u (t₀, y) = 0)
    (hdu₀ : ∀ y ∈ Metric.ball x₀ R, deriv (fun s ↦ u (s, y)) t₀ = 0)
    {t : ℝ} {x : E} (hlt : ‖x - x₀‖ + |t - t₀| < R) :
    u (t, x) = 0 := by
  have hf : ContDiff ℝ 1 (fun y ↦ u (t₀, y)) :=
    (hu.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have hmem : ∀ θ : sphere (0 : E) 1, x + (t - t₀) • (θ : E) ∈ Metric.ball x₀ R := fun θ ↦ by
    rw [mem_ball, dist_eq_norm, show x + (t - t₀) • (θ : E) - x₀ =
      (x - x₀) + (t - t₀) • (θ : E) by abel]
    calc ‖(x - x₀) + (t - t₀) • (θ : E)‖
      _ ≤ ‖x - x₀‖ + ‖(t - t₀) • (θ : E)‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + |t - t₀| := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs]
      _ < R := hlt
  have hfd_zero : ∀ z ∈ Metric.ball x₀ R, fderiv ℝ (fun y ↦ u (t₀, y)) z = 0 := fun z hz ↦ by
    have hev : (fun y ↦ u (t₀, y)) =ᶠ[𝓝 z] Function.const E (0 : F) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hu₀
    rw [hev.fderiv_eq]
    exact fderiv_const_apply 0
  rw [eq_kirchhoffWaveOp_of_waveEq hdim hu hwave t₀ t x,
    TauCeti.kirchhoffWaveOp_eq_expanded hf, TauCeti.kirchhoffWaveOpExpanded_def,
    TauCeti.sphericalMean_def, TauCeti.radialDerivSphericalMean_def, TauCeti.sphericalMean_def,
    show (fun θ : sphere (0 : E) 1 ↦ u (t₀, x + (t - t₀) • (θ : E))) = fun _ ↦ 0 from
      funext fun θ ↦ hu₀ _ (hmem θ),
    show (fun θ : sphere (0 : E) 1 ↦
        fderiv ℝ (fun y ↦ u (t₀, y)) (x + (t - t₀) • (θ : E)) (θ : E)) = fun _ ↦ 0 from
      funext fun θ ↦ by rw [hfd_zero _ (hmem θ)]; simp,
    show (fun θ : sphere (0 : E) 1 ↦
        deriv (fun s ↦ u (s, x + (t - t₀) • (θ : E))) t₀) = fun _ ↦ 0 from
      funext fun θ ↦ hdu₀ _ (hmem θ)]
  simp

/-- **Finite speed of propagation outside the light cone in dimension `3`.** If the Cauchy data of
a `C^2` solution `u` of `∂_t² u - Δ_x u = 0` at time `t₀` are supported in `Metric.closedBall x₀ R`,
then `u(t, x) = 0` whenever `|t - t₀| < ‖x - x₀‖ - R`. -/
theorem eq_zero_outside_lightCone_of_waveEq (hdim : Module.finrank ℝ E = 3)
    {u : ℝ × E → F} (hu : ContDiff ℝ 2 u)
    (hwave : ∀ t x, deriv (deriv (fun s ↦ u (s, x))) t -
      Δ (fun y ↦ u (t, y)) x = 0)
    {t₀ R : ℝ} {x₀ : E}
    (hsupp_u : Function.support (fun y ↦ u (t₀, y)) ⊆ Metric.closedBall x₀ R)
    (hsupp_du : Function.support (fun y ↦ deriv (fun s ↦ u (s, y)) t₀) ⊆
      Metric.closedBall x₀ R)
    {t : ℝ} {x : E} (hlt : |t - t₀| < ‖x - x₀‖ - R) :
    u (t, x) = 0 := by
  have hf : ContDiff ℝ 1 (fun y ↦ u (t₀, y)) :=
    (hu.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  rw [eq_kirchhoffWaveOp_of_waveEq hdim hu hwave t₀ t x]
  exact TauCeti.kirchhoffWaveOp_eq_zero_of_abs_sub_lt hf hsupp_u hsupp_du hlt

/-- **Compact-support propagation for 3D classical waves.** If `u(t₀, ·)` and `∂_t u(t₀, ·)` have
compact spatial support at some initial time `t₀ : ℝ`, then for every `t : ℝ` the spatial slice
`y ↦ u(t, y)` has compact support. -/
theorem hasCompactSupport_slice_of_waveEq (hdim : Module.finrank ℝ E = 3)
    {u : ℝ × E → F} (hu : ContDiff ℝ 2 u)
    (hwave : ∀ t x, deriv (deriv (fun s ↦ u (s, x))) t -
      Δ (fun y ↦ u (t, y)) x = 0)
    {t₀ : ℝ} (hsupp_u : HasCompactSupport (fun y ↦ u (t₀, y)))
    (hsupp_du : HasCompactSupport (fun y ↦ deriv (fun s ↦ u (s, y)) t₀))
    (t : ℝ) :
    HasCompactSupport (fun y ↦ u (t, y)) := by
  obtain ⟨R, hR⟩ := (hsupp_u.isCompact.union hsupp_du.isCompact).isBounded.subset_closedBall
    (0 : E)
  have hsu : Function.support (fun y ↦ u (t₀, y)) ⊆ Metric.closedBall 0 R :=
    (subset_tsupport _).trans (subset_union_left.trans hR)
  have hsdu : Function.support (fun y ↦ deriv (fun s ↦ u (s, y)) t₀) ⊆ Metric.closedBall 0 R :=
    (subset_tsupport _).trans (subset_union_right.trans hR)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E) (R + |t - t₀|)) fun x hx ↦ ?_
  by_contra hxB
  rw [mem_closedBall, dist_zero_right, not_le] at hxB
  exact hx (eq_zero_outside_lightCone_of_waveEq hdim hu hwave hsu hsdu
    (by rw [sub_zero]; linarith))

end ThreeDimWave

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

/-- **Quadratic non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`.** The non-constant `C^2`
spacetime polynomial `u(t, x) = ‖x‖ ^ 2 + 3 * t ^ 2` satisfies `∂_t² u - Δ_x u = 0` everywhere
and is identically recovered from its Cauchy data at any `t₀ : ℝ` by `TauCeti.kirchhoffWaveOp`. -/
theorem kirchhoffUniqueness_quadratic_witness (t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    let u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ ‖p.2‖ ^ 2 + 3 * p.1 ^ 2
    ContDiff ℝ 2 u ∧
      (∀ s y, deriv (deriv (fun τ ↦ u (τ, y))) s - Δ (fun z ↦ u (s, z)) y = 0) ∧
      TauCeti.kirchhoffWaveOp (fun y ↦ u (t₀, y))
        (fun y ↦ deriv (fun s ↦ u (s, y)) t₀) t₀ t x = ‖x‖ ^ 2 + 3 * t ^ 2 := by
  intro u
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hu : ContDiff ℝ 2 u :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd).add
      (contDiff_const.mul (contDiff_fst.pow 2))
  have hwave : ∀ s y, deriv (deriv (fun τ ↦ u (τ, y))) s - Δ (fun z ↦ u (s, z)) y = 0 :=
    fun s y ↦ by
      have hd1 : deriv (fun τ : ℝ ↦ ‖y‖ ^ 2 + 3 * τ ^ 2) = fun τ ↦ 6 * τ := funext fun τ ↦ by
        have h : HasDerivAt (fun t : ℝ ↦ ‖y‖ ^ 2 + 3 * t ^ 2) (6 * τ) τ := by
          have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * τ) τ := by
            simpa using hasDerivAt_pow 2 τ
          exact ((hasDerivAt_const τ (‖y‖ ^ 2)).add (hpow.const_mul (3 : ℝ))).congr_deriv
            (by ring)
        exact h.deriv
      have hd2 : deriv (deriv (fun τ ↦ u (τ, y))) s = 6 := by
        change deriv (deriv (fun τ : ℝ ↦ ‖y‖ ^ 2 + 3 * τ ^ 2)) s = 6
        rw [hd1]
        have h : HasDerivAt (fun τ : ℝ ↦ 6 * τ) 6 s := by
          simpa using (hasDerivAt_id s).const_mul (6 : ℝ)
        exact h.deriv
      have hlap : Δ (fun z ↦ u (s, z)) y = 6 := by
        let f₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ ‖z‖ ^ 2
        let f₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 3 * s ^ 2
        have hadd : Δ (f₁ + f₂) y = Δ f₁ y + Δ f₂ y :=
          ContDiffAt.laplacian_add (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ)
            (f₁ := f₁) (f₂ := f₂) (x := y)
            ((contDiff_norm_sq ℝ).contDiffAt) (contDiff_const.contDiffAt)
        change Δ (f₁ + f₂) y = 6
        rw [hadd]
        have h1 : Δ f₁ y = 6 := by
          change (Δ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2)) y = 6
          rw [TauCeti.laplacian_norm_sq, hdim]
          norm_num
        have h2 : Δ f₂ y = 0 := by
          rw [show f₂ = fun _ : EuclideanSpace ℝ (Fin 3) ↦ 3 * s ^ 2 from rfl,
            laplacian_const, Pi.zero_apply]
        rw [h1, h2, add_zero]
      rw [hd2, hlap, sub_self]
  exact ⟨hu, hwave, (eq_kirchhoffWaveOp_of_waveEq hdim hu hwave t₀ t x).symm⟩

/-- **Sharpness of the initial-velocity hypothesis in `eq_zero_of_waveEq_of_init_eq_zero`.** The
classical `C^2` wave `u(t, x) = t` on `ℝ × EuclideanSpace ℝ (Fin 3)` solves `∂_t² u - Δ_x u = 0`
and satisfies `u(0, y) = 0` for all `y`, yet `u(1, 0) = 1 ≠ 0` because `∂_t u(0, y) = 1`. -/
theorem kirchhoffUniqueness_velocity_sharpness :
    ∃ u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ 2 u ∧
      (∀ t x, deriv (deriv (fun s ↦ u (s, x))) t - Δ (fun y ↦ u (t, y)) x = 0) ∧
      (∀ y, u (0, y) = 0) ∧
      (∀ y, deriv (fun s ↦ u (s, y)) 0 = 1) ∧
      u (1, 0) = 1 := by
  refine ⟨fun p ↦ p.1, contDiff_fst, fun t x ↦ ?_, fun _ ↦ rfl, fun _ ↦ deriv_id (0 : ℝ), rfl⟩
  rw [show deriv (fun s : ℝ ↦ s) = fun _ ↦ (1 : ℝ) from funext deriv_id,
    deriv_const]
  change (0 : ℝ) - (Δ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ t) x : ℝ) = 0
  rw [laplacian_const, Pi.zero_apply, sub_self]

end Witnesses

end HyperbolicWave
