module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, Jean Mawhin, Calin Serban,
   "Periodic solutions for p(t)-Lienard equations with a singular nonlinearity of attractive
   type", arXiv:2506.04927 (v2), https://arxiv.org/abs/2506.04927v2, DOI:
   https://doi.org/10.1016/j.jde.2026.114620. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04927.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Auxiliary Periodic $p(t)$-Laplacian Problems and Uniform Bounds

This module formalizes the auxiliary periodic $p(t)$-Laplacian boundary value problems and a priori
estimates from Section 2 of
`JeMaSe-arXiv.tex` (`arXiv:2506.04927v2`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2506_04927.dampedRhs`: right-hand side
  $\ell_\varepsilon(t, x, y) = e(t) + \varepsilon x - \theta(x) y$ of the damped auxiliary problem
  `\eqref{pbepsilon}`.
* `Papers.arxiv_2506_04927.existence_and_bound_damped` (`\ref{thepsilon}`): existence and uniform
  $C_T^1$ ball localization $u \in B(0, R)$ with zero mean $\overline{u} = 0$ for all
  $\varepsilon \in (0, \varepsilon^*]$.
* `Papers.arxiv_2506_04927.compactInverse_equiv` (`\ref{thpfix}`): $L^1$-to-$C_T^1$ continuity
  and relative compactness on equi-integrable sets for the nonlinear inverse operator
  $\mathcal{K}$, complete continuity of the fixed-point operator $\mathcal{G}_\ell$, and
  fixed-point equivalence for `\eqref{pbell}`.
* `Papers.arxiv_2506_04927.existence_zero_damped` (`\ref{thoper}`): existence of a zero-mean
  solution of the undamped problem `\eqref{pboper}` ($\varepsilon = 0$) via passage to the limit
  as $\varepsilon_n \to 0^+$.
* `Papers.arxiv_2506_04927.existence_and_uniform_bound_shifted` (`\ref{lemaf0}`): existence of a
  zero-mean solution of the shifted problem `\eqref{pbc}` with a uniform $L^\infty$ bound
  $\|u\|_\infty \le K(T, p_-, e)$ independent of $\theta$, $c$, and $u$.

## Source correspondence

* `JeMaSe-arXiv.tex` (`arXiv:2506.04927v2`), Section 2
  (`\label{sectiunea2bis}`, lines 213–406):
  * `dampedRhs`: `\eqref{pbepsilon}`, line 217.
  * `existence_and_bound_damped`: `Theorem \ref{thepsilon}`, lines 224–292.
  * `compactInverse_equiv`: `Lemma \ref{thpfix}`, lines 305–308.
  * `existence_zero_damped`: `Theorem \ref{thoper}`, lines 314–360.
  * `existence_and_uniform_bound_shifted`: `Proposition \ref{lemaf0}`, lines 364–406.

## Formalization notes

None in the formalized auxiliary statements; see `Papers.arxiv_2506_04927.MainResult` and
`Papers/arxiv_2506_04927/README.md` (`## Formalization Notes`) regarding the exponent sign in
display `\eqref{estim2}` (`JeMaSe-arXiv.tex:265`).
-/

@[expose] public section

namespace Papers.arxiv_2506_04927

open Filter MeasureTheory PaperLib Set Topology
open scoped Pointwise

/-! ### 1. Right-Hand Side of the Auxiliary Damped Problem -/

section DampedRhs

/-- Right-hand side $\ell_\varepsilon(t, x, y) = e(t) + \varepsilon x - \theta(x) y$ of the
auxiliary damped $p(t)$-Laplacian periodic boundary value problem. -/
def dampedRhs (θ : ℝ → ℝ) (eps : ℝ) (e : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  e t + eps * x - θ x * y

/-- Definitional unfolding of `dampedRhs`. -/
theorem dampedRhs_def (θ : ℝ → ℝ) (eps : ℝ) (e : ℝ → ℝ) (t x y : ℝ) :
    dampedRhs θ eps e t x y = e t + eps * x - θ x * y := rfl

/-- Evaluation formula for `dampedRhs`. -/
@[simp, grind =]
theorem dampedRhs_apply (θ : ℝ → ℝ) (eps : ℝ) (e : ℝ → ℝ) (t x y : ℝ) :
    dampedRhs θ eps e t x y = e t + eps * x - θ x * y := rfl

private lemma isCaratheodoryOn_dampedRhs {T : ℝ} {θ : ℝ → ℝ} (hθ : Continuous θ)
    (eps : ℝ) {e : ℝ → ℝ} (he : IntegrableOn e (Set.Icc 0 T)) :
    ODE.IsCaratheodoryOn T (dampedRhs θ eps e) := by
  have hF : Continuous (Function.uncurry fun x y : ℝ ↦ eps * x - θ x * y) :=
    (continuous_const.mul continuous_fst).sub
      ((hθ.comp continuous_fst).mul continuous_snd)
  have heq : dampedRhs θ eps e = fun t x y ↦ e t + (eps * x - θ x * y) := by
    ext t x y
    simp [dampedRhs_apply, add_sub_assoc]
  rw [heq]
  exact ODE.isCaratheodoryOn_integrable_add_continuous he hF

end DampedRhs

/-! ### 2. Calculus, Mean-Zero, and Energy Identities for Auxiliary Solutions -/

section EnergyEstimates

private lemma integral_comp_mul_derivVal_eq_zero {T : ℝ} (hT : 0 < T)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (u : ODE.PeriodicC1 T) :
    ∫ t in (0 : ℝ)..T, φ (u.val hT.le t) * u.derivVal hT.le t = 0 := by
  let Φ : ℝ → ℝ := fun x ↦ ∫ r in (0 : ℝ)..x, φ r
  have hΦ_deriv : ∀ x : ℝ, HasDerivAt Φ (φ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 x)
      (hφ.stronglyMeasurableAtFilter volume (𝓝 x)) hφ.continuousAt
  have hΦ_cont : Continuous Φ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hφ.intervalIntegrable a b) 0
  have hcont_int : Continuous (fun t ↦ φ (u.val hT.le t) * u.derivVal hT.le t) :=
    (hφ.comp (u.continuous_val hT.le)).mul (u.continuous_derivVal hT.le)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (hΦ_cont.comp (u.continuous_val hT.le)).continuousOn
    (fun s hs ↦ (hΦ_deriv (u.val hT.le s)).comp s (u.hasDerivAt_val hT hs))
    (hcont_int.intervalIntegrable 0 T)
  dsimp only [Function.comp_apply] at hftc
  rw [u.val_zero_eq_val_T hT.le, sub_self] at hftc
  exact hftc

private lemma intervalMean_eq_zero_of_homotopy_damped {T : ℝ} {p θ e : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) (hθ : Continuous θ)
    (he_int : IntegrableOn e (Set.Icc 0 T)) (he_mean : ODE.intervalMean T e = 0)
    {lam eps : ℝ} (hlam : lam ≠ 0) (heps : eps ≠ 0) {u : ODE.PeriodicC1 T}
    (hsol : IsCaratheodoryBvpSol T p (fun t x y ↦ lam * dampedRhs θ eps e t x y) u) :
    ODE.intervalMean T (u.val hp.nonneg) = 0 := by
  have hℓ := (isCaratheodoryOn_dampedRhs hθ eps he_int).const_mul lam
  have hint0 := ODE.integral_eq_zero_of_isPeriodicPLaplacianSol hp.pos hℓ hp.periodic hsol
  have he_ii : IntervalIntegrable e volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hp.nonneg).mpr he_int
  have hu_ii : IntervalIntegrable (u.val hp.nonneg) volume 0 T :=
    (u.continuous_val hp.nonneg).intervalIntegrable 0 T
  have hθu_ii : IntervalIntegrable (fun t ↦ θ (u.val hp.nonneg t) * u.derivVal hp.nonneg t)
      volume 0 T :=
    (((hθ.comp (u.continuous_val hp.nonneg)).mul
      (u.continuous_derivVal hp.nonneg)).intervalIntegrable 0 T)
  have hcongr : ∫ t in (0 : ℝ)..T,
      lam * dampedRhs θ eps e t (u.val hp.nonneg t) (u.derivVal hp.nonneg t) =
      lam * ((∫ t in (0 : ℝ)..T, e t) + eps * (∫ t in (0 : ℝ)..T, u.val hp.nonneg t) -
        (∫ t in (0 : ℝ)..T, θ (u.val hp.nonneg t) * u.derivVal hp.nonneg t)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    simp only [dampedRhs_apply]
    rw [intervalIntegral.integral_sub (he_ii.add (hu_ii.const_mul eps)) hθu_ii,
      intervalIntegral.integral_add he_ii (hu_ii.const_mul eps),
      intervalIntegral.integral_const_mul]
  have he_int0 : ∫ t in (0 : ℝ)..T, e t = 0 := by
    have h1 := congrArg (fun x ↦ T * x) he_mean
    rw [ODE.intervalMean_def, ← mul_assoc, mul_inv_cancel₀ hp.pos.ne', one_mul, mul_zero] at h1
    exact h1
  rw [hcongr, he_int0, integral_comp_mul_derivVal_eq_zero hp.pos hθ u, zero_add, sub_zero] at hint0
  have hint_u0 : ∫ t in (0 : ℝ)..T, u.val hp.nonneg t = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hint0).resolve_left hlam)).resolve_left heps
  rw [ODE.intervalMean_def, hint_u0, mul_zero]

private lemma energy_identity_damped {T : ℝ} {p θ e : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) (hθ : Continuous θ)
    (he_int : IntegrableOn e (Set.Icc 0 T)) (lam eps : ℝ) {u : ODE.PeriodicC1 T}
    (hsol : IsCaratheodoryBvpSol T p (fun t x y ↦ lam * dampedRhs θ eps e t x y) u) :
    (∫ t in (0 : ℝ)..T, |u.derivVal hp.nonneg t| ^ p t) +
      lam * eps * (∫ t in (0 : ℝ)..T, (u.val hp.nonneg t) ^ 2) =
      -lam * (∫ t in (0 : ℝ)..T, e t * u.val hp.nonneg t) := by
  let f : ℝ → ℝ := fun t ↦ ODE.phiPower (p t) (u.derivVal hp.nonneg t)
  let f' : ℝ → ℝ := fun t ↦ lam * dampedRhs θ eps e t (u.val hp.nonneg t) (u.derivVal hp.nonneg t)
  let g : ℝ → ℝ := u.val hp.nonneg
  let g' : ℝ → ℝ := u.derivVal hp.nonneg
  rcases hsol with ⟨_, hf_ac, hf_ae⟩
  have hff' : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt f (f' t) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf_ae] with t ht hmem
    rw [uIoc_of_le hp.nonneg] at hmem
    exact ht ⟨hmem.1.le, hmem.2⟩
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T := by
    have hv_uIcc : ContinuousOn g (uIcc 0 T) := by
      rw [uIcc_of_le hp.nonneg]
      exact (u.continuous_val hp.nonneg).continuousOn
    exact hv_uIcc.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := ∅) countable_empty
      (fun s hs ↦ by
        rw [min_eq_left hp.nonneg, max_eq_right hp.nonneg] at hs
        exact u.hasDerivAt_val hp.pos hs.1)
      ((u.continuous_derivVal hp.nonneg).intervalIntegrable 0 T)
  have hgg' : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt g (g' t) t := by
    filter_upwards [(by simp [ae_iff, measure_singleton] : ∀ᵐ t, t ≠ T)] with t htT hmem
    rw [uIoc_of_le hp.nonneg] at hmem
    exact u.hasDerivAt_val hp.pos ⟨hmem.1, lt_of_le_of_ne hmem.2 htT⟩
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hf_ac hg_ac hff' hgg'
  have hbdry : f T * g T - f 0 * g 0 = 0 := by
    dsimp only [f, g]
    rw [← hp.periodic, ← u.derivVal_zero_eq_derivVal_T hp.nonneg,
      ← u.val_zero_eq_val_T hp.nonneg, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hfg'_eq : ∫ t in (0 : ℝ)..T, f t * g' t =
      ∫ t in (0 : ℝ)..T, |u.derivVal hp.nonneg t| ^ p t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hp.nonneg] at ht
    exact ODE.phiPower_mul_self (hp.one_lt ht)
  have he_ii : IntervalIntegrable e volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hp.nonneg).mpr he_int
  have heu_ii : IntervalIntegrable (fun t ↦ e t * u.val hp.nonneg t) volume 0 T :=
    he_ii.mul_continuousOn (u.continuous_val hp.nonneg).continuousOn
  have hu2_ii : IntervalIntegrable (fun t ↦ (u.val hp.nonneg t) ^ 2) volume 0 T :=
    ((u.continuous_val hp.nonneg).pow 2).intervalIntegrable 0 T
  have hθu2_ii : IntervalIntegrable
      (fun t ↦ (θ (u.val hp.nonneg t) * u.val hp.nonneg t) * u.derivVal hp.nonneg t) volume 0 T :=
    (((hθ.comp (u.continuous_val hp.nonneg)).mul (u.continuous_val hp.nonneg)).mul
      (u.continuous_derivVal hp.nonneg)).intervalIntegrable 0 T
  have hf'g_eq : ∫ t in (0 : ℝ)..T, f' t * g t =
      lam * ((∫ t in (0 : ℝ)..T, e t * u.val hp.nonneg t) +
        eps * (∫ t in (0 : ℝ)..T, (u.val hp.nonneg t) ^ 2) -
        (∫ t in (0 : ℝ)..T, (θ (u.val hp.nonneg t) * u.val hp.nonneg t) *
          u.derivVal hp.nonneg t)) := by
    have h1 : ∫ t in (0 : ℝ)..T, f' t * g t =
        lam * ∫ t in (0 : ℝ)..T, (e t * u.val hp.nonneg t + eps * (u.val hp.nonneg t) ^ 2 -
          (θ (u.val hp.nonneg t) * u.val hp.nonneg t) * u.derivVal hp.nonneg t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [f', g, dampedRhs]
      ring
    rw [h1, intervalIntegral.integral_sub (heu_ii.add (hu2_ii.const_mul eps)) hθu2_ii,
      intervalIntegral.integral_add heu_ii (hu2_ii.const_mul eps),
      intervalIntegral.integral_const_mul]
  rw [hfg'_eq, hf'g_eq,
    integral_comp_mul_derivVal_eq_zero hp.pos (φ := fun x ↦ θ x * x) (hθ.mul continuous_id) u,
    sub_zero] at hibp
  linarith

private lemma variable_rpow_le_e_mul_supNorm {T : ℝ} {p θ e : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) (hθ : Continuous θ)
    (he_int : IntegrableOn e (Set.Icc 0 T)) {lam eps : ℝ}
    (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) (heps : 0 ≤ eps) {u : ODE.PeriodicC1 T}
    (hsol : IsCaratheodoryBvpSol T p (fun t x y ↦ lam * dampedRhs θ eps e t x y) u) :
    ∫ t in (0 : ℝ)..T, |u.derivVal hp.nonneg t| ^ p t ≤
      (∫ t in (0 : ℝ)..T, |e t|) * supNormIcc T (u.val hp.nonneg) := by
  have henergy := energy_identity_damped hp hθ he_int lam eps hsol
  have hquad_nonneg : 0 ≤ lam * eps * ∫ t in (0 : ℝ)..T, (u.val hp.nonneg t) ^ 2 :=
    mul_nonneg (mul_nonneg hlam.1.le heps)
      (intervalIntegral.integral_nonneg hp.nonneg fun _ _ ↦ sq_nonneg _)
  have he_ii : IntervalIntegrable e volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hp.nonneg).mpr he_int
  have heu_ii : IntervalIntegrable (fun t ↦ e t * u.val hp.nonneg t) volume 0 T :=
    he_ii.mul_continuousOn (u.continuous_val hp.nonneg).continuousOn
  have hint_eu : |∫ t in (0 : ℝ)..T, e t * u.val hp.nonneg t| ≤
      (∫ t in (0 : ℝ)..T, |e t|) * supNormIcc T (u.val hp.nonneg) := by
    calc |∫ t in (0 : ℝ)..T, e t * u.val hp.nonneg t|
        ≤ ∫ t in (0 : ℝ)..T, |e t * u.val hp.nonneg t| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦ e t * u.val hp.nonneg t)
              hp.nonneg
      _ ≤ ∫ t in (0 : ℝ)..T, |e t| * supNormIcc T (u.val hp.nonneg) :=
          intervalIntegral.integral_mono_on hp.nonneg heu_ii.abs
            (he_ii.abs.mul_const _) fun t ht ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (abs_le_supNormIcc (u.continuous_val hp.nonneg).continuousOn ht) (abs_nonneg _)
      _ = (∫ t in (0 : ℝ)..T, |e t|) * supNormIcc T (u.val hp.nonneg) :=
          intervalIntegral.integral_mul_const _ _
  have hrhs_le : -lam * (∫ t in (0 : ℝ)..T, e t * u.val hp.nonneg t) ≤
      (∫ t in (0 : ℝ)..T, |e t|) * supNormIcc T (u.val hp.nonneg) := by
    have habs : |-lam * (∫ t in (0 : ℝ)..T, e t * u.val hp.nonneg t)| ≤
        (∫ t in (0 : ℝ)..T, |e t|) * supNormIcc T (u.val hp.nonneg) := by
      rw [abs_mul, abs_neg, abs_of_pos hlam.1]
      calc lam * |∫ t in (0 : ℝ)..T, e t * u.val hp.nonneg t|
          ≤ 1 * |∫ t in (0 : ℝ)..T, e t * u.val hp.nonneg t| :=
            mul_le_mul_of_nonneg_right hlam.2 (abs_nonneg _)
        _ = |∫ t in (0 : ℝ)..T, e t * u.val hp.nonneg t| := one_mul _
        _ ≤ (∫ t in (0 : ℝ)..T, |e t|) * supNormIcc T (u.val hp.nonneg) := hint_eu
    exact (le_abs_self _).trans habs
  linarith

private lemma supNorm_val_le_of_energy_bound {T : ℝ} {p e : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) {u : ODE.PeriodicC1 T}
    (hmean : ODE.intervalMean T (u.val hp.nonneg) = 0)
    (henergy : ∫ t in (0 : ℝ)..T, |u.derivVal hp.nonneg t| ^ p t ≤
      (∫ t in (0 : ℝ)..T, |e t|) * supNormIcc T (u.val hp.nonneg)) :
    supNormIcc T (u.val hp.nonneg) ≤
      T ^ ((pMin T p - 1) / pMin T p) *
        ODE.rpowLinearRoot (pMin T p)
          ((∫ t in (0 : ℝ)..T, |e t|) * T ^ ((pMin T p - 1) / pMin T p)) T := by
  set p₀ := pMin T p
  have hp₀ : 1 < p₀ := one_lt_pMin hp
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  set E₁ := ∫ t in (0 : ℝ)..T, |e t|
  have hE₁_nonneg : 0 ≤ E₁ := intervalIntegral.integral_nonneg hp.nonneg fun _ _ ↦ abs_nonneg _
  set C_T := T ^ ((p₀ - 1) / p₀)
  have hC_T_nonneg : 0 ≤ C_T := Real.rpow_nonneg hp.nonneg _
  set I_p₀ := ∫ t in (0 : ℝ)..T, |u.derivVal hp.nonneg t| ^ p₀
  have hI_nonneg : 0 ≤ I_p₀ :=
    intervalIntegral.integral_nonneg hp.nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsup_le_L1 : supNormIcc T (u.val hp.nonneg) ≤ ∫ s in (0 : ℝ)..T, |u.derivVal hp.nonneg s| :=
    supNormIcc_le_of_forall hp.nonneg fun t ht ↦
      ODE.abs_le_integral_abs_deriv_of_intervalMean_eq_zero hp.pos
        (u.continuous_val hp.nonneg).continuousOn (u.continuous_derivVal hp.nonneg).continuousOn
        (fun s hs ↦ u.hasDerivAt_val hp.pos hs) hmean ht
  have hL1_le_Lp₀ : ∫ s in (0 : ℝ)..T, |u.derivVal hp.nonneg s| ≤ C_T * I_p₀ ^ (1 / p₀) :=
    ODE.integral_abs_le_rpow_mul_integral_rpow hp.pos hp₀
      (u.continuous_derivVal hp.nonneg).continuousOn
  have hsup_le_Lp₀ : supNormIcc T (u.val hp.nonneg) ≤ C_T * I_p₀ ^ (1 / p₀) :=
    hsup_le_L1.trans hL1_le_Lp₀
  have hIp₀_le : I_p₀ ≤ T + E₁ * supNormIcc T (u.val hp.nonneg) :=
    ODE.integral_rpow_pMin_le_of_variable_rpow hp.pos hp₀ hp.continuousOn
      (fun t ht ↦ pMin_le hp ht) (u.continuous_derivVal hp.nonneg).continuousOn henergy
  set x := I_p₀ ^ (1 / p₀)
  have hx_nonneg : 0 ≤ x := Real.rpow_nonneg hI_nonneg _
  have hx_pow : x ^ p₀ = I_p₀ := by
    dsimp [x]
    rw [← Real.rpow_mul hI_nonneg, one_div_mul_cancel hp₀_pos.ne', Real.rpow_one]
  have hx_ineq : x ^ p₀ ≤ (E₁ * C_T) * x + T := by
    rw [hx_pow]
    have hmul : E₁ * supNormIcc T (u.val hp.nonneg) ≤ (E₁ * C_T) * x := by
      calc E₁ * supNormIcc T (u.val hp.nonneg)
          ≤ E₁ * (C_T * x) := mul_le_mul_of_nonneg_left hsup_le_Lp₀ hE₁_nonneg
        _ = (E₁ * C_T) * x := by ring
    linarith
  have hx_le := ODE.le_rpowLinearRoot_of_rpow_le hp₀ (mul_nonneg hE₁_nonneg hC_T_nonneg)
    hp.pos hx_nonneg hx_ineq
  exact hsup_le_Lp₀.trans (mul_le_mul_of_nonneg_left hx_le hC_T_nonneg)

end EnergyEstimates

/-! ### 3. Existence and Localization for the Damped Problem -/

section DampedExistence

private lemma exists_supNorm_derivVal_bound_damped {T : ℝ} {p θ e : ℝ → ℝ} {eps_star R₂ : ℝ}
    (hp : IsPeriodicExponent T p) (hθ : Continuous θ)
    (he_int : IntegrableOn e (Set.Icc 0 T)) (heps_star : 0 < eps_star) (hR₂ : 0 ≤ R₂) :
    ∃ R₄ : ℝ, 0 ≤ R₄ ∧ ∀ {lam eps : ℝ}, lam ∈ Set.Ioc (0 : ℝ) 1 → eps ∈ Set.Ioc 0 eps_star →
      ∀ {u : ODE.PeriodicC1 T},
        IsCaratheodoryBvpSol T p (fun t x y ↦ lam * dampedRhs θ eps e t x y) u →
        supNormIcc T (u.val hp.nonneg) ≤ R₂ →
        supNormIcc T (u.derivVal hp.nonneg) ≤ R₄ := by
  obtain ⟨M_θ_raw, hM_θ_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hθ.continuousOn (s := Set.Icc (-R₂) R₂))
  set M_θ : ℝ := max M_θ_raw 0
  have hM_θ_nonneg : 0 ≤ M_θ := le_max_right _ _
  have hθ_bound : ∀ x : ℝ, |x| ≤ R₂ → |θ x| ≤ M_θ := fun x hx ↦
    (Real.norm_eq_abs (θ x) ▸ hM_θ_raw x (abs_le.mp hx)).trans (le_max_left _ _)
  set E₁ : ℝ := ∫ t in (0 : ℝ)..T, |e t|
  have hE₁_nonneg : 0 ≤ E₁ := intervalIntegral.integral_nonneg hp.nonneg fun _ _ ↦ abs_nonneg _
  set R₃ : ℝ := max (E₁ + 2 * R₂ * M_θ + eps_star * R₂ * T) 1
  have hR₃_ge_one : 1 ≤ R₃ := le_max_right _ _
  have hR₃_nonneg : 0 ≤ R₃ := zero_le_one.trans hR₃_ge_one
  refine ⟨R₃ ^ (pMin T p - 1)⁻¹, Real.rpow_nonneg hR₃_nonneg _, ?_⟩
  intro lam eps hlam heps u hsol hu_bound
  obtain ⟨τ, hτ_ioo, hτ_deriv⟩ := exists_deriv_eq_zero hp.pos
    (u.continuous_val hp.nonneg).continuousOn (u.val_zero_eq_val_T hp.nonneg)
  have hτ_icc : τ ∈ Set.Icc 0 T := Ioo_subset_Icc_self hτ_ioo
  have hdu_τ : u.derivVal hp.nonneg τ = 0 := by
    rw [← (u.hasDerivAt_val hp.pos hτ_ioo).deriv, hτ_deriv]
  have hℓ := (isCaratheodoryOn_dampedRhs hθ eps he_int).const_mul lam
  have hvol := (ODE.isPeriodicPLaplacianSol_iff_integral hp.pos hℓ u).mp hsol
  have he_ii : IntervalIntegrable e volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hp.nonneg).mpr he_int
  have hu_ii : IntervalIntegrable (u.val hp.nonneg) volume 0 T :=
    (u.continuous_val hp.nonneg).intervalIntegrable 0 T
  have hθu_ii : IntervalIntegrable (fun s ↦ θ (u.val hp.nonneg s) * u.derivVal hp.nonneg s)
      volume 0 T :=
    (((hθ.comp (u.continuous_val hp.nonneg)).mul
      (u.continuous_derivVal hp.nonneg)).intervalIntegrable 0 T)
  have hrhs_ii : IntervalIntegrable
      (fun s ↦ lam * dampedRhs θ eps e s (u.val hp.nonneg s) (u.derivVal hp.nonneg s))
      volume 0 T :=
    ((he_ii.add (hu_ii.const_mul eps)).sub hθu_ii).const_mul lam
  let Θ' : ℝ → ℝ := fun x ↦ ∫ r in (0 : ℝ)..x, θ r
  have hΘ'_deriv : ∀ x : ℝ, HasDerivAt Θ' (θ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hθ.intervalIntegrable 0 x)
      (hθ.stronglyMeasurableAtFilter volume (𝓝 x)) hθ.continuousAt
  have hΘ'_cont : Continuous Θ' :=
    intervalIntegral.continuous_primitive (fun a b ↦ hθ.intervalIntegrable a b) 0
  refine supNormIcc_le_of_forall hp.nonneg fun t ht ↦ ?_
  have hsub_icc : uIcc τ t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hp.nonneg]
    exact uIcc_subset_Icc hτ_icc ht
  have hsub_t0 : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hp.nonneg, uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hsub_τ0 : uIcc 0 τ ⊆ uIcc 0 T := by
    rw [uIcc_of_le hp.nonneg, uIcc_of_le hτ_icc.1]
    exact Icc_subset_Icc_right hτ_icc.2
  have hphi_eq : ODE.phiPower (p t) (u.derivVal hp.nonneg t) =
      lam * ((∫ s in τ..t, e s) + eps * (∫ s in τ..t, u.val hp.nonneg s) -
        (∫ s in τ..t, θ (u.val hp.nonneg s) * u.derivVal hp.nonneg s)) := by
    have hvt := hvol t ht
    have hvτ := hvol τ hτ_icc
    rw [hdu_τ, ODE.phiPower_zero] at hvτ
    have hdiff := intervalIntegral.integral_interval_sub_left
      (hrhs_ii.mono_set hsub_t0) (hrhs_ii.mono_set hsub_τ0)
    have hphi_diff : ODE.phiPower (p t) (u.derivVal hp.nonneg t) =
        ∫ s in τ..t, lam * dampedRhs θ eps e s (u.val hp.nonneg s) (u.derivVal hp.nonneg s) := by
      linarith
    rw [hphi_diff, intervalIntegral.integral_const_mul]
    congr 1
    simp only [dampedRhs_apply]
    rw [intervalIntegral.integral_sub
        ((he_ii.mono_set hsub_icc).add ((hu_ii.mono_set hsub_icc).const_mul eps))
        (hθu_ii.mono_set hsub_icc),
      intervalIntegral.integral_add (he_ii.mono_set hsub_icc)
        ((hu_ii.mono_set hsub_icc).const_mul eps),
      intervalIntegral.integral_const_mul]
  have he_seg : |∫ s in τ..t, e s| ≤ E₁ := by
    rcases le_total τ t with hτt | htτ
    · calc |∫ s in τ..t, e s|
          ≤ ∫ s in τ..t, |e s| := by
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (f := e) hτt
        _ ≤ ∫ s in (0 : ℝ)..T, |e s| :=
            intervalIntegral.integral_mono_interval hτ_icc.1 hτt ht.2
              (Eventually.of_forall fun _ ↦ abs_nonneg _) he_ii.norm
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ s in t..τ, e s|
          ≤ ∫ s in t..τ, |e s| := by
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (f := e) htτ
        _ ≤ ∫ s in (0 : ℝ)..T, |e s| :=
            intervalIntegral.integral_mono_interval ht.1 htτ hτ_icc.2
              (Eventually.of_forall fun _ ↦ abs_nonneg _) he_ii.norm
  have hu_seg : |eps * ∫ s in τ..t, u.val hp.nonneg s| ≤ eps_star * R₂ * T := by
    have h1 : |∫ s in τ..t, u.val hp.nonneg s| ≤ R₂ * |t - τ| := by
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ) (b := t)
        (f := u.val hp.nonneg) (C := R₂) fun s hs ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_le_supNormIcc (u.continuous_val hp.nonneg).continuousOn
            (by rw [← uIcc_of_le hp.nonneg]; exact hsub_icc (uIoc_subset_uIcc hs))).trans hu_bound
      rwa [Real.norm_eq_abs] at hi
    have hdt : |t - τ| ≤ T :=
      abs_le.mpr ⟨by linarith [ht.1, hτ_icc.2], by linarith [ht.2, hτ_icc.1]⟩
    rw [abs_mul, abs_of_pos heps.1]
    calc eps * |∫ s in τ..t, u.val hp.nonneg s|
        ≤ eps_star * (R₂ * T) :=
          mul_le_mul heps.2 (h1.trans (mul_le_mul_of_nonneg_left hdt hR₂))
            (abs_nonneg _) heps_star.le
      _ = eps_star * R₂ * T := by ring
  have hθ_seg : |∫ s in τ..t, θ (u.val hp.nonneg s) * u.derivVal hp.nonneg s| ≤ 2 * R₂ * M_θ := by
    have hftc1 : ∫ s in τ..t, θ (u.val hp.nonneg s) * u.derivVal hp.nonneg s =
        Θ' (u.val hp.nonneg t) - Θ' (u.val hp.nonneg τ) := by
      rcases le_total τ t with hτt | htτ
      · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτt
          (hΘ'_cont.comp (u.continuous_val hp.nonneg)).continuousOn
          (fun s hs ↦ (hΘ'_deriv (u.val hp.nonneg s)).comp s
            (u.hasDerivAt_val hp.pos ⟨lt_of_le_of_lt hτ_icc.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩))
          (hθu_ii.mono_set hsub_icc)
      · rw [intervalIntegral.integral_symm,
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htτ
            (hΘ'_cont.comp (u.continuous_val hp.nonneg)).continuousOn
            (fun s hs ↦ (hΘ'_deriv (u.val hp.nonneg s)).comp s
              (u.hasDerivAt_val hp.pos ⟨lt_of_le_of_lt ht.1 hs.1, lt_of_lt_of_le hs.2 hτ_icc.2⟩))
            (hθu_ii.mono_set (by rw [uIcc_comm]; exact hsub_icc))]
        dsimp only [Function.comp_apply]
        ring
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u.val hp.nonneg τ)
      (b := u.val hp.nonneg t) (fun x _ ↦ hΘ'_deriv x) (hθ.intervalIntegrable _ _)
    rw [hftc1, ← hftc2]
    have huτ_le : |u.val hp.nonneg τ| ≤ R₂ :=
      (abs_le_supNormIcc (u.continuous_val hp.nonneg).continuousOn hτ_icc).trans hu_bound
    have hut_le : |u.val hp.nonneg t| ≤ R₂ :=
      (abs_le_supNormIcc (u.continuous_val hp.nonneg).continuousOn ht).trans hu_bound
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := u.val hp.nonneg τ) (b := u.val hp.nonneg t) (f := θ) (C := M_θ) fun r hr ↦ by
        rw [Real.norm_eq_abs]
        refine hθ_bound r ?_
        have hr_uIcc := uIoc_subset_uIcc hr
        rcases le_total (u.val hp.nonneg τ) (u.val hp.nonneg t) with hle | hge
        · rw [uIcc_of_le hle] at hr_uIcc
          exact abs_le.mpr ⟨(abs_le.mp huτ_le).1.trans hr_uIcc.1,
            hr_uIcc.2.trans (abs_le.mp hut_le).2⟩
        · rw [uIcc_of_ge hge] at hr_uIcc
          exact abs_le.mpr ⟨(abs_le.mp hut_le).1.trans hr_uIcc.1,
            hr_uIcc.2.trans (abs_le.mp huτ_le).2⟩
    rw [Real.norm_eq_abs] at hi
    have hdiff_u : |u.val hp.nonneg t - u.val hp.nonneg τ| ≤ 2 * R₂ := by
      linarith [abs_sub (u.val hp.nonneg t) (u.val hp.nonneg τ)]
    calc |∫ r in (u.val hp.nonneg τ)..(u.val hp.nonneg t), θ r|
        ≤ M_θ * |u.val hp.nonneg t - u.val hp.nonneg τ| := hi
      _ ≤ M_θ * (2 * R₂) := mul_le_mul_of_nonneg_left hdiff_u hM_θ_nonneg
      _ = 2 * R₂ * M_θ := by ring
  have hphi_le : |ODE.phiPower (p t) (u.derivVal hp.nonneg t)| ≤ R₃ := by
    rw [hphi_eq, abs_mul, abs_of_pos hlam.1]
    have hsum : |(∫ s in τ..t, e s) + eps * (∫ s in τ..t, u.val hp.nonneg s) -
        (∫ s in τ..t, θ (u.val hp.nonneg s) * u.derivVal hp.nonneg s)| ≤
        E₁ + 2 * R₂ * M_θ + eps_star * R₂ * T := by
      have h1 := abs_sub ((∫ s in τ..t, e s) + eps * (∫ s in τ..t, u.val hp.nonneg s))
        (∫ s in τ..t, θ (u.val hp.nonneg s) * u.derivVal hp.nonneg s)
      have h2 := abs_add_le (∫ s in τ..t, e s) (eps * (∫ s in τ..t, u.val hp.nonneg s))
      linarith
    calc lam * |(∫ s in τ..t, e s) + eps * (∫ s in τ..t, u.val hp.nonneg s) -
          (∫ s in τ..t, θ (u.val hp.nonneg s) * u.derivVal hp.nonneg s)|
        ≤ 1 * (E₁ + 2 * R₂ * M_θ + eps_star * R₂ * T) :=
          mul_le_mul hlam.2 hsum (abs_nonneg _) zero_le_one
      _ = E₁ + 2 * R₂ * M_θ + eps_star * R₂ * T := one_mul _
      _ ≤ R₃ := le_max_left _ _
  exact ODE.abs_le_rpow_of_abs_phiPower_le (one_lt_pMin hp) (pMin_le hp ht) hphi_le hR₃_ge_one

/-- For any $\varepsilon^* > 0$, there exists $R = R(\varepsilon^*) > 0$ such that for every
$\varepsilon \in (0, \varepsilon^*]$, the damped auxiliary problem
$(\phi_{p(t)}(u'))' + \theta(u)u' - \varepsilon u = e(t)$ has at least one Carathéodory
$T$-periodic solution in $B(0, R) \subset C_T^1$, and every such solution $u$ lies in $B(0, R)$
and has zero mean $\overline{u} = 0$. -/
theorem existence_and_bound_damped {T : ℝ} {p θ e : ℝ → ℝ} {eps_star : ℝ}
    (hp : IsPeriodicExponent T p) (hθ : Continuous θ)
    (he_int : IntegrableOn e (Set.Icc 0 T)) (he_mean : ODE.intervalMean T e = 0)
    (heps_star : 0 < eps_star) :
    ∃ R > 0,
      (∀ eps ∈ Set.Ioc 0 eps_star,
        ∃ u ∈ Metric.ball (0 : ODE.PeriodicC1 T) R,
          IsCaratheodoryBvpSol T p (dampedRhs θ eps e) u) ∧
      (∀ eps ∈ Set.Ioc 0 eps_star, ∀ u : ODE.PeriodicC1 T,
        IsCaratheodoryBvpSol T p (dampedRhs θ eps e) u →
          u ∈ Metric.ball (0 : ODE.PeriodicC1 T) R ∧ ODE.intervalMean T (u.val hp.nonneg) = 0) := by
  set p₀ := pMin T p
  have hp₀ : 1 < p₀ := one_lt_pMin hp
  set E₁ := ∫ t in (0 : ℝ)..T, |e t|
  have hE₁_nonneg : 0 ≤ E₁ := intervalIntegral.integral_nonneg hp.nonneg fun _ _ ↦ abs_nonneg _
  set C_T := T ^ ((p₀ - 1) / p₀)
  have hC_T_pos : 0 < C_T := Real.rpow_pos_of_pos hp.pos _
  set R₂ := C_T * ODE.rpowLinearRoot p₀ (E₁ * C_T) T
  have hR₂_pos : 0 < R₂ := mul_pos hC_T_pos
    (ODE.rpowLinearRoot_pos hp₀ (mul_nonneg hE₁_nonneg hC_T_pos.le) hp.pos)
  obtain ⟨R₄, hR₄_nonneg, hR₄_bound⟩ := exists_supNorm_derivVal_bound_damped hp hθ he_int
    heps_star hR₂_pos.le
  set R := R₂ + R₄ + 1
  have hR_pos : 0 < R := by linarith
  have hhom_bound : ∀ {lam eps : ℝ}, lam ∈ Set.Ioc (0 : ℝ) 1 → eps ∈ Set.Ioc 0 eps_star →
      ∀ {u : ODE.PeriodicC1 T},
        IsCaratheodoryBvpSol T p (fun t x y ↦ lam * dampedRhs θ eps e t x y) u →
        u ∈ Metric.ball (0 : ODE.PeriodicC1 T) R ∧ ODE.intervalMean T (u.val hp.nonneg) = 0 := by
    intro lam eps hlam heps u hsol
    have hmean := intervalMean_eq_zero_of_homotopy_damped hp hθ he_int he_mean
      hlam.1.ne' heps.1.ne' hsol
    have henergy := variable_rpow_le_e_mul_supNorm hp hθ he_int hlam heps.1.le hsol
    have hu_le : supNormIcc T (u.val hp.nonneg) ≤ R₂ :=
      supNorm_val_le_of_energy_bound hp hmean henergy
    have hdu_le : supNormIcc T (u.derivVal hp.nonneg) ≤ R₄ :=
      hR₄_bound hlam heps hsol hu_le
    refine ⟨?_, hmean⟩
    rw [Metric.mem_ball, dist_zero_right, norm_periodicC1_eq_supNormIcc hp.nonneg]
    linarith
  have hsol_one : ∀ {eps : ℝ} {u : ODE.PeriodicC1 T},
      IsCaratheodoryBvpSol T p (dampedRhs θ eps e) u →
      IsCaratheodoryBvpSol T p (fun t x y ↦ (1 : ℝ) * dampedRhs θ eps e t x y) u := by
    intro eps u hsol
    simpa only [one_mul] using hsol
  refine ⟨R, hR_pos, ?_, fun eps heps u hsol ↦
    hhom_bound ⟨zero_lt_one, le_rfl⟩ heps (hsol_one hsol)⟩
  intro eps heps
  have he_ii : IntervalIntegrable e volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hp.nonneg).mpr he_int
  have hmean_const : ∀ a : ℝ, ODE.intervalMean T (fun t ↦ dampedRhs θ eps e t a 0) = eps * a := by
    intro a
    have hfun : (fun t ↦ dampedRhs θ eps e t a 0) = fun t ↦ e t + eps * a := by
      ext t
      simp [dampedRhs_apply]
    rw [hfun, ODE.intervalMean_add he_ii intervalIntegrable_const, he_mean, zero_add,
      ODE.intervalMean_const hp.pos.ne']
  have hsign : ODE.intervalMean T (fun t ↦ dampedRhs θ eps e t (-R) 0) *
      ODE.intervalMean T (fun t ↦ dampedRhs θ eps e t R 0) < 0 := by
    rw [hmean_const (-R), hmean_const R]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg heps.1 (neg_lt_zero.mpr hR_pos))
      (mul_pos heps.1 hR_pos)
  obtain ⟨u, _, hsol⟩ := ODE.exists_periodicPLaplacianSol_ball_of_sign_change hp.pos
    hp.continuousOn hp.2.2.1 hp.periodic (isCaratheodoryOn_dampedRhs hθ eps he_int) hR_pos
    (fun lam hlam u hu_fr hsol_lam ↦ by
      have hu_ball := (hhom_bound ⟨hlam.1, hlam.2.le⟩ heps hsol_lam).1
      have hnot := hu_fr.2
      rw [Metric.isOpen_ball.interior_eq] at hnot
      exact hnot hu_ball)
    hsign
  exact ⟨u, (hhom_bound ⟨zero_lt_one, le_rfl⟩ heps (hsol_one hsol)).1, hsol⟩

end DampedExistence

/-! ### 4. Compact Inverse and Fixed-Point Equivalence -/

section CompactFixedPoint

private lemma continuous_vplFixedPointOp {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p)
    {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : ODE.IsCaratheodoryOn T ℓ) :
    Continuous (ODE.vplFixedPointOp T p ℓ) := by
  refine continuous_iff_seqContinuous.mpr fun uSeq u₀ hu ↦ ?_
  have hlim_u : TendstoUniformlyOn (fun k ↦ (uSeq k).val hp.nonneg)
      (u₀.val hp.nonneg) atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [Metric.tendsto_nhds.mp hu η hη] with k hk t ht
    rw [Real.dist_eq, abs_sub_comm, ODE.PeriodicC1.val_of_mem_Icc _ hp.nonneg ht,
      ODE.PeriodicC1.val_of_mem_Icc _ hp.nonneg ht, ← ContinuousMap.sub_apply,
      ← ODE.PeriodicC1.toFun_sub]
    exact ((uSeq k - u₀).abs_toFun_le_norm ⟨t, ht⟩).trans_lt (by simpa [dist_eq_norm] using hk)
  have hlim_du : TendstoUniformlyOn (fun k ↦ (uSeq k).derivVal hp.nonneg)
      (u₀.derivVal hp.nonneg) atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [Metric.tendsto_nhds.mp hu η hη] with k hk t ht
    rw [Real.dist_eq, abs_sub_comm, ODE.PeriodicC1.derivVal_of_mem_Icc _ hp.nonneg ht,
      ODE.PeriodicC1.derivVal_of_mem_Icc _ hp.nonneg ht, ← ContinuousMap.sub_apply,
      ← ODE.PeriodicC1.derivFun_sub]
    exact ((uSeq k - u₀).abs_derivFun_le_norm ⟨t, ht⟩).trans_lt (by simpa [dist_eq_norm] using hk)
  let h : ℕ → ℝ → ℝ := fun k ↦ ODE.nemytskiiFun ℓ (uSeq k)
  let h₀ : ℝ → ℝ := ODE.nemytskiiFun ℓ u₀
  have hh_ii : ∀ k : ℕ, IntervalIntegrable (h k) volume 0 T := fun k ↦
    (hℓ.intervalIntegrable_comp hp.nonneg ((uSeq k).continuous_val hp.nonneg).continuousOn
      ((uSeq k).continuous_derivVal hp.nonneg).continuousOn).congr fun t _ ↦
      (ODE.nemytskiiFun_apply_of_nonneg hp.nonneg _ (uSeq k) t).symm
  have hh₀_ii : IntervalIntegrable h₀ volume 0 T :=
    (hℓ.intervalIntegrable_comp hp.nonneg (u₀.continuous_val hp.nonneg).continuousOn
      (u₀.continuous_derivVal hp.nonneg).continuousOn).congr fun t _ ↦
      (ODE.nemytskiiFun_apply_of_nonneg hp.nonneg _ u₀ t).symm
  have htend_L1 : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..T, |h k t - h₀ t|) atTop (𝓝 0) := by
    have hraw := hℓ.tendsto_integral_abs_sub hp.nonneg
      (fun k ↦ ((uSeq k).continuous_val hp.nonneg).continuousOn)
      (fun k ↦ ((uSeq k).continuous_derivVal hp.nonneg).continuousOn)
      (u₀.continuous_val hp.nonneg).continuousOn (u₀.continuous_derivVal hp.nonneg).continuousOn
      hlim_u hlim_du
    simpa only [h, h₀, ODE.nemytskiiFun_apply_of_nonneg hp.nonneg] using hraw
  have htend_P : Tendsto (fun k ↦ ODE.PeriodicC1.projP T hp.nonneg (uSeq k)) atTop
      (𝓝 (ODE.PeriodicC1.projP T hp.nonneg u₀)) :=
    ((ODE.PeriodicC1.projP T hp.nonneg).continuous.tendsto u₀).comp hu
  have htend_Q : Tendsto (fun k ↦ ODE.meanProjQ T (h k)) atTop (𝓝 (ODE.meanProjQ T h₀)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [Metric.tendsto_nhds.mp htend_L1 (η * T) (mul_pos hη hp.pos)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg hp.nonneg
      fun _ _ ↦ abs_nonneg _)] at hk
    rw [ODE.meanProjQ_def, ODE.meanProjQ_def, ODE.PeriodicC1.dist_const hp.nonneg, Real.dist_eq,
      ← ODE.intervalMean_sub (hh_ii k) hh₀_ii]
    exact (ODE.abs_intervalMean_le hp.pos _).trans_lt
      ((mul_lt_mul_of_pos_left hk (inv_pos.mpr hp.pos)).trans_eq (by field_simp [hp.pos.ne']))
  have htend_K : Tendsto (fun k ↦ ODE.vplInvOp T p (h k)) atTop (𝓝 (ODE.vplInvOp T p h₀)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ, hK_cont⟩ := ODE.norm_vplInvOp_sub_le_of_norm_sub_lt hp.pos
      hp.continuousOn hp.2.2.1 hp.periodic hh₀_ii hη
    filter_upwards [Metric.tendsto_nhds.mp htend_L1 δ hδ] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg hp.nonneg
      fun _ _ ↦ abs_nonneg _)] at hk
    rw [dist_eq_norm]
    exact hK_cont (hh_ii k) hk
  have heq_seq : ODE.vplFixedPointOp T p ℓ ∘ uSeq =
      fun k ↦ ODE.PeriodicC1.projP T hp.nonneg (uSeq k) +
        ODE.meanProjQ T (h k) + ODE.vplInvOp T p (h k) :=
    funext fun k ↦ ODE.vplFixedPointOp_def hp.nonneg _ _ _
  rw [heq_seq, ODE.vplFixedPointOp_def hp.nonneg]
  exact (htend_P.add htend_Q).add htend_K

private lemma isCompact_closure_vplFixedPointOp_image {T : ℝ} {p : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : ODE.IsCaratheodoryOn T ℓ)
    {S : Set (ODE.PeriodicC1 T)} (hS : Bornology.IsBounded S) :
    IsCompact (closure (ODE.vplFixedPointOp T p ℓ '' S)) := by
  have hequi := ODE.isEquiIntegrableOn_image_nemytskii_of_bounded hp.pos hℓ hS
  obtain ⟨M₀, -, hM₀⟩ := ODE.exists_bound_integral_abs_of_isEquiIntegrableOn hp.pos hequi
  let K_box : Set (ODE.PeriodicC1 T) :=
    (closure (ODE.PeriodicC1.projP T hp.nonneg '' S) +
      ODE.PeriodicC1.const T '' Set.Icc (-(T⁻¹ * M₀)) (T⁻¹ * M₀)) +
    closure (ODE.vplInvOp T p '' (ODE.nemytskiiFun ℓ '' S))
  have hK_box : IsCompact K_box :=
    ((ODE.PeriodicC1.isCompact_closure_projP_image hp.nonneg hS).add
      (isCompact_Icc.image (ODE.PeriodicC1.constCLM T).continuous)).add
      (ODE.isCompact_closure_vplInvOp_image_of_isEquiIntegrableOn
        hp.pos hp.continuousOn hp.2.2.1 hp.periodic hequi)
  refine hK_box.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK_box.isClosed)
  rintro _ ⟨u, huS, rfl⟩
  dsimp only [K_box]
  rw [ODE.vplFixedPointOp_def hp.nonneg]
  exact Set.add_mem_add
    (Set.add_mem_add (subset_closure ⟨u, huS, rfl⟩)
      ⟨ODE.intervalMean T (ODE.nemytskiiFun ℓ u),
        abs_le.mp ((ODE.abs_intervalMean_le hp.pos _).trans
          (mul_le_mul_of_nonneg_left (hM₀ _ ⟨u, huS, rfl⟩) (inv_nonneg.mpr hp.nonneg))),
        rfl⟩)
    (subset_closure ⟨ODE.nemytskiiFun ℓ u, ⟨u, huS, rfl⟩, rfl⟩)

/-- Compactness and fixed-point equivalence for Carathéodory periodic $p(t)$-Laplacian
problems: for any Carathéodory right-hand side $\ell$, the nonlinear right-inverse operator
$\mathcal{K} = \mathrm{vplInvOp}(T, p)$ is continuous from $L^1([0, T])$ into $C_T^1$ and maps
equi-integrable sets in $L^1([0, T])$ into relatively compact sets in $C_T^1$, the operator
$\mathcal{G}_\ell = P + Q N_\ell + \mathcal{K} N_\ell$ is completely continuous on $C_T^1$, and
$u \in C_T^1$ is a Carathéodory periodic solution of $(\phi_{p(t)}(u'))' = \ell(t, u, u')$ if and
only if $u = \mathcal{G}_\ell(u)$. -/
theorem compactInverse_equiv {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p)
    {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : ODE.IsCaratheodoryOn T ℓ) :
    (∀ h₀ : ℝ → ℝ, IntervalIntegrable h₀ volume 0 T → ∀ ε > 0, ∃ δ > 0,
      ∀ h : ℝ → ℝ, IntervalIntegrable h volume 0 T →
        (∫ t in (0 : ℝ)..T, |h t - h₀ t|) < δ →
        ‖ODE.vplInvOp T p h - ODE.vplInvOp T p h₀‖ ≤ ε) ∧
    (∀ ℰ : Set (ℝ → ℝ), ODE.IsEquiIntegrableOn T ℰ →
      IsCompact (closure (ODE.vplInvOp T p '' ℰ))) ∧
    (Continuous (ODE.vplFixedPointOp T p ℓ) ∧
      ∀ S : Set (ODE.PeriodicC1 T), Bornology.IsBounded S →
        IsCompact (closure (ODE.vplFixedPointOp T p ℓ '' S))) ∧
    (∀ u : ODE.PeriodicC1 T,
      IsCaratheodoryBvpSol T p ℓ u ↔ u = ODE.vplFixedPointOp T p ℓ u) := by
  refine ⟨fun _ hh₀ _ hε ↦ ?_,
    fun _ hℰ ↦ ODE.isCompact_closure_vplInvOp_image_of_isEquiIntegrableOn
      hp.pos hp.continuousOn hp.2.2.1 hp.periodic hℰ,
    ⟨continuous_vplFixedPointOp hp hℓ,
      fun _ hS ↦ isCompact_closure_vplFixedPointOp_image hp hℓ hS⟩,
    fun u ↦ ?_⟩
  · obtain ⟨δ, hδ, hcont⟩ := ODE.norm_vplInvOp_sub_le_of_norm_sub_lt
      hp.pos hp.continuousOn hp.2.2.1 hp.periodic hh₀ hε
    exact ⟨δ, hδ, fun _ hh hlt ↦ (hcont hh hlt).le⟩
  · rw [eq_comm]
    exact (ODE.vplFixedPointOp_fixed_iff hp.pos hp.continuousOn hp.2.2.1 hp.periodic hℓ u).symm

end CompactFixedPoint

/-! ### 5. Existence for the Undamped Problem -/

section ZeroDampedExistence

/-- If $\theta : \mathbb{R} \to \mathbb{R}$ is continuous and $e \in L^1([0, T])$ satisfies
$\overline{e} = 0$, then the undamped periodic $p(t)$-Laplacian problem
$(\phi_{p(t)}(u'))' + \theta(u)u' = e(t)$ admits at least one Carathéodory periodic solution $u$
with $\overline{u} = 0$. -/
theorem existence_zero_damped {T : ℝ} {p θ e : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) (hθ : Continuous θ)
    (he_int : IntegrableOn e (Set.Icc 0 T)) (he_mean : ODE.intervalMean T e = 0) :
    ∃ u : ODE.PeriodicC1 T,
      IsCaratheodoryBvpSol T p (dampedRhs θ 0 e) u ∧ ODE.intervalMean T (u.val hp.nonneg) = 0 := by
  obtain ⟨R, hR, hex, hbound⟩ := existence_and_bound_damped hp hθ he_int he_mean zero_lt_one
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have heps_mem : ∀ n : ℕ, eps n ∈ Set.Ioc (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hex_seq : ∀ n : ℕ, ∃ u_n ∈ Metric.ball (0 : ODE.PeriodicC1 T) R,
      IsCaratheodoryBvpSol T p (dampedRhs θ (eps n) e) u_n :=
    fun n ↦ hex (eps n) (heps_mem n)
  choose u hu_ball hu_sol using hex_seq
  have hu_mean : ∀ n : ℕ, ODE.intervalMean T ((u n).val hp.nonneg) = 0 :=
    fun n ↦ (hbound (eps n) (heps_mem n) (u n) (hu_sol n)).2
  have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ R := fun n ↦ by
    have hb := Metric.mem_ball.mp (hu_ball n)
    rw [dist_zero_right] at hb
    exact hb.le
  obtain ⟨M_θ_raw, hM_θ_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hθ.continuousOn (s := Set.Icc (-R) R))
  set M_θ : ℝ := max M_θ_raw 0
  have hθ_bound : ∀ x : ℝ, |x| ≤ R → |θ x| ≤ M_θ := fun x hx ↦
    (Real.norm_eq_abs (θ x) ▸ hM_θ_raw x (abs_le.mp hx)).trans (le_max_left _ _)
  let h : ℕ → ℝ → ℝ := fun n ↦ ODE.nemytskiiFun (dampedRhs θ (eps n) e) (u n)
  let α : ℝ → ℝ := fun t ↦ |e t| + (M_θ + 1) * R
  have hα_int : IntegrableOn α (Set.Icc 0 T) :=
    he_int.norm.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hα_ii : IntervalIntegrable α volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hp.nonneg).mpr hα_int
  have hdom_all : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, |h n t| ≤ α t := by
    intro n t ht
    dsimp only [h]
    rw [ODE.nemytskiiFun_apply_of_nonneg hp.nonneg, dampedRhs_apply]
    have hu_t : |(u n).val hp.nonneg t| ≤ R :=
      ((u n).val_of_mem_Icc hp.nonneg ht ▸ (u n).abs_toFun_le_norm ⟨t, ht⟩).trans (hu_norm n)
    have hdu_t : |(u n).derivVal hp.nonneg t| ≤ R :=
      ((u n).derivVal_of_mem_Icc hp.nonneg ht ▸ (u n).abs_derivFun_le_norm ⟨t, ht⟩).trans
        (hu_norm n)
    have h1 := abs_sub (e t + eps n * (u n).val hp.nonneg t)
      (θ ((u n).val hp.nonneg t) * (u n).derivVal hp.nonneg t)
    have h2 := abs_add_le (e t) (eps n * (u n).val hp.nonneg t)
    have h3 : |eps n * (u n).val hp.nonneg t| ≤ 1 * R := by
      rw [abs_mul, abs_of_pos (heps_mem n).1]
      exact mul_le_mul (heps_mem n).2 hu_t (abs_nonneg _) zero_le_one
    have h4 : |θ ((u n).val hp.nonneg t) * (u n).derivVal hp.nonneg t| ≤ M_θ * R := by
      rw [abs_mul]
      exact mul_le_mul (hθ_bound _ hu_t) hdu_t (abs_nonneg _) (le_max_right _ _)
    dsimp only [α]
    nlinarith
  have hequi : ODE.IsEquiIntegrableOn T (Set.range h) := by
    refine ODE.isEquiIntegrableOn_of_dominated hp.nonneg ?_ ⟨α, hα_int, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact ((isCaratheodoryOn_dampedRhs hθ (eps n) he_int).aestronglyMeasurable_comp
        ((u n).continuous_val hp.nonneg).continuousOn
        ((u n).continuous_derivVal hp.nonneg).continuousOn).congr
        ((ae_restrict_iff' measurableSet_Icc).mpr
          (Eventually.of_forall fun t _ ↦
            (ODE.nemytskiiFun_apply_of_nonneg hp.nonneg _ (u n) t).symm))
    · rintro _ ⟨n, rfl⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hdom_all n t ht
  have hℓ₀ : ODE.IsCaratheodoryOn T (dampedRhs θ 0 e) := isCaratheodoryOn_dampedRhs hθ 0 he_int
  have hK₃ : IsCompact (closure (ODE.vplInvOp T p '' Set.range h)) :=
    (compactInverse_equiv hp hℓ₀).2.1 (Set.range h) hequi
  have hK₁ : IsCompact (closure (ODE.PeriodicC1.projP T hp.nonneg ''
      Metric.ball (0 : ODE.PeriodicC1 T) R)) :=
    ODE.PeriodicC1.isCompact_closure_projP_image hp.nonneg Metric.isBounded_ball
  set M_q : ℝ := T⁻¹ * ∫ t in (0 : ℝ)..T, α t
  have hK₂ : IsCompact (ODE.PeriodicC1.const T '' Set.Icc (-M_q) M_q) :=
    isCompact_Icc.image (ODE.PeriodicC1.constCLM T).continuous
  let K_box : Set (ODE.PeriodicC1 T) :=
    (closure (ODE.PeriodicC1.projP T hp.nonneg '' Metric.ball (0 : ODE.PeriodicC1 T) R) +
      ODE.PeriodicC1.const T '' Set.Icc (-M_q) M_q) +
    closure (ODE.vplInvOp T p '' Set.range h)
  have hK_box : IsCompact K_box := (hK₁.add hK₂).add hK₃
  have hu_mem_box : ∀ n : ℕ, u n ∈ K_box := by
    intro n
    have hfix := ((compactInverse_equiv hp (isCaratheodoryOn_dampedRhs hθ (eps n) he_int)).2.2.2
      (u n)).mp (hu_sol n)
    rw [hfix, ODE.vplFixedPointOp_def hp.nonneg]
    refine Set.add_mem_add (Set.add_mem_add (subset_closure ⟨u n, hu_ball n, rfl⟩) ?_)
      (subset_closure ⟨h n, ⟨n, rfl⟩, rfl⟩)
    refine ⟨ODE.intervalMean T (h n), abs_le.mp ?_, rfl⟩
    have hh_ii : IntervalIntegrable (h n) volume 0 T :=
      hequi.1 (h n) ⟨n, rfl⟩
    exact (ODE.abs_intervalMean_le hp.pos (h n)).trans
      (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on hp.nonneg hh_ii.abs hα_ii (hdom_all n))
        (inv_nonneg.mpr hp.nonneg))
  obtain ⟨u₀, -, φ, hφ, hu_tend⟩ := hK_box.tendsto_subseq hu_mem_box
  let h₀ : ℝ → ℝ := ODE.nemytskiiFun (dampedRhs θ 0 e) u₀
  have hh₀_ii : IntervalIntegrable h₀ volume 0 T :=
    (hℓ₀.intervalIntegrable_comp hp.nonneg (u₀.continuous_val hp.nonneg).continuousOn
      (u₀.continuous_derivVal hp.nonneg).continuousOn).congr fun t _ ↦
      (ODE.nemytskiiFun_apply_of_nonneg hp.nonneg _ u₀ t).symm
  have hlim_u : TendstoUniformlyOn (fun k ↦ (u (φ k)).val hp.nonneg)
      (u₀.val hp.nonneg) atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [Metric.tendsto_nhds.mp hu_tend η hη] with k hk t ht
    rw [Real.dist_eq, abs_sub_comm, ODE.PeriodicC1.val_of_mem_Icc _ hp.nonneg ht,
      ODE.PeriodicC1.val_of_mem_Icc _ hp.nonneg ht, ← ContinuousMap.sub_apply,
      ← ODE.PeriodicC1.toFun_sub]
    exact ((u (φ k) - u₀).abs_toFun_le_norm ⟨t, ht⟩).trans_lt (by simpa [dist_eq_norm] using hk)
  have hlim_du : TendstoUniformlyOn (fun k ↦ (u (φ k)).derivVal hp.nonneg)
      (u₀.derivVal hp.nonneg) atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [Metric.tendsto_nhds.mp hu_tend η hη] with k hk t ht
    rw [Real.dist_eq, abs_sub_comm, ODE.PeriodicC1.derivVal_of_mem_Icc _ hp.nonneg ht,
      ODE.PeriodicC1.derivVal_of_mem_Icc _ hp.nonneg ht, ← ContinuousMap.sub_apply,
      ← ODE.PeriodicC1.derivFun_sub]
    exact ((u (φ k) - u₀).abs_derivFun_le_norm ⟨t, ht⟩).trans_lt
      (by simpa [dist_eq_norm] using hk)
  have hℓ_θ : ODE.IsCaratheodoryOn T (fun _ x y : ℝ ↦ θ x * y) :=
    ODE.isCaratheodoryOn_of_continuousOn
      ((hθ.comp (continuous_fst.comp continuous_snd)).mul
        (continuous_snd.comp continuous_snd)).continuousOn
  have htend_θ := hℓ_θ.tendsto_integral_abs_sub hp.nonneg
    (fun k ↦ ((u (φ k)).continuous_val hp.nonneg).continuousOn)
    (fun k ↦ ((u (φ k)).continuous_derivVal hp.nonneg).continuousOn)
    (u₀.continuous_val hp.nonneg).continuousOn (u₀.continuous_derivVal hp.nonneg).continuousOn
    hlim_u hlim_du
  have heps_tend : Tendsto (fun k ↦ eps (φ k)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ.tendsto_atTop
  have htend_L1 : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..T, |h (φ k) t - h₀ t|) atTop (𝓝 0) := by
    have hsplit : ∀ k : ℕ, ∫ t in (0 : ℝ)..T, |h (φ k) t - h₀ t| ≤
        eps (φ k) * (R * T) +
          ∫ t in (0 : ℝ)..T,
            |θ ((u (φ k)).val hp.nonneg t) * (u (φ k)).derivVal hp.nonneg t -
              θ (u₀.val hp.nonneg t) * u₀.derivVal hp.nonneg t| := by
      intro k
      have hhφ_ii : IntervalIntegrable (h (φ k)) volume 0 T := hequi.1 (h (φ k)) ⟨φ k, rfl⟩
      have hθdiff_ii : IntervalIntegrable
          (fun t ↦ |θ ((u (φ k)).val hp.nonneg t) * (u (φ k)).derivVal hp.nonneg t -
            θ (u₀.val hp.nonneg t) * u₀.derivVal hp.nonneg t|) volume 0 T :=
        (((hθ.comp ((u (φ k)).continuous_val hp.nonneg)).mul
            ((u (φ k)).continuous_derivVal hp.nonneg)).sub
          ((hθ.comp (u₀.continuous_val hp.nonneg)).mul
            (u₀.continuous_derivVal hp.nonneg))).abs.intervalIntegrable 0 T
      have hmono := intervalIntegral.integral_mono_on hp.nonneg (hhφ_ii.sub hh₀_ii).abs
        ((intervalIntegrable_const (c := eps (φ k) * R)).add hθdiff_ii) fun t ht ↦ by
          simp only [h, h₀, ODE.nemytskiiFun_apply_of_nonneg hp.nonneg, dampedRhs_apply]
          have heq_sub : (e t + eps (φ k) * (u (φ k)).val hp.nonneg t -
              θ ((u (φ k)).val hp.nonneg t) * (u (φ k)).derivVal hp.nonneg t) -
              (e t + 0 * u₀.val hp.nonneg t -
                θ (u₀.val hp.nonneg t) * u₀.derivVal hp.nonneg t) =
              eps (φ k) * (u (φ k)).val hp.nonneg t -
                (θ ((u (φ k)).val hp.nonneg t) * (u (φ k)).derivVal hp.nonneg t -
                  θ (u₀.val hp.nonneg t) * u₀.derivVal hp.nonneg t) := by ring
          rw [heq_sub]
          have hu_t : |(u (φ k)).val hp.nonneg t| ≤ R :=
            ((u (φ k)).val_of_mem_Icc hp.nonneg ht ▸
              (u (φ k)).abs_toFun_le_norm ⟨t, ht⟩).trans (hu_norm (φ k))
          have h1 := abs_sub (eps (φ k) * (u (φ k)).val hp.nonneg t)
            (θ ((u (φ k)).val hp.nonneg t) * (u (φ k)).derivVal hp.nonneg t -
              θ (u₀.val hp.nonneg t) * u₀.derivVal hp.nonneg t)
          have h2 : |eps (φ k) * (u (φ k)).val hp.nonneg t| ≤ eps (φ k) * R := by
            rw [abs_mul, abs_of_pos (heps_mem (φ k)).1]
            exact mul_le_mul_of_nonneg_left hu_t (heps_mem (φ k)).1.le
          linarith
      rw [intervalIntegral.integral_add (intervalIntegrable_const (c := eps (φ k) * R)) hθdiff_ii,
        intervalIntegral.integral_const (eps (φ k) * R), smul_eq_mul, sub_zero] at hmono
      linarith [show T * (eps (φ k) * R) = eps (φ k) * (R * T) by ring]
    refine squeeze_zero (fun _ ↦ intervalIntegral.integral_nonneg hp.nonneg fun _ _ ↦ abs_nonneg _)
      hsplit ?_
    simpa only [zero_mul, zero_add] using (heps_tend.mul_const (R * T)).add htend_θ
  have htend_P : Tendsto (fun k ↦ ODE.PeriodicC1.projP T hp.nonneg (u (φ k))) atTop
      (𝓝 (ODE.PeriodicC1.projP T hp.nonneg u₀)) :=
    (ODE.PeriodicC1.projP T hp.nonneg).continuous.tendsto u₀ |>.comp hu_tend
  have htend_Q : Tendsto (fun k ↦ ODE.meanProjQ T (h (φ k))) atTop
      (𝓝 (ODE.meanProjQ T h₀)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [Metric.tendsto_nhds.mp htend_L1 (η * T) (mul_pos hη hp.pos)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg hp.nonneg
      fun _ _ ↦ abs_nonneg _)] at hk
    rw [ODE.meanProjQ_def, ODE.meanProjQ_def, ODE.PeriodicC1.dist_const hp.nonneg, Real.dist_eq,
      ← ODE.intervalMean_sub (hequi.1 (h (φ k)) ⟨φ k, rfl⟩) hh₀_ii]
    exact (ODE.abs_intervalMean_le hp.pos _).trans_lt
      ((mul_lt_mul_of_pos_left hk (inv_pos.mpr hp.pos)).trans_eq (by field_simp [hp.pos.ne']))
  have htend_K : Tendsto (fun k ↦ ODE.vplInvOp T p (h (φ k))) atTop
      (𝓝 (ODE.vplInvOp T p h₀)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ, hK_cont⟩ := ODE.norm_vplInvOp_sub_le_of_norm_sub_lt hp.pos
      hp.continuousOn hp.2.2.1 hp.periodic hh₀_ii hη
    filter_upwards [Metric.tendsto_nhds.mp htend_L1 δ hδ] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg hp.nonneg
      fun _ _ ↦ abs_nonneg _)] at hk
    rw [dist_eq_norm]
    exact hK_cont (hequi.1 (h (φ k)) ⟨φ k, rfl⟩) hk
  have htend_G : Tendsto (fun k ↦ ODE.vplFixedPointOp T p (dampedRhs θ (eps (φ k)) e) (u (φ k)))
      atTop (𝓝 (ODE.vplFixedPointOp T p (dampedRhs θ 0 e) u₀)) := by
    have heq_seq : (fun k ↦ ODE.vplFixedPointOp T p (dampedRhs θ (eps (φ k)) e) (u (φ k))) =
        fun k ↦ ODE.PeriodicC1.projP T hp.nonneg (u (φ k)) +
          ODE.meanProjQ T (h (φ k)) + ODE.vplInvOp T p (h (φ k)) :=
      funext fun k ↦ ODE.vplFixedPointOp_def hp.nonneg _ _ _
    rw [heq_seq, ODE.vplFixedPointOp_def hp.nonneg]
    exact (htend_P.add htend_Q).add htend_K
  have hseq_eq : (fun k ↦ u (φ k)) =
      fun k ↦ ODE.vplFixedPointOp T p (dampedRhs θ (eps (φ k)) e) (u (φ k)) :=
    funext fun k ↦
      ((compactInverse_equiv hp (isCaratheodoryOn_dampedRhs hθ (eps (φ k)) he_int)).2.2.2
        (u (φ k))).mp (hu_sol (φ k))
  have hu₀_fix : u₀ = ODE.vplFixedPointOp T p (dampedRhs θ 0 e) u₀ :=
    tendsto_nhds_unique (hseq_eq ▸ hu_tend) htend_G
  refine ⟨u₀, ((compactInverse_equiv hp hℓ₀).2.2.2 u₀).mpr hu₀_fix, ?_⟩
  have hmean_tend : Tendsto (fun k ↦ ODE.intervalMean T ((u (φ k)).val hp.nonneg)) atTop
      (𝓝 (ODE.intervalMean T (u₀.val hp.nonneg))) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [Metric.tendsto_nhds.mp hu_tend η hη] with k hk
    rw [Real.dist_eq, ← ODE.intervalMean_sub
      ((u (φ k)).continuous_val hp.nonneg |>.intervalIntegrable 0 T)
      (u₀.continuous_val hp.nonneg |>.intervalIntegrable 0 T)]
    have habs_int :
        ∫ t in (0 : ℝ)..T, |(u (φ k)).val hp.nonneg t - u₀.val hp.nonneg t| < η * T := by
      have hbound_t : ∀ t ∈ Set.Icc 0 T,
          |(u (φ k)).val hp.nonneg t - u₀.val hp.nonneg t| ≤ ‖u (φ k) - u₀‖ := fun t ht ↦ by
        rw [ODE.PeriodicC1.val_of_mem_Icc _ hp.nonneg ht,
          ODE.PeriodicC1.val_of_mem_Icc _ hp.nonneg ht,
          ← ContinuousMap.sub_apply, ← ODE.PeriodicC1.toFun_sub]
        exact (u (φ k) - u₀).abs_toFun_le_norm ⟨t, ht⟩
      have hi := intervalIntegral.integral_mono_on hp.nonneg
        (((u (φ k)).continuous_val hp.nonneg).sub (u₀.continuous_val hp.nonneg)
          |>.abs.intervalIntegrable 0 T)
        (intervalIntegrable_const (μ := volume)) hbound_t
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
      rw [dist_eq_norm] at hk
      dsimp only [Function.comp_apply] at hk
      exact hi.trans_lt (by nlinarith [hp.pos])
    exact (ODE.abs_intervalMean_le hp.pos _).trans_lt
      ((mul_lt_mul_of_pos_left habs_int (inv_pos.mpr hp.pos)).trans_eq
        (by field_simp [hp.pos.ne']))
  have hzero_seq : (fun k ↦ ODE.intervalMean T ((u (φ k)).val hp.nonneg)) = fun _ ↦ (0 : ℝ) :=
    funext fun k ↦ hu_mean (φ k)
  rw [hzero_seq] at hmean_tend
  exact tendsto_nhds_unique hmean_tend tendsto_const_nhds

end ZeroDampedExistence

/-! ### 6. Uniform $L^\infty$ Bound for Shifted Undamped Problems -/

section ShiftedUniformBound

/-- Let $e \in L^1([0, T])$ satisfy $\overline{e} = 0$. There exists a constant
$K = K(T, p_-, e) > 0$, independent of $\theta$, $c$, and $u$, such that for every continuous
$\theta : \mathbb{R} \to \mathbb{R}$ and every $c \in \mathbb{R}$, the shifted undamped
problem $(\phi_{p(t)}(u'))' + \theta(c + u)u' = e(t)$ admits at least one Carathéodory periodic
solution $u$ with $\overline{u} = 0$, and every such zero-mean solution satisfies
$\|u\|_\infty \le K$. -/
theorem existence_and_uniform_bound_shifted {T : ℝ} {p e : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) (he_int : IntegrableOn e (Set.Icc 0 T))
    (he_mean : ODE.intervalMean T e = 0) :
    ∃ K > 0, ∀ (θ : ℝ → ℝ), Continuous θ → ∀ c : ℝ,
      (∃ u : ODE.PeriodicC1 T,
        IsCaratheodoryBvpSol T p (dampedRhs (fun x ↦ θ (c + x)) 0 e) u ∧
        ODE.intervalMean T (u.val hp.nonneg) = 0) ∧
      (∀ u : ODE.PeriodicC1 T,
        IsCaratheodoryBvpSol T p (dampedRhs (fun x ↦ θ (c + x)) 0 e) u →
        ODE.intervalMean T (u.val hp.nonneg) = 0 →
        ∀ t ∈ Set.Icc 0 T, |u.val hp.nonneg t| ≤ K) := by
  set p₀ := pMin T p
  have hp₀ : 1 < p₀ := one_lt_pMin hp
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  set E₁ := ∫ t in (0 : ℝ)..T, |e t|
  have hE₁_nonneg : 0 ≤ E₁ := intervalIntegral.integral_nonneg hp.nonneg fun _ _ ↦ abs_nonneg _
  set c₀ := T ^ p₀
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hp.pos _
  set c₁ := T ^ (-(1 / p₀)) + T ^ ((p₀ - 1) / p₀)
  have hc₁_pos : 0 < c₁ :=
    add_pos (Real.rpow_pos_of_pos hp.pos _) (Real.rpow_pos_of_pos hp.pos _)
  set A := c₁ ^ p₀ * (c₀ + 1) * E₁
  set B := c₁ ^ p₀ * (c₀ + 1) * T
  have hA_nonneg : 0 ≤ A :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hc₁_pos.le _) (by linarith)) hE₁_nonneg
  have hB_pos : 0 < B :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hc₁_pos _) (by linarith)) hp.pos
  refine ⟨ODE.rpowLinearRoot p₀ A B, ODE.rpowLinearRoot_pos hp₀ hA_nonneg hB_pos, ?_⟩
  intro θ hθ c
  have hθ_c : Continuous (fun x ↦ θ (c + x)) := hθ.comp (continuous_const.add continuous_id)
  refine ⟨existence_zero_damped hp hθ_c he_int he_mean, fun u hsol hmean ↦ ?_⟩
  have hsol_one : IsCaratheodoryBvpSol T p
      (fun t x y ↦ (1 : ℝ) * dampedRhs (fun x ↦ θ (c + x)) 0 e t x y) u := by
    simpa only [one_mul] using hsol
  have henergy :=
    variable_rpow_le_e_mul_supNorm hp hθ_c he_int ⟨zero_lt_one, le_rfl⟩ le_rfl hsol_one
  have hdu_p₀ : ∫ t in (0 : ℝ)..T, |u.derivVal hp.nonneg t| ^ p₀ ≤
      T + E₁ * supNormIcc T (u.val hp.nonneg) :=
    ODE.integral_rpow_pMin_le_of_variable_rpow hp.pos hp₀ hp.continuousOn
      (fun t ht ↦ pMin_le hp ht) (u.continuous_derivVal hp.nonneg).continuousOn henergy
  have hu_p₀ : ∫ t in (0 : ℝ)..T, |u.val hp.nonneg t| ^ p₀ ≤
      c₀ * ∫ t in (0 : ℝ)..T, |u.derivVal hp.nonneg t| ^ p₀ :=
    ODE.integral_abs_rpow_le_poincare_of_intervalMean_eq_zero hp.pos hp₀
      (u.continuous_val hp.nonneg).continuousOn (u.continuous_derivVal hp.nonneg).continuousOn
      (fun t ht ↦ u.hasDerivAt_val hp.pos ht) hmean
  set W := (∫ t in (0 : ℝ)..T, |u.val hp.nonneg t| ^ p₀) +
    (∫ t in (0 : ℝ)..T, |u.derivVal hp.nonneg t| ^ p₀)
  have hW_nonneg : 0 ≤ W := add_nonneg
    (intervalIntegral.integral_nonneg hp.nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (intervalIntegral.integral_nonneg hp.nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hW_le : W ≤ (c₀ + 1) * (T + E₁ * supNormIcc T (u.val hp.nonneg)) := by
    dsimp only [W]
    nlinarith
  have hsup_le : supNormIcc T (u.val hp.nonneg) ≤ c₁ * W ^ (1 / p₀) :=
    supNormIcc_le_of_forall hp.nonneg fun t ht ↦
      ODE.abs_le_w1p_norm_of_continuousOn hp.pos hp₀
        (u.continuous_val hp.nonneg).continuousOn (u.continuous_derivVal hp.nonneg).continuousOn
        (fun s hs ↦ u.hasDerivAt_val hp.pos hs) ht
  have hsup_pow : (supNormIcc T (u.val hp.nonneg)) ^ p₀ ≤
      A * supNormIcc T (u.val hp.nonneg) + B := by
    calc (supNormIcc T (u.val hp.nonneg)) ^ p₀
        ≤ (c₁ * W ^ (1 / p₀)) ^ p₀ :=
          Real.rpow_le_rpow (supNormIcc_nonneg T _) hsup_le hp₀_pos.le
      _ = c₁ ^ p₀ * (W ^ (1 / p₀)) ^ p₀ :=
          Real.mul_rpow hc₁_pos.le (Real.rpow_nonneg hW_nonneg _)
      _ = c₁ ^ p₀ * W := by
          rw [← Real.rpow_mul hW_nonneg, one_div_mul_cancel hp₀_pos.ne', Real.rpow_one]
      _ ≤ c₁ ^ p₀ * ((c₀ + 1) * (T + E₁ * supNormIcc T (u.val hp.nonneg))) :=
          mul_le_mul_of_nonneg_left hW_le (Real.rpow_nonneg hc₁_pos.le _)
      _ = A * supNormIcc T (u.val hp.nonneg) + B := by
          dsimp only [A, B]
          ring
  have hsup_le_K : supNormIcc T (u.val hp.nonneg) ≤ ODE.rpowLinearRoot p₀ A B :=
    ODE.le_rpowLinearRoot_of_rpow_le hp₀ hA_nonneg hB_pos (supNormIcc_nonneg T _) hsup_pow
  exact fun t ht ↦ (abs_le_supNormIcc (u.continuous_val hp.nonneg).continuousOn ht).trans hsup_le_K

end ShiftedUniformBound

end Papers.arxiv_2506_04927
