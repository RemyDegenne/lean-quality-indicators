module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David John Needham, John Christopher Meyer,
   "A note on time-asymptotic bounds with a sharp algebraic rate and a transitional exponent for
   the sublinear Fujita problem", arXiv:2411.07437 (v1), https://arxiv.org/abs/2411.07437, DOI:
   https://doi.org/10.1017/prm.2025.10111. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07437.ExcessProfile

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Linearized Sublinear Evolution `[IVP W]` and Uniform Dispersive Bounds

This module formalizes the linearized parabolic evolution problem `[IVP W]` (`(W1)`--`(W3)`) on
$\mathbb{R} \times [1, \infty)$ and its explicit solution $\mathcal{W}(x, t; p, u_0)$ from Section 2
(`Preliminary constructions`) of Needham and Meyer (`arXiv:2411.07437v1`), establishing global
classical $C(\mathbb{R} \times [1, \infty)) \cap C^{2,1}(\mathbb{R} \times (1, \infty))$
regularity, existence and uniqueness, strict positivity, and the uniform $L^\infty$
algebraic-dispersive upper bound.

## Main declarations

* `Papers.«arxiv-2411.07437».linearizedSublinearSol`,
  `Papers.«arxiv-2411.07437».linearizedSublinearSol_eq_mul_heatCauchyPotential`,
  `Papers.«arxiv-2411.07437».IsLinearizedSublinearIVPSol`,
  `Papers.«arxiv-2411.07437».isParabolicC21Global_linearizedSublinearSol`,
  `Papers.«arxiv-2411.07437».isLinearizedSublinearIVPSol_linearizedSublinearSol`,
  `Papers.«arxiv-2411.07437».eq_linearizedSublinearSol_of_isLinearizedSublinearIVPSol`.
* `Papers.«arxiv-2411.07437».linearizedSublinearSol_pos`,
  `Papers.«arxiv-2411.07437».linearizedSublinearSol_le_min`,
  `Papers.«arxiv-2411.07437».supNorm_linearizedSublinearSol_le_min`.

## Source correspondence

* `\label{eqnw}` (`\tag{W1}`--`\tag{W3}`), `\label{eqn2.4}`, `\label{eqn2.5}`, `\label{eqn2.6}`:
  `linearizedSublinearSol`, `IsLinearizedSublinearIVPSol`,
  `isParabolicC21Global_linearizedSublinearSol`,
  `isLinearizedSublinearIVPSol_linearizedSublinearSol`,
  `eq_linearizedSublinearSol_of_isLinearizedSublinearIVPSol`, `linearizedSublinearSol_pos`,
  `linearizedSublinearSol_le_min`, `supNorm_linearizedSublinearSol_le_min`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07437

open InnerProductSpace Laplacian MeasureTheory Set Filter TauCeti.PDE
open scoped ContDiff Convolution NNReal Topology

private lemma rpow_neg_half_four_pi_mul_shift {τ : ℝ} (hτ : 0 < τ) :
    (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) = 1 / (2 * √(Real.pi * τ)) := by
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, show 4 * Real.pi * τ = 4 * (Real.pi * τ) by ring,
    Real.sqrt_mul zero_le_four, h4, one_div]

private lemma laplacian_eq_deriv_deriv_real_shift (f : ℝ → ℝ) (x : ℝ) :
    Δ f x = deriv (deriv f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]

/-- Explicit solution $\mathcal{W}(x, t; p, u_0)$ to the linearized evolution problem `[IVP W]`,
equal to $\mathcal{E}(x; p, u_0)$ for $t \le 1$ and given for $t > 1$ by
$$\mathcal{W}(x, t; p, u_0) = \frac{t^{\frac{p}{1 - p}}}{2\sqrt{\pi(t - 1)}}
  \int_{-\infty}^\infty \mathcal{E}(s; p, u_0)
  \exp\left(-\frac{(s - x)^2}{4(t - 1)}\right)\,ds.$$ -/
def linearizedSublinearSol (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if t ≤ 1 then excessInitialProfile p u₀ x
  else (t ^ (p / (1 - p)) / (2 * √(Real.pi * (t - 1)))) *
    ∫ s, excessInitialProfile p u₀ s * Real.exp (-(s - x) ^ 2 / (4 * (t - 1)))

theorem linearizedSublinearSol_def (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    linearizedSublinearSol p u₀ x t =
      if t ≤ 1 then excessInitialProfile p u₀ x
      else (t ^ (p / (1 - p)) / (2 * √(Real.pi * (t - 1)))) *
        ∫ s, excessInitialProfile p u₀ s * Real.exp (-(s - x) ^ 2 / (4 * (t - 1))) := by rfl

@[simp]
theorem linearizedSublinearSol_of_le_one {p : ℝ} {u₀ : ℝ → ℝ} {x t : ℝ} (ht : t ≤ 1) :
    linearizedSublinearSol p u₀ x t = excessInitialProfile p u₀ x := by
  simp [linearizedSublinearSol, ht]

theorem linearizedSublinearSol_one (p : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    linearizedSublinearSol p u₀ x 1 = excessInitialProfile p u₀ x :=
  linearizedSublinearSol_of_le_one le_rfl

/-- Explicit Gaussian integral representation of `linearizedSublinearSol p u₀ x t` for $t > 1$. -/
theorem linearizedSublinearSol_of_gt_one {p : ℝ} {u₀ : ℝ → ℝ} {x t : ℝ} (ht : 1 < t) :
    linearizedSublinearSol p u₀ x t =
      (t ^ (p / (1 - p)) / (2 * √(Real.pi * (t - 1)))) *
        ∫ s, excessInitialProfile p u₀ s * Real.exp (-(s - x) ^ 2 / (4 * (t - 1))) := by
  simp [linearizedSublinearSol, ht.not_ge]

/-- Representation of `linearizedSublinearSol p u₀ x t` on $t \ge 1$ as $t^{p / (1 - p)}$ times the
shifted Cauchy heat potential of `excessInitialProfile p u₀` at elapsed time $t - 1$. -/
theorem linearizedSublinearSol_eq_mul_heatCauchyPotential {p : ℝ} {u₀ : ℝ → ℝ} (x : ℝ) {t : ℝ}
    (ht : 1 ≤ t) :
    linearizedSublinearSol p u₀ x t =
      t ^ (p / (1 - p)) * TauCeti.heatCauchyPotential (excessInitialProfile p u₀) (t - 1) x := by
  rcases ht.eq_or_lt with rfl | ht_gt
  · simp
  · have hsub : 0 < t - 1 := sub_pos.mpr ht_gt
    rw [linearizedSublinearSol_of_gt_one ht_gt,
      TauCeti.heatCauchyPotential_eq_convolution _ hsub x, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hchg := integral_sub_left_eq_self
      (fun s : ℝ ↦ TauCeti.heatKernel (t - 1) (x - s) * excessInitialProfile p u₀ s) volume x
    simp only [sub_sub_cancel] at hchg
    rw [hchg]
    have hker : (fun s : ℝ ↦ TauCeti.heatKernel (t - 1) (x - s) * excessInitialProfile p u₀ s) =
        fun s : ℝ ↦ (1 / (2 * √(Real.pi * (t - 1)))) *
          (excessInitialProfile p u₀ s * Real.exp (-(s - x) ^ 2 / (4 * (t - 1)))) := by
      ext s
      rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one,
        rpow_neg_half_four_pi_mul_shift hsub, Real.norm_eq_abs, sq_abs,
        show -(x - s) ^ 2 / (4 * (t - 1)) = -(s - x) ^ 2 / (4 * (t - 1)) by ring]
      ring
    rw [hker, integral_const_mul]
    ring

/-- Classical global solution predicate for the linearized evolution problem `[IVP W]`
(`(W1)`--`(W3)`): $W \in C(\mathbb{R} \times [1, \infty)) \cap
C^{2,1}(\mathbb{R} \times (1, \infty))$, $W$ is bounded on $\mathbb{R} \times [1, T]$ for every
$T > 1$, $W(\cdot, 1) = \mathcal{E}(\cdot; p, u_0)$, and
$W_t = W_{xx} + p ((1 - p) t)^{-1} W$ on $\mathbb{R} \times (1, \infty)$. -/
def IsLinearizedSublinearIVPSol (p : ℝ) (u₀ : ℝ → ℝ) (W : ℝ → ℝ → ℝ) : Prop :=
  IsParabolicC21Global 1 W ∧ (∀ T > 1, IsBoundedOnSlab 1 T W) ∧
    (∀ x, W x 1 = excessInitialProfile p u₀ x) ∧
    ∀ x, ∀ t > 1, deriv (W x) t = deriv (deriv (fun y ↦ W y t)) x + p * ((1 - p) * t)⁻¹ * W x t

theorem isLinearizedSublinearIVPSol_def (p : ℝ) (u₀ : ℝ → ℝ) (W : ℝ → ℝ → ℝ) :
    IsLinearizedSublinearIVPSol p u₀ W =
      (IsParabolicC21Global 1 W ∧ (∀ T > 1, IsBoundedOnSlab 1 T W) ∧
        (∀ x, W x 1 = excessInitialProfile p u₀ x) ∧
        ∀ x, ∀ t > 1,
          deriv (W x) t = deriv (deriv (fun y ↦ W y t)) x + p * ((1 - p) * t)⁻¹ * W x t) := by rfl

@[simp, grind =]
theorem isLinearizedSublinearIVPSol_iff {p : ℝ} {u₀ : ℝ → ℝ} {W : ℝ → ℝ → ℝ} :
    IsLinearizedSublinearIVPSol p u₀ W ↔
      IsParabolicC21Global 1 W ∧ (∀ T > 1, IsBoundedOnSlab 1 T W) ∧
        (∀ x, W x 1 = excessInitialProfile p u₀ x) ∧
        ∀ x, ∀ t > 1,
          deriv (W x) t = deriv (deriv (fun y ↦ W y t)) x + p * ((1 - p) * t)⁻¹ * W x t :=
  by rfl

private lemma hasDerivAt_linearizedSublinearSol_aux {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (linearizedSublinearSol p u₀ x)
      (deriv (deriv (fun y ↦ linearizedSublinearSol p u₀ y t)) x +
        p * ((1 - p) * t)⁻¹ * linearizedSublinearSol p u₀ x t) t := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hsub : 0 < t - 1 := sub_pos.mpr ht
  set g : ℝ → ℝ := excessInitialProfile p u₀
  have hnorm : ∀ y, ‖g y‖ ≤ supNorm g := fun y ↦ by
    simpa [Real.norm_eq_abs] using abs_excessInitialProfile_le_supNorm hp₁ hu₀ y
  have hd_pow : HasDerivAt (fun s : ℝ ↦ s ^ (p / (1 - p)))
      (p * ((1 - p) * t)⁻¹ * t ^ (p / (1 - p))) t := by
    refine ((hasDerivAt_id t).rpow_const (p := p / (1 - p)) (Or.inl ht_pos.ne')).congr_deriv ?_
    rw [id, Real.rpow_sub_one ht_pos.ne']
    field_simp [h1p.ne', ht_pos.ne']
  have hd_pot : HasDerivAt (fun s : ℝ ↦ TauCeti.heatCauchyPotential g (s - 1) x)
      (deriv (deriv (TauCeti.heatCauchyPotential g (t - 1))) x) t := by
    have hd0 := TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le (E := ℝ) (F := ℝ)
      (ae_of_all _ hnorm) hsub x
    rw [laplacian_eq_deriv_deriv_real_shift] at hd0
    exact (hd0.scomp t ((hasDerivAt_id t).sub_const 1)).congr_deriv (one_smul ℝ _)
  have hd_prod := hd_pow.mul hd_pot
  have hev : (fun s : ℝ ↦ s ^ (p / (1 - p)) * TauCeti.heatCauchyPotential g (s - 1) x) =ᶠ[𝓝 t]
      linearizedSublinearSol p u₀ x := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 1 < s)
    exact (linearizedSublinearSol_eq_mul_heatCauchyPotential x hs.le).symm
  have hslice : (fun y ↦ linearizedSublinearSol p u₀ y t) =
      fun y ↦ t ^ (p / (1 - p)) * TauCeti.heatCauchyPotential g (t - 1) y :=
    funext fun y ↦ linearizedSublinearSol_eq_mul_heatCauchyPotential y ht.le
  have hd_xx : deriv (deriv (fun y ↦ linearizedSublinearSol p u₀ y t)) x =
      t ^ (p / (1 - p)) * deriv (deriv (TauCeti.heatCauchyPotential g (t - 1))) x := by
    rw [hslice]; simp [deriv_const_mul_field]
  refine (hd_prod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [hd_xx, linearizedSublinearSol_eq_mul_heatCauchyPotential x ht.le]
  ring

/-- For $p < 1$, $u_0 \in K^+(\mathbb{R})$, and $t > 1$, `linearizedSublinearSol p u₀` satisfies
the linearized PDE $\mathcal{W}_t = \mathcal{W}_{xx} + p ((1 - p) t)^{-1} \mathcal{W}$. -/
theorem deriv_time_linearizedSublinearSol {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 1 < t) :
    deriv (linearizedSublinearSol p u₀ x) t =
      deriv (deriv (fun y ↦ linearizedSublinearSol p u₀ y t)) x +
        p * ((1 - p) * t)⁻¹ * linearizedSublinearSol p u₀ x t :=
  (hasDerivAt_linearizedSublinearSol_aux hp₁ hu₀ x ht).deriv

/-- Classical parabolic regularity
$\mathcal{W} \in C(\mathbb{R} \times [1, \infty)) \cap C^{2,1}(\mathbb{R} \times (1, \infty))$
for $p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem isParabolicC21Global_linearizedSublinearSol {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) :
    IsParabolicC21Global 1 (linearizedSublinearSol p u₀) := by
  set g : ℝ → ℝ := excessInitialProfile p u₀
  obtain ⟨hU_reg, -⟩ := isParabolicC21Global_heatCauchyPotential
    (contDiff_excessInitialProfile hp₁ hu₀).continuous
    (abs_excessInitialProfile_le_supNorm hp₁ hu₀)
  have hpow_cont_Ici : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 ^ (p / (1 - p)))
      (Set.univ ×ˢ Set.Ici 1) :=
    continuousOn_snd.rpow_const fun q hq ↦ Or.inl (zero_lt_one.trans_le hq.2).ne'
  have hpot_cont_Ici : ContinuousOn
      (fun q : ℝ × ℝ ↦ TauCeti.heatCauchyPotential g (q.2 - 1) q.1)
      (Set.univ ×ˢ Set.Ici 1) :=
    hU_reg.continuousOn.comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
      fun q hq ↦ ⟨trivial, sub_nonneg.mpr hq.2⟩
  have hcont : ContinuousOn (Function.uncurry (linearizedSublinearSol p u₀))
      (Set.univ ×ˢ Set.Ici 1) :=
    (hpow_cont_Ici.mul hpot_cont_Ici).congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦
      linearizedSublinearSol_eq_mul_heatCauchyPotential x ht
  have hx : ∀ t > 1, ContDiff ℝ 2 (fun y ↦ linearizedSublinearSol p u₀ y t) := fun t ht ↦ by
    have hslice : (fun y ↦ linearizedSublinearSol p u₀ y t) =
        fun y ↦ t ^ (p / (1 - p)) * TauCeti.heatCauchyPotential g (t - 1) y :=
      funext fun y ↦ linearizedSublinearSol_eq_mul_heatCauchyPotential y ht.le
    rw [hslice]
    exact contDiff_const.mul (hU_reg.contDiff_space (sub_pos.mpr ht))
  have huxx : ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (deriv (fun y ↦ linearizedSublinearSol p u₀ y q.2)) q.1)
      (Set.univ ×ˢ Set.Ioi 1) := by
    have hpot_uxx : ContinuousOn
        (fun q : ℝ × ℝ ↦ deriv (deriv (TauCeti.heatCauchyPotential g (q.2 - 1))) q.1)
        (Set.univ ×ˢ Set.Ioi 1) :=
      hU_reg.continuousOn_uxx.comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun q hq ↦ ⟨trivial, sub_pos.mpr hq.2⟩
    refine ((hpow_cont_Ici.mono (prod_mono le_rfl Ioi_subset_Ici_self)).mul hpot_uxx).congr ?_
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have hslice : (fun y ↦ linearizedSublinearSol p u₀ y t) =
        fun y ↦ t ^ (p / (1 - p)) * TauCeti.heatCauchyPotential g (t - 1) y :=
      funext fun y ↦ linearizedSublinearSol_eq_mul_heatCauchyPotential y ht.le
    dsimp only; rw [hslice]; simp [deriv_const_mul_field]
  have hut : ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (linearizedSublinearSol p u₀ q.1) q.2)
      (Set.univ ×ˢ Set.Ioi 1) := by
    have hinv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ p * ((1 - p) * q.2)⁻¹)
        (Set.univ ×ˢ Set.Ioi 1) :=
      continuousOn_const.mul <| (continuousOn_const.mul continuousOn_snd).inv₀ fun q hq ↦
        mul_ne_zero (sub_pos.mpr hp₁).ne' (zero_lt_one.trans hq.2).ne'
    refine (huxx.add (hinv_cont.mul (hcont.mono (prod_mono le_rfl Ioi_subset_Ici_self)))).congr ?_
    rintro ⟨x, t⟩ ⟨_, ht⟩
    exact deriv_time_linearizedSublinearSol hp₁ hu₀ x ht
  exact IsParabolicC21Global.of_uxx_ut hcont hx
    (fun x t ht ↦ (hasDerivAt_linearizedSublinearSol_aux hp₁ hu₀ x ht).differentiableAt)
    huxx hut

/-- Strict positivity $\mathcal{W}(x, t; p, u_0) > 0$ for all $x \in \mathbb{R}$ and $t \ge 1$ when
$p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem linearizedSublinearSol_pos {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    0 < linearizedSublinearSol p u₀ x t := by
  rcases ht.eq_or_lt with rfl | ht_gt
  · simp [excessInitialProfile_pos hp₁ hu₀ x]
  · rw [linearizedSublinearSol_eq_mul_heatCauchyPotential x ht]
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht_gt) _)
      (heatCauchyPotential_pos_of_continuous_of_exists_pos
        (contDiff_excessInitialProfile hp₁ hu₀).continuous
        (abs_excessInitialProfile_le_supNorm hp₁ hu₀)
        (fun y ↦ (excessInitialProfile_pos hp₁ hu₀ y).le)
        ⟨0, excessInitialProfile_pos hp₁ hu₀ 0⟩ (sub_pos.mpr ht_gt) x)

/-- Nonnegativity $\mathcal{W}(x, t; p, u_0) \ge 0$ for all $x \in \mathbb{R}$ and $t \ge 1$ when
$p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem linearizedSublinearSol_nonneg {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ linearizedSublinearSol p u₀ x t :=
  (linearizedSublinearSol_pos hp₁ hu₀ x ht).le

/-- Pointwise maximum-principle upper bound
$\mathcal{W}(x, t; p, u_0) \le t^{p / (1 - p)} \|\mathcal{E}(\cdot; p, u_0)\|_\infty$ for $t \ge 1$,
$p < 1$, and $u_0 \in K^+(\mathbb{R})$. -/
theorem linearizedSublinearSol_le_mul_supNorm {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    linearizedSublinearSol p u₀ x t ≤
      t ^ (p / (1 - p)) * supNorm (excessInitialProfile p u₀) := by
  rw [linearizedSublinearSol_eq_mul_heatCauchyPotential x ht]
  have hnorm : ∀ y, ‖excessInitialProfile p u₀ y‖ ≤ supNorm (excessInitialProfile p u₀) :=
    fun y ↦ by simpa [Real.norm_eq_abs] using abs_excessInitialProfile_le_supNorm hp₁ hu₀ y
  have hpot : TauCeti.heatCauchyPotential (excessInitialProfile p u₀) (t - 1) x ≤
      supNorm (excessInitialProfile p u₀) :=
    (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le hnorm (t - 1) x)
  exact mul_le_mul_of_nonneg_left hpot (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _).le

/-- For $0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$, `linearizedSublinearSol p u₀` solves
`[IVP W]`. -/
theorem isLinearizedSublinearIVPSol_linearizedSublinearSol {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    IsLinearizedSublinearIVPSol p u₀ (linearizedSublinearSol p u₀) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  refine ⟨isParabolicC21Global_linearizedSublinearSol hp₁ hu₀, fun T _ ↦ ?_,
    linearizedSublinearSol_one p u₀, fun x t ht ↦ deriv_time_linearizedSublinearSol hp₁ hu₀ x ht⟩
  rw [isBoundedOnSlab_def]
  refine ⟨T ^ (p / (1 - p)) * supNorm (excessInitialProfile p u₀), fun x t ht ↦ ?_⟩
  rw [abs_of_nonneg (linearizedSublinearSol_nonneg hp₁ hu₀ x ht.1)]
  exact (linearizedSublinearSol_le_mul_supNorm hp₁ hu₀ x ht.1).trans
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (zero_le_one.trans ht.1) ht.2 (div_nonneg hp₀.le h1p.le))
      (supNorm_nonneg _))

private lemma le_of_isLinearizedSublinearIVPSol {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} {W₁ W₂ : ℝ → ℝ → ℝ}
    (hW₁ : IsLinearizedSublinearIVPSol p u₀ W₁) (hW₂ : IsLinearizedSublinearIVPSol p u₀ W₂)
    (x : ℝ) {t : ℝ} (ht : 1 ≤ t) : W₁ x t ≤ W₂ x t := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  set T : ℝ := t + 1
  have hT : 1 < T := by linarith
  set D : ℝ → ℝ → ℝ := fun y s ↦ W₁ y s - W₂ y s
  set q : ℝ := -(p / (1 - p))
  have hq_nonpos : q ≤ 0 := neg_nonpos.mpr (div_nonneg hp₀.le h1p.le)
  set v : ℝ → ℝ → ℝ := fun y s ↦ s ^ q * D y s
  have hD_reg : IsParabolicC21Global 1 D := hW₁.1.sub hW₂.1
  have hD_slab : IsParabolicC21Slab 1 T D := hD_reg.toSlab T
  have hD_bdd : IsBoundedOnSlab 1 T D := (hW₁.2.1 T hT).sub (hW₂.2.1 T hT)
  rw [isBoundedOnSlab_def] at hD_bdd
  obtain ⟨MD, hMD⟩ := hD_bdd
  have hv_cont : ContinuousOn (Function.uncurry v) (parabolicSlabClosed 1 T) :=
    (continuousOn_snd.rpow_const fun r hr ↦
      Or.inl (zero_lt_one.trans_le (mem_parabolicSlabClosed.mp hr).1).ne').mul hD_slab.continuousOn
  have hv_bdd : ∃ M : ℝ, ∀ y, ∀ s ∈ Set.Icc 1 T, v y s ≤ M := by
    refine ⟨max MD 0, fun y s hs ↦ ?_⟩
    have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
    have hpow_le : s ^ q ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hs.1 hq_nonpos
    calc
      v y s ≤ |v y s| := le_abs_self _
      _ = s ^ q * |D y s| := by rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos q)]
      _ ≤ 1 * max MD 0 :=
        mul_le_mul hpow_le ((hMD y s hs).trans (le_max_left _ _)) (abs_nonneg _) zero_le_one
      _ = max MD 0 := one_mul _
  have hle := le_zero_of_sub_heat_le_zero_slab hT hv_cont hv_bdd
    (fun s hs y ↦ (contDiff_const.mul (hD_reg.contDiff_space hs.1)).contDiffAt)
    (fun s hs y ↦ (differentiableAt_id.rpow_const
      (Or.inl (zero_lt_one.trans hs.1).ne')).mul (hD_reg.differentiableAt_time y hs.1))
    (fun y s hs ↦ by
      have hs_pos : 0 < s := zero_lt_one.trans hs.1
      have hd_pow : HasDerivAt (fun r : ℝ ↦ r ^ q) (-p * ((1 - p) * s)⁻¹ * s ^ q) s := by
        refine ((hasDerivAt_id s).rpow_const (p := q) (Or.inl hs_pos.ne')).congr_deriv ?_
        rw [id, Real.rpow_sub_one hs_pos.ne']; dsimp only [q]; field_simp [h1p.ne', hs_pos.ne']
      have hd_D : HasDerivAt (D y) (deriv (W₁ y) s - deriv (W₂ y) s) s :=
        (hW₁.1.differentiableAt_time y hs.1).hasDerivAt.sub
          (hW₂.1.differentiableAt_time y hs.1).hasDerivAt
      have hd_v : deriv (v y) s =
          -p * ((1 - p) * s)⁻¹ * s ^ q * D y s + s ^ q * (deriv (W₁ y) s - deriv (W₂ y) s) :=
        (hd_pow.mul hd_D).deriv
      have hd_Dx : deriv (fun z ↦ D z s) =
          fun z ↦ deriv (fun r ↦ W₁ r s) z - deriv (fun r ↦ W₂ r s) z :=
        funext fun z ↦ deriv_sub ((hW₁.1.contDiff_space hs.1).differentiable (by norm_num) z)
          ((hW₂.1.contDiff_space hs.1).differentiable (by norm_num) z)
      have hd_Dxx : deriv (deriv (fun z ↦ D z s)) y =
          deriv (deriv (fun z ↦ W₁ z s)) y - deriv (deriv (fun z ↦ W₂ z s)) y := by
        rw [hd_Dx]
        exact deriv_sub ((hW₁.1.contDiff_space hs.1).differentiable_deriv_two y)
          ((hW₂.1.contDiff_space hs.1).differentiable_deriv_two y)
      have hd_vxx : deriv (deriv (fun z ↦ v z s)) y = s ^ q * deriv (deriv (fun z ↦ D z s)) y := by
        dsimp only [v]; simp [deriv_const_mul_field]
      rw [hd_v, hd_vxx, hd_Dxx, hW₁.2.2.2 y s hs.1, hW₂.2.2.2 y s hs.1]
      dsimp only [D]
      linarith [show -p * ((1 - p) * s)⁻¹ * s ^ q * (W₁ y s - W₂ y s) +
        s ^ q * (p * ((1 - p) * s)⁻¹ * W₁ y s - p * ((1 - p) * s)⁻¹ * W₂ y s) = 0 by ring])
    (fun y ↦ by simp [v, D, hW₁.2.2.1 y, hW₂.2.2.1 y])
    x t ⟨ht, by linarith⟩
  have ht_pow_pos : 0 < t ^ q := Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) q
  linarith [nonpos_of_mul_nonpos_right hle ht_pow_pos]

/-- Uniqueness for `[IVP W]`: any classical global solution $W$ to `[IVP W]` on
$\mathbb{R} \times [1, \infty)$ with $0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$ agrees with
`linearizedSublinearSol p u₀`. -/
theorem eq_linearizedSublinearSol_of_isLinearizedSublinearIVPSol {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) {W : ℝ → ℝ → ℝ}
    (hW : IsLinearizedSublinearIVPSol p u₀ W) (x : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    W x t = linearizedSublinearSol p u₀ x t :=
  le_antisymm
    (le_of_isLinearizedSublinearIVPSol hp₀ hp₁ hW
      (isLinearizedSublinearIVPSol_linearizedSublinearSol hp₀ hp₁ hu₀) x ht)
    (le_of_isLinearizedSublinearIVPSol hp₀ hp₁
      (isLinearizedSublinearIVPSol_linearizedSublinearSol hp₀ hp₁ hu₀) hW x ht)

/-- Strict positivity of the Gaussian convolution integral of `excessInitialProfile p u₀` for
$p < 1$, $u_0 \in K^+(\mathbb{R})$, and $t > 1$. -/
theorem integral_excessInitialProfile_mul_exp_pos {p : ℝ} (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 1 < t) :
    0 < ∫ s, excessInitialProfile p u₀ s * Real.exp (-(s - x) ^ 2 / (4 * (t - 1))) := by
  have hpos := linearizedSublinearSol_pos hp₁ hu₀ x ht.le
  rw [linearizedSublinearSol_of_gt_one ht] at hpos
  have hpref : 0 < t ^ (p / (1 - p)) / (2 * √(Real.pi * (t - 1))) :=
    div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _)
      (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (sub_pos.mpr ht))))
  exact (mul_pos_iff_of_pos_left hpref).mp hpos

/-- Upper bound $\int_{-\infty}^\infty \mathcal{E}(s; p, u_0)
\exp\left(-\frac{(s - x)^2}{4(t - 1)}\right)\,ds \le I(p, u_0)$ for $0 < p < 1$,
$u_0 \in K^+(\mathbb{R})$, and $t > 1$. -/
theorem integral_excessInitialProfile_mul_exp_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 1 < t) :
    (∫ s, excessInitialProfile p u₀ s * Real.exp (-(s - x) ^ 2 / (4 * (t - 1)))) ≤
      excessIntegral p u₀ := by
  have hint := integrable_excessInitialProfile hp₀ hp₁ hu₀
  have hsub : 0 < t - 1 := sub_pos.mpr ht
  have hexp_le : ∀ s : ℝ, Real.exp (-(s - x) ^ 2 / (4 * (t - 1))) ≤ 1 := fun s ↦
    Real.exp_le_one_iff.mpr <|
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hint_prod : Integrable
      (fun s ↦ excessInitialProfile p u₀ s * Real.exp (-(s - x) ^ 2 / (4 * (t - 1)))) volume := by
    refine hint.mono'
      (((contDiff_excessInitialProfile hp₁ hu₀).continuous.mul (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (excessInitialProfile_pos hp₁ hu₀ s),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (excessInitialProfile_pos hp₁ hu₀ s).le (hexp_le s)
  rw [excessIntegral_def]
  exact integral_mono hint_prod hint fun s ↦
    mul_le_of_le_one_right (excessInitialProfile_pos hp₁ hu₀ s).le (hexp_le s)

/-- Pointwise algebraic-dispersive upper bound on $\mathcal{W}(x, t; p, u_0)$ for $0 < p < 1$,
$u_0 \in K^+(\mathbb{R})$, and $t > 1$:
$$\mathcal{W}(x, t; p, u_0) \le \min\left(t^{\frac{p}{1 - p}} \|\mathcal{E}(\cdot; p, u_0)\|_\infty,
  \frac{t^{\frac{p}{1 - p}}}{2\sqrt{\pi(t - 1)}} I(p, u_0)\right).$$ -/
theorem linearizedSublinearSol_le_min {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 1 < t) :
    linearizedSublinearSol p u₀ x t ≤
      min (t ^ (p / (1 - p)) * supNorm (excessInitialProfile p u₀))
        ((t ^ (p / (1 - p)) / (2 * √(Real.pi * (t - 1)))) * excessIntegral p u₀) := by
  refine le_min (linearizedSublinearSol_le_mul_supNorm hp₁ hu₀ x ht.le) ?_
  rw [linearizedSublinearSol_of_gt_one ht]
  have hsub : 0 < t - 1 := sub_pos.mpr ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  exact mul_le_mul_of_nonneg_left (integral_excessInitialProfile_mul_exp_le hp₀ hp₁ hu₀ x ht)
    (by positivity)

/-- Uniform $L^\infty$ bound on $\mathcal{W}(\cdot, t; p, u_0)$ for $0 < p < 1$,
$u_0 \in K^+(\mathbb{R})$, and $t > 1$:
$$\|\mathcal{W}(\cdot, t; p, u_0)\|_\infty \le \min\left(
  t^{\frac{p}{1 - p}} \|\mathcal{E}(\cdot; p, u_0)\|_\infty,
  \frac{t^{\frac{p}{1 - p}}}{2\sqrt{\pi(t - 1)}} I(p, u_0)\right).$$ -/
theorem supNorm_linearizedSublinearSol_le_min {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) {t : ℝ} (ht : 1 < t) :
    supNorm (fun x ↦ linearizedSublinearSol p u₀ x t) ≤
      min (t ^ (p / (1 - p)) * supNorm (excessInitialProfile p u₀))
        ((t ^ (p / (1 - p)) / (2 * √(Real.pi * (t - 1)))) * excessIntegral p u₀) := by
  rw [supNorm_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [abs_of_pos (linearizedSublinearSol_pos hp₁ hu₀ x ht.le)]
  exact linearizedSublinearSol_le_min hp₀ hp₁ hu₀ x ht

end Papers.arxiv_2411_07437

end
