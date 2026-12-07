module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import Papers.arxiv_2507_21227.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# FLRW Background Cosmology and Rigid Elastic Rod Energy-Momentum Tensor

Formalizes Sections 1 and 2 of Simão Correia, José Natário, and Jorge Drumond Silva,
*"Elastic rigid rod in an expanding universe"*, `arXiv:2507.21227v1`, using standard Lean axioms:

1. **FLRW background cosmology (Section 1)**: Friedmann equations `\eqref{Friedmann}`,
   constancy of `ρ a³`, nonnegativity `Λ ≥ 0`, monotonicity of Gauss curvature `K = ä / a`,
   asymptotic limit `K(t) → Λ / 3`, and concrete de Sitter and Einstein–de Sitter witnesses.
2. **Rigid elastic rod energy-momentum tensor (Section 2)**: energy density `μ = (μ₀/2)(n² + 1)`,
   pressure `p = (μ₀/2)(n² - 1)`, equation of state `dp/dμ = 1` (`μ - p = μ₀`), 2D Lorentzian
   orthogonal decomposition yielding `\eqref{eq:energymomentumtensor}`, and covariant divergence
   `div_g T = μ₀ (□_g λ) dλ` giving `div_g T = 0 ↔ □_g λ = 0`.

## Main declarations

- `Papers.«arxiv-2507.21227».IsFLRWScaleFactor`, `flrwCurvature`, `flrw_density_const`,
  `flrw_cosmological_const_nonneg`, `flrw_curvature_monotone`, `flrw_curvature_deriv_nonneg`,
  `flrw_curvature_tendsto`, `deSitterScaleFactor`, `einsteinDeSitterScaleFactor`.
- `Papers.«arxiv-2507.21227».rodEnergyDensity`, `rodPressure`, `perfectFluidEMT`,
  `rodScalarEMTBilin`, `lorentzian2_ortho_decomp`, `perfectFluidEMT_eq_rodScalarEMTBilin`,
  `divBilin_rodScalarEMTBilin`, `divBilin_rodScalarEMTBilin_eq_zero_iff`.

## Source correspondence

- `Expanding_rod.tex`, Section 1 (`\label{section1}`): lines 126–150 (`\eqref{Friedmann}`).
- `Expanding_rod.tex`, Section 2 (`\label{section2}`): lines 156–199.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Bundle CovariantDerivative Filter Function LinearMap.BilinForm Manifold
open Set TauCeti.Manifold Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Section 1: FLRW Universes and Friedmann Equations -/

/-- An expanding FLRW cosmological scale factor `a(t)` and dust density `ρ(t)` on `(0, ∞)` with
cosmological constant `Λ`, satisfying `\eqref{Friedmann}` and the hypotheses of Section 1. -/
structure IsFLRWScaleFactor (a ρ : ℝ → ℝ) (Λ : ℝ) : Prop where
  /-- `a` is `C^2` on `(0, ∞)`. -/
  contDiffOn_a : ContDiffOn ℝ 2 a (Set.Ioi 0)
  /-- `ρ` is `C^1` on `(0, ∞)`. -/
  contDiffOn_rho : ContDiffOn ℝ 1 ρ (Set.Ioi 0)
  /-- Positivity `a(t) > 0` on `(0, ∞)`. -/
  a_pos : ∀ t > 0, 0 < a t
  /-- Nonnegative dust energy density `ρ(t) ≥ 0` on `(0, ∞)`. -/
  rho_nonneg : ∀ t > 0, 0 ≤ ρ t
  /-- Expanding universe: `a` is strictly increasing on `(0, ∞)`. -/
  strictMonoOn_a : StrictMonoOn a (Set.Ioi 0)
  /-- Unboundedness of `a` as `t → ∞`. -/
  unbounded_a : ∀ M : ℝ, ∃ t > 0, M < a t
  /-- Friedmann acceleration equation `ä / a = -4πρ / 3 + Λ / 3`. -/
  friedmann_accel : ∀ t > 0, deriv (deriv a) t / a t = -(4 * Real.pi * ρ t) / 3 + Λ / 3
  /-- Dust conservation `d/dt (ρ a³) = 0`. -/
  friedmann_mass : ∀ t > 0, deriv (fun s ↦ ρ s * a s ^ 3) t = 0

/-- Gauss curvature `K(t) = ä(t) / a(t)` of the totally geodesic 2D FLRW spacetime slice. -/
def flrwCurvature (a : ℝ → ℝ) (t : ℝ) : ℝ := deriv (deriv a) t / a t

theorem flrwCurvature_def (a : ℝ → ℝ) (t : ℝ) :
    flrwCurvature a t = deriv (deriv a) t / a t := by rfl

@[simp] theorem flrwCurvature_apply (a : ℝ → ℝ) (t : ℝ) :
    flrwCurvature a t = deriv (deriv a) t / a t := by rfl

private lemma IsFLRWScaleFactor.differentiableAt_a {a ρ : ℝ → ℝ} {Λ : ℝ}
    (h : IsFLRWScaleFactor a ρ Λ) {t : ℝ} (ht : t ∈ Set.Ioi 0) : DifferentiableAt ℝ a t :=
  (h.contDiffOn_a.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by norm_num)

private lemma IsFLRWScaleFactor.differentiableAt_deriv_a {a ρ : ℝ → ℝ} {Λ : ℝ}
    (h : IsFLRWScaleFactor a ρ Λ) {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    DifferentiableAt ℝ (deriv a) t :=
  ((h.contDiffOn_a.deriv_of_isOpen isOpen_Ioi (m := (1 : ℕ∞ω)) (by norm_num)).contDiffAt
    (isOpen_Ioi.mem_nhds ht)).differentiableAt (by norm_num)

private lemma IsFLRWScaleFactor.differentiableAt_rho {a ρ : ℝ → ℝ} {Λ : ℝ}
    (h : IsFLRWScaleFactor a ρ Λ) {t : ℝ} (ht : t ∈ Set.Ioi 0) : DifferentiableAt ℝ ρ t :=
  (h.contDiffOn_rho.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by norm_num)

/-- Conservation of dust mass: `ρ(t) a(t)³ = c` is a nonnegative constant on `(0, ∞)`. -/
theorem flrw_density_const {a ρ : ℝ → ℝ} {Λ : ℝ} (h : IsFLRWScaleFactor a ρ Λ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t > 0, ρ t * a t ^ 3 = c := by
  refine ⟨ρ 1 * a 1 ^ 3,
    mul_nonneg (h.rho_nonneg 1 one_pos) (pow_nonneg (h.a_pos 1 one_pos).le 3), fun t ht ↦ ?_⟩
  have hf : DifferentiableOn ℝ (fun s ↦ ρ s * a s ^ 3) (Set.Ioi 0) := fun s hs ↦
    ((h.differentiableAt_rho hs).mul ((h.differentiableAt_a hs).pow 3)).differentiableWithinAt
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hf
    (fun s hs ↦ h.friedmann_mass s hs) ht (Set.mem_Ioi.mpr one_pos)

/-- For an expanding, unbounded FLRW universe with `ρ ≥ 0`, `Λ ≥ 0`. -/
theorem flrw_cosmological_const_nonneg {a ρ : ℝ → ℝ} {Λ : ℝ} (h : IsFLRWScaleFactor a ρ Λ) :
    0 ≤ Λ := by
  by_contra! hΛ
  let c₀ : ℝ := (Λ / 3) * a 1
  have hc₀ : c₀ < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hΛ (by norm_num)) (h.a_pos 1 one_pos)
  have hbound : ∀ t ≥ (1 : ℝ), deriv (deriv a) t ≤ c₀ := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have hmul : deriv (deriv a) t = (-(4 * Real.pi * ρ t) / 3 + Λ / 3) * a t := by
      rw [← h.friedmann_accel t ht0, div_mul_cancel₀ _ (h.a_pos t ht0).ne']
    have hpi : 0 ≤ 4 * Real.pi * ρ t / 3 := by
      have := Real.pi_pos; have := h.rho_nonneg t ht0; positivity
    calc deriv (deriv a) t = (-(4 * Real.pi * ρ t) / 3 + Λ / 3) * a t := hmul
      _ ≤ (Λ / 3) * a t := mul_le_mul_of_nonneg_right (by linarith) (h.a_pos t ht0).le
      _ ≤ (Λ / 3) * a 1 := mul_le_mul_of_nonpos_left
          (h.strictMonoOn_a.monotoneOn one_pos ht0 ht) (by linarith)
  let t₁ : ℝ := max 1 (1 + (deriv a 1 + 1) / (-c₀))
  have ht₁_ge : 1 ≤ t₁ := le_max_left _ _
  have hslope_le : deriv a 1 + c₀ * (t₁ - 1) ≤ -1 := by
    have h1 : 1 + (deriv a 1 + 1) / (-c₀) ≤ t₁ := le_max_right 1 _
    have h1' : (deriv a 1 + 1) / (-c₀) ≤ t₁ - 1 := by linarith
    have h2 := (div_le_iff₀ (neg_pos.mpr hc₀)).mp h1'
    linarith [show deriv a 1 + c₀ * (t₁ - 1) = deriv a 1 - (t₁ - 1) * (-c₀) by ring]
  have hda_diff : DifferentiableOn ℝ (deriv a) (Set.Ici 1) := fun s hs ↦
    (h.differentiableAt_deriv_a (lt_of_lt_of_le one_pos hs)).differentiableWithinAt
  have hda_neg : ∀ s ∈ Set.Icc t₁ (t₁ + 1), deriv a s ≤ 0 := fun s hs ↦ by
    have hmvt := (convex_Ici (1 : ℝ)).image_sub_le_mul_sub_of_deriv_le hda_diff.continuousOn
      (hda_diff.mono interior_subset) (fun r hr ↦ hbound r (interior_subset hr))
      1 (Set.mem_Ici.mpr le_rfl) s (le_trans ht₁_ge hs.1) (le_trans ht₁_ge hs.1)
    linarith [mul_le_mul_of_nonpos_left (by linarith [hs.1] : t₁ - 1 ≤ s - 1) hc₀.le]
  have ha_diff : DifferentiableOn ℝ a (Set.Icc t₁ (t₁ + 1)) := fun s hs ↦
    (h.differentiableAt_a (lt_of_lt_of_le one_pos (le_trans ht₁_ge hs.1))).differentiableWithinAt
  have ha_mvt := (convex_Icc t₁ (t₁ + 1)).image_sub_le_mul_sub_of_deriv_le ha_diff.continuousOn
    (ha_diff.mono interior_subset) (fun s hs ↦ hda_neg s (interior_subset hs)) t₁
    (Set.left_mem_Icc.mpr (by linarith)) (t₁ + 1) (Set.right_mem_Icc.mpr (by linarith))
    (by linarith)
  simp only [zero_mul] at ha_mvt
  linarith [h.strictMonoOn_a (lt_of_lt_of_le one_pos ht₁_ge)
    (Set.mem_Ioi.mpr (by linarith : 0 < t₁ + 1)) (by linarith : t₁ < t₁ + 1)]

/-- Expresses `flrwCurvature a t = -(4πc)/(3 a(t)³) + Λ/3` using `ρ a³ = c`. -/
theorem flrw_curvature_eq_of_density_const {a ρ : ℝ → ℝ} {Λ c : ℝ}
    (h : IsFLRWScaleFactor a ρ Λ) (hc : ∀ t > 0, ρ t * a t ^ 3 = c) {t : ℝ} (ht : 0 < t) :
    flrwCurvature a t = -(4 * Real.pi * c) / (3 * a t ^ 3) + Λ / 3 := by
  have hrho : ρ t = c / a t ^ 3 := eq_div_of_mul_eq (pow_ne_zero 3 (h.a_pos t ht).ne') (hc t ht)
  rw [flrwCurvature_apply, h.friedmann_accel t ht, hrho]; field_simp

/-- Under the Section 1 hypotheses, `K(t) = ä(t) / a(t)` is nondecreasing on `(0, ∞)`. -/
theorem flrw_curvature_monotone {a ρ : ℝ → ℝ} {Λ : ℝ} (h : IsFLRWScaleFactor a ρ Λ) :
    MonotoneOn (flrwCurvature a) (Set.Ioi 0) := by
  obtain ⟨c, hc0, hc⟩ := flrw_density_const h
  intro t₁ ht₁ t₂ ht₂ hle
  rw [flrw_curvature_eq_of_density_const h hc ht₁, flrw_curvature_eq_of_density_const h hc ht₂]
  have ha1 : 0 < a t₁ := h.a_pos t₁ ht₁
  have hale : a t₁ ≤ a t₂ := h.strictMonoOn_a.monotoneOn ht₁ ht₂ hle
  have hinv : (3 * a t₂ ^ 3)⁻¹ ≤ (3 * a t₁ ^ 3)⁻¹ := by gcongr
  have hcoeff : 0 ≤ 4 * Real.pi * c := by have := Real.pi_pos; positivity
  have hmul := mul_le_mul_of_nonneg_left hinv hcoeff
  simp only [div_eq_mul_inv, neg_mul] at *; linarith

/-- Nonnegativity of `deriv (flrwCurvature a) t` for `t > 0` under the Section 1 hypotheses. -/
theorem flrw_curvature_deriv_nonneg {a ρ : ℝ → ℝ} {Λ : ℝ} (h : IsFLRWScaleFactor a ρ Λ)
    {t : ℝ} (ht : 0 < t) : 0 ≤ deriv (flrwCurvature a) t := by
  obtain ⟨c, _, hc⟩ := flrw_density_const h
  let g : ℝ → ℝ := fun s ↦ -(4 * Real.pi * c) / (3 * a s ^ 3) + Λ / 3
  have hev : flrwCurvature a =ᶠ[𝓝 t] g := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact flrw_curvature_eq_of_density_const h hc hs
  have hmono : MonotoneOn g (Set.Ioi 0) := fun s₁ hs₁ s₂ hs₂ hle ↦ by
    have hK := flrw_curvature_monotone h hs₁ hs₂ hle
    rwa [flrw_curvature_eq_of_density_const h hc hs₁,
      flrw_curvature_eq_of_density_const h hc hs₂] at hK
  have h3a : 3 * a t ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 (h.a_pos t ht).ne')
  have hgd : DifferentiableAt ℝ g t :=
    (((differentiableAt_const _).div ((differentiableAt_const (3 : ℝ)).mul
      ((h.differentiableAt_a ht).pow 3)) h3a)).add (differentiableAt_const _)
  have hslope : Tendsto (slope g t) (𝓝[>] t) (𝓝 (deriv g t)) :=
    (hasDerivAt_iff_tendsto_slope.mp hgd.hasDerivAt).mono_left (nhdsGT_le_nhdsNE t)
  have hnonneg : ∀ᶠ y in 𝓝[>] t, 0 ≤ slope g t y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono ht (lt_trans ht hy) hy.le)) (sub_pos.mpr hy).le
  rw [hev.deriv_eq]; exact le_of_tendsto_of_tendsto tendsto_const_nhds hslope hnonneg

/-- For an expanding, unbounded FLRW universe, `lim_{t → ∞} K(t) = Λ / 3`. -/
theorem flrw_curvature_tendsto {a ρ : ℝ → ℝ} {Λ : ℝ} (h : IsFLRWScaleFactor a ρ Λ) :
    Tendsto (flrwCurvature a) atTop (𝓝 (Λ / 3)) := by
  obtain ⟨c, _, hc⟩ := flrw_density_const h
  have ha_top : Tendsto a atTop atTop := Filter.tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨t₀, ht₀, hM⟩ := h.unbounded_a M
    exact ⟨t₀, fun t ht ↦
      hM.le.trans (h.strictMonoOn_a.monotoneOn ht₀ (lt_of_lt_of_le ht₀ ht) ht)⟩
  have hden_top : Tendsto (fun t ↦ 3 * a t ^ 3) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp ha_top).const_mul_atTop (by norm_num)
  have hlim : Tendsto (fun t ↦ -(4 * Real.pi * c) / (3 * a t ^ 3) + Λ / 3) atTop (𝓝 (Λ / 3)) := by
    simpa using (tendsto_const_nhds.div_atTop hden_top).add tendsto_const_nhds
  exact hlim.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact
    (flrw_curvature_eq_of_density_const h hc ht).symm)

/-- **De Sitter witness**: `a(t) = e^{Ht}`, `ρ ≡ 0`, `Λ = 3 H² > 0` (`H > 0`), showing joint
satisfiability of `IsFLRWScaleFactor` with `Λ > 0` and constant curvature `K ≡ H² > 0`. -/
theorem deSitterScaleFactor (H : ℝ) (hH : 0 < H) :
    IsFLRWScaleFactor (fun t ↦ Real.exp (H * t)) (fun _ ↦ 0) (3 * H ^ 2) where
  contDiffOn_a := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  contDiffOn_rho := contDiffOn_const
  a_pos t _ := Real.exp_pos (H * t)
  rho_nonneg _ _ := le_rfl
  strictMonoOn_a _ _ _ _ hlt := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hH)
  unbounded_a M := by
    refine ⟨max M 1 / H, div_pos (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hH, ?_⟩
    rw [mul_div_cancel₀ _ hH.ne']
    linarith [Real.add_one_le_exp (max M 1), le_max_left M 1]
  friedmann_accel t _ := by
    have hd1 : deriv (fun s ↦ Real.exp (H * s)) = fun s ↦ H * Real.exp (H * s) := funext fun s ↦ by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul H).exp).deriv
    have hd2 : HasDerivAt (fun s ↦ H * Real.exp (H * s)) (H * (Real.exp (H * t) * H)) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).const_mul H).exp).const_mul H
    rw [hd1, hd2.deriv]
    have hexp : Real.exp (H * t) ≠ 0 := (Real.exp_pos _).ne'
    field_simp; ring
  friedmann_mass t _ := by
    simp only [zero_mul, deriv_const']

/-- Constant Gauss curvature `K(t) = H²` for the de Sitter scale factor `a(t) = e^{Ht}`. -/
theorem flrwCurvature_deSitter (H t : ℝ) :
    flrwCurvature (fun s ↦ Real.exp (H * s)) t = H ^ 2 := by
  have hd1 : deriv (fun s ↦ Real.exp (H * s)) = fun s ↦ H * Real.exp (H * s) := funext fun s ↦ by
    simpa [mul_comm] using (((hasDerivAt_id s).const_mul H).exp).deriv
  have hd2 : HasDerivAt (fun s ↦ H * Real.exp (H * s)) (H * (Real.exp (H * t) * H)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul H).exp).const_mul H
  rw [flrwCurvature_apply, hd1, hd2.deriv]
  have hexp : Real.exp (H * t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- **Einstein–de Sitter witness**: `a(t) = t^{2/3}`, `ρ(t) = 1/(6πt²) > 0`, `Λ = 0`, showing
joint satisfiability of `IsFLRWScaleFactor` with `ρ > 0`, `Λ = 0`, `K(t) = -2/(9t²) < 0`,
and `K̇(t) > 0`. -/
theorem einsteinDeSitterScaleFactor :
    IsFLRWScaleFactor (fun t ↦ t ^ ((2 : ℝ) / 3)) (fun t ↦ 1 / (6 * Real.pi * t ^ 2)) 0 where
  contDiffOn_a _ ht := (contDiffAt_id.rpow_const_of_ne (ne_of_gt ht)).contDiffWithinAt
  contDiffOn_rho t ht := by
    have hpi : 6 * Real.pi * t ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 2 (ne_of_gt ht))
    exact ((contDiffAt_const (c := (1 : ℝ))).div
      ((contDiffAt_const (c := 6 * Real.pi)).mul (contDiffAt_id.pow 2)) hpi).contDiffWithinAt
  a_pos _ ht := Real.rpow_pos_of_pos ht _
  rho_nonneg _ ht := by have := Real.pi_pos; positivity
  strictMonoOn_a _ ht₁ _ _ hlt := Real.rpow_lt_rpow ht₁.le hlt (by norm_num)
  unbounded_a M := by
    let u : ℝ := max M 0 + 1
    have hu1 : 1 ≤ u := by simp [u]
    refine ⟨u ^ 3, by positivity, ?_⟩
    have hrpow : (u ^ 3) ^ ((2 : ℝ) / 3) = u ^ 2 := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul (by positivity)]
      norm_num [Real.rpow_natCast]
    rw [hrpow]
    have hle : u ≤ u ^ 2 := by nlinarith
    linarith [le_max_left M 0]
  friedmann_accel t ht := by
    have heq : deriv (fun s : ℝ ↦ s ^ ((2 : ℝ) / 3)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ ((2 : ℝ) / 3) * s ^ ((2 : ℝ) / 3 - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs))).deriv
    have hd2 : HasDerivAt (fun s : ℝ ↦ ((2 : ℝ) / 3) * s ^ ((2 : ℝ) / 3 - 1))
        (((2 : ℝ) / 3) * (((2 : ℝ) / 3 - 1) * t ^ ((2 : ℝ) / 3 - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul ((2 : ℝ) / 3)
    rw [heq.deriv_eq, hd2.deriv]
    have hexp : t ^ ((2 : ℝ) / 3 - 1 - 1) / t ^ ((2 : ℝ) / 3) = (t ^ 2)⁻¹ := by
      rw [← Real.rpow_sub ht, show (2 : ℝ) / 3 - 1 - 1 - (2 : ℝ) / 3 = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg ht.le, Real.rpow_natCast]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc ((2 : ℝ) / 3) * (((2 : ℝ) / 3 - 1) * t ^ ((2 : ℝ) / 3 - 1 - 1)) / t ^ ((2 : ℝ) / 3)
        = ((2 : ℝ) / 3 * ((2 : ℝ) / 3 - 1)) *
            (t ^ ((2 : ℝ) / 3 - 1 - 1) / t ^ ((2 : ℝ) / 3)) := by ring
      _ = ((2 : ℝ) / 3 * ((2 : ℝ) / 3 - 1)) * (t ^ 2)⁻¹ := by rw [hexp]
      _ = -(4 * Real.pi * (1 / (6 * Real.pi * t ^ 2))) / 3 + 0 / 3 := by
        field_simp [ht.ne']; ring
  friedmann_mass t ht := by
    have heq : (fun s : ℝ ↦ 1 / (6 * Real.pi * s ^ 2) * (s ^ ((2 : ℝ) / 3)) ^ 3) =ᶠ[𝓝 t]
        fun _ ↦ 1 / (6 * Real.pi) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      have hs3 : (s ^ ((2 : ℝ) / 3)) ^ 3 = s ^ 2 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (le_of_lt hs)]
        norm_num [Real.rpow_natCast]
      rw [hs3]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hs.ne']
    rw [heq.deriv_eq, deriv_const']

/-- Gauss curvature `K(t) = -2 / (9 t²) < 0` for the Einstein–de Sitter universe on `t > 0`. -/
theorem flrwCurvature_einsteinDeSitter {t : ℝ} (ht : 0 < t) :
    flrwCurvature (fun s ↦ s ^ ((2 : ℝ) / 3)) t = -2 / (9 * t ^ 2) := by
  rw [flrwCurvature_apply, einsteinDeSitterScaleFactor.friedmann_accel t ht]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [ht.ne']; ring

/-- Positive curvature derivative `K̇(t) = 4 / (9 t³) > 0` for Einstein–de Sitter on `t > 0`. -/
theorem deriv_flrwCurvature_einsteinDeSitter {t : ℝ} (ht : 0 < t) :
    deriv (flrwCurvature (fun s ↦ s ^ ((2 : ℝ) / 3))) t = 4 / (9 * t ^ 3) := by
  have heq : flrwCurvature (fun s ↦ s ^ ((2 : ℝ) / 3)) =ᶠ[𝓝 t] fun s ↦ -2 / (9 * s ^ 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact flrwCurvature_einsteinDeSitter hs
  have hd : HasDerivAt (fun s : ℝ ↦ -2 / (9 * s ^ 2)) (4 / (9 * t ^ 3)) t := by
    have hd_den : HasDerivAt (fun s : ℝ ↦ 9 * s ^ 2) (9 * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul 9)
    have hq := (hasDerivAt_const t (-2 : ℝ)).div hd_den (by positivity)
    convert hq using 1
    field_simp [ht.ne']; ring
  rw [heq.deriv_eq, hd.deriv]

/-! ### 2. Section 2: Elastic Rigid Rod and Energy-Momentum Tensor -/

/-- Energy density `μ = (μ₀ / 2) (n² + 1)` of the rigid elastic rod. -/
def rodEnergyDensity (μ₀ n2 : ℝ) : ℝ := (μ₀ / 2) * (n2 + 1)

theorem rodEnergyDensity_def (μ₀ n2 : ℝ) : rodEnergyDensity μ₀ n2 = (μ₀ / 2) * (n2 + 1) := by rfl

@[simp] theorem rodEnergyDensity_apply (μ₀ n2 : ℝ) :
    rodEnergyDensity μ₀ n2 = (μ₀ / 2) * (n2 + 1) := by rfl

/-- Pressure (tensile force) `p = (μ₀ / 2) (n² - 1)` of the rigid elastic rod. -/
def rodPressure (μ₀ n2 : ℝ) : ℝ := (μ₀ / 2) * (n2 - 1)

theorem rodPressure_def (μ₀ n2 : ℝ) : rodPressure μ₀ n2 = (μ₀ / 2) * (n2 - 1) := by rfl

@[simp] theorem rodPressure_apply (μ₀ n2 : ℝ) :
    rodPressure μ₀ n2 = (μ₀ / 2) * (n2 - 1) := by rfl

/-- Rigid rod equation of state: `μ - p = μ₀` (`p = μ - μ₀`, so `dp/dμ = 1`). -/
theorem rodEnergyDensity_sub_rodPressure (μ₀ n2 : ℝ) :
    rodEnergyDensity μ₀ n2 - rodPressure μ₀ n2 = μ₀ := by
  rw [rodEnergyDensity_def, rodPressure_def]; ring

/-- Sum of rigid rod energy density and pressure: `μ + p = μ₀ n²`. -/
theorem rodEnergyDensity_add_rodPressure (μ₀ n2 : ℝ) :
    rodEnergyDensity μ₀ n2 + rodPressure μ₀ n2 = μ₀ * n2 := by
  rw [rodEnergyDensity_def, rodPressure_def]; ring

/-- Speed-of-sound-one identity `d/d(n²)(p) / d/d(n²)(μ) = 1` for the rigid elastic rod. -/
theorem deriv_rodPressure_div_deriv_rodEnergyDensity {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0) (n2 : ℝ) :
    deriv (rodPressure μ₀) n2 / deriv (rodEnergyDensity μ₀) n2 = 1 := by
  have hp : (rodPressure μ₀) = fun t ↦ (μ₀ / 2) * (t - 1) := funext (rodPressure_apply μ₀)
  have hmu : (rodEnergyDensity μ₀) = fun t ↦ (μ₀ / 2) * (t + 1) :=
    funext (rodEnergyDensity_apply μ₀)
  have hdp : HasDerivAt (fun t ↦ (μ₀ / 2) * (t - 1)) (μ₀ / 2) n2 := by
    simpa using ((hasDerivAt_id n2).sub_const 1).const_mul (μ₀ / 2)
  have hdmu : HasDerivAt (fun t ↦ (μ₀ / 2) * (t + 1)) (μ₀ / 2) n2 := by
    simpa using ((hasDerivAt_id n2).add_const 1).const_mul (μ₀ / 2)
  rw [hp, hmu, hdp.deriv, hdmu.deriv, div_self (div_ne_zero hμ₀ two_ne_zero)]

section RodEMT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Perfect-fluid energy-momentum tensor `T_{αβ} = (μ + p) u_α u_β + p g_{αβ}`. -/
def perfectFluidEMT (x : M) (μ p : ℝ) (U : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (μ + p) • (g x U).smulRight (g x U) + p • g x

theorem perfectFluidEMT_def (x : M) (μ p : ℝ) (U : TangentSpace I x) :
    perfectFluidEMT g x μ p U = (μ + p) • (g x U).smulRight (g x U) + p • g x := by rfl

@[simp] theorem perfectFluidEMT_apply (x : M) (μ p : ℝ) (U v w : TangentSpace I x) :
    perfectFluidEMT g x μ p U v w = (μ + p) * (g x U v * g x U w) + p * g x v w := by
  simp only [perfectFluidEMT_def, _root_.add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- Rigid rod energy-momentum tensor `\eqref{eq:energymomentumtensor}` in scalar-field form:
`T_EM(v, w) = μ₀ * (dλ(v) dλ(w) - (1/2) (|∇λ|_g² + 1) g(v, w))`. -/
def rodScalarEMTBilin (μ₀ : ℝ) (lam : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  μ₀ • ((mvfderiv I lam x).smulRight (mvfderiv I lam x) -
    ((1 / 2 : ℝ) * (g x (lorentzGrad g lam x) (lorentzGrad g lam x) + 1)) • g x)

theorem rodScalarEMTBilin_def (μ₀ : ℝ) (lam : M → ℝ) (x : M) :
    rodScalarEMTBilin g μ₀ lam x =
      μ₀ • ((mvfderiv I lam x).smulRight (mvfderiv I lam x) -
        ((1 / 2 : ℝ) * (g x (lorentzGrad g lam x) (lorentzGrad g lam x) + 1)) • g x) := by rfl

@[simp] theorem rodScalarEMTBilin_apply (μ₀ : ℝ) (lam : M → ℝ) (x : M)
    (v w : TangentSpace I x) :
    rodScalarEMTBilin g μ₀ lam x v w =
      μ₀ * (mvfderiv I lam x v * mvfderiv I lam x w -
        (1 / 2 : ℝ) * g x (lorentzGrad g lam x) (lorentzGrad g lam x) * g x v w -
        (1 / 2 : ℝ) * g x v w) := by
  simp only [rodScalarEMTBilin_def, smul_apply, _root_.sub_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- **2D Lorentzian orthogonal decomposition** at `x`: if `dim E = 2`, `g(U, U) = -1`, and `∇λ`
is orthogonal to `U` with `n² ≠ 0`, then `g(v, w) = -u(v) u(w) + (n²)⁻¹ dλ(v) dλ(w)`. -/
theorem lorentzian2_ortho_decomp (hdim : Module.finrank ℝ E = 2) (lam : M → ℝ) (x : M)
    (U : TangentSpace I x) (hU : g x U U = -1) (horth : g x U (lorentzGrad g lam x) = 0)
    (hn2 : g x (lorentzGrad g lam x) (lorentzGrad g lam x) ≠ 0) (v w : TangentSpace I x) :
    let n2 := g x (lorentzGrad g lam x) (lorentzGrad g lam x)
    g x v w = -(g x U v * g x U w) + n2⁻¹ * mvfderiv I lam x v * mvfderiv I lam x w := by
  intro n2; let ρ := lorentzGrad g lam x
  have hρU : g x ρ U = 0 := by rw [g.apply_comm x ρ U, horth]
  have hdU : mvfderiv I lam x U = 0 := by rw [← apply_lorentzGrad_apply g lam x U]; exact hρU
  have hdρ : mvfderiv I lam x ρ = n2 := by rw [← apply_lorentzGrad_apply g lam x ρ]
  have hli : LinearIndependent ℝ ![U, ρ] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; rw [Fin.sum_univ_two] at hc
    have h0 := congrArg (fun z ↦ g x z U) hc
    have h1 := congrArg (fun z ↦ g x z ρ) hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add,
      map_smul, _root_.add_apply, smul_apply, smul_eq_mul, map_zero, _root_.zero_apply, hU, hρU,
      mul_zero, add_zero] at h0 h1
    change c 0 * (-1) = 0 at h0; change c 0 * g x U ρ + c 1 * n2 = 0 at h1
    rw [horth, mul_zero, zero_add] at h1
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hn2
    fin_cases i
    · exact hc0
    · exact hc1
  let b : Module.Basis (Fin 2) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [TauCeti.finrank_tangentSpace, hdim])
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    -(g x U).toLinearMap.smulRight (g x U).toLinearMap +
      n2⁻¹ • (mvfderiv I lam x).toLinearMap.smulRight (mvfderiv I lam x).toLinearMap
  have hBeq : (g x).toBilinForm = B := by
    refine b.ext fun i ↦ b.ext fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, ContinuousLinearMap.toBilinForm_apply, B,
        LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        ContinuousLinearMap.coe_coe, smul_eq_mul, b, coe_basisOfLinearIndependentOfCardEqFinrank,
        Matrix.cons_val_zero, Matrix.cons_val_one, hU, hρU, hdU, hdρ]
    · ring
    · rw [horth]; ring
    · rw [horth]; ring
    · rw [horth]; ring_nf; rw [sq, mul_assoc, mul_inv_cancel₀ hn2, mul_one]
  have hvw := congrArg (fun M : LinearMap.BilinForm ℝ (TangentSpace I x) ↦ M v w) hBeq
  simp only [ContinuousLinearMap.toBilinForm_apply, B, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
    smul_eq_mul] at hvw
  linarith [hvw]

/-- Equivalence between the 2D perfect-fluid EMT with `μ = (μ₀/2)(n² + 1)`, `p = (μ₀/2)(n² - 1)`
and the scalar-field EMT `\eqref{eq:energymomentumtensor}`. -/
theorem perfectFluidEMT_eq_rodScalarEMTBilin (hdim : Module.finrank ℝ E = 2) (μ₀ : ℝ)
    (lam : M → ℝ) (x : M) (U : TangentSpace I x) (hU : g x U U = -1)
    (horth : g x U (lorentzGrad g lam x) = 0)
    (hn2 : g x (lorentzGrad g lam x) (lorentzGrad g lam x) ≠ 0) (v w : TangentSpace I x) :
    let n2 := g x (lorentzGrad g lam x) (lorentzGrad g lam x)
    perfectFluidEMT g x (rodEnergyDensity μ₀ n2) (rodPressure μ₀ n2) U v w =
      rodScalarEMTBilin g μ₀ lam x v w := by
  intro n2
  have hUU : g x U v * g x U w = n2⁻¹ * mvfderiv I lam x v * mvfderiv I lam x w - g x v w := by
    linarith [lorentzian2_ortho_decomp g hdim lam x U hU horth hn2 v w]
  rw [perfectFluidEMT_apply, rodEnergyDensity_add_rodPressure, rodPressure_def, hUU,
    rodScalarEMTBilin_apply]
  change (μ₀ * n2) * (n2⁻¹ * mvfderiv I lam x v * mvfderiv I lam x w - g x v w) +
      (μ₀ / 2) * (n2 - 1) * g x v w =
    μ₀ * (mvfderiv I lam x v * mvfderiv I lam x w - (1 / 2 : ℝ) * n2 * g x v w -
      (1 / 2 : ℝ) * g x v w)
  calc _ = μ₀ * (n2 * n2⁻¹) * mvfderiv I lam x v * mvfderiv I lam x w -
          μ₀ * (1 / 2 : ℝ) * n2 * g x v w - μ₀ * (1 / 2 : ℝ) * g x v w := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn2, mul_one]; ring

section T2Div

variable [T2Space M]

/-- **Covariant divergence identity (Section 2)**: for any smooth scalar field `λ` on a smooth
pseudo-Riemannian manifold `(M, g)`, `div_g T_EM(v) = μ₀ (□_g λ) dλ(v)`. -/
theorem divBilin_rodScalarEMTBilin (μ₀ : ℝ) {lam : M → ℝ} (hlam : ContMDiff I 𝓘(ℝ) ∞ lam)
    (x : M) (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection (rodScalarEMTBilin g μ₀ lam) x v =
      μ₀ * g.dalembertian lam x * mvfderiv I lam x v := by
  let ρ : Π y : M, TangentSpace I y := lorentzGrad g lam
  have hρ : CMDiff ∞ (T% ρ) := contMDiff_lorentzGrad g hlam
  let α₁ : M → ℝ := fun _ ↦ μ₀
  let α₂ : M → ℝ := fun y ↦ -(μ₀ / 2) * (g y (ρ y) (ρ y) + 1)
  have hα₁ : ContMDiff I 𝓘(ℝ) ∞ α₁ := contMDiff_const
  have hgρρ : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (ρ y) (ρ y)) := fun y ↦
    (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hρ y) (hρ y))).2
  have hα₂ : ContMDiff I 𝓘(ℝ) ∞ α₂ := contMDiff_const.mul (hgρρ.add contMDiff_const)
  let Q : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y := fun y ↦
    μ₀ • (mvfderiv I lam y).smulRight (ρ y) + α₂ y • ContinuousLinearMap.id ℝ (TangentSpace I y)
  have hQ_eq : ∀ (y : M) (u : TangentSpace I y),
      Q y u = (α₁ y * g y u (ρ y)) • ρ y + α₂ y • u := fun y u ↦ by
    simp only [Q, α₁, ρ, _root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_smul, apply_apply_lorentzGrad g lam y u]
  have hQdiff : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (Q y)) x :=
    ((g.contMDiff_of_eq_rankOne_add_smul hα₁ hα₂ hρ hQ_eq) x).mdifferentiableAt (by simp)
  have hBQ : ∀ (y : M) (u w : TangentSpace I y),
      rodScalarEMTBilin g μ₀ lam y u w = g y (Q y u) w := fun y u w ↦ by
    rw [hQ_eq y u, map_add, map_smul, map_smul, _root_.add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, apply_lorentzGrad_apply g lam y w, rodScalarEMTBilin_apply,
      apply_apply_lorentzGrad g lam y u]
    simp only [α₁, α₂, ρ]; ring
  have hsym : ∀ (y : M) (u w : TangentSpace I y), g y (Q y u) w = g y u (Q y w) := fun y u w ↦ by
    rw [← hBQ y u w, g.apply_comm y u (Q y w), ← hBQ y w u, rodScalarEMTBilin_apply,
      rodScalarEMTBilin_apply, g.apply_comm y w u]; ring
  rw [g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.divBilin_eq_trace_hom
    hQdiff hBQ hsym v]
  have hd_α₂ : ∀ u : TangentSpace I x,
      mvfderiv I α₂ x u = -μ₀ * g x (g.leviCivitaConnection ρ x u) (ρ x) := fun u ↦ by
    have h1 : MDiffAt (fun y ↦ g y (ρ y) (ρ y) + 1) x :=
      ((hgρρ.add contMDiff_const) x).mdifferentiableAt (by simp)
    have hm := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u)
      (mvfderiv_mul (mdifferentiableAt_const (c := -(μ₀ / 2))) h1)
    rw [show ((fun _ : M ↦ -(μ₀ / 2)) * fun y ↦ g y (ρ y) (ρ y) + 1) = α₂ from rfl, mvfderiv_const,
      _root_.add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, _root_.zero_apply,
      mul_zero, add_zero, mvfderiv_fun_add ((hgρρ x).mdifferentiableAt (by simp))
      (mdifferentiableAt_const (c := (1 : ℝ))), _root_.add_apply, mvfderiv_const, _root_.zero_apply,
      add_zero, g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      ((hρ x).mdifferentiableAt (by simp)) ((hρ x).mdifferentiableAt (by simp)) u,
      g.apply_comm x (ρ x)] at hm
    rw [hm]; ring
  let L₁ : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    ((-μ₀) • (g x (g.leviCivitaConnection ρ x (ρ x))).toLinearMap).smulRight v
  let L₂ : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (μ₀ • (g x (g.leviCivitaConnection ρ x v)).toLinearMap).smulRight (ρ x)
  let L₃ : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (μ₀ * mvfderiv I lam x v) • (g.hessianOp lam x).toLinearMap
  have hmap : (g.leviCivitaConnection.hom g.leviCivitaConnection Q x).toLinearMap₁₂.flip v =
      L₁ + L₂ + L₃ := by
    ext u
    change g.leviCivitaConnection.hom g.leviCivitaConnection Q x u v = L₁ u + L₂ u + L₃ u
    rw [g.hom_eq_of_rankOne_add_smul hα₁ hα₂ hρ hQ_eq x u v]
    simp only [α₁, mvfderiv_const, _root_.zero_apply, zero_mul, zero_smul, add_zero, hd_α₂ u, L₁,
      L₂, L₃, LinearMap.smul_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
      ContMDiffNondegenerateMetric.hessianOp_apply, smul_eq_mul]
    rw [show g x (g.leviCivitaConnection ρ x u) (ρ x) =
        g x (g.leviCivitaConnection ρ x (ρ x)) u by
        rw [g.apply_leviCivitaConnection_lorentzGrad_comm hlam x u (ρ x), g.apply_comm],
      show g x v (g.leviCivitaConnection ρ x u) = g x (g.leviCivitaConnection ρ x v) u by
        rw [g.apply_leviCivitaConnection_lorentzGrad_comm hlam x v u, g.apply_comm],
      apply_apply_lorentzGrad g lam x v]; module
  rw [hmap, map_add, map_add, map_smul, smul_eq_mul, LinearMap.trace_smulRight,
    LinearMap.trace_smulRight, (g.dalembertian_eq_trace_hessianOp lam x).symm]
  have hcancel : g x (g.leviCivitaConnection ρ x (ρ x)) v =
      g x (g.leviCivitaConnection ρ x v) (ρ x) := by
    rw [g.apply_comm x _ v, g.apply_leviCivitaConnection_lorentzGrad_comm hlam x v (ρ x),
      g.apply_comm]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, hcancel]; ring

/-- Local conservation `div_g T_EM = 0` is equivalent to `□_g λ = 0` when `μ₀ ≠ 0`, `dλ_x ≠ 0`. -/
theorem divBilin_rodScalarEMTBilin_eq_zero_iff {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0) {lam : M → ℝ}
    (hlam : ContMDiff I 𝓘(ℝ) ∞ lam) {x : M} (hdx : mvfderiv I lam x ≠ 0) :
    g.divBilin g.leviCivitaConnection (rodScalarEMTBilin g μ₀ lam) x = 0 ↔
      g.dalembertian lam x = 0 := by
  constructor
  · intro hdiv
    obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x, mvfderiv I lam x v ≠ 0 := by
      by_contra! hall; exact hdx (ContinuousLinearMap.ext hall)
    have h0 := congrArg (fun φ : TangentSpace I x →ₗ[ℝ] ℝ ↦ φ v) hdiv
    rw [LinearMap.zero_apply, divBilin_rodScalarEMTBilin g μ₀ hlam x v] at h0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hv)).resolve_left hμ₀
  · intro hbox; ext v
    rw [LinearMap.zero_apply, divBilin_rodScalarEMTBilin g μ₀ hlam x v, hbox, mul_zero, zero_mul]

/-- Same equivalence assuming `μ₀ ≠ 0` and spacelike gradient `0 < g(∇λ, ∇λ)`. -/
theorem divBilin_rodScalarEMTBilin_eq_zero_iff_of_spacelike {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0)
    {lam : M → ℝ} (hlam : ContMDiff I 𝓘(ℝ) ∞ lam) {x : M}
    (hn2 : 0 < g x (lorentzGrad g lam x) (lorentzGrad g lam x)) :
    g.divBilin g.leviCivitaConnection (rodScalarEMTBilin g μ₀ lam) x = 0 ↔
      g.dalembertian lam x = 0 := by
  refine divBilin_rodScalarEMTBilin_eq_zero_iff g hμ₀ hlam fun h0 ↦ ?_
  have hval := apply_lorentzGrad_apply g lam x (lorentzGrad g lam x)
  rw [h0, _root_.zero_apply] at hval; linarith

end T2Div
end FiniteDim
end RodEMT

end Papers.arxiv_2507_21227
