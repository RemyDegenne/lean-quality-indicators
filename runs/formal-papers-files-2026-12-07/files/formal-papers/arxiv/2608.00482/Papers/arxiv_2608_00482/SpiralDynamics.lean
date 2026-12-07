module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Tung Quoc Le, "On the
   Iterate Convergence of AdaGrad for Generalized Smooth Convex Optimization",
   arXiv:2608.00482 (v1), https://arxiv.org/abs/2608.00482v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2608_00482.SpiralTrapping

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Logarithmic Spiral Phase Contraction and Non-Convergence of AdaGrad

Contraction of the logarithmic spiral phase `β_k = θ_k + log (1 - r_k)` at rate
`O((1 - r_k) ^ (a - b + 1))`, asymptotic vanishing of the angular increments `|θ_k - θ_{k+1}|`,
and the resulting spiraling behavior and iterate non-convergence for all three AdaGrad variants
(`AdaGrad-Norm`, `AdaGrad-Diag`, and `AdaGrad-Full`) on smooth bounded-below extensions of the
Mexican-hat variant in `ℝ²`, under standard Lean axioms.

## Main declarations

- **Logarithmic spiral phase dynamics**: `spiralPhaseSeq_bound_of_le`,
  `bound_and_tendsto_spiralPhaseSeq`.
- **Main spiral behavior theorems**: `exists_spiral_behavior_adaGrad`,
  `exists_spiral_behavior_mexicanHatSmoothExt`.
- **Geometric spiraling & iterate non-convergence**:
  `unitSphere_subset_clusterPt_of_spiral_behavior`, `not_exists_tendsto_of_spiral_behavior`,
  `exists_not_convergent_adaGrad_of_isLSmooth`.

## Source correspondence

Anchored to `appendix.tex` (`arXiv:2608.00482v1`):
- `\label{lemma:dynamics-angle}`: `spiralPhaseSeq_bound_of_le`,
  `bound_and_tendsto_spiralPhaseSeq`.
- `\label{theorem:sprial-behavior}`: `exists_spiral_behavior_adaGrad`,
  `exists_spiral_behavior_mexicanHatSmoothExt`.
- Geometric spiraling commentary (`r_k < 1`, `r_k → 1`, `θ_k → +∞`, `|θ_k - θ_{k+1}| → 0`,
  non-singleton unit-circle accumulation set, and iterate divergence):
  `unitSphere_subset_clusterPt_of_spiral_behavior`, `not_exists_tendsto_of_spiral_behavior`,
  `exists_not_convergent_adaGrad_of_isLSmooth`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace
  Topology

namespace Papers.arxiv_2608_00482

/-! ### 1. Elementary Scalar Taylor Remainder Bounds -/

private lemma one_sub_cos_le_half_sq (t : ℝ) : 1 - Real.cos t ≤ (1 / 2) * t ^ 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

private lemma abs_sin_sub_le (t : ℝ) : |Real.sin t - t| ≤ (1 / 6) * |t| ^ 3 := by
  rw [abs_sub_comm]
  linarith [Real.abs_sub_sin_le t]

private lemma abs_arctan_sub_le (t : ℝ) : |Real.arctan t - t| ≤ (1 / 3) * |t| ^ 3 := by
  wlog ht : 0 ≤ t
  · push Not at ht
    have h := this (-t) (by linarith)
    rwa [Real.arctan_neg, abs_neg, show -Real.arctan t - -t = -(Real.arctan t - t) by ring,
      abs_neg] at h
  have hle : Real.arctan t ≤ t := Real.arctan_le_self ht
  rw [abs_of_nonneg ht, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
  let g : ℝ → ℝ := fun u ↦ (1 / 3) * u ^ 3 - (u - Real.arctan u)
  have hderiv : ∀ u : ℝ, HasDerivAt g (u ^ 4 / (1 + u ^ 2)) u := fun u ↦ by
    refine (((hasDerivAt_pow 3 u).const_mul (1 / 3)).sub
      ((hasDerivAt_id u).sub (Real.hasDerivAt_arctan u))).congr_deriv ?_
    push_cast
    field_simp [(by positivity : 1 + u ^ 2 ≠ 0)]
    ring
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun u ↦ (hderiv u).differentiableAt)
    fun u ↦ by rw [(hderiv u).deriv]; positivity
  have h0 : g 0 ≤ g t := hmono ht
  dsimp only [g] at h0
  have h0_zero : Real.arctan 0 = 0 := Real.arctan_zero
  linarith

private lemma abs_log_one_add_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have ht_lo : 1 / 2 ≤ 1 + t := by linarith [(abs_le.1 ht).1]
  have ht_pos : 0 < 1 + t := by linarith
  have hup : Real.log (1 + t) ≤ t := by
    linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hlo : -Real.log (1 + t) ≤ (1 + t)⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.2 ht_pos)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hup)]
  have hfrac : t + ((1 + t)⁻¹ - 1) = t ^ 2 / (1 + t) := by
    field_simp [ht_pos.ne']; ring
  have hdiv : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by
    rw [div_le_iff₀ ht_pos]
    nlinarith [sq_nonneg t]
  linarith

private lemma abs_pow_succ_sub_le (d : ℕ) {u v B : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huB : u ≤ B) (hvB : v ≤ B) :
    |u ^ (d + 1) - v ^ (d + 1)| ≤ ((d + 1 : ℕ) : ℝ) * B ^ d * |u - v| := by
  have hB : 0 ≤ B := hu.trans huB
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : u ^ (d + 2) - v ^ (d + 2) =
        u * (u ^ (d + 1) - v ^ (d + 1)) + (u - v) * v ^ (d + 1) := by ring
    have h1 : |u * (u ^ (d + 1) - v ^ (d + 1))| ≤
        ((d + 1 : ℕ) : ℝ) * B ^ (d + 1) * |u - v| := by
      rw [abs_mul, abs_of_nonneg hu]
      calc u * |u ^ (d + 1) - v ^ (d + 1)|
          ≤ B * (((d + 1 : ℕ) : ℝ) * B ^ d * |u - v|) :=
            mul_le_mul huB ih (abs_nonneg _) hB
        _ = ((d + 1 : ℕ) : ℝ) * B ^ (d + 1) * |u - v| := by ring
    have h2 : |(u - v) * v ^ (d + 1)| ≤ B ^ (d + 1) * |u - v| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hv _), mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hvB _) (abs_nonneg _)
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    calc |u * (u ^ (d + 1) - v ^ (d + 1))| + |(u - v) * v ^ (d + 1)|
        ≤ ((d + 1 : ℕ) : ℝ) * B ^ (d + 1) * |u - v| + B ^ (d + 1) * |u - v| :=
          add_le_add h1 h2
      _ = ((d + 2 : ℕ) : ℝ) * B ^ (d + 1) * |u - v| := by push_cast; ring

private lemma abs_sqrt_add_sq_sub_le {α β : ℝ} (hα : 0 < α) :
    |Real.sqrt (α ^ 2 + β ^ 2) - α| ≤ β ^ 2 / (2 * α) := by
  have hge : α ≤ Real.sqrt (α ^ 2 + β ^ 2) :=
    (Real.sqrt_sq hα.le).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg β)))
  have hle : Real.sqrt (α ^ 2 + β ^ 2) ≤ α + β ^ 2 / (2 * α) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ α + β ^ 2 / (2 * α))]
    refine Real.sqrt_le_sqrt ?_
    have hsq : (α + β ^ 2 / (2 * α)) ^ 2 = α ^ 2 + β ^ 2 + (β ^ 2 / (2 * α)) ^ 2 := by
      field_simp [hα.ne']; ring
    linarith [sq_nonneg (β ^ 2 / (2 * α))]
  rw [abs_of_nonneg (sub_nonneg.2 hge)]
  linarith

/-! ### 2. Dynamics and Contraction of the Logarithmic Spiral Phase (`β_k`) -/

private lemma precond_norm_and_inner_bounds {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsLSmooth L f) (hbdd : BddBelow (Set.range f))
    (variant : AdaGradVariant) {δ : ℝ} (hLδ : L ≤ δ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (hfx0 : f x₀ ≤ 1) (k : ℕ) :
    let Γ_k := adaGradPrecond variant f δ 1 x₀ k
    let lamMin := 1 / (δ + 1 - sInf (Set.range f))
    (∀ u, ‖Γ_k.toEuclideanLin u‖ ≤ (1 / δ) * ‖u‖) ∧
      (∀ w u, |⟪w, Γ_k.toEuclideanLin u⟫_ℝ| ≤ (1 / δ) * ‖w‖ * ‖u‖) ∧
      (∀ u, lamMin * ‖u‖ ^ 2 ≤ ⟪u, Γ_k.toEuclideanLin u⟫_ℝ ∧
        ⟪u, Γ_k.toEuclideanLin u⟫_ℝ ≤ (1 / δ) * ‖u‖ ^ 2) := by
  intro Γ_k lamMin
  have hδ : 0 < δ := hL.trans_le hLδ
  have hstep : (1 : ℝ) / δ ≤ 1 / L := one_div_le_one_div_of_le hL hLδ
  let Gk := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) Γ_k
  have hop : ‖Gk‖ ≤ 1 / δ :=
    (Matrix.l2_opNorm_toEuclideanCLM Γ_k).trans_le (norm_adaGradPrecond_le variant f hδ 1 x₀ k)
  have hnorm : ∀ u, ‖Γ_k.toEuclideanLin u‖ ≤ (1 / δ) * ‖u‖ := fun u ↦ by
    rw [← Matrix.toEuclideanCLM_apply]
    exact (Gk.le_opNorm u).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg u))
  have hinner : ∀ w u, |⟪w, Γ_k.toEuclideanLin u⟫_ℝ| ≤ (1 / δ) * ‖w‖ * ‖u‖ := fun w u ↦ by
    calc |⟪w, Γ_k.toEuclideanLin u⟫_ℝ|
        ≤ ‖w‖ * ‖Γ_k.toEuclideanLin u‖ := abs_real_inner_le_norm w _
      _ ≤ ‖w‖ * ((1 / δ) * ‖u‖) := mul_le_mul_of_nonneg_left (hnorm u) (norm_nonneg w)
      _ = (1 / δ) * ‖w‖ * ‖u‖ := by ring
  refine ⟨hnorm, hinner, fun u ↦ ⟨?_, ?_⟩⟩
  · have hlo := le_inner_adaGradPrecond_self variant f hδ 1 x₀ k u
    have hsqrt_le := sqrt_add_gradNormSqSum_le_of_isLSmooth hf hbdd variant hL zero_lt_one hδ
      hstep x₀ k
    have hsqrt_pos : 0 < Real.sqrt (δ ^ 2 + gradNormSqSum f (adaGradIter variant f δ 1 x₀) k) := by
      by_contra hnp
      have hzero : Real.sqrt (δ ^ 2 + gradNormSqSum f (adaGradIter variant f δ 1 x₀) k) = 0 :=
        le_antisymm (le_of_not_gt hnp) (Real.sqrt_nonneg _)
      have hsq : δ ^ 2 + gradNormSqSum f (adaGradIter variant f δ 1 x₀) k ≤ 0 := by
        by_contra hpos
        exact (Real.sqrt_pos.2 (lt_of_not_ge hpos)).ne' hzero
      have hsum_nn : 0 ≤ gradNormSqSum f (adaGradIter variant f δ 1 x₀) k := by
        rw [gradNormSqSum_def]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith [sq_pos_of_pos hδ]
    have hden_le : Real.sqrt (δ ^ 2 + gradNormSqSum f (adaGradIter variant f δ 1 x₀) k) ≤
        δ + 1 - sInf (Set.range f) := by
      linarith [show (f x₀ - sInf (Set.range f)) / (1 : ℝ) = f x₀ - sInf (Set.range f) by ring]
    calc lamMin * ‖u‖ ^ 2
        = ‖u‖ ^ 2 / (δ + 1 - sInf (Set.range f)) := by dsimp [lamMin]; ring
      _ ≤ ‖u‖ ^ 2 / Real.sqrt (δ ^ 2 + gradNormSqSum f (adaGradIter variant f δ 1 x₀) k) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hsqrt_pos hden_le
      _ ≤ ⟪u, Γ_k.toEuclideanLin u⟫_ℝ := hlo
  · calc ⟪u, Γ_k.toEuclideanLin u⟫_ℝ
        ≤ |⟪u, Γ_k.toEuclideanLin u⟫_ℝ| := le_abs_self _
      _ ≤ (1 / δ) * ‖u‖ * ‖u‖ := hinner u u
      _ = (1 / δ) * ‖u‖ ^ 2 := by ring

private lemma phase_contraction_one_step {a b d : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a)
    (hd : d = a - b) {δ lamMin C c₀ K_g K_step K_rem s₀ sk sk1 rk ρr ρθ βk βk1 Pk Λk ζr
      gk_norm step_norm : ℝ}
    (hδ_ge16 : 16 ≤ δ) (hlam_pos : 0 < lamMin) (hC_pos : 0 < C)
    (hc₀_def : c₀ = 2 * ((a + 1 : ℕ) : ℝ) / δ) (hClam : C * lamMin = 2 * c₀)
    (hKg_def : K_g = ((a + 1 : ℕ) : ℝ) + (b : ℝ) * C ^ 2 + 2 * C)
    (hKstep_def : K_step = K_g / δ)
    (hKrem_def : K_rem = (b : ℝ) * C ^ 2 / δ + C ^ 3 / (3 * δ) + 9 * K_step ^ 2 +
      C * ((d + 1 : ℕ) : ℝ) * (2 ^ d : ℝ) * K_step)
    (hs0_rem : K_rem * s₀ ≤ c₀)
    (hsk_pos : 0 < sk) (hsk_le : sk ≤ s₀) (hs₀_lt : s₀ < 1 / 4) (hsk1_pos : 0 < sk1)
    (hrk_eq : rk = 1 - sk)
    (hstep_nn : 0 ≤ step_norm) (hstep_16 : step_norm ≤ (1 / 16) * sk)
    (hρr_abs : |ρr| ≤ step_norm) (hρθ_abs : |ρθ| ≤ step_norm) (hds_abs : |sk1 - sk| ≤ step_norm)
    (hdyn_s1 : sk1 = 1 - Real.sqrt ((rk - ρr) ^ 2 + ρθ ^ 2))
    (hPk_def : Pk = -((a + 1 : ℕ) : ℝ) * sk ^ a - (b : ℝ) * sk ^ (b - 1) * (1 - Real.cos βk))
    (hgk_le : gk_norm ≤ |Pk| + sk ^ b * |Real.sin βk| * (2 / sk))
    (hstep_gk : step_norm ≤ (1 / δ) * gk_norm)
    (hζr_abs : |ζr| ≤ 2 / (δ * sk))
    (hΛ_lo : lamMin * sk ^ (b - 2) ≤ Λk) (hΛ_hi : Λk ≤ (2 / δ) * sk ^ (b - 2))
    (hβ_eq : βk1 = βk * (1 - Λk) + Pk * ζr - (Real.sin βk - βk) * Λk -
      (Real.arctan (ρθ / (rk - ρr)) - ρθ / rk) + (Real.log (sk1 / sk) - ρr / sk))
    (ih : |βk| ≤ C * sk ^ (d + 1)) :
    |βk1| ≤ C * sk1 ^ (d + 1) := by
  have hδ_pos : 0 < δ := by linarith
  have hsk_le1 : sk ≤ 1 := by linarith
  have hrk_pos : 0 < rk := by linarith
  have hrk_gt : 3 / 4 < rk := by linarith
  have hrk_sub_gt : 1 / 2 < rk - ρr := by linarith [le_abs_self ρr]
  have hrk_sub_pos : 0 < rk - ρr := by linarith
  have hKg_nn : 0 ≤ K_g := by rw [hKg_def]; positivity
  have hKstep_nn : 0 ≤ K_step := by rw [hKstep_def]; exact div_nonneg hKg_nn hδ_pos.le
  have hKrem_nn : 0 ≤ K_rem := by rw [hKrem_def]; positivity
  have hΛ_lt_one : Λk < 1 := by
    have h1 : sk ^ (b - 2) ≤ 1 := pow_le_one₀ hsk_pos.le hsk_le1
    have h2 : 2 / δ ≤ 1 / 8 := by rw [div_le_iff₀ hδ_pos]; linarith
    calc Λk ≤ (2 / δ) * sk ^ (b - 2) := hΛ_hi
      _ ≤ (1 / 8) * 1 := mul_le_mul h2 h1 (pow_nonneg hsk_pos.le _) (by positivity)
      _ < 1 := by norm_num
  have hcos_βk : 0 ≤ 1 - Real.cos βk ∧
      1 - Real.cos βk ≤ (1 / 2) * C ^ 2 * sk ^ (2 * (d + 1)) := by
    refine ⟨sub_nonneg.2 (Real.cos_le_one βk), (one_sub_cos_le_half_sq βk).trans ?_⟩
    have hsq : βk ^ 2 ≤ (C * sk ^ (d + 1)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ih 2
    calc (1 / 2) * βk ^ 2 ≤ (1 / 2) * (C * sk ^ (d + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = (1 / 2) * C ^ 2 * sk ^ (2 * (d + 1)) := by rw [mul_pow, ← pow_mul]; ring
  have hPk_abs : |Pk| ≤ ((a + 1 : ℕ) : ℝ) * sk ^ a + ((b : ℝ) / 2) * C ^ 2 * sk ^ (a + 1) := by
    have hPk_nonpos : Pk ≤ 0 := by
      rw [hPk_def]
      have h1 : 0 ≤ ((a + 1 : ℕ) : ℝ) * sk ^ a := by positivity
      have h2 : 0 ≤ (b : ℝ) * sk ^ (b - 1) * (1 - Real.cos βk) :=
        mul_nonneg (by positivity) hcos_βk.1
      linarith
    rw [abs_of_nonpos hPk_nonpos]
    have hpow_le : sk ^ ((b - 1) + 2 * (d + 1)) ≤ sk ^ (a + 1) :=
      pow_le_pow_of_le_one hsk_pos.le hsk_le1 (by omega)
    have hterm2 : (b : ℝ) * sk ^ (b - 1) * (1 - Real.cos βk) ≤
        ((b : ℝ) / 2) * C ^ 2 * sk ^ (a + 1) := by
      calc (b : ℝ) * sk ^ (b - 1) * (1 - Real.cos βk)
          ≤ (b : ℝ) * sk ^ (b - 1) * ((1 / 2) * C ^ 2 * sk ^ (2 * (d + 1))) :=
            mul_le_mul_of_nonneg_left hcos_βk.2 (by positivity)
        _ = ((b : ℝ) / 2) * C ^ 2 * sk ^ ((b - 1) + 2 * (d + 1)) := by rw [pow_add]; ring
        _ ≤ ((b : ℝ) / 2) * C ^ 2 * sk ^ (a + 1) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    rw [hPk_def]; linarith
  have hgk_bound : gk_norm ≤ K_g * sk ^ a := by
    have hpow1 : sk ^ (a + 1) ≤ sk ^ a := pow_le_pow_of_le_one hsk_pos.le hsk_le1 (by omega)
    have hhalf : ((b : ℝ) / 2) * C ^ 2 * sk ^ (a + 1) ≤ (b : ℝ) * C ^ 2 * sk ^ a := by
      have hbc_nn : 0 ≤ ((b : ℝ) * C ^ 2) * sk ^ a :=
        mul_nonneg (by positivity) (pow_nonneg hsk_pos.le a)
      calc ((b : ℝ) / 2) * C ^ 2 * sk ^ (a + 1)
          = (1 / 2) * ((b : ℝ) * C ^ 2) * sk ^ (a + 1) := by ring
        _ ≤ (1 / 2) * ((b : ℝ) * C ^ 2) * sk ^ a :=
            mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ ≤ (b : ℝ) * C ^ 2 * sk ^ a := by linarith
    have hsin_le : |Real.sin βk| ≤ C * sk ^ (d + 1) := (Real.abs_sin_le_abs).trans ih
    have hsin_term : sk ^ b * |Real.sin βk| * (2 / sk) ≤ 2 * C * sk ^ a := by
      have hab_eq : b + d = a := by omega
      calc sk ^ b * |Real.sin βk| * (2 / sk)
          ≤ sk ^ b * (C * sk ^ (d + 1)) * (2 / sk) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsin_le (pow_nonneg hsk_pos.le b)) (by positivity)
        _ = 2 * C * (sk ^ (b + d) * sk * (1 / sk)) := by rw [pow_succ, pow_add]; ring
        _ = 2 * C * sk ^ a := by rw [hab_eq]; field_simp [hsk_pos.ne']
    rw [hKg_def]; linarith
  have hstep_le : step_norm ≤ K_step * sk ^ a := by
    calc step_norm ≤ (1 / δ) * gk_norm := hstep_gk
      _ ≤ (1 / δ) * (K_g * sk ^ a) := mul_le_mul_of_nonneg_left hgk_bound (by positivity)
      _ = K_step * sk ^ a := by rw [hKstep_def]; ring
  have hT1 : |βk * (1 - Λk)| ≤ C * sk ^ (d + 1) - 2 * c₀ * sk ^ (a - 1) := by
    rw [abs_mul, abs_of_pos (sub_pos.2 hΛ_lt_one)]
    have hexp_a1 : (d + 1) + (b - 2) = a - 1 := by omega
    calc |βk| * (1 - Λk)
        ≤ (C * sk ^ (d + 1)) * (1 - lamMin * sk ^ (b - 2)) :=
          mul_le_mul ih (sub_le_sub_left hΛ_lo 1) (sub_pos.2 hΛ_lt_one).le (by positivity)
      _ = C * sk ^ (d + 1) - (C * lamMin) * (sk ^ (d + 1) * sk ^ (b - 2)) := by ring
      _ = C * sk ^ (d + 1) - 2 * c₀ * sk ^ (a - 1) := by rw [hClam, ← pow_add, hexp_a1]
  have hT2 : |Pk * ζr| ≤ c₀ * sk ^ (a - 1) + ((b : ℝ) * C ^ 2 / δ) * sk ^ a := by
    rw [abs_mul]
    have ha_pred : sk ^ a * (2 / (δ * sk)) = (2 / δ) * sk ^ (a - 1) := by
      have ha1 : a = (a - 1) + 1 := by omega
      conv_lhs => rw [ha1, pow_succ]
      field_simp [hδ_pos.ne', hsk_pos.ne']
    have ha_succ : sk ^ (a + 1) * (2 / (δ * sk)) = (2 / δ) * sk ^ a := by
      rw [pow_succ]; field_simp [hδ_pos.ne', hsk_pos.ne']
    calc |Pk| * |ζr|
        ≤ (((a + 1 : ℕ) : ℝ) * sk ^ a + ((b : ℝ) / 2) * C ^ 2 * sk ^ (a + 1)) *
            (2 / (δ * sk)) :=
          mul_le_mul hPk_abs hζr_abs (abs_nonneg _) (by positivity)
      _ = ((a + 1 : ℕ) : ℝ) * (sk ^ a * (2 / (δ * sk))) +
            ((b : ℝ) / 2) * C ^ 2 * (sk ^ (a + 1) * (2 / (δ * sk))) := by ring
      _ = c₀ * sk ^ (a - 1) + ((b : ℝ) * C ^ 2 / δ) * sk ^ a := by
          rw [ha_pred, ha_succ, hc₀_def]; ring
  have hT3 : |(Real.sin βk - βk) * Λk| ≤ (C ^ 3 / (3 * δ)) * sk ^ a := by
    have hΛ_nn : 0 ≤ Λk := (mul_nonneg hlam_pos.le (pow_nonneg hsk_pos.le _)).trans hΛ_lo
    rw [abs_mul, abs_of_nonneg hΛ_nn]
    have hcube : |βk| ^ 3 ≤ C ^ 3 * sk ^ (3 * (d + 1)) := by
      calc |βk| ^ 3 ≤ (C * sk ^ (d + 1)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ih 3
        _ = C ^ 3 * sk ^ (3 * (d + 1)) := by rw [mul_pow, ← pow_mul, mul_comm (d + 1) 3]
    have hexp3 : sk ^ (3 * (d + 1) + (b - 2)) ≤ sk ^ a :=
      pow_le_pow_of_le_one hsk_pos.le hsk_le1 (by omega)
    calc |Real.sin βk - βk| * Λk
        ≤ ((1 / 6) * |βk| ^ 3) * ((2 / δ) * sk ^ (b - 2)) :=
          mul_le_mul (abs_sin_sub_le βk) hΛ_hi hΛ_nn (by positivity)
      _ ≤ ((1 / 6) * (C ^ 3 * sk ^ (3 * (d + 1)))) * ((2 / δ) * sk ^ (b - 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcube (by norm_num)) (by positivity)
      _ = (C ^ 3 / (3 * δ)) * sk ^ (3 * (d + 1) + (b - 2)) := by rw [pow_add]; ring
      _ ≤ (C ^ 3 / (3 * δ)) * sk ^ a := mul_le_mul_of_nonneg_left hexp3 (by positivity)
  have hstep_sq_le : step_norm ^ 2 ≤ K_step ^ 2 * sk ^ a := by
    have hpow2a : sk ^ (2 * a) ≤ sk ^ a := pow_le_pow_of_le_one hsk_pos.le hsk_le1 (by omega)
    calc step_norm ^ 2 ≤ (K_step * sk ^ a) ^ 2 := pow_le_pow_left₀ hstep_nn hstep_le 2
      _ = K_step ^ 2 * sk ^ (2 * a) := by rw [mul_pow, ← pow_mul, mul_comm a 2]
      _ ≤ K_step ^ 2 * sk ^ a := mul_le_mul_of_nonneg_left hpow2a (sq_nonneg _)
  have hT4 : |Real.arctan (ρθ / (rk - ρr)) - ρθ / rk| ≤ 6 * K_step ^ 2 * sk ^ a := by
    set u := ρθ / (rk - ρr)
    have hu_abs : |u| ≤ 2 * step_norm := by
      dsimp only [u]
      rw [abs_div, abs_of_pos hrk_sub_pos, div_le_iff₀ hrk_sub_pos]
      have hmul : step_norm ≤ 2 * step_norm * (rk - ρr) := by
        calc step_norm = 2 * step_norm * (1 / 2) := by ring
          _ ≤ 2 * step_norm * (rk - ρr) := mul_le_mul_of_nonneg_left hrk_sub_gt.le (by positivity)
      exact hρθ_abs.trans hmul
    have hu_le1 : |u| ≤ 1 := by linarith
    have hp1 : |Real.arctan u - u| ≤ 2 * step_norm ^ 2 := by
      have hc : |u| ^ 3 ≤ |u| ^ 2 := pow_le_pow_of_le_one (abs_nonneg u) hu_le1 (by omega)
      have hsq : |u| ^ 2 ≤ 4 * step_norm ^ 2 := by
        calc |u| ^ 2 ≤ (2 * step_norm) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
          _ = 4 * step_norm ^ 2 := by ring
      linarith [abs_arctan_sub_le u, sq_nonneg step_norm]
    have hp2 : |u - ρθ / rk| ≤ 4 * step_norm ^ 2 := by
      have hdiff_u : u - ρθ / rk = (ρθ * ρr) / (rk * (rk - ρr)) := by
        dsimp only [u]; field_simp [hrk_pos.ne', hrk_sub_pos.ne']; ring
      rw [hdiff_u, abs_div, abs_mul, abs_of_pos (mul_pos hrk_pos hrk_sub_pos),
        div_le_iff₀ (mul_pos hrk_pos hrk_sub_pos)]
      have hnum : |ρθ| * |ρr| ≤ step_norm ^ 2 := by
        calc |ρθ| * |ρr| ≤ step_norm * step_norm :=
              mul_le_mul hρθ_abs hρr_abs (abs_nonneg _) hstep_nn
          _ = step_norm ^ 2 := (sq _).symm
      have hden : (1 / 4 : ℝ) ≤ rk * (rk - ρr) := by
        calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
          _ ≤ rk * (rk - ρr) := mul_le_mul (by linarith) hrk_sub_gt.le (by norm_num) hrk_pos.le
      calc |ρθ| * |ρr| ≤ step_norm ^ 2 := hnum
        _ = 4 * step_norm ^ 2 * (1 / 4) := by ring
        _ ≤ 4 * step_norm ^ 2 * (rk * (rk - ρr)) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
    have htri : |Real.arctan u - ρθ / rk| ≤ |Real.arctan u - u| + |u - ρθ / rk| :=
      abs_sub_le _ _ _
    linarith [mul_le_mul_of_nonneg_left hstep_sq_le (by norm_num : (0 : ℝ) ≤ 6)]
  have hT5 : |Real.log (sk1 / sk) - ρr / sk| ≤ 3 * K_step ^ 2 * sk ^ a := by
    set tk := (sk1 - sk) / sk
    have h1_add : 1 + tk = sk1 / sk := by dsimp only [tk]; field_simp [hsk_pos.ne']; ring
    have htk_abs : |tk| ≤ 1 / 2 := by
      dsimp only [tk]
      rw [abs_div, abs_of_pos hsk_pos, div_le_iff₀ hsk_pos]
      linarith
    have hlog1 : |Real.log (sk1 / sk) - tk| ≤ 2 * K_step ^ 2 * sk ^ a := by
      rw [← h1_add]
      have htk_le : |tk| ≤ K_step * sk ^ (a - 1) := by
        dsimp only [tk]
        rw [abs_div, abs_of_pos hsk_pos]
        have hdiv : sk ^ a / sk = sk ^ (a - 1) := by
          have ha1 : a = (a - 1) + 1 := by omega
          conv_lhs => rw [ha1, pow_succ]
          field_simp [hsk_pos.ne']
        calc |sk1 - sk| / sk ≤ (K_step * sk ^ a) / sk :=
              div_le_div_of_nonneg_right (hds_abs.trans hstep_le) hsk_pos.le
          _ = K_step * (sk ^ a / sk) := by ring
          _ = K_step * sk ^ (a - 1) := by rw [hdiv]
      have hpow : sk ^ (2 * (a - 1)) ≤ sk ^ a :=
        pow_le_pow_of_le_one hsk_pos.le hsk_le1 (by omega)
      calc |Real.log (1 + tk) - tk|
          ≤ 2 * tk ^ 2 := abs_log_one_add_sub_le htk_abs
        _ = 2 * |tk| ^ 2 := by rw [sq_abs]
        _ ≤ 2 * (K_step * sk ^ (a - 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) htk_le 2) (by norm_num)
        _ = 2 * K_step ^ 2 * sk ^ (2 * (a - 1)) := by
            rw [mul_pow, ← pow_mul, mul_comm (a - 1) 2]; ring
        _ ≤ 2 * K_step ^ 2 * sk ^ a := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hlog2 : |tk - ρr / sk| ≤ K_step ^ 2 * sk ^ a := by
      have hnum_eq : sk1 - sk - ρr = (rk - ρr) - Real.sqrt ((rk - ρr) ^ 2 + ρθ ^ 2) := by
        rw [hdyn_s1, hrk_eq]; ring
      have hdiff_tk : tk - ρr / sk = (sk1 - sk - ρr) / sk := by dsimp [tk]; ring
      have hnum_le : |sk1 - sk - ρr| ≤ step_norm ^ 2 := by
        rw [hnum_eq, abs_sub_comm]
        have hsq := abs_sqrt_add_sq_sub_le hrk_sub_pos (β := ρθ)
        have hdiv_le : ρθ ^ 2 / (2 * (rk - ρr)) ≤ ρθ ^ 2 :=
          div_le_self (sq_nonneg ρθ) (by linarith)
        have hρθ_sq : ρθ ^ 2 ≤ step_norm ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρθ_abs 2
        linarith
      have hstep_sq_div : step_norm ^ 2 / sk ≤ K_step ^ 2 * sk ^ a := by
        have h1 : step_norm ^ 2 ≤ K_step ^ 2 * sk ^ (2 * a) := by
          calc step_norm ^ 2 ≤ (K_step * sk ^ a) ^ 2 := pow_le_pow_left₀ hstep_nn hstep_le 2
            _ = K_step ^ 2 * sk ^ (2 * a) := by rw [mul_pow, ← pow_mul, mul_comm a 2]
        have hdiv : sk ^ (2 * a) / sk = sk ^ (2 * a - 1) := by
          have h2a : 2 * a = (2 * a - 1) + 1 := by omega
          conv_lhs => rw [h2a, pow_succ]
          field_simp [hsk_pos.ne']
        have hpow : sk ^ (2 * a - 1) ≤ sk ^ a :=
          pow_le_pow_of_le_one hsk_pos.le hsk_le1 (by omega)
        calc step_norm ^ 2 / sk ≤ (K_step ^ 2 * sk ^ (2 * a)) / sk :=
              div_le_div_of_nonneg_right h1 hsk_pos.le
          _ = K_step ^ 2 * (sk ^ (2 * a) / sk) := by ring
          _ = K_step ^ 2 * sk ^ (2 * a - 1) := by rw [hdiv]
          _ ≤ K_step ^ 2 * sk ^ a := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      rw [hdiff_tk, abs_div, abs_of_pos hsk_pos]
      exact (div_le_div_of_nonneg_right hnum_le hsk_pos.le).trans hstep_sq_div
    have htri : |Real.log (sk1 / sk) - ρr / sk| ≤
        |Real.log (sk1 / sk) - tk| + |tk - ρr / sk| := abs_sub_le _ _ _
    linarith
  have hT6 : C * |sk ^ (d + 1) - sk1 ^ (d + 1)| ≤
      C * ((d + 1 : ℕ) : ℝ) * (2 ^ d : ℝ) * K_step * sk ^ a := by
    have hsk1_le_2sk : sk1 ≤ 2 * sk := by linarith [le_abs_self (sk1 - sk)]
    have hpow_diff := abs_pow_succ_sub_le d hsk_pos.le hsk1_pos.le
      (by linarith : sk ≤ 2 * sk) hsk1_le_2sk
    have hpow_ad : sk ^ (a + d) ≤ sk ^ a :=
      pow_le_pow_of_le_one hsk_pos.le hsk_le1 (by omega)
    rw [abs_sub_comm sk sk1] at hpow_diff
    have hd_step : ((d + 1 : ℕ) : ℝ) * (2 * sk) ^ d * |sk1 - sk| ≤
        ((d + 1 : ℕ) : ℝ) * (2 ^ d : ℝ) * K_step * sk ^ (a + d) := by
      calc ((d + 1 : ℕ) : ℝ) * (2 * sk) ^ d * |sk1 - sk|
          ≤ ((d + 1 : ℕ) : ℝ) * (2 * sk) ^ d * (K_step * sk ^ a) :=
            mul_le_mul_of_nonneg_left (hds_abs.trans hstep_le) (by positivity)
        _ = ((d + 1 : ℕ) : ℝ) * (2 ^ d : ℝ) * K_step * sk ^ (a + d) := by
            rw [mul_pow, pow_add]; ring
    calc C * |sk ^ (d + 1) - sk1 ^ (d + 1)|
        ≤ C * (((d + 1 : ℕ) : ℝ) * (2 ^ d : ℝ) * K_step * sk ^ (a + d)) :=
          mul_le_mul_of_nonneg_left (hpow_diff.trans hd_step) hC_pos.le
      _ = C * ((d + 1 : ℕ) : ℝ) * (2 ^ d : ℝ) * K_step * sk ^ (a + d) := by ring
      _ ≤ C * ((d + 1 : ℕ) : ℝ) * (2 ^ d : ℝ) * K_step * sk ^ a :=
          mul_le_mul_of_nonneg_left hpow_ad
            (mul_nonneg (by positivity) hKstep_nn)
  have htri_all : |βk1| ≤ |βk * (1 - Λk)| + |Pk * ζr| + |(Real.sin βk - βk) * Λk| +
      |Real.arctan (ρθ / (rk - ρr)) - ρθ / rk| + |Real.log (sk1 / sk) - ρr / sk| := by
    rw [hβ_eq]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    exact abs_add_le _ _
  have hsk_shift : C * sk ^ (d + 1) ≤ C * sk1 ^ (d + 1) + C * |sk ^ (d + 1) - sk1 ^ (d + 1)| := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (sk ^ (d + 1) - sk1 ^ (d + 1))) hC_pos.le]
  have hcomb : |βk1| ≤ C * sk1 ^ (d + 1) - c₀ * sk ^ (a - 1) + K_rem * sk ^ a := by
    rw [hKrem_def]
    linarith [htri_all, hT1, hT2, hT3, hT4, hT5, hT6, hsk_shift]
  have hrem_le : K_rem * sk ^ a ≤ c₀ * sk ^ (a - 1) := by
    have ha_split : sk ^ a = sk * sk ^ (a - 1) := by
      have ha1 : a = (a - 1) + 1 := by omega
      conv_lhs => rw [ha1, pow_succ, mul_comm]
    have hK_sk : K_rem * sk ≤ c₀ :=
      (mul_le_mul_of_nonneg_left hsk_le hKrem_nn).trans hs0_rem
    rw [ha_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK_sk (pow_nonneg hsk_pos.le _)
  linarith

/-- Quantitative contraction of the logarithmic spiral phase `|β_k| ≤ C * s_k ^ (a - b + 1)` and
vanishing of both `β_k` and `|θ_k - θ_{k+1}|` for any fixed damping parameter
`δ ≥ spiralDeltaZero a b L` and sufficiently small initial distance `s₀ ∈ (0, s_max')` uniform
across all three AdaGrad variants (`3 ≤ b`, `b - 1 < a`). -/
theorem spiralPhaseSeq_bound_of_le {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a)
    {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsLSmooth L f)
    (hext : ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ,
      f x = mexicanHatTilde a b x)
    {δ : ℝ} (hδ : spiralDeltaZero a b L ≤ δ) :
    ∃ C > 0, ∃ s_max' ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ∀ (variant : AdaGradVariant) {s₀ : ℝ}, s₀ ∈ Set.Ioo 0 s_max' →
        let θ₀ := -Real.log s₀
        let x₀ := (1 - s₀) • polarRadialVec θ₀
        let x := adaGradIter variant f δ 1 x₀
        (∀ k, |spiralPhaseSeq x θ₀ k| ≤ C * (spiralDistSeq x k) ^ (a - b + 1)) ∧
          Tendsto (spiralPhaseSeq x θ₀) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ |polarAngleSeq x θ₀ k - polarAngleSeq x θ₀ (k + 1)|) atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range f) := bddBelow_of_isLSmooth_eq_mexicanHatTilde hf hext
  set f_star := sInf (Set.range f)
  have hf_star_nonpos : f_star ≤ 0 := by
    have hc : polarRadialVec 0 ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ := by
      rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_polarRadialVec]; norm_num
    have hf0 : f (polarRadialVec 0) = 0 := by
      rw [hext _ hc, mexicanHatTilde_eq_zero_of_one_le_norm (by simp)]
    exact (csInf_le hbdd (mem_range_self (polarRadialVec 0))).trans hf0.le
  have hLδ : L ≤ δ := (le_spiralDeltaZero_left a b L).trans hδ
  have hMδ : 4 * ((a + 2 * b + 4 : ℕ) : ℝ) ≤ δ := (le_spiralDeltaZero_right a b L).trans hδ
  have hδ_ge16 : 16 ≤ δ := by
    have : (4 : ℝ) ≤ ((a + 2 * b + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 4 (a + 2 * b)
    linarith
  have hδ_pos : 0 < δ := by linarith
  set lamMin : ℝ := 1 / (δ + 1 - f_star)
  have hlam_pos : 0 < lamMin := by
    have : 0 < δ + 1 - f_star := by linarith
    positivity
  set C : ℝ := 4 * ((a + 1 : ℕ) : ℝ) / (δ * lamMin)
  have hC_pos : 0 < C := by
    have ha1 : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
    positivity
  set c₀ : ℝ := 2 * ((a + 1 : ℕ) : ℝ) / δ
  have hc₀_pos : 0 < c₀ := by
    have ha1 : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
    positivity
  have hClam : C * lamMin = 2 * c₀ := by
    dsimp [C, c₀]
    field_simp [hδ_pos.ne', hlam_pos.ne']
    ring
  set d : ℕ := a - b
  have hd_eq : a - b + 1 = d + 1 := by omega
  set K_g : ℝ := ((a + 1 : ℕ) : ℝ) + (b : ℝ) * C ^ 2 + 2 * C
  set K_step : ℝ := K_g / δ
  set K_rem : ℝ :=
    (b : ℝ) * C ^ 2 / δ + C ^ 3 / (3 * δ) + 9 * K_step ^ 2 +
      C * ((d + 1 : ℕ) : ℝ) * (2 ^ d : ℝ) * K_step
  have hK_rem_nn : 0 ≤ K_rem := by positivity
  set s_max' : ℝ := min (1 / 8) (c₀ / (K_rem + 1))
  have hs_max'_pos : 0 < s_max' := lt_min (by norm_num) (by positivity)
  have hs_max'_lt : s_max' < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨C, hC_pos, s_max', ⟨hs_max'_pos, hs_max'_lt⟩, fun variant {s₀} hs₀ ↦ ?_⟩
  intro θ₀ x₀ x
  have hs₀_pos : 0 < s₀ := hs₀.1
  have hs₀_lt_max : s₀ < s_max' := hs₀.2
  have hs₀_Ioo : s₀ ∈ Set.Ioo (0 : ℝ) (1 / 4) := ⟨hs₀_pos, hs₀_lt_max.trans hs_max'_lt⟩
  have hs0_rem : K_rem * s₀ ≤ c₀ := by
    have hs0_le_frac : s₀ ≤ c₀ / (K_rem + 1) := hs₀_lt_max.le.trans (min_le_right _ _)
    have hmul : s₀ * (K_rem + 1) ≤ c₀ := (le_div_iff₀ (by positivity)).1 hs0_le_frac
    nlinarith [hs₀_pos]
  obtain ⟨htrap, hstep_bound, hpol, htend_s⟩ :=
    trapping_spiralDistSeq_of_le hb hab hL hf hext variant hδ hs₀_Ioo
  have hfx0_le : f x₀ ≤ 1 := by
    have hx0_norm : ‖x₀‖ = 1 - s₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs₀_Ioo.2]),
        norm_polarRadialVec, mul_one]
    have hx0_c : x₀ ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ := by
      rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, hx0_norm]; linarith [hs₀_Ioo.2]
    rw [hext x₀ hx0_c, mexicanHatTilde_polar_neg_log hs₀_pos (by linarith [hs₀_Ioo.2])]
    exact pow_le_one₀ hs₀_pos.le (by linarith [hs₀_Ioo.2])
  have hβ_bound : ∀ k, |spiralPhaseSeq x θ₀ k| ≤ C * (spiralDistSeq x k) ^ (d + 1) := by
    intro k
    induction k with
    | zero =>
      have hx0_eq : x 0 = x₀ := adaGradIter_zero variant f δ 1 x₀
      have hs0_eq : spiralDistSeq x 0 = s₀ := by
        rw [spiralDistSeq_apply, polarRadius_apply, hx0_eq, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith [hs₀_Ioo.2]), norm_polarRadialVec, mul_one, sub_sub_cancel]
      have hβ0 : spiralPhaseSeq x θ₀ 0 = 0 := by
        rw [spiralPhaseSeq_apply, polarAngleSeq_zero, hs0_eq]
        dsimp [θ₀]; ring
      rw [hβ0, abs_zero]
      exact mul_nonneg hC_pos.le (pow_nonneg (htrap 0).1.le _)
    | succ k ih =>
      set sk := spiralDistSeq x k
      set sk1 := spiralDistSeq x (k + 1)
      set rk := polarRadius (x k)
      set θk := polarAngleSeq x θ₀ k
      set βk := spiralPhaseSeq x θ₀ k
      set Γk := adaGradPrecond variant f δ 1 x₀ k
      set gk := gradient f (x k)
      set step := Γk.toEuclideanLin gk
      set ρr := ⟪polarRadialVec θk, step⟫_ℝ
      set ρθ := ⟪polarTangentVec θk, step⟫_ℝ
      have hsk_pos : 0 < sk := (htrap k).1
      have hsk_le : sk ≤ s₀ := (htrap k).2
      have hsk1_pos : 0 < sk1 := (htrap (k + 1)).1
      have hsk_lt14 : sk < 1 / 4 := hsk_le.trans_lt hs₀_Ioo.2
      have hrk_eq : rk = 1 - sk := by simp [rk, sk]
      have hrk_pos : 0 < rk := by linarith
      have hrk_lt1 : rk < 1 := by linarith
      have hstep_16 : ‖x (k + 1) - x k‖ ≤ (1 / 16) * sk := hstep_bound k
      have hdiff_step : x (k + 1) - x k = -step := by
        change adaGradIter variant f δ 1 x₀ (k + 1) - x k = -step
        rw [adaGradIter_succ, one_smul]; abel
      have hstep_norm_eq : ‖step‖ = ‖x (k + 1) - x k‖ := by rw [hdiff_step, norm_neg]
      have hρr_abs : |ρr| ≤ ‖step‖ := by
        simpa using abs_real_inner_le_norm (polarRadialVec θk) step
      have hρθ_abs : |ρθ| ≤ ‖step‖ := by
        simpa using abs_real_inner_le_norm (polarTangentVec θk) step
      have hρr_lt_rk : ρr < rk := by
        have : ρr ≤ (1 / 16) * sk :=
          (le_abs_self ρr).trans ((hρr_abs.trans hstep_norm_eq.le).trans hstep_16)
        linarith
      obtain ⟨hdyn_s1, _, hdyn_β1, _⟩ :=
        adaGrad_polar_dynamics_step variant f δ x₀ θ₀ k (hpol k) hrk_pos hsk_pos hsk1_pos
          hρr_lt_rk
      obtain ⟨hΓ_norm, hΓ_inner, hΓ_quad⟩ :=
        precond_norm_and_inner_bounds hL hf hbdd variant hLδ x₀ hfx0_le k
      set Pk : ℝ := -((a + 1 : ℕ) : ℝ) * sk ^ a - (b : ℝ) * sk ^ (b - 1) * (1 - Real.cos βk)
      set ζk : EuclideanSpace ℝ (Fin 2) :=
        (1 / sk) • polarRadialVec θk - (1 / rk) • polarTangentVec θk
      have hgk_eq : gk = Pk • polarRadialVec θk - (sk ^ b * Real.sin βk) • ζk := by
        have hnorm_xk : 1 / 2 < ‖x k‖ := by
          have : ‖x k‖ = rk := (polarRadius_apply (x k)).symm
          linarith
        have h1 : gk = gradient (mexicanHatTilde a b) (rk • polarRadialVec θk) := by
          dsimp only [gk]
          rw [gradient_eq_mexicanHatTilde_of_lt_norm hext hnorm_xk, ← hpol k]
        rw [h1, gradient_mexicanHatTilde_polar (by omega) hrk_pos hrk_lt1]
        have h1mr : 1 - rk = sk := by linarith
        have hβ_eq : θk + Real.log sk = βk := (spiralPhaseSeq_apply x θ₀ k).symm
        have hpow_sk : sk ^ b * (1 / sk) = sk ^ (b - 1) := by
          have hb1 : b = (b - 1) + 1 := by omega
          conv_lhs => rw [hb1, pow_succ]
          field_simp [hsk_pos.ne']
        rw [h1mr, hβ_eq]
        ext i; simp only [Pk, ζk, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        calc (-((a + 1 : ℕ) : ℝ) * sk ^ a - (b : ℝ) * sk ^ (b - 1) * (1 - Real.cos βk) -
                sk ^ (b - 1) * Real.sin βk) * (polarRadialVec θk).ofLp i +
              sk ^ b * Real.sin βk / rk * (polarTangentVec θk).ofLp i
            = (-((a + 1 : ℕ) : ℝ) * sk ^ a - (b : ℝ) * sk ^ (b - 1) * (1 - Real.cos βk)) *
                (polarRadialVec θk).ofLp i -
              (sk ^ b * (1 / sk)) * Real.sin βk * (polarRadialVec θk).ofLp i +
              sk ^ b * Real.sin βk * (1 / rk * (polarTangentVec θk).ofLp i) := by
                rw [hpow_sk]; ring
          _ = _ := by ring
      have hζ_sq : ‖ζk‖ ^ 2 = (1 / sk) ^ 2 + (1 / rk) ^ 2 := by
        have hn : ‖ζk‖ = Real.sqrt ((1 / sk) ^ 2 + (-(1 / rk)) ^ 2) := by
          dsimp only [ζk]
          rw [sub_eq_add_neg, ← neg_smul, norm_polar_linComb]
        rw [hn, neg_sq, Real.sq_sqrt (by positivity)]
      have hinv_rk_le : 1 / rk ≤ 1 / sk := one_div_le_one_div_of_le hsk_pos (by linarith)
      have hζ_sq_lo : 1 / sk ^ 2 ≤ ‖ζk‖ ^ 2 := by
        rw [hζ_sq, one_div_pow]; linarith [sq_nonneg (1 / rk)]
      have hζ_sq_hi : ‖ζk‖ ^ 2 ≤ 2 / sk ^ 2 := by
        have hsq_rk : (1 / rk) ^ 2 ≤ (1 / sk) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hinv_rk_le 2
        rw [hζ_sq]
        calc (1 / sk) ^ 2 + (1 / rk) ^ 2 ≤ (1 / sk) ^ 2 + (1 / sk) ^ 2 := add_le_add_right hsq_rk _
          _ = 2 / sk ^ 2 := by ring
      have hζ_norm_le : ‖ζk‖ ≤ 2 / sk := by
        dsimp only [ζk]
        calc ‖(1 / sk) • polarRadialVec θk - (1 / rk) • polarTangentVec θk‖
            ≤ ‖(1 / sk) • polarRadialVec θk‖ + ‖(1 / rk) • polarTangentVec θk‖ := norm_sub_le _ _
          _ = 1 / sk + 1 / rk := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_polarRadialVec,
                norm_polarTangentVec, mul_one, mul_one, abs_of_pos (one_div_pos.2 hsk_pos),
                abs_of_pos (one_div_pos.2 hrk_pos)]
          _ ≤ 1 / sk + 1 / sk := add_le_add_right hinv_rk_le _
          _ = 2 / sk := by ring
      set Λk : ℝ := sk ^ b * ⟪ζk, Γk.toEuclideanLin ζk⟫_ℝ
      have hsk_b_cancel : sk ^ b * (1 / sk ^ 2) = sk ^ (b - 2) := by
        have hb2 : b = (b - 2) + 2 := by omega
        conv_lhs => rw [hb2, pow_add]
        field_simp [hsk_pos.ne']
      have hΛ_lo : lamMin * sk ^ (b - 2) ≤ Λk := by
        calc lamMin * sk ^ (b - 2)
            = sk ^ b * (lamMin * (1 / sk ^ 2)) := by rw [← hsk_b_cancel]; ring
          _ ≤ sk ^ b * (lamMin * ‖ζk‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hζ_sq_lo hlam_pos.le) (pow_nonneg hsk_pos.le b)
          _ ≤ Λk := mul_le_mul_of_nonneg_left (hΓ_quad ζk).1 (pow_nonneg hsk_pos.le b)
      have hΛ_hi : Λk ≤ (2 / δ) * sk ^ (b - 2) := by
        calc Λk ≤ sk ^ b * ((1 / δ) * ‖ζk‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hΓ_quad ζk).2 (pow_nonneg hsk_pos.le b)
          _ ≤ sk ^ b * ((1 / δ) * (2 / sk ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hζ_sq_hi (by positivity)) (pow_nonneg hsk_pos.le b)
          _ = (2 / δ) * (sk ^ b * (1 / sk ^ 2)) := by ring
          _ = (2 / δ) * sk ^ (b - 2) := by rw [hsk_b_cancel]
      set ζr : ℝ := ⟪ζk, Γk.toEuclideanLin (polarRadialVec θk)⟫_ℝ
      have hζr_abs : |ζr| ≤ 2 / (δ * sk) := by
        calc |ζr| ≤ (1 / δ) * ‖ζk‖ * ‖polarRadialVec θk‖ := hΓ_inner ζk _
          _ ≤ (1 / δ) * (2 / sk) * 1 := by
              rw [norm_polarRadialVec]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hζ_norm_le (by positivity)) zero_le_one
          _ = 2 / (δ * sk) := by ring
      have hgk_le : ‖gk‖ ≤ |Pk| + sk ^ b * |Real.sin βk| * (2 / sk) := by
        rw [hgk_eq]
        calc ‖Pk • polarRadialVec θk - (sk ^ b * Real.sin βk) • ζk‖
            ≤ ‖Pk • polarRadialVec θk‖ + ‖(sk ^ b * Real.sin βk) • ζk‖ := norm_sub_le _ _
          _ = |Pk| + sk ^ b * |Real.sin βk| * ‖ζk‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_polarRadialVec,
                mul_one, abs_mul, abs_of_nonneg (pow_nonneg hsk_pos.le b)]
          _ ≤ |Pk| + sk ^ b * |Real.sin βk| * (2 / sk) :=
              add_le_add_right
                (mul_le_mul_of_nonneg_left hζ_norm_le (by positivity)) _
      have hds_abs : |sk1 - sk| ≤ ‖step‖ := by
        have htri1 : ‖x (k + 1)‖ - ‖x k‖ ≤ ‖x (k + 1) - x k‖ := norm_sub_norm_le (x (k + 1)) (x k)
        have htri2 : ‖x k‖ - ‖x (k + 1)‖ ≤ ‖x (k + 1) - x k‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le (x k) (x (k + 1))
        have hsub : sk1 - sk = ‖x k‖ - ‖x (k + 1)‖ := by
          simp only [sk1, sk, spiralDistSeq_apply, polarRadius_apply]; ring
        rw [hsub, hstep_norm_eq, abs_le]
        exact ⟨by linarith, htri2⟩
      have hβ_succ_eq : spiralPhaseSeq x θ₀ (k + 1) =
          βk * (1 - Λk) + Pk * ζr - (Real.sin βk - βk) * Λk -
            (Real.arctan (ρθ / (rk - ρr)) - ρθ / rk) + (Real.log (sk1 / sk) - ρr / sk) := by
        have h1 : ⟪ζk, step⟫_ℝ = ρr / sk - ρθ / rk := by
          dsimp only [ζk, ρr, ρθ]
          rw [inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real]; ring
        have h2 : step = Pk • Γk.toEuclideanLin (polarRadialVec θk) -
            (sk ^ b * Real.sin βk) • Γk.toEuclideanLin ζk := by
          dsimp only [step]; rw [hgk_eq, map_sub, map_smul, map_smul]
        have hlin_id : ρr / sk - ρθ / rk = Pk * ζr - Real.sin βk * Λk := by
          rw [← h1, h2, inner_sub_right, inner_smul_right, inner_smul_right]
          dsimp only [Λk, ζr]; ring
        have hdyn_β1' : spiralPhaseSeq x θ₀ (k + 1) =
            βk - Real.arctan (ρθ / (rk - ρr)) + Real.log (sk1 / sk) := hdyn_β1
        rw [hdyn_β1']; linarith [hlin_id]
      exact phase_contraction_one_step hb hab rfl hδ_ge16 hlam_pos hC_pos rfl hClam rfl rfl rfl
        hs0_rem hsk_pos hsk_le hs₀_Ioo.2 hsk1_pos hrk_eq (norm_nonneg step)
        (hstep_norm_eq.trans_le hstep_16) hρr_abs hρθ_abs hds_abs hdyn_s1 rfl hgk_le
        (hΓ_norm gk) hζr_abs hΛ_lo hΛ_hi hβ_succ_eq ih
  have hβ_bound' : ∀ k, |spiralPhaseSeq x θ₀ k| ≤ C * (spiralDistSeq x k) ^ (a - b + 1) := by
    simpa only [hd_eq] using hβ_bound
  have htend_β : Tendsto (spiralPhaseSeq x θ₀) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun k ↦ C * (spiralDistSeq x k) ^ (a - b + 1)) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : a - b + 1 ≠ 0)] using (htend_s.pow (a - b + 1)).const_mul C
    exact squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using hβ_bound' k) hlim_rhs
  have htend_Δθ : Tendsto (fun k ↦ |polarAngleSeq x θ₀ k - polarAngleSeq x θ₀ (k + 1)|)
      atTop (𝓝 0) := by
    have hΔ_le : ∀ k, |polarAngleSeq x θ₀ k - polarAngleSeq x θ₀ (k + 1)| ≤
        (1 / 8) * spiralDistSeq x k := fun k ↦ by
      set sk := spiralDistSeq x k
      set rk := polarRadius (x k)
      set θk := polarAngleSeq x θ₀ k
      set step := (adaGradPrecond variant f δ 1 x₀ k).toEuclideanLin (gradient f (x k))
      set ρr := ⟪polarRadialVec θk, step⟫_ℝ
      set ρθ := ⟪polarTangentVec θk, step⟫_ℝ
      have hsk_pos : 0 < sk := (htrap k).1
      have hsk_le : sk ≤ s₀ := (htrap k).2
      have hrk_gt : 3 / 4 < rk := by
        have : rk = 1 - sk := by simp [rk, sk]
        linarith [hs₀_Ioo.2]
      have hdiff_step : x (k + 1) - x k = -step := by
        change adaGradIter variant f δ 1 x₀ (k + 1) - x k = -step
        rw [adaGradIter_succ, one_smul]; abel
      have hstep_16 : ‖step‖ ≤ (1 / 16) * sk := by
        rw [← norm_neg, ← hdiff_step]; exact hstep_bound k
      have hρr_le : ρr ≤ (1 / 16) * sk :=
        (le_abs_self ρr).trans ((by simpa using abs_real_inner_le_norm (polarRadialVec θk) step :
          |ρr| ≤ ‖step‖).trans hstep_16)
      have hρθ_abs : |ρθ| ≤ (1 / 16) * sk :=
        (by simpa using abs_real_inner_le_norm (polarTangentVec θk) step :
          |ρθ| ≤ ‖step‖).trans hstep_16
      have hrk_sub_gt : 1 / 2 < rk - ρr := by linarith [hs₀_Ioo.2]
      have hrk_sub_pos : 0 < rk - ρr := by linarith
      obtain ⟨_, hdyn_θ1, _, _⟩ :=
        adaGrad_polar_dynamics_step variant f δ x₀ θ₀ k (hpol k) (by linarith) hsk_pos
          (htrap (k + 1)).1 (by linarith)
      have hsub_θ : θk - polarAngleSeq x θ₀ (k + 1) = Real.arctan (ρθ / (rk - ρr)) := by
        have hdyn_θ1' : polarAngleSeq x θ₀ (k + 1) = θk - Real.arctan (ρθ / (rk - ρr)) := hdyn_θ1
        linarith
      rw [hsub_θ]
      calc |Real.arctan (ρθ / (rk - ρr))|
          ≤ |ρθ / (rk - ρr)| := Real.abs_arctan_le_abs
        _ = |ρθ| / (rk - ρr) := by rw [abs_div, abs_of_pos hrk_sub_pos]
        _ ≤ ((1 / 16) * sk) / (1 / 2) :=
            div_le_div₀ (by positivity) hρθ_abs (by norm_num) hrk_sub_gt.le
        _ = (1 / 8) * sk := by ring
    exact squeeze_zero (fun _ ↦ abs_nonneg _) hΔ_le
      (by simpa using htend_s.const_mul (1 / 8 : ℝ))
  exact ⟨hβ_bound', htend_β, htend_Δθ⟩

/-- Combined unit-ball trapping, logarithmic spiral phase bound `|β_k| ≤ C * s_k ^ (a - b + 1)`,
and vanishing limits `s_k → 0`, `β_k → 0`, and `|θ_k - θ_{k+1}| → 0` for sufficiently large `δ ≥ δ₀`
and sufficiently small `s₀ ∈ (0, s_max')` along `θ₀ = -log s₀` (`3 ≤ b`, `b - 1 < a`). -/
theorem bound_and_tendsto_spiralPhaseSeq {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a)
    {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsLSmooth L f)
    (hext : ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ,
      f x = mexicanHatTilde a b x) :
    ∃ δ₀ > 0, ∀ {δ : ℝ}, δ₀ ≤ δ → ∃ C > 0, ∃ s_max' ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ∀ (variant : AdaGradVariant) {s₀ : ℝ}, s₀ ∈ Set.Ioo 0 s_max' →
        let θ₀ := -Real.log s₀
        let x₀ := (1 - s₀) • polarRadialVec θ₀
        let x := adaGradIter variant f δ 1 x₀
        (∀ k, 0 < spiralDistSeq x k ∧ spiralDistSeq x k ≤ s₀) ∧
          (∀ k, |spiralPhaseSeq x θ₀ k| ≤ C * (spiralDistSeq x k) ^ (a - b + 1)) ∧
          Tendsto (spiralPhaseSeq x θ₀) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ |polarAngleSeq x θ₀ k - polarAngleSeq x θ₀ (k + 1)|) atTop (𝓝 0) := by
  refine ⟨spiralDeltaZero a b L, spiralDeltaZero_pos a b L, fun {δ} hδ ↦ ?_⟩
  obtain ⟨C, hC, s_max', hs_max', hphase⟩ := spiralPhaseSeq_bound_of_le hb hab hL hf hext hδ
  refine ⟨C, hC, s_max', hs_max', fun variant {s₀} hs₀ ↦ ?_⟩
  obtain ⟨htrap, _, _, _⟩ :=
    trapping_spiralDistSeq_of_le hb hab hL hf hext variant hδ ⟨hs₀.1, hs₀.2.trans hs_max'.2⟩
  obtain ⟨hbnd, htend_β, htend_Δ⟩ := hphase variant hs₀
  exact ⟨htrap, hbnd, htend_β, htend_Δ⟩

/-! ### 3. Main Spiral Behavior Theorem and Iterate Non-Convergence -/

/-- For any `3 ≤ b`, `b - 1 < a`, `variant : AdaGradVariant`, and any `L`-smooth function `f` on
`ℝ²` agreeing with `mexicanHatTilde a b` outside `Metric.ball 0 (1 / 2)`, there exist an initial
point `x₀`, polar angle `θ₀` with `x₀ = ‖x₀‖ • polarRadialVec θ₀`, step size `η > 0`, and damping
constant `δ > 0` such that the AdaGrad iterates `x_k` satisfy all four spiral properties:
1. `r_k < 1` (equivalently `s_k = 1 - r_k > 0`) and `x_k = r_k • polarRadialVec θ_k` for all `k`,
2. `r_k → 1` (equivalently `s_k → 0`),
3. `θ_k + log (1 - r_k) → 0`,
4. `|θ_k - θ_{k+1}| → 0`. -/
theorem exists_spiral_behavior_adaGrad {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a)
    {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsLSmooth L f)
    (hext : ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ,
      f x = mexicanHatTilde a b x)
    (variant : AdaGradVariant) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ η δ : ℝ),
      0 < η ∧ 0 < δ ∧ x₀ = ‖x₀‖ • polarRadialVec θ₀ ∧
        let x := adaGradIter variant f δ η x₀
        (∀ k, polarRadius (x k) < 1 ∧ 0 < spiralDistSeq x k ∧
          x k = polarRadius (x k) • polarRadialVec (polarAngleSeq x θ₀ k)) ∧
        (Tendsto (fun k ↦ polarRadius (x k)) atTop (𝓝 1) ∧
          Tendsto (spiralDistSeq x) atTop (𝓝 0)) ∧
        Tendsto (fun k ↦ polarAngleSeq x θ₀ k + Real.log (1 - polarRadius (x k))) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ |polarAngleSeq x θ₀ k - polarAngleSeq x θ₀ (k + 1)|) atTop (𝓝 0) := by
  set δ := spiralDeltaZero a b L
  obtain ⟨C, _, s_max', hs_max', hphase⟩ :=
    spiralPhaseSeq_bound_of_le hb hab hL hf hext (le_rfl : spiralDeltaZero a b L ≤ δ)
  set s₀ := s_max' / 2
  have hs₀_mem : s₀ ∈ Set.Ioo 0 s_max' := ⟨half_pos hs_max'.1, half_lt_self hs_max'.1⟩
  have hs₀_Ioo : s₀ ∈ Set.Ioo (0 : ℝ) (1 / 4) := ⟨hs₀_mem.1, hs₀_mem.2.trans hs_max'.2⟩
  set θ₀ := -Real.log s₀
  set x₀ := (1 - s₀) • polarRadialVec θ₀
  have hx₀_pol : x₀ = ‖x₀‖ • polarRadialVec θ₀ := by
    have hnorm : ‖x₀‖ = 1 - s₀ := by
      dsimp only [x₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs₀_Ioo.2]),
        norm_polarRadialVec, mul_one]
    rw [hnorm]
  obtain ⟨htrap, _, hpol, htend_s⟩ :=
    trapping_spiralDistSeq_of_le hb hab hL hf hext variant le_rfl hs₀_Ioo
  obtain ⟨_, htend_β, htend_Δ⟩ := hphase variant hs₀_mem
  have htend_r : Tendsto (fun k ↦ polarRadius (adaGradIter variant f δ 1 x₀ k)) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub htend_s
    simpa [spiralDistSeq_apply] using hsub
  refine ⟨x₀, θ₀, 1, δ, zero_lt_one, spiralDeltaZero_pos a b L, hx₀_pol, ?_,
    ⟨htend_r, htend_s⟩, ?_, htend_Δ⟩
  · intro k
    have hs_pos : 0 < spiralDistSeq (adaGradIter variant f δ 1 x₀) k := (htrap k).1
    have hr_lt : polarRadius (adaGradIter variant f δ 1 x₀ k) < 1 := by
      have := spiralDistSeq_apply (adaGradIter variant f δ 1 x₀) k
      linarith
    exact ⟨hr_lt, hs_pos, hpol k⟩
  · exact htend_β.congr fun k ↦ by
      rw [spiralPhaseSeq_apply, spiralDistSeq_apply]

/-- Specialization of `exists_spiral_behavior_adaGrad` to the concrete globally `C²` and `L`-smooth
extension `mexicanHatSmoothExt a b` (`3 ≤ b`, `b - 1 < a`). -/
theorem exists_spiral_behavior_mexicanHatSmoothExt {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a)
    (variant : AdaGradVariant) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ η δ : ℝ),
      0 < η ∧ 0 < δ ∧ x₀ = ‖x₀‖ • polarRadialVec θ₀ ∧
        let x := adaGradIter variant (mexicanHatSmoothExt a b) δ η x₀
        (∀ k, polarRadius (x k) < 1 ∧ 0 < spiralDistSeq x k ∧
          x k = polarRadius (x k) • polarRadialVec (polarAngleSeq x θ₀ k)) ∧
        (Tendsto (fun k ↦ polarRadius (x k)) atTop (𝓝 1) ∧
          Tendsto (spiralDistSeq x) atTop (𝓝 0)) ∧
        Tendsto (fun k ↦ polarAngleSeq x θ₀ k + Real.log (1 - polarRadius (x k))) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ |polarAngleSeq x θ₀ k - polarAngleSeq x θ₀ (k + 1)|) atTop (𝓝 0) := by
  obtain ⟨L, hL, hf⟩ := exists_isLSmooth_mexicanHatSmoothExt hb hab
  exact exists_spiral_behavior_adaGrad hb hab hL hf (mexicanHatSmoothExt_eq_on_compl_ball a b)
    variant

private lemma norm_polarRadialVec_sub_le (α β : ℝ) :
    ‖polarRadialVec α - polarRadialVec β‖ ≤ |α - β| := by
  have hsq : ‖polarRadialVec α - polarRadialVec β‖ ^ 2 ≤ |α - β| ^ 2 := by
    have hinner : ⟪polarRadialVec α, polarRadialVec β⟫_ℝ = Real.cos (α - β) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [polarRadialVec_zero_coord, polarRadialVec_one_coord, RCLike.inner_apply,
        conj_trivial, Real.cos_sub]
      ring
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_polarRadialVec_self, inner_polarRadialVec_self, real_inner_comm (polarRadialVec α),
      hinner, sq_abs]
    linarith [one_sub_cos_le_half_sq (α - β)]
  nlinarith [norm_nonneg (polarRadialVec α - polarRadialVec β), abs_nonneg (α - β)]

private lemma polarRadialVec_add_nat_mul_two_pi (φ : ℝ) (m : ℕ) :
    polarRadialVec (φ + (m : ℝ) * (2 * Real.pi)) = polarRadialVec φ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ∀ ψ : ℝ, polarRadialVec (ψ + 2 * Real.pi) = polarRadialVec ψ := fun ψ ↦ by
      ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [Nat.cast_succ, right_distrib, one_mul, ← add_assoc, hstep, ih]

private lemma exists_step_near_target {θ : ℕ → ℝ} {N : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (hlo : θ N ≤ T) (hΔ : ∀ k ≥ N, |θ k - θ (k + 1)| < ε) :
    ∀ d : ℕ, T ≤ θ (N + d) → ∃ k ≥ N, |θ k - T| < ε
  | 0, hhi => ⟨N, le_rfl, by simp [le_antisymm hlo hhi, hε]⟩
  | d + 1, hhi => by
    by_cases hmid : T ≤ θ (N + d)
    · exact exists_step_near_target hε hlo hΔ d hmid
    · push Not at hmid
      rw [← Nat.add_assoc] at hhi
      refine ⟨N + d, Nat.le_add_right N d, ?_⟩
      have hstep := hΔ (N + d) (Nat.le_add_right N d)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have hle : θ (N + d + 1) - θ (N + d) ≤ |θ (N + d) - θ (N + d + 1)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith

/-- Any trajectory `x : ℕ → ℝ²` satisfying the four polar spiral conditions (`r_k < 1`,
`x_k = r_k • polarRadialVec θ_k`, `r_k → 1`, `θ_k + log (1 - r_k) → 0`, and `|θ_k - θ_{k+1}| → 0`)
has unboundedly growing angle `θ_k → +∞` and accumulates at **every** point of the unit circle
`Metric.sphere 0 1`. -/
theorem unitSphere_subset_clusterPt_of_spiral_behavior {x : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : ℝ}
    (hr_lt : ∀ k, polarRadius (x k) < 1)
    (hpol : ∀ k, x k = polarRadius (x k) • polarRadialVec (polarAngleSeq x θ₀ k))
    (hr_lim : Tendsto (fun k ↦ polarRadius (x k)) atTop (𝓝 1))
    (hβ_lim : Tendsto (fun k ↦ polarAngleSeq x θ₀ k + Real.log (1 - polarRadius (x k))) atTop (𝓝 0))
    (hΔ_lim : Tendsto (fun k ↦ |polarAngleSeq x θ₀ k - polarAngleSeq x θ₀ (k + 1)|) atTop (𝓝 0)) :
    Tendsto (polarAngleSeq x θ₀) atTop atTop ∧
      ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, MapClusterPt z atTop x := by
  set θ := polarAngleSeq x θ₀
  set s : ℕ → ℝ := fun k ↦ 1 - polarRadius (x k)
  have hs_pos : ∀ k, 0 < s k := fun k ↦ sub_pos.2 (hr_lt k)
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    simpa [s] using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_lim
  have hneg_log_top : Tendsto (fun k ↦ -Real.log (s k)) atTop atTop :=
    Filter.tendsto_atTop.2 fun B ↦
      (hs_lim.eventually (gt_mem_nhds (Real.exp_pos (-B)))).mono fun k hk ↦ by
        have hlog := Real.log_lt_log (hs_pos k) hk
        rw [Real.log_exp] at hlog
        linarith
  have hθ_top : Tendsto θ atTop atTop :=
    Filter.tendsto_atTop.2 fun B ↦ by
      have hev1 := hβ_lim.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
      have hev2 := hneg_log_top.eventually (Filter.eventually_ge_atTop (B + 1))
      exact (hev1.and hev2).mono fun k ⟨hk1, hk2⟩ ↦ by
        have h1 : -1 < θ k + Real.log (s k) := hk1
        have h2 : B + 1 ≤ -Real.log (s k) := hk2
        linarith
  refine ⟨hθ_top, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ = 1 := by simpa using hz
  obtain ⟨φ, hz_pol⟩ := exists_polarRadialVec z
  rw [hz_norm, one_smul] at hz_pol
  rw [mapClusterPt_iff_frequently]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  rw [Filter.frequently_atTop]
  intro N₀
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    (hr_lim.eventually (Metric.ball_mem_nhds 1 (half_pos hε)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1
    (hΔ_lim.eventually (gt_mem_nhds (half_pos hε)))
  set N := max N₀ (max N₁ N₂)
  have hN_ge0 : N₀ ≤ N := le_max_left _ _
  have hN_ge1 : N₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN_ge2 : N₂ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have htwo_pi_pos : 0 < 2 * Real.pi := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt ((θ N - φ) / (2 * Real.pi))
  set T := φ + (m : ℝ) * (2 * Real.pi)
  have hθN_le : θ N ≤ T := by
    have := (div_lt_iff₀ htwo_pi_pos).1 hm
    dsimp [T]; linarith
  obtain ⟨M, hM_ge, hTM⟩ := ((Filter.eventually_ge_atTop N).and
    (hθ_top.eventually (Filter.eventually_ge_atTop T))).exists
  obtain ⟨k, hk_ge, hk_close⟩ := exists_step_near_target (half_pos hε) hθN_le
    (fun j hj ↦ hN₂ j (hN_ge2.trans hj)) (M - N) (by rwa [Nat.add_sub_of_le hM_ge])
  refine ⟨k, hN_ge0.trans hk_ge, hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, hpol k, hz_pol, ← polarRadialVec_add_nat_mul_two_pi φ m]
  have hrk_close : |polarRadius (x k) - 1| < ε / 2 := by
    simpa [Real.dist_eq] using hN₁ k (hN_ge1.trans hk_ge)
  have hsplit : polarRadius (x k) • polarRadialVec (θ k) - polarRadialVec T =
      (polarRadius (x k) - 1) • polarRadialVec (θ k) +
        (polarRadialVec (θ k) - polarRadialVec T) := by
    rw [sub_smul, one_smul]; abel
  rw [hsplit]
  calc ‖(polarRadius (x k) - 1) • polarRadialVec (θ k) +
          (polarRadialVec (θ k) - polarRadialVec T)‖
      ≤ ‖(polarRadius (x k) - 1) • polarRadialVec (θ k)‖ +
          ‖polarRadialVec (θ k) - polarRadialVec T‖ := norm_add_le _ _
    _ ≤ |polarRadius (x k) - 1| + |θ k - T| := by
        rw [norm_smul, Real.norm_eq_abs, norm_polarRadialVec, mul_one]
        linarith [norm_polarRadialVec_sub_le (θ k) T]
    _ < ε / 2 + ε / 2 := add_lt_add hrk_close hk_close
    _ = ε := add_halves ε

/-- Any trajectory `x : ℕ → ℝ²` whose cluster-point set contains the unit circle
`Metric.sphere 0 1` fails to converge to any point `x_star : ℝ²`. -/
theorem not_exists_tendsto_of_spiral_behavior {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hcl : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, MapClusterPt z atTop x) :
    ¬ ∃ x_star : EuclideanSpace ℝ (Fin 2), Tendsto x atTop (𝓝 x_star) := by
  rintro ⟨x_star, hx_lim⟩
  have hcl_eq : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, z = x_star := fun z hz ↦ by
    by_contra hne
    have hd_pos : 0 < ‖z - x_star‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hfreq := (mapClusterPt_iff_frequently.1 (hcl z hz))
      (Metric.ball z (‖z - x_star‖ / 3)) (Metric.ball_mem_nhds z (by linarith))
    have hev := hx_lim.eventually
      (Metric.ball_mem_nhds x_star (by linarith : 0 < ‖z - x_star‖ / 3))
    obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
    have hk1' : ‖x k - z‖ < ‖z - x_star‖ / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hk1
    have hk2' : ‖x k - x_star‖ < ‖z - x_star‖ / 3 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hk2
    have htri : ‖z - x_star‖ ≤ ‖x k - z‖ + ‖x k - x_star‖ := by
      calc ‖z - x_star‖ = ‖(z - x k) + (x k - x_star)‖ := by abel_nf
        _ ≤ ‖z - x k‖ + ‖x k - x_star‖ := norm_add_le _ _
        _ = ‖x k - z‖ + ‖x k - x_star‖ := by rw [norm_sub_rev]
    linarith
  have hp0 : polarRadialVec 0 = x_star := hcl_eq _ (by simp)
  have hppi : polarRadialVec Real.pi = x_star := hcl_eq _ (by simp)
  have heq : (polarRadialVec 0) 0 = (polarRadialVec Real.pi) 0 := by rw [hp0, hppi]
  simp only [polarRadialVec_zero_coord, Real.cos_zero, Real.cos_pi] at heq
  linarith

/-- Non-convergence of all three AdaGrad variants on `L`-smooth bounded-below nonconvex objectives
in `ℝ²`: for any `3 ≤ b`, `b - 1 < a`, and `variant : AdaGradVariant`, the globally `C²` and
`L`-smooth nonnegative function `mexicanHatSmoothExt a b` admits hyperparameters `η > 0`, `δ > 0`
and an initialization `x₀` such that the AdaGrad iterates remain bounded inside `Metric.ball 0 1`,
accumulate at every point of the unit circle `Metric.sphere 0 1`, and fail to converge. -/
theorem exists_not_convergent_adaGrad_of_isLSmooth {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a)
    (variant : AdaGradVariant) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (η δ : ℝ),
      0 < L ∧ ContDiff ℝ 2 f ∧ IsLSmooth L f ∧ (∀ y, 0 ≤ f y) ∧
        0 < η ∧ 0 < δ ∧
        (∀ k, adaGradIter variant f δ η x₀ k ∈ Metric.ball 0 1) ∧
        (∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          MapClusterPt z atTop (adaGradIter variant f δ η x₀)) ∧
        ¬ ∃ x_star, Tendsto (adaGradIter variant f δ η x₀) atTop (𝓝 x_star) := by
  obtain ⟨L, hL, hf⟩ := exists_isLSmooth_mexicanHatSmoothExt hb hab
  obtain ⟨x₀, θ₀, η, δ, hη, hδ, _, htrap, ⟨hr_lim, _⟩, hβ_lim, hΔ_lim⟩ :=
    exists_spiral_behavior_adaGrad hb hab hL hf (mexicanHatSmoothExt_eq_on_compl_ball a b) variant
  obtain ⟨_, hcl⟩ := unitSphere_subset_clusterPt_of_spiral_behavior
    (fun k ↦ (htrap k).1) (fun k ↦ (htrap k).2.2) hr_lim hβ_lim hΔ_lim
  refine ⟨mexicanHatSmoothExt a b, L, x₀, η, δ, hL, contDiff_mexicanHatSmoothExt hb hab, hf,
    mexicanHatSmoothExt_nonneg a b, hη, hδ, fun k ↦ ?_, hcl,
    not_exists_tendsto_of_spiral_behavior hcl⟩
  simpa [Metric.mem_ball, dist_zero_right] using (htrap k).1

end Papers.arxiv_2608_00482
