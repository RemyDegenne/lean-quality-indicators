module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, "On growth error bound
   conditions with an application to heavy ball method", arXiv:2310.03947,
   https://arxiv.org/abs/2310.03947. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Papers.arxiv_2310_03947.DesingularizingKL

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Differentiability
import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

/-!
# Convex Kurdyka–Łojasiewicz Conditions, Growth Error Bounds, and Moreau Envelopes

This module formalizes Section 1 and Section 2a (lines 154–402) of Qinian Jin, *On growth error
bound conditions with an application to heavy ball method* (`arXiv:2310.03947v2`), in Lean with
standard axioms:

1. Forward convex subgradient implication from growth error bounds to `KL` inequalities
   (`satisfiesConvexKLAt_inv_smul_of_growthErrorBound`), together with a counterexample showing the
   `c⁻¹` rescaling factor is necessary when `c < 1` (`not_satisfiesConvexKLAt_unscaled_example`).
2. The proximal-point proof that convex `KL` conditions imply growth error bounds with factor `2`
   (`infDist_argminSet_le_two_mul_of_convex_kl`,
   `infDist_argminSet_le_two_mul_of_convex_kl_real`, and
   `SatisfiesConvexKLAt.satisfiesGrowthErrorBoundAt`).
3. Tight `KL`-exponent transfer (`max (1 / 2) γ` for `γ ∈ [0, 1)`) and growth error bound transfer
   (`min α (1 / 2)` for `α ∈ (0, 1]`) from a proper lower semicontinuous convex functional to its
   Moreau envelope `TauCeti.moreauEnvelope`.
4. Non-degenerate witnesses on arbitrary nontrivial Hilbert spaces (`f(x) = ‖x‖`) and with a
   non-singleton line of minimizers (`f(x) = |x₀| + x₀²` on `ℝ²`).

## Main declarations

* `Papers.arxiv_2310_03947.satisfiesConvexKLAt_inv_smul_of_growthErrorBound`,
  `Papers.arxiv_2310_03947.rpow_sub_le_mul_norm_of_growthErrorBound`: convex forward
  implications from growth error bounds to `KL` inequalities.
* `Papers.arxiv_2310_03947.infDist_argminSet_le_two_mul_of_convex_kl`,
  `Papers.arxiv_2310_03947.infDist_argminSet_le_two_mul_of_convex_kl_real`: convex `KL` implies
  growth error bound via the proximal point algorithm.
* `Papers.arxiv_2310_03947.satisfiesConvexKLAt_moreauEnvelope_lojasiewiczProfile`,
  `Papers.arxiv_2310_03947.exists_infDist_le_mul_moreauEnvelope_rpow`: Moreau envelope `KL`
  exponent transfer (`max (1 / 2) γ`) and growth error bound transfer (`min α (1 / 2)`).
* `Papers.arxiv_2310_03947.exists_hilbert_norm_convex_kl_and_moreau_geb_witness`,
  `Papers.arxiv_2310_03947.exists_nonSingleton_argmin_convex_kl_and_moreau_geb_witness`:
  non-degenerate witnesses satisfying all hypotheses of the convex theorems.

## Source correspondence

Read against `main2024.tex`:

* Lines 157–174: `satisfiesConvexKLAt_inv_smul_of_growthErrorBound`,
  `not_satisfiesConvexKLAt_unscaled_example`.
* Lines 210–301 (Theorem 2.1): `infDist_argminSet_le_two_mul_of_convex_kl`,
  `infDist_argminSet_le_two_mul_of_convex_kl_real`,
  `SatisfiesConvexKLAt.satisfiesGrowthErrorBoundAt`.
* Lines 303–390 (Corollary 2.2): `subdifferential_coe_moreauEnvelope_eq_singleton`,
  `rpow_sub_le_mul_norm_of_growthErrorBound`,
  `rpow_sub_le_div_mul_norm_of_growthErrorBound`,
  `exists_infDist_le_mul_moreauEnvelope_rpow`.
* Lines 392–401 (Remark 2.3): `satisfiesConvexKLAt_moreauEnvelope_lojasiewiczProfile`.

## Formalization Notes

* In Section 1's introductory summary of `[BNPS2017, Theorem 5(ii)]` (lines 158–167,
  `\label{phi}`–`\label{KL0}`), assuming $d(x, S) \le \varphi(f(x) - f(\bar x))$ together with
  $s \varphi'(s) \ge c \varphi(s)$ ($c > 0$) yields the `KL` inequality for the rescaled
  desingularizing profile $c^{-1} \varphi$ (i.e.,
  $c^{-1} \varphi'(f(x) - f(\bar x)) d(0, \partial f(x)) \ge 1$, matching `[BNPS2017, Theorem 5]`
  and the $C / \alpha$ factor at `\label{KL.131}`), rather than for unscaled $\varphi$ when $c < 1$;
  see `satisfiesConvexKLAt_inv_smul_of_growthErrorBound` and
  `not_satisfiesConvexKLAt_unscaled_example` ($f(x) = 4 |x|$, $\varphi(s) = \sqrt{s}$, $c = 1/2$,
  $x = 3$).
-/

@[expose] public section

noncomputable section

open Filter Set Topology Real
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2310_03947

/-! ### Forward implication: convex growth error bound implies KL condition -/

/-- Fundamental convex subgradient inequality: if `xBar ∈ argminSet f` (`f` finite at `xBar`),
`z ∈ argminSet f`, and `ξ ∈ ∂f(x)`, then `(f x).toReal - (f xBar).toReal ≤ ‖ξ‖ * ‖x - z‖`. -/
private lemma toReal_sub_le_norm_mul_norm_of_mem_subdifferential {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {f : X → EReal} {xBar z x ξ : X}
    (hxBar : xBar ∈ argminSet f) (htop_xBar : f xBar ≠ ⊤) (hz : z ∈ argminSet f)
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ X) f x) :
    (f x).toReal - (f xBar).toReal ≤ ‖ξ‖ * ‖x - z‖ := by
  have hfz : f z = f xBar := le_antisymm (isMinOn_univ_iff.1 hz xBar) (isMinOn_univ_iff.1 hxBar z)
  have hfz_top : f z ≠ ⊤ := hfz ▸ htop_xBar
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hξ hfz_top
  rw [innerₗ_apply_apply, hfz] at hsub
  have hcs : ⟪x - z, ξ⟫_ℝ ≤ ‖ξ‖ * ‖x - z‖ := by
    rw [real_inner_comm]
    exact real_inner_le_norm ξ (x - z)
  have hneg : ⟪z - x, ξ⟫_ℝ = -⟪x - z, ξ⟫_ℝ := by
    rw [← inner_neg_left, neg_sub]
  rw [hneg] at hsub
  linarith

/-- If `xBar ∈ argminSet f` (`f` finite at `xBar`) and `ξ ∈ ∂f(x)`, then
`(f x).toReal - (f xBar).toReal ≤ ‖ξ‖ * Metric.infDist x (argminSet f)`. -/
theorem toReal_sub_le_norm_mul_infDist_of_mem_subdifferential {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {f : X → EReal} {xBar x ξ : X}
    (hxBar : xBar ∈ argminSet f) (htop_xBar : f xBar ≠ ⊤)
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ X) f x) :
    (f x).toReal - (f xBar).toReal ≤ ‖ξ‖ * Metric.infDist x (argminSet f) := by
  rcases eq_or_lt_of_le (norm_nonneg ξ) with hξ0 | hξ_pos
  · have h0 : ξ = 0 := norm_eq_zero.1 hξ0.symm
    have hmin_x : x ∈ argminSet f := by
      rw [mem_argminSet_iff, isMinOn_univ_iff]
      intro z
      have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ X) hξ z
      simpa [h0] using hsub
    have hfx : f x = f xBar :=
      le_antisymm (isMinOn_univ_iff.1 hmin_x xBar) (isMinOn_univ_iff.1 hxBar x)
    rw [hfx, sub_self, ← hξ0, zero_mul]
  · rw [← div_le_iff₀' hξ_pos]
    refine (Metric.le_infDist ⟨xBar, hxBar⟩).2 fun z hz ↦ ?_
    rw [div_le_iff₀' hξ_pos, dist_eq_norm]
    exact toReal_sub_le_norm_mul_norm_of_mem_subdifferential hxBar htop_xBar hz hξ

/-- **Forward convex implication from growth error bound to `KL` (rescaled by `c⁻¹`).**
If `f` satisfies `SatisfiesGrowthErrorBoundAt f xBar r η φ` and `c * φ s ≤ s * deriv φ s` on
`desingIoo η` (`c > 0`), then `f` satisfies
`SatisfiesConvexKLAt f xBar r η (fun s ↦ c⁻¹ * φ s)`. -/
theorem satisfiesConvexKLAt_inv_smul_of_growthErrorBound {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {f : X → EReal} {xBar : X} {r c : ℝ}
    {η : ℝ≥0∞} {φ : ℝ → ℝ} (hgeb : SatisfiesGrowthErrorBoundAt f xBar r η φ) (hc : 0 < c)
    (hphi : ∀ s ∈ desingIoo η, c * φ s ≤ s * deriv φ s) :
    SatisfiesConvexKLAt f xBar r η (fun s ↦ c⁻¹ * φ s) := by
  rcases hgeb with ⟨hxBar, htop, hbot, hr, hφ, hbound⟩
  refine ⟨htop, hbot, hr, hφ.const_mul (inv_pos.2 hc), fun x hx hgt hlt ↦ ?_⟩
  have hmem := (coe_lt_and_lt_add_coe_iff_mem_desingIoo (c := (f xBar).toReal)
    (v := f x) (η := η)).1
    ⟨by rwa [EReal.coe_toReal htop hbot], by rwa [EReal.coe_toReal htop hbot]⟩
  set s := (f x).toReal - (f xBar).toReal
  have hs_oo : s ∈ desingIoo η := hmem.2.2
  have hs_pos : 0 < s := hs_oo.1
  have hd_eq : deriv (fun t ↦ c⁻¹ * φ t) s = c⁻¹ * deriv φ s :=
    deriv_const_mul c⁻¹ (hφ.differentiableAt hs_oo)
  have hd_pos : 0 < deriv (fun t ↦ c⁻¹ * φ t) s := by
    rw [hd_eq]
    exact mul_pos (inv_pos.2 hc) (hφ.deriv_pos hs_oo)
  rw [one_le_ofReal_mul_infEDist_zero_iff hd_pos]
  intro ξ hξ
  have hdist := hbound x hx hgt.le hlt
  have hsub := toReal_sub_le_norm_mul_infDist_of_mem_subdifferential hxBar htop hξ
  have hs_le : s ≤ ‖ξ‖ * φ s := hsub.trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg ξ))
  have hφ_pos : 0 < φ s := hφ.pos hs_oo
  have hφ_le : φ s ≤ s * (c⁻¹ * deriv φ s) := by
    have hmul := mul_le_mul_of_nonneg_left (hphi s hs_oo) (inv_nonneg.2 hc.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
    exact hmul.trans_eq (by ring)
  have hs_chain : s ≤ s * (c⁻¹ * deriv φ s * ‖ξ‖) := by
    calc s ≤ ‖ξ‖ * φ s := hs_le
      _ ≤ ‖ξ‖ * (s * (c⁻¹ * deriv φ s)) := mul_le_mul_of_nonneg_left hφ_le (norm_nonneg ξ)
      _ = s * (c⁻¹ * deriv φ s * ‖ξ‖) := by ring
  rw [hd_eq]
  exact le_of_mul_le_mul_left (by simpa [mul_one] using hs_chain) hs_pos

/-- **Counterexample showing the `c⁻¹` factor in `satisfiesConvexKLAt_inv_smul_of_growthErrorBound`
is necessary when `c < 1`:** for `f(x) = 4 * |x|` on `ℝ` (`xBar = 0`, `r = 4`, `η = ⊤`) and
`φ(s) = √s`, `f` satisfies `SatisfiesGrowthErrorBoundAt f 0 4 ⊤ φ` and `s * deriv φ s ≥ (1/2) * φ s`
on `(0, ∞)`, yet `SatisfiesConvexKLAt f 0 4 ⊤ φ` fails at `x = 3` (whereas it holds for `2 * φ`). -/
theorem not_satisfiesConvexKLAt_unscaled_example :
    let f : ℝ → EReal := fun x ↦ ((4 * |x| : ℝ) : EReal)
    let φ : ℝ → ℝ := powerDesingFun 1 (1 / 2)
    SatisfiesGrowthErrorBoundAt f 0 4 ⊤ φ ∧
      (∀ s ∈ desingIoo ⊤, (1 / 2 : ℝ) * φ s ≤ s * deriv φ s) ∧
      ¬ SatisfiesConvexKLAt f 0 4 ⊤ φ := by
  intro f φ
  have hφ : IsDesingularizingFun ⊤ φ :=
    isDesingularizingFun_top_powerDesingFun zero_lt_one ⟨by norm_num, by norm_num⟩
  have hmin0 : (0 : ℝ) ∈ argminSet f := by
    rw [mem_argminSet_iff, isMinOn_univ_iff]
    intro x
    change ((4 * |(0 : ℝ)| : ℝ) : EReal) ≤ ((4 * |x| : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff, abs_zero, mul_zero]
    positivity
  have hgeb : SatisfiesGrowthErrorBoundAt f 0 4 ⊤ φ := by
    refine ⟨hmin0, by simp [f], by simp [f], by norm_num, hφ, fun x hx _ _ ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    have hdist : Metric.infDist x (argminSet f) ≤ |x| := by
      simpa [dist_zero_right, Real.norm_eq_abs] using Metric.infDist_le_dist_of_mem hmin0
    have hfx_sub : (f x).toReal - (f 0).toReal = 4 * |x| := by
      simp only [f, EReal.toReal_coe]
      simp
    rw [hfx_sub]
    rcases eq_or_lt_of_le (abs_nonneg x) with hx0 | hx_pos
    · rw [← hx0, mul_zero, hφ.map_zero]
      exact hx0 ▸ hdist
    · dsimp [φ]
      rw [powerDesingFun_of_pos (by positivity), one_mul, ← Real.sqrt_eq_rpow]
      have hsq : |x| ^ 2 ≤ 4 * |x| := by nlinarith [abs_nonneg x]
      exact hdist.trans (Real.le_sqrt_of_sq_le hsq)
  have hphi : ∀ s ∈ desingIoo ⊤, (1 / 2 : ℝ) * φ s ≤ s * deriv φ s := by
    intro s hs
    rw [desingIoo_top] at hs
    dsimp [φ]
    rw [powerDesingFun_of_pos hs, deriv_powerDesingFun hs, one_mul]
    have hs_pow :
        s * (1 * (1 / 2 : ℝ) * s ^ ((1 / 2 : ℝ) - 1)) = (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) := by
      calc s * (1 * (1 / 2 : ℝ) * s ^ ((1 / 2 : ℝ) - 1))
          = (1 / 2 : ℝ) * (s ^ (1 : ℝ) * s ^ ((1 / 2 : ℝ) - 1)) := by rw [Real.rpow_one]; ring
        _ = (1 / 2 : ℝ) * s ^ (1 + ((1 / 2 : ℝ) - 1)) := by rw [← Real.rpow_add hs]
        _ = (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) := by ring_nf
    exact le_of_eq hs_pow.symm
  refine ⟨hgeb, hphi, fun hkl ↦ ?_⟩
  have h3_ball : (3 : ℝ) ∈ Metric.ball (0 : ℝ) 4 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    norm_num
  have h3_gt : f 0 < f 3 := by
    change ((4 * |(0 : ℝ)| : ℝ) : EReal) < ((4 * |(3 : ℝ)| : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff]
    norm_num
  have h3_lt : f 3 < f 0 + ((⊤ : ℝ≥0∞) : EReal) := by
    change ((4 * |(3 : ℝ)| : ℝ) : EReal) < ((4 * |(0 : ℝ)| : ℝ) : EReal) + ((⊤ : ℝ≥0∞) : EReal)
    rw [EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact EReal.coe_lt_top _
  have hkl3 := hkl.2.2.2.2 3 h3_ball h3_gt h3_lt
  have hsub3 : (f 3).toReal - (f 0).toReal = 12 := by
    simp only [f, EReal.toReal_coe]
    norm_num
  have hd_eq : deriv φ 12 = 1 / (2 * Real.sqrt 12) := by
    dsimp [φ]
    rw [deriv_powerDesingFun (by norm_num), one_mul]
    have hpow : (12 : ℝ) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt 12)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow]
    rw [hpow]
    ring
  have hd_pos : 0 < deriv φ ((f 3).toReal - (f 0).toReal) := by
    rw [hsub3, hd_eq]
    positivity
  rw [one_le_ofReal_mul_infEDist_zero_iff hd_pos, hsub3, hd_eq] at hkl3
  have h4_sub : (4 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) f 3 := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    have h3abs : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
    linarith [le_abs_self x', h3abs]
  have hbad := hkl3 4 h4_sub
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hbad
  have hsqrt12 : (2 : ℝ) < Real.sqrt 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hprod : 1 / (2 * Real.sqrt 12) * 4 < 1 := by
    rw [show 1 / (2 * Real.sqrt 12) * 4 = 2 / Real.sqrt 12 by ring, div_lt_one (by positivity)]
    exact hsqrt12
  linarith

/-! ### Theorem 2.1: Convex KL implies growth error bound via the proximal point algorithm -/

/-- For a proper, lower semicontinuous, convex functional `f : X → EReal` with `xBar ∈ argminSet f`,
iterating `T := VariationalAnalysis.proximalOp f τ` (`τ > 0`) from `x ∈ Metric.ball xBar r`
produces nonincreasing distances to `xBar`, nonincreasing energy values, and a weak limit
`x_star ∈ argminSet f`, yielding
`Metric.infDist x (argminSet f) ≤ 2 * φ ((f x).toReal - (f xBar).toReal)`
for every `x ∈ Metric.ball xBar r` with `f xBar ≤ f x` and `f x < f xBar + (η : EReal)`. -/
theorem infDist_argminSet_le_two_mul_of_convex_kl {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    {xBar : X} (hxBar : xBar ∈ argminSet f) {r : ℝ} {η : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsDesingularizingFun η φ)
    (hkl : ∀ x ∈ Metric.ball xBar r, f xBar < f x → f x < f xBar + (η : EReal) →
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (deriv φ ((f x).toReal - (f xBar).toReal)) *
        Metric.infEDist (0 : X) (TauCeti.subdifferential (innerₗ X) f x))
    {x : X} (hx_ball : x ∈ Metric.ball xBar r) (hx_ge : f xBar ≤ f x)
    (hx_lt : f x < f xBar + (η : EReal)) :
    Metric.infDist x (argminSet f) ≤ 2 * φ ((f x).toReal - (f xBar).toReal) := by
  have hfin_xBar := apply_ne_top_and_ne_bot_of_mem_argminSet hf_prop hxBar
  have hx_mem_ico := (coe_le_and_lt_add_coe_iff_mem_desingIco
    (c := (f xBar).toReal) (v := f x) (η := η)).1
    ⟨by rwa [EReal.coe_toReal hfin_xBar.1 hfin_xBar.2],
     by rwa [EReal.coe_toReal hfin_xBar.1 hfin_xBar.2]⟩
  · have hf_pot : VariationalAnalysis.IsProperPotential f := ⟨hf_prop.ne_bot, hf_prop.exists_ne_top⟩
    have hx_sub_nn : 0 ≤ (f x).toReal - (f xBar).toReal := hx_mem_ico.2.2.1
    rcases eq_or_lt_of_le hx_sub_nn with hx0 | hx_pos
    · have hfx_eq : f x = f xBar := by
        rw [← EReal.coe_toReal hx_mem_ico.2.1 hx_mem_ico.1,
          ← EReal.coe_toReal hfin_xBar.1 hfin_xBar.2, EReal.coe_eq_coe_iff]
        linarith
      have hx_min : x ∈ argminSet f := by
        rw [mem_argminSet_iff, isMinOn_univ_iff]
        intro z
        rw [hfx_eq]
        exact isMinOn_univ_iff.1 hxBar z
      rw [Metric.infDist_zero_of_mem hx_min, ← hx0, hφ.map_zero, mul_zero]
    have htau_bound : ∀ τ : ℝ, 0 < τ →
        Metric.infDist x (argminSet f) ≤
          2 * Real.sqrt (2 * τ * ((f x).toReal - (f xBar).toReal)) +
            2 * φ ((f x).toReal - (f xBar).toReal) := by
      intro τ hτ_pos
      set τnn : ℝ≥0 := ⟨τ, hτ_pos.le⟩
      have hτnn : 0 < τnn := NNReal.coe_pos.1 hτ_pos
      let T : X → X := VariationalAnalysis.proximalOp f τnn
      let u : ℕ → X := fun k ↦ T^[k] x
      let e : ℕ → ℝ := fun k ↦ (f (u k)).toReal - (f xBar).toReal
      have hu_succ (k : ℕ) : u (k + 1) = T (u k) := Function.iterate_succ_apply' T k x
      have hT_nonexp : LipschitzWith 1 T :=
        VariationalAnalysis.lipschitzWith_one_proximalOp hf_pot hf_conv hf_lsc hτnn
      have hT_xBar : T xBar = xBar :=
        (VariationalAnalysis.proximalOp_eq_self_iff_isMinOn hf_pot hf_conv hf_lsc hτnn).2 hxBar
      have hu_ball (k : ℕ) : u k ∈ Metric.ball xBar r := by
        induction k with
        | zero => simpa [u] using hx_ball
        | succ k ih =>
          rw [Metric.mem_ball, dist_eq_norm, hu_succ, ← hT_xBar]
          have hlip := hT_nonexp.dist_le_mul (u k) xBar
          simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
          rw [Metric.mem_ball, dist_eq_norm] at ih
          exact hlip.trans_lt ih
      have hu_dec (k : ℕ) :
          f (u (k + 1)) + ((‖u (k + 1) - u k‖ ^ 2 / (2 * τ) : ℝ) : EReal) ≤ f (u k) := by
        rw [hu_succ]
        have hmem := VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent
          hf_pot hf_conv hf_lsc hτnn (u k)
        have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτnn hmem (u k)
        rw [dist_eq_norm, norm_sub_rev, dist_self, zero_pow two_ne_zero, zero_div, EReal.coe_zero,
          add_zero] at hmin
        exact hmin
      have hu_ne_top (k : ℕ) : f (u k) ≠ ⊤ := by
        cases k with
        | zero => exact hx_mem_ico.2.1
        | succ k =>
          rw [hu_succ]
          exact VariationalAnalysis.apply_proximalOp_ne_top hf_pot hf_conv hf_lsc hτnn (u k)
      have hu_ge_xBar (k : ℕ) : f xBar ≤ f (u k) := isMinOn_univ_iff.1 hxBar (u k)
      have he_dec (k : ℕ) : e (k + 1) + ‖u (k + 1) - u k‖ ^ 2 / (2 * τ) ≤ e k := by
        have hle := hu_dec k
        rw [← EReal.coe_toReal (hu_ne_top (k + 1)) (hf_prop.ne_bot _),
          ← EReal.coe_toReal (hu_ne_top k) (hf_prop.ne_bot _), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hle
        dsimp only [e]
        linarith
      have he_mono : Antitone e := by
        refine antitone_nat_of_succ_le fun k ↦ ?_
        have hsq : 0 ≤ ‖u (k + 1) - u k‖ ^ 2 / (2 * τ) := by positivity
        linarith [he_dec k]
      have he_nn (k : ℕ) : 0 ≤ e k :=
        sub_nonneg.2 (EReal.toReal_le_toReal (hu_ge_xBar k) hfin_xBar.2 (hu_ne_top k))
      have he_mem (k : ℕ) : e k ∈ desingIco η :=
        ⟨he_nn k, (ENNReal.ofReal_le_ofReal (he_mono (Nat.zero_le k))).trans_lt hx_mem_ico.2.2.2⟩
      have hu_lt (k : ℕ) : f (u k) < f xBar + (η : EReal) := by
        have hico := (coe_le_and_lt_add_coe_iff_mem_desingIco (c := (f xBar).toReal)
          (v := f (u k)) (η := η)).2 ⟨hf_prop.ne_bot _, hu_ne_top k, he_mem k⟩
        rw [EReal.coe_toReal hfin_xBar.1 hfin_xBar.2] at hico
        exact hico.2
      have hkl_step (k : ℕ) (hk1 : 1 ≤ k) :
          0 < e k → τ ≤ deriv φ (e k) * ‖u k - u (k - 1)‖ := by
        intro hek_pos
        have hk_gt : f xBar < f (u k) := by
          rw [← EReal.coe_toReal hfin_xBar.1 hfin_xBar.2,
            ← EReal.coe_toReal (hu_ne_top k) (hf_prop.ne_bot _), EReal.coe_lt_coe_iff]
          exact sub_pos.1 hek_pos
        have hk_oo : e k ∈ desingIoo η := ⟨hek_pos, (he_mem k).2⟩
        have hsub : (τ : ℝ)⁻¹ • (u (k - 1) - u k) ∈
            TauCeti.subdifferential (innerₗ X) f (u k) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hk1)
          rw [Nat.succ_sub_one, hu_succ]
          exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
            hf_pot hf_conv hf_lsc hτnn (u m)
        have hklk := hkl (u k) (hu_ball k) hk_gt (hu_lt k)
        have hd_pos : 0 < deriv φ ((f (u k)).toReal - (f xBar).toReal) :=
          hφ.deriv_pos hk_oo
        rw [one_le_ofReal_mul_infEDist_zero_iff hd_pos] at hklk
        have hnorm_sub := hklk ((τ : ℝ)⁻¹ • (u (k - 1) - u k)) hsub
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ_pos.le), norm_sub_rev] at hnorm_sub
        have hmul := mul_le_mul_of_nonneg_right hnorm_sub hτ_pos.le
        calc τ ≤ deriv φ ((f (u k)).toReal - (f xBar).toReal) * (τ⁻¹ * ‖u k - u (k - 1)‖) * τ := by
              simpa [one_mul] using hmul
          _ = deriv φ (e k) * ‖u k - u (k - 1)‖ * (τ⁻¹ * τ) := by dsimp only [e]; ring
          _ = deriv φ (e k) * ‖u k - u (k - 1)‖ := by rw [inv_mul_cancel₀ hτ_pos.ne', mul_one]
      have hbound_seq (l : ℕ) :
          ‖u l - x‖ ≤ 2 * ‖u 1 - x‖ + 2 * φ ((f x).toReal - (f xBar).toReal) := by
        cases l with
        | zero =>
          have hT0 : T^[0] x = x := rfl
          dsimp only [u]
          rw [hT0, sub_self, norm_zero]
          have hφx_nn : 0 ≤ φ ((f x).toReal - (f xBar).toReal) := hφ.nonneg hx_mem_ico.2.2
          linarith [norm_nonneg (T^[1] x - x)]
        | succ m =>
          have htel := hφ.sum_Icc_norm_sub_le_of_proximal_steps (x := u) (e := e) (j := m)
            (he_mem 0) (he_mem 1) (he_mem (m + 1)) (he_mono (Nat.zero_le 1))
            fun k hk1 _ ↦ hφ.two_mul_norm_sub_le_of_proximal_step hτ_pos (he_mem k)
              (he_nn (k + 1)) (he_dec k) (hkl_step k hk1)
          simpa [u, e] using htel.2
      obtain ⟨x_star, ⟨hx_star_min, hx_weak⟩, -⟩ :=
        VariationalAnalysis.existsUnique_tendsto_toWeakSpace_iterate_proximalOp
          hf_pot hf_conv hf_lsc hτnn ⟨xBar, hxBar⟩ x
      have hx_star_argmin : x_star ∈ argminSet f := hx_star_min
      have hweak_shift : Tendsto (fun l ↦ toWeakSpace ℝ X (u l - x)) atTop
          (𝓝 (toWeakSpace ℝ X (x_star - x))) := by
        simpa [u, map_sub] using hx_weak.sub tendsto_const_nhds
      have hliminf := TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace (p := 1) le_rfl hweak_shift
      simp only [Real.rpow_one] at hliminf
      have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun l : ℕ ↦ ‖u l - x‖) :=
        ⟨0, eventually_atTop.mpr ⟨0, fun l _ ↦ norm_nonneg (u l - x)⟩⟩
      have hlim_le : liminf (fun l : ℕ ↦ ‖u l - x‖) atTop ≤
          2 * ‖u 1 - x‖ + 2 * φ ((f x).toReal - (f xBar).toReal) :=
        liminf_le_of_le hbdd fun _ hb ↦ by
          obtain ⟨l, hl⟩ := hb.exists
          exact hl.trans (hbound_seq l)
      have hdist_xstar : Metric.infDist x (argminSet f) ≤ ‖x_star - x‖ := by
        have hd := Metric.infDist_le_dist_of_mem (x := x) hx_star_argmin
        rwa [dist_eq_norm, norm_sub_rev] at hd
      have hu1_sq : ‖u 1 - x‖ ^ 2 ≤ 2 * τ * ((f x).toReal - (f xBar).toReal) := by
        have h10 : e 1 + ‖u 1 - x‖ ^ 2 / (2 * τ) ≤ e 0 := by simpa [u] using he_dec 0
        have hdiv : ‖u 1 - x‖ ^ 2 / (2 * τ) ≤ e 0 := by linarith [he_nn 1]
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * τ)
        have hlhs : (2 * τ) * (‖u 1 - x‖ ^ 2 / (2 * τ)) = ‖u 1 - x‖ ^ 2 := by
          field_simp [hτ_pos.ne']
        rw [hlhs] at hmul
        simpa [e, u, mul_comm] using hmul
      have hu1_sqrt : ‖u 1 - x‖ ≤ Real.sqrt (2 * τ * ((f x).toReal - (f xBar).toReal)) :=
        Real.le_sqrt_of_sq_le hu1_sq
      linarith
    have hlim_rhs : Tendsto (fun τ : ℝ ↦
        2 * Real.sqrt (2 * τ * ((f x).toReal - (f xBar).toReal)) +
          2 * φ ((f x).toReal - (f xBar).toReal))
        (𝓝[>] 0) (𝓝 (2 * φ ((f x).toReal - (f xBar).toReal))) := by
      have hcont : Continuous (fun τ : ℝ ↦
          2 * Real.sqrt (2 * τ * ((f x).toReal - (f xBar).toReal)) +
            2 * φ ((f x).toReal - (f xBar).toReal)) := by fun_prop
      have hval : 2 * Real.sqrt (2 * 0 * ((f x).toReal - (f xBar).toReal)) +
          2 * φ ((f x).toReal - (f xBar).toReal) = 2 * φ ((f x).toReal - (f xBar).toReal) := by
        simp
      exact (hcont.tendsto' 0 _ hval).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact htau_bound τ hτ

/-- Finite-horizon (`η : ℝ`, `0 < η`) specialization of Theorem 2.1 matching `\label{thm:KLGC}`
directly. -/
theorem infDist_argminSet_le_two_mul_of_convex_kl_real {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    {xBar : X} (hxBar : xBar ∈ argminSet f) {r η : ℝ} (hη : 0 < η) {φ : ℝ → ℝ}
    (hφ : IsDesingularizingFun (ENNReal.ofReal η) φ)
    (hkl : ∀ x ∈ Metric.ball xBar r, f xBar < f x → f x < f xBar + (η : EReal) →
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (deriv φ ((f x).toReal - (f xBar).toReal)) *
        Metric.infEDist (0 : X) (TauCeti.subdifferential (innerₗ X) f x))
    {x : X} (hx_ball : x ∈ Metric.ball xBar r) (hx_ge : f xBar ≤ f x)
    (hx_lt : f x < f xBar + (η : EReal)) :
    Metric.infDist x (argminSet f) ≤ 2 * φ ((f x).toReal - (f xBar).toReal) := by
  have hcoe : ((ENNReal.ofReal η : ℝ≥0∞) : EReal) = (η : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hη.le]
  refine infDist_argminSet_le_two_mul_of_convex_kl hf_prop hf_lsc hf_conv hxBar hφ ?_
    hx_ball hx_ge (hcoe ▸ hx_lt)
  intro y hy hy_gt hy_lt
  exact hkl y hy hy_gt (hcoe ▸ hy_lt)

/-- Predicate wrapper for Theorem 2.1: if a proper, lower semicontinuous, convex functional `f`
satisfies `SatisfiesConvexKLAt f xBar r η φ` at a minimizer `xBar ∈ argminSet f`, then `f` satisfies
`SatisfiesGrowthErrorBoundAt f xBar r η (fun s ↦ 2 * φ s)`. -/
theorem SatisfiesConvexKLAt.satisfiesGrowthErrorBoundAt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    {xBar : X} (hxBar : xBar ∈ argminSet f) {r : ℝ} {η : ℝ≥0∞} {φ : ℝ → ℝ}
    (hkl : SatisfiesConvexKLAt f xBar r η φ) :
    SatisfiesGrowthErrorBoundAt f xBar r η (fun s ↦ 2 * φ s) := by
  rcases hkl with ⟨htop, hbot, hr, hφ, hbound⟩
  refine ⟨hxBar, htop, hbot, hr, hφ.const_mul two_pos, fun x hx hge hlt ↦ ?_⟩
  exact infDist_argminSet_le_two_mul_of_convex_kl hf_prop hf_lsc hf_conv hxBar hφ hbound
    hx hge hlt

/-! ### Corollary 2.2 and Remark 2.3: Moreau envelope KL and growth error bound transfer -/

/-- For a proper, lower semicontinuous, convex functional `f` and `λ > 0`, the convex
subdifferential of `(moreauEnvelope f ⟨λ, hλ.le⟩ : X → EReal)` at `x` is the singleton
`{∇ (moreauEnvelope f ⟨λ, hλ.le⟩) x}`. -/
theorem subdifferential_coe_moreauEnvelope_eq_singleton {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    {lam : ℝ} (hlam : 0 < lam) (x : X) :
    TauCeti.subdifferential (innerₗ X)
        (fun z ↦ (TauCeti.moreauEnvelope f ⟨lam, hlam.le⟩ z : EReal)) x =
      {gradient (TauCeti.moreauEnvelope f ⟨lam, hlam.le⟩) x} := by
  set τ : ℝ≥0 := ⟨lam, hlam.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 hlam
  set M := TauCeti.moreauEnvelope f τ
  have hconvM : Convex ℝ {p : X × ℝ | (M p.1 : EReal) ≤ p.2} := by
    have hcon := (TauCeti.convexOn_moreauEnvelope hf_prop hf_conv hf_lsc hτ).convex_epigraph
    have heq : {p : X × ℝ | (M p.1 : EReal) ≤ p.2} =
        {p : X × ℝ | p.1 ∈ univ ∧ M p.1 ≤ p.2} := by
      ext p
      simp
    rw [heq]
    exact hcon
  have hgrad := TauCeti.hasGradientAt_moreauEnvelope hf_prop hf_conv hf_lsc hτ x
  have hdiff : DifferentiableAt ℝ M x := hgrad.differentiableAt
  ext ξ
  rw [mem_singleton_iff]
  constructor
  · intro hξ
    have hgrad_ξ := TauCeti.hasGradientAt_toReal_of_mem_subdifferential (f := fun z ↦ (M z : EReal))
      hξ (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
      (by simpa [EReal.toReal_coe] using hdiff)
    have hgrad_M : HasGradientAt (fun z ↦ (M z : EReal).toReal) (gradient M x) x := by
      have hgrad_base : HasGradientAt M (gradient M x) x := hdiff.hasGradientAt
      simpa [EReal.toReal_coe] using hgrad_base
    exact hgrad_ξ.unique hgrad_M
  · rintro rfl
    have hmem := TauCeti.gradient_toReal_mem_subdifferential hconvM
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (by simpa [EReal.toReal_coe] using hdiff)
    simpa [EReal.toReal_coe] using hmem

/-- Power growth error bound `d(x, S) ≤ C * (f(x) - f(xBar))^α` (`α ∈ (0, 1]`) yields the
subgradient lower bound `(f(x) - f(xBar))^(1 - α) ≤ C * ‖ξ‖` whenever `f xBar < f x` and
`ξ ∈ ∂f(x)` (avoiding `0^0 = 1` when `α = 1` and `f x = f xBar`), and `≤ (C / α) * ‖ξ‖`. -/
theorem rpow_sub_le_mul_norm_of_growthErrorBound {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {f : X → EReal} {xBar : X} {C r α : ℝ} {η : ℝ≥0∞}
    (hxBar : xBar ∈ argminSet f) (htop : f xBar ≠ ⊤) (hbot : f xBar ≠ ⊥)
    (_hC : 0 < C) (_hr : 0 < r) (_hη : 0 < η) (_hα : α ∈ Ioc 0 1)
    (hgeb : ∀ x ∈ Metric.ball xBar r, f xBar ≤ f x → f x < f xBar + (η : EReal) →
      Metric.infDist x (argminSet f) ≤ C * ((f x).toReal - (f xBar).toReal) ^ α)
    {x : X} (hx : x ∈ Metric.ball xBar r) (hgt : f xBar < f x) (hlt : f x < f xBar + (η : EReal))
    {ξ : X} (hξ : ξ ∈ TauCeti.subdifferential (innerₗ X) f x) :
    ((f x).toReal - (f xBar).toReal) ^ (1 - α) ≤ C * ‖ξ‖ := by
  have hmem := (coe_lt_and_lt_add_coe_iff_mem_desingIoo (c := (f xBar).toReal)
    (v := f x) (η := η)).1
    ⟨by rwa [EReal.coe_toReal htop hbot], by rwa [EReal.coe_toReal htop hbot]⟩
  set s := (f x).toReal - (f xBar).toReal
  have hs_pos : 0 < s := hmem.2.2.1
  have hsub := toReal_sub_le_norm_mul_infDist_of_mem_subdifferential hxBar htop hξ
  have hdist := hgeb x hx hgt.le hlt
  have hs_le : s ≤ C * s ^ α * ‖ξ‖ := by
    calc s ≤ ‖ξ‖ * Metric.infDist x (argminSet f) := hsub
      _ ≤ ‖ξ‖ * (C * s ^ α) := mul_le_mul_of_nonneg_left hdist (norm_nonneg ξ)
      _ = C * s ^ α * ‖ξ‖ := by ring
  have hs_alpha_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs_pos α
  have hpow_mul : s ^ (1 - α) * s ^ α = s := by
    rw [← Real.rpow_add hs_pos, sub_add_cancel, Real.rpow_one]
  have hmul : s ^ (1 - α) * s ^ α ≤ (C * ‖ξ‖) * s ^ α := by
    simpa [hpow_mul, mul_assoc, mul_comm, mul_left_comm] using hs_le
  exact le_of_mul_le_mul_right hmul hs_alpha_pos

/-- Weakened `(C / α)` form of `rpow_sub_le_mul_norm_of_growthErrorBound` matching `\label{KL.131}`,
valid since `α ∈ (0, 1]` implies `C ≤ C / α`. -/
theorem rpow_sub_le_div_mul_norm_of_growthErrorBound {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {f : X → EReal} {xBar : X} {C r α : ℝ} {η : ℝ≥0∞}
    (hxBar : xBar ∈ argminSet f) (htop : f xBar ≠ ⊤) (hbot : f xBar ≠ ⊥)
    (hC : 0 < C) (hr : 0 < r) (hη : 0 < η) (hα : α ∈ Ioc 0 1)
    (hgeb : ∀ x ∈ Metric.ball xBar r, f xBar ≤ f x → f x < f xBar + (η : EReal) →
      Metric.infDist x (argminSet f) ≤ C * ((f x).toReal - (f xBar).toReal) ^ α)
    {x : X} (hx : x ∈ Metric.ball xBar r) (hgt : f xBar < f x) (hlt : f x < f xBar + (η : EReal))
    {ξ : X} (hξ : ξ ∈ TauCeti.subdifferential (innerₗ X) f x) :
    ((f x).toReal - (f xBar).toReal) ^ (1 - α) ≤ (C / α) * ‖ξ‖ := by
  have hle :=
    rpow_sub_le_mul_norm_of_growthErrorBound hxBar htop hbot hC hr hη hα hgeb hx hgt hlt hξ
  have hC_le : C ≤ C / α := le_div_self hC.le hα.1 hα.2
  exact hle.trans (mul_le_mul_of_nonneg_right hC_le (norm_nonneg ξ))

/-- **Moreau envelope `KL` exponent transfer (Remark 2.3):** if a proper, lower semicontinuous,
convex functional `f : X → EReal` satisfies `(f(z) - f(xBar))^γ ≤ K * ‖ξ‖` (`γ ∈ Set.Ico 0 1`)
for all `z ∈ Metric.ball xBar r` with `f xBar < f z < f xBar + η` and `ξ ∈ ∂f(z)`, then for every
`λ > 0`, `M := TauCeti.moreauEnvelope f ⟨λ, hλ.le⟩` satisfies `SatisfiesConvexKLAt` at `xBar` with
radius `r`, horizon `η`, and `TauCeti.lojasiewiczProfile K₁ (max (1 / 2) γ)` for some `K₁ > 0`. -/
theorem satisfiesConvexKLAt_moreauEnvelope_lojasiewiczProfile {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    {xBar : X} (hxBar : xBar ∈ argminSet f) {K r γ : ℝ} {η : ℝ≥0∞}
    (hK : 0 < K) (hr : 0 < r) (hη : 0 < η) (hγ : γ ∈ Ico 0 1)
    (hkl : ∀ z ∈ Metric.ball xBar r, f xBar < f z → f z < f xBar + (η : EReal) →
      ∀ ξ ∈ TauCeti.subdifferential (innerₗ X) f z, ((f z).toReal - (f xBar).toReal) ^ γ ≤ K * ‖ξ‖)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ K₁ > 0,
      SatisfiesConvexKLAt (fun z ↦ (TauCeti.moreauEnvelope f ⟨lam, hlam.le⟩ z : EReal)) xBar r η
        (TauCeti.lojasiewiczProfile K₁ (max (1 / 2) γ)) := by
  set τ : ℝ≥0 := ⟨lam, hlam.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 hlam
  set M := TauCeti.moreauEnvelope f τ
  set prox := TauCeti.proximalMap f τ
  set θ : ℝ := max (1 / 2) γ
  have hθ_nn : 0 ≤ θ := le_trans (by norm_num) (le_max_left _ _)
  have hθ_lt : θ < 1 := max_lt (by norm_num) hγ.2
  have hθ_mem : θ ∈ Ico 0 1 := ⟨hθ_nn, hθ_lt⟩
  have hfin_xBar := apply_ne_top_and_ne_bot_of_mem_argminSet hf_prop hxBar
  have hprox_xBar : TauCeti.proximalMap f τ xBar = xBar :=
    (TauCeti.proximalMap_eq_self_iff_isMinOn hf_prop hf_conv hf_lsc hτ xBar).2 hxBar
  have hMxBar : M xBar = (f xBar).toReal := by
    change TauCeti.moreauEnvelope f τ xBar = (f xBar).toReal
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hf_prop hf_conv hf_lsc hτ xBar, hprox_xBar,
      sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero]
  have hgrad_xBar : (τ : ℝ)⁻¹ • (xBar - prox xBar) = 0 := by
    change (τ : ℝ)⁻¹ • (xBar - TauCeti.proximalMap f τ xBar) = 0
    rw [hprox_xBar, sub_self, smul_zero]
  have hbound_pos : 0 < r / lam := div_pos hr hlam
  set q : ℝ := θ⁻¹
  have hq_ge : 1 ≤ q := (one_le_inv₀ (by linarith [le_max_left (1 / 2 : ℝ) γ])).2 hθ_lt.le
  have hq_le2 : q ≤ 2 := by
    rw [show q = θ⁻¹ from rfl]
    calc θ⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_max_left _ _)
      _ = 2 := by norm_num
  set C_f : ℝ := if h0 : γ = 0 then r * K else K ^ γ⁻¹ * (r / lam) ^ (γ⁻¹ - q)
  set C_q : ℝ := (lam / 2) * (r / lam) ^ (2 - q)
  set C_tot : ℝ := C_f + C_q
  have hC_f_pos : 0 < C_f := by
    by_cases h0 : γ = 0
    · simp [C_f, h0, mul_pos hr hK]
    · simp only [C_f, h0, ↓reduceDIte]
      exact mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos hbound_pos _)
  have hC_q_nn : 0 ≤ C_q := mul_nonneg (by positivity) (Real.rpow_nonneg hbound_pos.le _)
  have hC_tot_pos : 0 < C_tot := add_pos_of_pos_of_nonneg hC_f_pos hC_q_nn
  set K₁ : ℝ := C_tot ^ θ
  have hK₁_pos : 0 < K₁ := Real.rpow_pos_of_pos hC_tot_pos θ
  refine ⟨K₁, hK₁_pos, by simp [hMxBar], by simp [hMxBar], hr,
    isDesingularizingFun_lojasiewiczProfile hη hK₁_pos hθ_mem, fun x hx hM_gt hM_lt ↦ ?_⟩
  have hM_band : (M x - M xBar) ∈ desingIoo η := by
    have hmem := (coe_lt_and_lt_add_coe_iff_mem_desingIoo (c := M xBar) (v := (M x : EReal))
      (η := η)).1 ⟨hM_gt, hM_lt⟩
    simpa [EReal.toReal_coe] using hmem.2.2
  have hd_eq :
      deriv (TauCeti.lojasiewiczProfile K₁ θ) ((M x : EReal).toReal - (M xBar : EReal).toReal) =
        K₁ * (M x - M xBar) ^ (-θ) := by
    simpa [EReal.toReal_coe] using TauCeti.deriv_lojasiewiczProfile (c := K₁) hθ_lt hM_band.1
  have hd_pos : 0 < deriv (TauCeti.lojasiewiczProfile K₁ θ)
      ((M x : EReal).toReal - (M xBar : EReal).toReal) := by
    rw [hd_eq]
    exact mul_pos hK₁_pos (Real.rpow_pos_of_pos hM_band.1 _)
  rw [one_le_ofReal_mul_infEDist_zero_iff hd_pos, subdifferential_coe_moreauEnvelope_eq_singleton
    hf_prop hf_lsc hf_conv hlam x]
  intro ξ hξ
  rw [mem_singleton_iff] at hξ
  subst hξ
  set g := gradient M x
  have hg_eq : g = (τ : ℝ)⁻¹ • (x - prox x) :=
    TauCeti.gradient_moreauEnvelope hf_prop hf_conv hf_lsc hτ x
  have hg_sub : g ∈ TauCeti.subdifferential (innerₗ X) f (prox x) := by
    rw [hg_eq]
    exact TauCeti.smul_sub_proximalMap_mem_subdifferential hf_prop hf_conv hf_lsc hτ x
  have hprox_ball : prox x ∈ Metric.ball xBar r := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖TauCeti.proximalMap f τ x - xBar‖ < r
    rw [← hprox_xBar]
    have hlip := (TauCeti.lipschitzWith_proximalMap hf_prop hf_conv hf_lsc hτ).dist_le_mul x xBar
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact hlip.trans_lt hx
  have hg_norm_bound : ‖g‖ < r / lam := by
    have hlip :=
      (TauCeti.lipschitzWith_smul_sub_proximalMap hf_prop hf_conv hf_lsc hτ).dist_le_mul x xBar
    have h1 : dist ((τ : ℝ)⁻¹ • (x - prox x)) ((τ : ℝ)⁻¹ • (xBar - prox xBar)) ≤
        ((τ⁻¹ : ℝ≥0) : ℝ) * dist x xBar := hlip
    rw [hgrad_xBar, dist_zero_right, dist_eq_norm, ← hg_eq, NNReal.coe_inv] at h1
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hmul : (τ : ℝ)⁻¹ * ‖x - xBar‖ < (τ : ℝ)⁻¹ * r :=
      mul_lt_mul_of_pos_left hx (inv_pos.2 hlam)
    have hlt := h1.trans_lt hmul
    have hτ_coe : (τ : ℝ) = lam := rfl
    rw [hτ_coe] at hlt
    simpa [div_eq_inv_mul, mul_comm] using hlt
  have hM_att : M x = (f (prox x)).toReal + (lam / 2) * ‖g‖ ^ 2 := by
    change TauCeti.moreauEnvelope f τ x = (f (prox x)).toReal + (lam / 2) * ‖g‖ ^ 2
    have he := TauCeti.moreauEnvelope_eq_toReal_add_div hf_prop hf_conv hf_lsc hτ x
    have hnorm : ‖x - prox x‖ = lam * ‖g‖ := by
      have hx_sub : x - prox x = (τ : ℝ) • g := by
        rw [hg_eq, smul_smul, mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hτ.ne'), one_smul]
      rw [hx_sub, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg τ)]
      rfl
    rw [hnorm] at he
    have hcalc : (lam * ‖g‖) ^ 2 / (2 * (τ : ℝ)) = (lam / 2) * ‖g‖ ^ 2 := by
      have hτ_coe : (τ : ℝ) = lam := rfl
      rw [hτ_coe]
      field_simp [hlam.ne']
    linarith
  have hM_sub : M x - M xBar = ((f (prox x)).toReal - (f xBar).toReal) + (lam / 2) * ‖g‖ ^ 2 := by
    linarith
  have hprox_top : f (prox x) ≠ ⊤ :=
    TauCeti.apply_proximalMap_ne_top hf_prop hf_conv hf_lsc hτ x
  have hprox_ge : f xBar ≤ f (prox x) := isMinOn_univ_iff.1 hxBar (prox x)
  have hprox_sub_nn : 0 ≤ (f (prox x)).toReal - (f xBar).toReal :=
    sub_nonneg.2 (EReal.toReal_le_toReal hprox_ge hfin_xBar.2 hprox_top)
  have hprox_lt : f (prox x) < f xBar + (η : EReal) := by
    have hle_M : (f (prox x)).toReal ≤ M x := by
      have hsq : 0 ≤ (lam / 2) * ‖g‖ ^ 2 := by positivity
      linarith
    have hcoe_le : f (prox x) ≤ (M x : EReal) := by
      rw [← EReal.coe_toReal hprox_top (hf_prop.ne_bot _), EReal.coe_le_coe_iff]
      exact hle_M
    have hlt' : (M x : EReal) < ((f xBar).toReal : EReal) + (η : EReal) := by
      simpa [hMxBar, EReal.coe_toReal hfin_xBar.1 hfin_xBar.2] using hM_lt
    rw [← EReal.coe_toReal hfin_xBar.1 hfin_xBar.2]
    exact hcoe_le.trans_lt hlt'
  have h_fg : (f (prox x)).toReal - (f xBar).toReal ≤ C_f * ‖g‖ ^ q := by
    rcases eq_or_lt_of_le hprox_sub_nn with hfp0 | hfp_pos
    · rw [← hfp0]
      exact mul_nonneg hC_f_pos.le (Real.rpow_nonneg (norm_nonneg g) q)
    · have hfp_gt : f xBar < f (prox x) := by
        rw [← EReal.coe_toReal hfin_xBar.1 hfin_xBar.2,
          ← EReal.coe_toReal hprox_top (hf_prop.ne_bot _), EReal.coe_lt_coe_iff]
        exact sub_pos.1 hfp_pos
      have hkl_prox := hkl (prox x) hprox_ball hfp_gt hprox_lt g hg_sub
      by_cases h0 : γ = 0
      · have htheta0 : θ = 1 / 2 := by simp [θ, h0]
        have hq0 : q = 2 := by simp [q, htheta0]
        have hkl0 : 1 ≤ K * ‖g‖ := by simpa [h0] using hkl_prox
        have hconv_f : (f (prox x)).toReal - (f xBar).toReal ≤ ‖g‖ * ‖prox x - xBar‖ :=
          toReal_sub_le_norm_mul_norm_of_mem_subdifferential hxBar hfin_xBar.1 hxBar hg_sub
        have hdist_r : ‖prox x - xBar‖ < r := by
          simpa [Metric.mem_ball, dist_eq_norm] using hprox_ball
        have h1 : (f (prox x)).toReal - (f xBar).toReal ≤ r * ‖g‖ := by
          calc (f (prox x)).toReal - (f xBar).toReal ≤ ‖g‖ * ‖prox x - xBar‖ := hconv_f
            _ ≤ ‖g‖ * r := mul_le_mul_of_nonneg_left hdist_r.le (norm_nonneg g)
            _ = r * ‖g‖ := mul_comm _ _
        have h2 : r * ‖g‖ ≤ r * K * ‖g‖ ^ (2 : ℝ) := by
          rw [Real.rpow_two, sq]
          calc r * ‖g‖ = (r * ‖g‖) * 1 := by ring
            _ ≤ (r * ‖g‖) * (K * ‖g‖) := mul_le_mul_of_nonneg_left hkl0 (by positivity)
            _ = r * K * (‖g‖ * ‖g‖) := by ring
        simpa [C_f, h0, hq0] using h1.trans h2
      · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ.1 (Ne.symm h0)
        have hg_pos : 0 < ‖g‖ := by
          have hpow_pos : 0 < ((f (prox x)).toReal - (f xBar).toReal) ^ γ :=
            Real.rpow_pos_of_pos hfp_pos γ
          nlinarith [norm_nonneg g]
        have hpow_le :=
          Real.rpow_le_rpow (Real.rpow_nonneg hfp_pos.le γ) hkl_prox (inv_nonneg.2 hγ_pos.le)
        rw [← Real.rpow_mul hfp_pos.le, mul_inv_cancel₀ hγ_pos.ne', Real.rpow_one,
          Real.mul_rpow hK.le (norm_nonneg g)] at hpow_le
        have hdiff_nn : 0 ≤ γ⁻¹ - q := sub_nonneg.2 <| by
          simpa [q] using inv_anti₀ hγ_pos (le_max_right (1 / 2) γ)
        have hr_pow : ‖g‖ ^ (γ⁻¹ - q) ≤ (r / lam) ^ (γ⁻¹ - q) :=
          Real.rpow_le_rpow (norm_nonneg g) hg_norm_bound.le hdiff_nn
        have hsplit : ‖g‖ ^ γ⁻¹ = ‖g‖ ^ (γ⁻¹ - q) * ‖g‖ ^ q := by
          rw [← Real.rpow_add hg_pos, sub_add_cancel]
        have hmul_K : K ^ γ⁻¹ * ‖g‖ ^ γ⁻¹ ≤ (K ^ γ⁻¹ * (r / lam) ^ (γ⁻¹ - q)) * ‖g‖ ^ q := by
          rw [hsplit]
          calc K ^ γ⁻¹ * (‖g‖ ^ (γ⁻¹ - q) * ‖g‖ ^ q)
              = (K ^ γ⁻¹ * ‖g‖ ^ (γ⁻¹ - q)) * ‖g‖ ^ q := by ring
            _ ≤ (K ^ γ⁻¹ * (r / lam) ^ (γ⁻¹ - q)) * ‖g‖ ^ q := by gcongr
        simpa [C_f, h0] using hpow_le.trans hmul_K
  have h_qg : (lam / 2) * ‖g‖ ^ 2 ≤ C_q * ‖g‖ ^ q := by
    rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hg_pos
    · have h0_eq : g = 0 := norm_eq_zero.1 hg0.symm
      simp [h0_eq, C_q, Real.zero_rpow (by linarith [hq_ge] : q ≠ 0)]
    · have h2_diff : 0 ≤ 2 - q := sub_nonneg.2 hq_le2
      have hr_pow : ‖g‖ ^ (2 - q) ≤ (r / lam) ^ (2 - q) :=
        Real.rpow_le_rpow (norm_nonneg g) hg_norm_bound.le h2_diff
      have hsplit : ‖g‖ ^ (2 : ℝ) = ‖g‖ ^ (2 - q) * ‖g‖ ^ q := by
        rw [← Real.rpow_add hg_pos, sub_add_cancel]
      calc (lam / 2) * ‖g‖ ^ 2
          = (lam / 2) * ‖g‖ ^ (2 : ℝ) := by rw [Real.rpow_two]
        _ = (lam / 2) * ‖g‖ ^ (2 - q) * ‖g‖ ^ q := by rw [hsplit]; ring
        _ ≤ (lam / 2) * (r / lam) ^ (2 - q) * ‖g‖ ^ q := by gcongr
  have hM_le_Ctot : M x - M xBar ≤ C_tot * ‖g‖ ^ q := by
    calc M x - M xBar = ((f (prox x)).toReal - (f xBar).toReal) + (lam / 2) * ‖g‖ ^ 2 := hM_sub
      _ ≤ C_f * ‖g‖ ^ q + C_q * ‖g‖ ^ q := add_le_add h_fg h_qg
      _ = C_tot * ‖g‖ ^ q := by ring
  have hpow_θ := Real.rpow_le_rpow hM_band.1.le hM_le_Ctot hθ_nn
  rw [Real.mul_rpow hC_tot_pos.le (Real.rpow_nonneg (norm_nonneg g) q),
    ← Real.rpow_mul (norm_nonneg g)] at hpow_θ
  have hqθ : q * θ = 1 := inv_mul_cancel₀ (by linarith [le_max_left (1 / 2 : ℝ) γ])
  rw [hqθ, Real.rpow_one] at hpow_θ
  have hpos_M_neg : 0 < (M x - M xBar) ^ (-θ) := Real.rpow_pos_of_pos hM_band.1 _
  have hmul_neg := mul_le_mul_of_nonneg_right hpow_θ hpos_M_neg.le
  have hcancel : (M x - M xBar) ^ θ * (M x - M xBar) ^ (-θ) = 1 := by
    rw [← Real.rpow_add hM_band.1, add_neg_cancel, Real.rpow_zero]
  rw [hcancel] at hmul_neg
  rw [hd_eq]
  simpa [EReal.toReal_coe, K₁, mul_assoc, mul_comm, mul_left_comm] using hmul_neg

/-- **Corollary 2.2:** if a proper, lower semicontinuous, convex functional
`f : X → EReal` satisfies the power growth error bound
`Metric.infDist x (argminSet f) ≤ C * ((f x).toReal - (f xBar).toReal) ^ α` (`α ∈ Set.Ioc 0 1`,
`C > 0`, `r > 0`, `η ∈ (0, ∞]`) on `Metric.ball xBar r ∩ {f xBar ≤ f < f xBar + η}`, then for every
`λ > 0`, there exists `C_tilde > 0` such that `M := TauCeti.moreauEnvelope f ⟨λ, hλ.le⟩`
satisfies `Metric.infDist x (argminSet f) ≤ C_tilde * (M x - M xBar) ^ (min α (1 / 2))` for all
`x ∈ Metric.ball xBar r` with `(M x : EReal) < (M xBar : EReal) + (η : EReal)`. -/
theorem exists_infDist_le_mul_moreauEnvelope_rpow {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    {xBar : X} (hxBar : xBar ∈ argminSet f) {C r α : ℝ} {η : ℝ≥0∞}
    (hC : 0 < C) (hr : 0 < r) (hη : 0 < η) (hα : α ∈ Ioc 0 1)
    (hgeb : ∀ x ∈ Metric.ball xBar r, f xBar ≤ f x → f x < f xBar + (η : EReal) →
      Metric.infDist x (argminSet f) ≤ C * ((f x).toReal - (f xBar).toReal) ^ α)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ C_tilde > 0,
      ∀ x ∈ Metric.ball xBar r,
        (TauCeti.moreauEnvelope f ⟨lam, hlam.le⟩ x : EReal) <
            (TauCeti.moreauEnvelope f ⟨lam, hlam.le⟩ xBar : EReal) + (η : EReal) →
          Metric.infDist x (argminSet f) ≤
            C_tilde *
              (TauCeti.moreauEnvelope f ⟨lam, hlam.le⟩ x -
                TauCeti.moreauEnvelope f ⟨lam, hlam.le⟩ xBar) ^ min α (1 / 2) := by
  set τ : ℝ≥0 := ⟨lam, hlam.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 hlam
  set M := TauCeti.moreauEnvelope f τ
  set prox := TauCeti.proximalMap f τ
  set γ : ℝ := 1 - α
  have hγ : γ ∈ Ico 0 1 := ⟨sub_nonneg.2 hα.2, sub_lt_self 1 hα.1⟩
  have hfin_xBar := apply_ne_top_and_ne_bot_of_mem_argminSet hf_prop hxBar
  have hprox_xBar : TauCeti.proximalMap f τ xBar = xBar :=
    (TauCeti.proximalMap_eq_self_iff_isMinOn hf_prop hf_conv hf_lsc hτ xBar).2 hxBar
  have hMxBar : M xBar = (f xBar).toReal := by
    change TauCeti.moreauEnvelope f τ xBar = (f xBar).toReal
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hf_prop hf_conv hf_lsc hτ xBar, hprox_xBar,
      sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero]
  have hM_ge : ∀ z : X, M xBar ≤ M z := fun z ↦ by
    change M xBar ≤ TauCeti.moreauEnvelope f τ z
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hf_prop hf_conv hf_lsc hτ z, hMxBar]
    have hfp_top := TauCeti.apply_proximalMap_ne_top hf_prop hf_conv hf_lsc hτ z
    have hfp_ge : (f xBar).toReal ≤ (f (prox z)).toReal :=
      EReal.toReal_le_toReal (isMinOn_univ_iff.1 hxBar (prox z)) hfin_xBar.2 hfp_top
    have hsq : 0 ≤ ‖z - prox z‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
    linarith
  have hkl_f : ∀ z ∈ Metric.ball xBar r, f xBar < f z → f z < f xBar + (η : EReal) →
      ∀ ξ ∈ TauCeti.subdifferential (innerₗ X) f z,
        ((f z).toReal - (f xBar).toReal) ^ γ ≤ (C / α) * ‖ξ‖ := by
    intro z hz hgt hlt ξ hξ
    exact rpow_sub_le_div_mul_norm_of_growthErrorBound hxBar
      hfin_xBar.1 hfin_xBar.2 hC hr hη hα hgeb hz hgt hlt hξ
  obtain ⟨K₁, hK₁_pos, hkl_M⟩ := satisfiesConvexKLAt_moreauEnvelope_lojasiewiczProfile
    hf_prop hf_lsc hf_conv hxBar (div_pos hC hα.1) hr hη hγ hkl_f hlam
  have hxBar_M : xBar ∈ argminSet (fun z ↦ (M z : EReal)) := by
    rw [mem_argminSet_iff, isMinOn_univ_iff]
    intro z
    exact EReal.coe_le_coe_iff.2 (hM_ge z)
  have harg_eq : argminSet (fun z ↦ (M z : EReal)) = argminSet f := by
    ext z
    simp only [mem_argminSet_iff, isMinOn_univ_iff, EReal.coe_le_coe_iff]
    constructor
    · intro hz
      have hMz_eq : M z = M xBar := le_antisymm (hz xBar) (hM_ge z)
      have hMz_exp : M z = (f (prox z)).toReal + ‖z - prox z‖ ^ 2 / (2 * (τ : ℝ)) :=
        TauCeti.moreauEnvelope_eq_toReal_add_div hf_prop hf_conv hf_lsc hτ z
      have hfp_top := TauCeti.apply_proximalMap_ne_top hf_prop hf_conv hf_lsc hτ z
      have hfp_ge : (f xBar).toReal ≤ (f (prox z)).toReal :=
        EReal.toReal_le_toReal (isMinOn_univ_iff.1 hxBar (prox z)) hfin_xBar.2 hfp_top
      have hsq_nn : 0 ≤ ‖z - prox z‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
      have hsq_zero : ‖z - prox z‖ ^ 2 / (2 * (τ : ℝ)) = 0 := by linarith
      have hzp : z = prox z := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
        ((div_eq_zero_iff.1 hsq_zero).resolve_right (by positivity))))
      exact isMinOn_univ_iff.1
        ((TauCeti.proximalMap_eq_self_iff_isMinOn hf_prop hf_conv hf_lsc hτ z).1 hzp.symm)
    · intro hz w
      have hz_min : IsMinOn f univ z := isMinOn_univ_iff.2 hz
      have hfz_eq : f z = f xBar := le_antisymm (hz xBar) (isMinOn_univ_iff.1 hxBar z)
      have hprox_z : TauCeti.proximalMap f τ z = z :=
        (TauCeti.proximalMap_eq_self_iff_isMinOn hf_prop hf_conv hf_lsc hτ z).2 hz_min
      have hMz : M z = M xBar := by
        change TauCeti.moreauEnvelope f τ z = M xBar
        rw [TauCeti.moreauEnvelope_eq_toReal_add_div hf_prop hf_conv hf_lsc hτ z, hprox_z,
          sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero, hfz_eq, hMxBar]
      rw [hMz]
      exact hM_ge w
  have hconvM : Convex ℝ {p : X × ℝ | (M p.1 : EReal) ≤ p.2} := by
    have hcon := (TauCeti.convexOn_moreauEnvelope hf_prop hf_conv hf_lsc hτ).convex_epigraph
    have heq : {p : X × ℝ | (M p.1 : EReal) ≤ p.2} =
        {p : X × ℝ | p.1 ∈ univ ∧ M p.1 ≤ p.2} := by
      ext p
      simp
    rw [heq]
    exact hcon
  have hlscM : LowerSemicontinuous (fun z ↦ (M z : EReal)) := by
    have hcont : Continuous M :=
      (TauCeti.differentiable_moreauEnvelope hf_prop hf_conv hf_lsc hτ).continuous
    exact continuous_coe_real_ereal.comp hcont |>.lowerSemicontinuous
  have hgeb_M := hkl_M.satisfiesGrowthErrorBoundAt
    (TauCeti.isProper_coe M) hlscM hconvM hxBar_M
  set θ : ℝ := max (1 / 2) γ
  have hθ_lt : θ < 1 := max_lt (by norm_num) hγ.2
  have hexp_eq : 1 - θ = min α (1 / 2) := by
    rcases le_total (1 / 2 : ℝ) γ with hle | hge
    · have hα_le : α ≤ 1 / 2 := by linarith
      rw [show θ = max (1 / 2) γ from rfl, max_eq_right hle, min_eq_left hα_le]
      dsimp only [γ]; ring
    · have hα_ge : 1 / 2 ≤ α := by linarith
      rw [show θ = max (1 / 2) γ from rfl, max_eq_left hge, min_eq_right hα_ge]
      norm_num
  refine ⟨2 * (K₁ / (1 - θ)), by positivity, fun x hx hlt ↦ ?_⟩
  have hge : (M xBar : EReal) ≤ (M x : EReal) := isMinOn_univ_iff.1 (mem_argminSet_iff.1 hxBar_M) x
  have hdist := hgeb_M.2.2.2.2.2 x hx hge hlt
  dsimp only at hdist
  rw [harg_eq, EReal.toReal_coe, EReal.toReal_coe] at hdist
  have hsub_nn : 0 ≤ M x - M xBar := sub_nonneg.2 (EReal.coe_le_coe_iff.1 hge)
  rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ_lt hsub_nn] at hdist
  rw [← hexp_eq, mul_assoc]
  exact hdist

/-! ### Non-degenerate intended-domain witnesses -/

/-- **Non-degenerate witness 1 (on any nontrivial Hilbert space `X`):** the norm functional
`f(x) = ‖x‖` is proper, lower semicontinuous, convex, attains its minimum at `0`, satisfies the
growth error bound with `C = 1`, `α = 1`, `r = 1`, `η = ⊤`, satisfies `SatisfiesConvexKLAt`,
and its Moreau envelope `moreauEnvelope f 1` satisfies the `1 / 2`-growth error bound of
Corollary 2.2 with a concrete nonzero point `x` in `Metric.ball 0 1` where `f x > f 0`. -/
theorem exists_hilbert_norm_convex_kl_and_moreau_geb_witness {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    ∃ (f : X → EReal) (x : X) (C_tilde : ℝ),
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} ∧
      (0 : X) ∈ argminSet f ∧ x ∈ Metric.ball (0 : X) 1 ∧ f 0 < f x ∧ 0 < C_tilde ∧
      SatisfiesConvexKLAt f 0 1 ⊤ (powerDesingFun 1 1) ∧
      SatisfiesGrowthErrorBoundAt f 0 1 ⊤ (fun s ↦ 2 * powerDesingFun 1 1 s) ∧
      Metric.infDist x (argminSet f) ≤
        C_tilde *
          (TauCeti.moreauEnvelope f 1 x - TauCeti.moreauEnvelope f 1 0) ^ min (1 : ℝ) (1 / 2) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let x : X := (1 / (2 * ‖v‖)) • v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hx_norm : ‖x‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_eq_iff (by positivity)]
    ring
  have hx_ball : x ∈ Metric.ball (0 : X) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hx_norm]
    norm_num
  let f : X → EReal := fun z ↦ (‖z‖ : EReal)
  have hf_prop : TauCeti.IsProper f := TauCeti.isProper_coe norm
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous
  have hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} := by
    have hcon := (convexOn_univ_norm (E := X)).convex_epigraph
    have heq : {p : X × ℝ | f p.1 ≤ p.2} = {p : X × ℝ | p.1 ∈ univ ∧ ‖p.1‖ ≤ p.2} := by
      ext p
      simp [f]
    rw [heq]
    exact hcon
  have hmin0 : (0 : X) ∈ argminSet f := by
    rw [mem_argminSet_iff, isMinOn_univ_iff]
    intro z
    change ((‖(0 : X)‖ : ℝ) : EReal) ≤ ((‖z‖ : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff, norm_zero]
    exact norm_nonneg z
  have hfx_gt : f 0 < f x := by
    change ((‖(0 : X)‖ : ℝ) : EReal) < ((‖x‖ : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff, norm_zero, hx_norm]
    norm_num
  have hφ : IsDesingularizingFun ⊤ (powerDesingFun 1 1) :=
    isDesingularizingFun_top_powerDesingFun zero_lt_one ⟨zero_lt_one, le_rfl⟩
  have hgeb : SatisfiesGrowthErrorBoundAt f 0 1 ⊤ (powerDesingFun 1 1) := by
    refine ⟨hmin0, by simp [f], by simp [f], zero_lt_one, hφ, fun z _ _ _ ↦ ?_⟩
    have hdist : Metric.infDist z (argminSet f) ≤ ‖z‖ := by
      simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem hmin0
    have hsub : (f z).toReal - (f 0).toReal = ‖z‖ := by simp [f]
    rw [hsub, powerDesingFun_eq_mul_rpow_of_nonneg zero_lt_one (norm_nonneg z), one_mul,
      Real.rpow_one]
    exact hdist
  have hphi : ∀ s ∈ desingIoo ⊤, (1 : ℝ) * powerDesingFun 1 1 s ≤
      s * deriv (powerDesingFun 1 1) s := by
    intro s hs
    rw [desingIoo_top] at hs
    rw [powerDesingFun_of_pos hs, deriv_powerDesingFun hs, sub_self, Real.rpow_zero, Real.rpow_one]
    ring_nf
    exact le_rfl
  have hkl : SatisfiesConvexKLAt f 0 1 ⊤ (powerDesingFun 1 1) := by
    simpa using satisfiesConvexKLAt_inv_smul_of_growthErrorBound hgeb zero_lt_one hphi
  have hgeb2 : SatisfiesGrowthErrorBoundAt f 0 1 ⊤ (fun s ↦ 2 * powerDesingFun 1 1 s) :=
    hkl.satisfiesGrowthErrorBoundAt hf_prop hf_lsc hf_conv hmin0
  obtain ⟨C_tilde, hC_pos, hmoreau⟩ := exists_infDist_le_mul_moreauEnvelope_rpow
    hf_prop hf_lsc hf_conv hmin0 zero_lt_one zero_lt_one bot_lt_top ⟨zero_lt_one, le_rfl⟩
    (fun z _ _ _ ↦ by
      have hdist : Metric.infDist z (argminSet f) ≤ ‖z‖ := by
        simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem hmin0
      simpa [f] using hdist)
    zero_lt_one
  refine ⟨f, x, C_tilde, hf_prop, hf_lsc, hf_conv, hmin0, hx_ball, hfx_gt, hC_pos, hkl, hgeb2,
    ?_⟩
  exact hmoreau x hx_ball (by simp [EReal.coe_ennreal_top])

/-- **Non-degenerate witness 2 (infinite line of minimizers on `ℝ²`):**
`f(x) = |x 0| + (x 0) ^ 2` on `EuclideanSpace ℝ (Fin 2)` has a non-singleton minimizer set
`argminSet f = {x | x 0 = 0}` containing distinct points `0` and `(0, 1)`, satisfies
`SatisfiesConvexKLAt` and `SatisfiesGrowthErrorBoundAt`, and demonstrates Corollary 2.2 on a
non-strongly-convex functional with unbounded minimizer set. -/
theorem exists_nonSingleton_argmin_convex_kl_and_moreau_geb_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EReal) (z₀ z₁ x : EuclideanSpace ℝ (Fin 2))
      (C_tilde : ℝ),
      z₀ ≠ z₁ ∧ z₀ ∈ argminSet f ∧ z₁ ∈ argminSet f ∧
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ p.2} ∧
      x ∈ Metric.ball z₀ 1 ∧ f z₀ < f x ∧ 0 < C_tilde ∧
      SatisfiesConvexKLAt f z₀ 1 ⊤ (powerDesingFun 1 1) ∧
      Metric.infDist x (argminSet f) ≤
        C_tilde *
          (TauCeti.moreauEnvelope f 1 x - TauCeti.moreauEnvelope f 1 z₀) ^ min (1 : ℝ) (1 / 2) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ |v 0| + (v 0) ^ 2
  let f : EuclideanSpace ℝ (Fin 2) → EReal := fun v ↦ (g v : EReal)
  let z₀ : EuclideanSpace ℝ (Fin 2) := 0
  let z₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
  have hz_ne : z₀ ≠ z₁ := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [z₀, z₁] at h1
  have hf_prop : TauCeti.IsProper f := TauCeti.isProper_coe g
  have hproj0 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
    (EuclideanSpace.proj 0).continuous
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, g, PiLp.add_apply, PiLp.smul_apply]
    have htri : |a * u 0 + b * v 0| ≤ a * |u 0| + b * |v 0| := by
      calc |a * u 0 + b * v 0| ≤ |a * u 0| + |b * v 0| := abs_add_le _ _
        _ = a * |u 0| + b * |v 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hsq_diff : a * (u 0) ^ 2 + b * (v 0) ^ 2 - (a * u 0 + b * v 0) ^ 2 =
        a * b * (u 0 - v 0) ^ 2 := by
      linear_combination (a * (u 0) ^ 2 + b * (v 0) ^ 2) * hab.symm
    have hsq : (a * u 0 + b * v 0) ^ 2 ≤ a * (u 0) ^ 2 + b * (v 0) ^ 2 := by
      nlinarith [sq_nonneg (u 0 - v 0), mul_nonneg ha hb]
    linarith
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ p.2} := by
    have heq : {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ p.2} =
        {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 ∈ univ ∧ g p.1 ≤ p.2} := by
      ext p
      simp [f]
    rw [heq]
    exact hg_conv.convex_epigraph
  have hg_nn (v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ g v := add_nonneg (abs_nonneg _) (sq_nonneg _)
  have hz₀_min : z₀ ∈ argminSet f := by
    rw [mem_argminSet_iff, isMinOn_univ_iff]
    intro v
    have h0 : g z₀ = 0 := by simp [g, z₀]
    rw [show f z₀ = (0 : ℝ) from by simp [f, h0], show f v = (g v : EReal) from rfl,
      EReal.coe_le_coe_iff]
    exact hg_nn v
  have hz₁_min : z₁ ∈ argminSet f := by
    rw [mem_argminSet_iff, isMinOn_univ_iff]
    intro v
    have h1 : g z₁ = 0 := by simp [g, z₁]
    rw [show f z₁ = (0 : ℝ) from by simp [f, h1], show f v = (g v : EReal) from rfl,
      EReal.coe_le_coe_iff]
    exact hg_nn v
  have harg_proj (v : EuclideanSpace ℝ (Fin 2)) :
      (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else v i)) ∈ argminSet f := by
    rw [mem_argminSet_iff, isMinOn_univ_iff]
    intro w
    have hv0 : g (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else v i)) = 0 := by simp [g]
    rw [show f (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else v i)) = (0 : ℝ) from by
        simp [f, hv0],
      show f w = (g w : EReal) from rfl, EReal.coe_le_coe_iff]
    exact hg_nn w
  have hdist_le_abs (v : EuclideanSpace ℝ (Fin 2)) : Metric.infDist v (argminSet f) ≤ |v 0| := by
    set pv : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else v i)
    have hmem : pv ∈ argminSet f := harg_proj v
    have hdist_eq : dist v pv = |v 0| := by
      have hsq : dist v pv ^ 2 = (v 0) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp [pv]
      have hsq_abs : dist v pv ^ 2 = |v 0| ^ 2 := by simpa [sq_abs] using hsq
      nlinarith [dist_nonneg (x := v) (y := pv), abs_nonneg (v 0),
        (sq_eq_sq₀ dist_nonneg (abs_nonneg (v 0))).1 hsq_abs]
    exact (Metric.infDist_le_dist_of_mem hmem).trans_eq hdist_eq
  have hφ : IsDesingularizingFun ⊤ (powerDesingFun 1 1) :=
    isDesingularizingFun_top_powerDesingFun zero_lt_one ⟨zero_lt_one, le_rfl⟩
  have hgeb : SatisfiesGrowthErrorBoundAt f z₀ 1 ⊤ (powerDesingFun 1 1) := by
    refine ⟨hz₀_min, by simp [f], by simp [f], zero_lt_one, hφ, fun v _ _ _ ↦ ?_⟩
    have hsub : (f v).toReal - (f z₀).toReal = g v := by
      dsimp only [f]
      rw [EReal.toReal_coe, EReal.toReal_coe]
      simp [g, z₀]
    rw [hsub, powerDesingFun_eq_mul_rpow_of_nonneg zero_lt_one (hg_nn v), one_mul, Real.rpow_one]
    exact (hdist_le_abs v).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hphi : ∀ s ∈ desingIoo ⊤, (1 : ℝ) * powerDesingFun 1 1 s ≤
      s * deriv (powerDesingFun 1 1) s := by
    intro s hs
    rw [desingIoo_top] at hs
    rw [powerDesingFun_of_pos hs, deriv_powerDesingFun hs, sub_self, Real.rpow_zero, Real.rpow_one]
    ring_nf
    exact le_rfl
  have hkl : SatisfiesConvexKLAt f z₀ 1 ⊤ (powerDesingFun 1 1) := by
    simpa using satisfiesConvexKLAt_inv_smul_of_growthErrorBound hgeb zero_lt_one hphi
  obtain ⟨C_tilde, hC_pos, hmoreau⟩ := exists_infDist_le_mul_moreauEnvelope_rpow
    hf_prop hf_lsc hf_conv hz₀_min zero_lt_one zero_lt_one bot_lt_top ⟨zero_lt_one, le_rfl⟩
    (fun v _ _ _ ↦ by
      have hsub : (f v).toReal - (f z₀).toReal = g v := by
        dsimp only [f]
        rw [EReal.toReal_coe, EReal.toReal_coe]
        simp [g, z₀]
      simpa [hsub] using (hdist_le_abs v).trans (le_add_of_nonneg_right (sq_nonneg _)))
    zero_lt_one
  have hx_ball : x ∈ Metric.ball z₀ 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖x - z₀‖ = 1 / 2 := by
      simp [x, z₀, EuclideanSpace.single, PiLp.norm_single]
    rw [hnorm]
    norm_num
  have hfx_gt : f z₀ < f x := by
    have h0 : g z₀ = 0 := by simp [g, z₀]
    have hx_val : g x = 3 / 4 := by
      simp [g, x]
      norm_num
    rw [show f z₀ = (0 : ℝ) from by simp [f, h0], show f x = ((3 / 4 : ℝ) : EReal) from by
        simp [f, hx_val], EReal.coe_lt_coe_iff]
    norm_num
  refine ⟨f, z₀, z₁, x, C_tilde, hz_ne, hz₀_min, hz₁_min, hf_prop, hf_lsc, hf_conv, hx_ball,
    hfx_gt, hC_pos, hkl, ?_⟩
  exact hmoreau x hx_ball (by simp [EReal.coe_ennreal_top])

end Papers.arxiv_2310_03947

end
