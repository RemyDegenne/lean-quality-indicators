module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Ahmed, Maria Cameron, Antonio
   Palacios, Hengyuan Qi, Samir Sahoo, "Effects of Heterogeneity in Two-Cell Feedforward
   Networks", arXiv:2602.12434 (v1), https://arxiv.org/abs/2602.12434. Original paper copyright
   (c) 2026 Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12434.StuartLandauCubicStrip
public import Papers.arxiv_2602_12434.StuartLandauCubicSingularitySlices

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Amplitude Scaling, Maximal Detuning, Shear Invariance, and Nonpositive Cubic Analysis

Formalizes Section 4.3 (`μ + ε ≤ 0`) and Section 4.5 Items 1, 3, 4, 5 of Ahmed, Cameron, Palacios,
Qi, and Sahoo, *Effects of Heterogeneity in Two-Cell Feedforward Networks* (`arXiv:2602.12434v1`,
2026-02-12) under standard Lean axioms (`main.tex:912, 1146--1169`),
including verified errata for lines 1161, 1162, and 1165--1166.
-/

public section

open Filter Matrix Metric Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### Private Helpers -/

section Helpers

private lemma complex_norm_sq_re_im (u : ℂ) : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring
private lemma coRot_planar_zero {μ σ ε lam γ : ℝ} {u : ℂ}
    (h : stuartLandauCubicCoRotField μ σ ε lam γ u = 0) :
    stuartLandauCubicCoRotPlanarField μ σ ε lam γ (u.re, u.im) = 0 := by
  rw [← Complex.equivRealProdCLM_apply, ← stuartLandauCubicCoRotPlanarField_conj_equivRealProd,
    h, map_zero]
private lemma coRot_conj_fun (μ σ ε lam γ : ℝ) : (fun p : ℝ × ℝ ↦ Complex.equivRealProdCLM
    (stuartLandauCubicCoRotField μ σ ε lam γ (Complex.equivRealProdCLM.symm p))) =
    stuartLandauCubicCoRotPlanarField μ σ ε lam γ := funext fun _ ↦ by
  rw [stuartLandauCubicCoRotPlanarField_conj_equivRealProd,
    ContinuousLinearEquiv.apply_symm_apply]
private lemma isLocallyAsymptoticallyStable_coRot_of_det_pos_trace_neg {μ σ ε lam γ : ℝ}
    {u : ℂ} (heq : stuartLandauCubicCoRotField μ σ ε lam γ u = 0)
    (hdet : 0 < (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).det)
    (htr : (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).trace < 0) :
    IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField μ σ ε lam γ) u := by
  have hc := isLocallyAsymptoticallyStable_conj_iff Complex.equivRealProdCLM
    (stuartLandauCubicCoRotField μ σ ε lam γ) u
  rw [coRot_conj_fun, Complex.equivRealProdCLM_apply] at hc
  exact hc.mp (isLocallyAsymptoticallyStable_stuartLandauCubicCoRot_of_det_pos_trace_neg
    (coRot_planar_zero heq) hdet htr)
private lemma coRot_not_lyapunov {μ σ ε lam γ : ℝ} {u : ℂ}
    (h : ¬ IsLyapunovStable (stuartLandauCubicCoRotPlanarField μ σ ε lam γ) (u.re, u.im)) :
    ¬ IsLyapunovStable (stuartLandauCubicCoRotField μ σ ε lam γ) u := by
  have hc := isLyapunovStable_conj_iff Complex.equivRealProdCLM
    (stuartLandauCubicCoRotField μ σ ε lam γ) u
  rw [coRot_conj_fun, Complex.equivRealProdCLM_apply] at hc; exact hc.not.mp h
private lemma not_isLyapunovStable_coRot_of_source {μ σ ε lam γ : ℝ} {u : ℂ}
    (heq : stuartLandauCubicCoRotField μ σ ε lam γ u = 0)
    (htr : 0 < (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).trace)
    (hdet : 0 < (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).det) :
    ¬ IsLyapunovStable (stuartLandauCubicCoRotField μ σ ε lam γ) u :=
  coRot_not_lyapunov <| not_isLyapunovStable_of_contDiffAt_source (coRot_planar_zero heq)
    ((contDiff_stuartLandauCubicCoRotPlanarField μ σ ε lam γ).of_le le_top).contDiffAt
    (hasFDerivAt_stuartLandauCubicCoRotPlanarField μ σ ε lam γ (u.re, u.im)) htr hdet
private lemma continuousOn_singularityG (μ σ ε lam γ : ℝ) (s : Set ℝ) :
    ContinuousOn (fun x ↦ stuartLandauCubicSingularityG x μ σ ε lam γ) s := by
  simp_rw [stuartLandauCubicSingularityG_apply]; fun_prop
private lemma strictMonoOn_G_Ici_of_Gx_pos (μ σ ε lam γ a : ℝ)
    (hpos : ∀ x ∈ Ioi a, 0 < stuartLandauCubicSingularityGx x μ σ ε γ) :
    StrictMonoOn (fun x ↦ stuartLandauCubicSingularityG x μ σ ε lam γ) (Ici a) :=
  strictMonoOn_of_deriv_pos (convex_Ici a) (continuousOn_singularityG μ σ ε lam γ _) fun x hx ↦ by
    rw [(hasDerivAt_stuartLandauCubicSingularityG_x x μ σ ε lam γ).deriv]
    exact hpos x (by rwa [interior_Ici] at hx)
private lemma coRot_norm_sq_eq {μ lam : ℝ} (hμ : 0 < μ) (hlam : lam ≠ 0) (σ ε γ : ℝ) {u : ℂ}
    (hu : stuartLandauCubicCoRotField μ σ ε lam γ u = 0) :
    ((μ + ε - ‖u‖ ^ 2) ^ 2 + (σ - γ * ‖u‖ ^ 2) ^ 2) * ‖u‖ ^ 2 = lam ^ 2 * μ :=
  ((stuartLandauCubicCoRotField_eq_zero_iff hμ hlam σ ε γ u).mp hu).1
private lemma singularityG_eq_zero_of_coRot {μ lam : ℝ} (hμ : 0 < μ) (hlam : lam ≠ 0)
    (σ ε γ : ℝ) {u : ℂ} (hu : stuartLandauCubicCoRotField μ σ ε lam γ u = 0) :
    stuartLandauCubicSingularityG (‖u‖ ^ 2) μ σ ε lam γ = 0 := by
  rw [stuartLandauCubicSingularityG_factored, coRot_norm_sq_eq hμ hlam σ ε γ hu, sub_self]
private lemma coRot_norm_sq_pos {μ lam : ℝ} (hμ : 0 < μ) (hlam : lam ≠ 0) (σ ε γ : ℝ) {u : ℂ}
    (hu : stuartLandauCubicCoRotField μ σ ε lam γ u = 0) : 0 < ‖u‖ ^ 2 :=
  lt_of_le_of_ne (sq_nonneg _) fun h ↦ (mul_pos (sq_pos_of_ne_zero hlam) hμ).ne <| by
    simpa [← h] using coRot_norm_sq_eq hμ hlam σ ε γ hu
private lemma coRot_tr_neg (μ σ ε γ : ℝ) (u : ℂ) (h : μ + ε < 2 * ‖u‖ ^ 2) :
    (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).trace < 0 := by
  rw [stuartLandauCubicCoRotJacobian_trace, ← complex_norm_sq_re_im]; linarith
private lemma coRot_tr_pos (μ σ ε γ : ℝ) (u : ℂ) (h : 2 * ‖u‖ ^ 2 < μ + ε) :
    0 < (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).trace := by
  rw [stuartLandauCubicCoRotJacobian_trace, ← complex_norm_sq_re_im]; linarith
private lemma coRot_det_eq_Gx (μ σ ε γ : ℝ) (u : ℂ) :
    (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).det =
      stuartLandauCubicSingularityGx (‖u‖ ^ 2) μ σ ε γ := by
  rw [← stuartLandauCubicSingularityGx_eq_coRotJacobian_det, complex_norm_sq_re_im]
private lemma coRot_det_pos_zero_gamma {μ σ ε : ℝ} {u : ℂ}
    (h : 0 < (μ + ε - ‖u‖ ^ 2) * (μ + ε - 3 * ‖u‖ ^ 2)) :
    0 < (stuartLandauCubicCoRotJacobian μ σ ε 0 u.re u.im).det := by
  rw [stuartLandauCubicCoRotJacobian_det, ← complex_norm_sq_re_im]; nlinarith [sq_nonneg σ]
private lemma coRot_eq_of_norm_sq_eq {μ lam : ℝ} (hμ : 0 < μ) (hlam : lam ≠ 0) (σ ε γ : ℝ)
    {u v : ℂ} (hu : stuartLandauCubicCoRotField μ σ ε lam γ u = 0)
    (hv : stuartLandauCubicCoRotField μ σ ε lam γ v = 0) (hn : ‖v‖ ^ 2 = ‖u‖ ^ 2) : v = u :=
  let h1 := (stuartLandauCubicCoRotField_eq_zero_iff hμ hlam σ ε γ v).mp hv
  let h2 := (stuartLandauCubicCoRotField_eq_zero_iff hμ hlam σ ε γ u).mp hu
  Complex.ext (by rw [h1.2.1, h2.2.1, hn]) (by rw [h1.2.2, h2.2.2, hn])
private lemma exists_coRot_norm_sq_in_Icc {a b : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a)
    {μ : ℝ} (hμ : 0 ≤ μ) (σ ε lam γ : ℝ)
    (ha : stuartLandauCubicSingularityG a μ σ ε lam γ ≤ 0)
    (hb : 0 ≤ stuartLandauCubicSingularityG b μ σ ε lam γ) :
    ∃ u : ℂ, stuartLandauCubicCoRotField μ σ ε lam γ u = 0 ∧ ‖u‖ ^ 2 ∈ Icc a b := by
  obtain ⟨x, hx, hGx⟩ := intermediate_value_Icc hab (continuousOn_singularityG _ _ _ _ _ _) ⟨ha, hb⟩
  obtain ⟨u, hu, hn⟩ := (exists_stuartLandauCubicCoRotField_eq_zero_iff hμ (ha0.trans hx.1)
    σ ε lam γ).mpr (by have := stuartLandauCubicSingularityG_factored x μ σ ε lam γ; linarith)
  exact ⟨u, hu, hn ▸ hx⟩
private lemma exists_coRot_norm_sq_ge {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {μ : ℝ} (hμ : 0 ≤ μ)
    (σ ε lam γ : ℝ) (hGx₀ : stuartLandauCubicSingularityG x₀ μ σ ε lam γ ≤ 0) :
    ∃ u : ℂ, stuartLandauCubicCoRotField μ σ ε lam γ u = 0 ∧ x₀ ≤ ‖u‖ ^ 2 := by
  let X : ℝ := max x₀ (max (|μ + ε| + 1) (lam ^ 2 * μ))
  have hX : x₀ ≤ X := le_max_left _ _
  obtain ⟨u, hu, hx⟩ := exists_coRot_norm_sq_in_Icc hX hx₀ hμ σ ε lam γ hGx₀ (by
    have h1 : |μ + ε| + 1 ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : lam ^ 2 * μ ≤ X := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [stuartLandauCubicSingularityG_factored]; nlinarith [hx₀.trans hX,
      sq_nonneg (σ - γ * X), show 1 ≤ (μ + ε - X) ^ 2 by nlinarith [le_abs_self (μ + ε)]])
  exact ⟨u, hu, hx.1⟩
private lemma existsUnique_coRot_of_strictMonoOn {μ lam : ℝ} (hμ : 0 < μ) (hlam : lam ≠ 0)
    (σ ε γ : ℝ)
    (hmono : StrictMonoOn (fun x ↦ stuartLandauCubicSingularityG x μ σ ε lam γ) (Ici 0)) :
    ∃! u : ℂ, stuartLandauCubicCoRotField μ σ ε lam γ u = 0 := by
  obtain ⟨u, hu, _⟩ := exists_coRot_norm_sq_ge le_rfl hμ.le σ ε lam γ
    (by rw [stuartLandauCubicSingularityG_factored, mul_zero, zero_sub, neg_nonpos]; positivity)
  exact ⟨u, hu, fun v hv ↦ coRot_eq_of_norm_sq_eq hμ hlam σ ε γ hu hv (hmono.injOn
    (sq_nonneg _) (sq_nonneg _) ((singularityG_eq_zero_of_coRot hμ hlam σ ε γ hv).trans
      (singularityG_eq_zero_of_coRot hμ hlam σ ε γ hu).symm))⟩
private lemma existsUnique_coRot_of_Gx_pos {μ lam : ℝ} (hμ : 0 < μ) (hlam : lam ≠ 0)
    (σ ε γ : ℝ) (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < stuartLandauCubicSingularityGx x μ σ ε γ) :
    ∃! u : ℂ, stuartLandauCubicCoRotField μ σ ε lam γ u = 0 :=
  existsUnique_coRot_of_strictMonoOn hμ hlam σ ε γ (strictMonoOn_G_Ici_of_Gx_pos μ σ ε lam γ 0 hpos)
private lemma norm_sq_lt_of_mono {μ lam : ℝ} (c : ℝ) (hμ : 0 < μ) (hlam : lam ≠ 0) (σ ε γ : ℝ)
    {s : Set ℝ} (hmono : StrictMonoOn (fun x ↦ stuartLandauCubicSingularityG x μ σ ε lam γ) s)
    {u : ℂ} (hu : stuartLandauCubicCoRotField μ σ ε lam γ u = 0) (hus : ‖u‖ ^ 2 ∈ s)
    (hcs : c ∈ s) (hc : 0 < stuartLandauCubicSingularityG c μ σ ε lam γ) : ‖u‖ ^ 2 < c :=
  not_le.mp fun hle ↦ by
    linarith [singularityG_eq_zero_of_coRot hμ hlam σ ε γ hu, hmono.monotoneOn hcs hus hle]
private lemma lt_norm_sq_of_mono {μ lam : ℝ} (c : ℝ) (hμ : 0 < μ) (hlam : lam ≠ 0) (σ ε γ : ℝ)
    {s : Set ℝ} (hmono : StrictMonoOn (fun x ↦ stuartLandauCubicSingularityG x μ σ ε lam γ) s)
    {u : ℂ} (hu : stuartLandauCubicCoRotField μ σ ε lam γ u = 0) (hus : ‖u‖ ^ 2 ∈ s)
    (hcs : c ∈ s) (hc : stuartLandauCubicSingularityG c μ σ ε lam γ < 0) : c < ‖u‖ ^ 2 :=
  not_le.mp fun hle ↦ by
    linarith [singularityG_eq_zero_of_coRot hμ hlam σ ε γ hu, hmono.monotoneOn hus hcs hle]
private lemma exists_branch {P : ℝ → Prop} {Q : ℝ → ℂ → Prop} (h : ∀ μ, P μ → ∃ u, Q μ u) :
    ∃ f : ℝ → ℂ, ∀ μ, P μ → Q μ (f μ) := by
  classical
  exact ⟨fun μ ↦ if hm : P μ then (h μ hm).choose else 0, fun μ hm ↦ by
    dsimp only; split_ifs; exact (h μ hm).choose_spec⟩
private lemma nhdsWithin_Iio_pos {a : ℝ} (ha : 0 < a) : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ < a :=
  nhdsWithin_le_nhds (Iio_mem_nhds ha)
private lemma tendsto_norm_sq_zero_of_mul_le {c k : ℝ} (hc : 0 < c) (hk : 0 < k) {u : ℝ → ℂ}
    (hle : ∀ᶠ μ in 𝓝[>] (0 : ℝ), c * ‖u μ‖ ^ 2 ≤ k * μ) :
    Tendsto (fun μ : ℝ ↦ ‖u μ‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; refine fun r hr ↦ ?_
  filter_upwards [hle, nhdsWithin_Iio_pos (by positivity : 0 < c * r / k)] with μ hmul hμ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]; nlinarith [(lt_div_iff₀' hk).mp hμ]
private lemma tendsto_coRot_norm_div_sqrt {σ ε lam γ c : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hc2 : ε ^ 2 + σ ^ 2 = c ^ 2) {u : ℝ → ℂ}
    (hu : ∀ᶠ μ in 𝓝[>] (0 : ℝ), stuartLandauCubicCoRotField μ σ ε lam γ (u μ) = 0)
    (hx : Tendsto (fun μ : ℝ ↦ ‖u μ‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun μ : ℝ ↦ ‖u μ‖ / ((lam / c) * Real.sqrt μ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let d : ℝ → ℝ := fun μ ↦ (μ + ε - ‖u μ‖ ^ 2) ^ 2 + (σ - γ * ‖u μ‖ ^ 2) ^ 2
  have hc2p : (0 : ℝ) < c ^ 2 := sq_pos_of_pos hc
  have hd : Tendsto d (𝓝[>] 0) (𝓝 (c ^ 2)) := by
    rw [← hc2, show ε ^ 2 + σ ^ 2 = (0 + ε - 0) ^ 2 + (σ - γ * 0) ^ 2 by ring]
    exact (((continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.add_const
      ε).sub hx).pow 2).add ((tendsto_const_nhds.sub (hx.const_mul γ)).pow 2)
  have hsq : Tendsto (fun μ : ℝ ↦ c ^ 2 / d μ) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := c ^ 2)).div hd hc2p.ne'; rwa [div_self hc2p.ne'] at h
  refine (by simpa only [Real.sqrt_one] using hsq.sqrt :
    Tendsto (fun μ : ℝ ↦ Real.sqrt (c ^ 2 / d μ)) (𝓝[>] 0) (𝓝 1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hu, hd.eventually (Ioi_mem_nhds (half_lt_self hc2p))]
    with μ (hμ : 0 < μ) heq hd_lt
  have hmul : ‖u μ‖ ^ 2 * d μ = lam ^ 2 * μ := by
    rw [← coRot_norm_sq_eq hμ hlam.ne' σ ε γ heq]; dsimp [d]; ring
  have hrat : c ^ 2 / d μ = ‖u μ‖ ^ 2 / ((lam / c) * Real.sqrt μ) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hμ.le, div_eq_div_iff (lt_trans (half_pos hc2p)
      hd_lt).ne' (by positivity), hmul]; field_simp [hc.ne']
  rw [hrat, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)]

end Helpers

/-! ### 1. Section 4.3: Nonpositive Effective Excitation `μ + ε ≤ 0` -/

section NonpositiveExcitation

private lemma singularityG_strictMonoOn_nonpos {μ ε : ℝ} (hnonpos : μ + ε ≤ 0) (σ lam γ : ℝ)
    (hγ : |γ| ≤ Real.sqrt 3) :
    StrictMonoOn (fun x ↦ stuartLandauCubicSingularityG x μ σ ε lam γ) (Ici 0) :=
  fun a ha b hb hab ↦ by
    have hγ2 : γ ^ 2 ≤ 3 := by
      nlinarith [sq_abs γ, abs_nonneg γ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [← sub_pos, show stuartLandauCubicSingularityG b μ σ ε lam γ -
        stuartLandauCubicSingularityG a μ σ ε lam γ = (b - a) * ((-(μ + ε)) ^ 2 +
        2 * (-(μ + ε)) * (a + b) + (σ - γ * (a + b)) ^ 2 + (b - a) ^ 2 +
        (3 - γ ^ 2) * (a * b)) by simp only [stuartLandauCubicSingularityG_apply]; ring]
    exact mul_pos (sub_pos.mpr hab) (by
      nlinarith [neg_nonneg.mpr hnonpos, mem_Ici.mp ha, mem_Ici.mp hb,
        sq_nonneg (σ - γ * (a + b)), sq_pos_of_pos (sub_pos.mpr hab),
        mul_nonneg (sub_nonneg.mpr hγ2) (mul_nonneg (mem_Ici.mp ha) (mem_Ici.mp hb))])

/-- When `μ > 0`, `lam ≠ 0`, `μ + ε ≤ 0`, and `|γ| ≤ √3`, `stuartLandauCubicCoRotField μ σ ε lam γ`
has a unique equilibrium `u` with `tr J(u) < 0` and `0 ≤ det J(u)`; whenever `(μ + ε < 0 ∧ |γ| ≤
√3) ∨ (μ + ε = 0 ∧ |γ| < √3)`, `0 < det J(u)` and `u` is locally asymptotically stable. -/
theorem stuartLandauCubic_coRot_nonpos_unique_stable_of_abs_gamma_le_sqrt_three
    {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : lam ≠ 0) (hnonpos : μ + ε ≤ 0)
    (σ γ : ℝ) (hγ : |γ| ≤ Real.sqrt 3) :
    (∃! u : ℂ, stuartLandauCubicCoRotField μ σ ε lam γ u = 0) ∧
      ∀ u : ℂ, stuartLandauCubicCoRotField μ σ ε lam γ u = 0 →
        (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).trace < 0 ∧
        0 ≤ (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).det ∧
        (((μ + ε < 0 ∧ |γ| ≤ Real.sqrt 3) ∨ (μ + ε = 0 ∧ |γ| < Real.sqrt 3)) →
          0 < (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).det ∧
          IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField μ σ ε lam γ) u) := by
  refine ⟨existsUnique_coRot_of_strictMonoOn hμ hlam σ ε γ
    (singularityG_strictMonoOn_nonpos hnonpos σ lam γ hγ), fun u hu ↦ ?_⟩
  have hu_pos := coRot_norm_sq_pos hμ hlam σ ε γ hu
  have htr := coRot_tr_neg μ σ ε γ u (by linarith)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hγ2 : γ ^ 2 ≤ 3 := by nlinarith [sq_abs γ, abs_nonneg γ, hs3]
  have hdet_eq : (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).det = (-(μ + ε)) ^ 2 +
      4 * (-(μ + ε)) * ‖u‖ ^ 2 + (3 - γ ^ 2) * (‖u‖ ^ 2) ^ 2 + (σ - 2 * γ * ‖u‖ ^ 2) ^ 2 := by
    rw [coRot_det_eq_Gx, stuartLandauCubicSingularityGx_apply]; ring
  refine ⟨htr, by rw [hdet_eq]; nlinarith [hnonpos, hu_pos, hγ2], fun h ↦ ?_⟩
  have hdet : 0 < (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).det := by
    rw [hdet_eq]; rcases h with ⟨hlt, _⟩ | ⟨_, hγlt⟩
    · nlinarith [sq_pos_of_pos (neg_pos.mpr hlt), sq_nonneg (σ - 2 * γ * ‖u‖ ^ 2)]
    · nlinarith [show γ ^ 2 < 3 by nlinarith [sq_abs γ, abs_nonneg γ, hs3],
        sq_nonneg (-(μ + ε)), sq_pos_of_pos hu_pos, sq_nonneg (σ - 2 * γ * ‖u‖ ^ 2),
        neg_nonneg.mpr hnonpos]
  exact ⟨hdet, isLocallyAsymptoticallyStable_coRot_of_det_pos_trace_neg hu hdet htr⟩

private lemma coRot_saddle_and_two_at_one {μ σ ε lam γ d a₁ b₀ b₁ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₀ : a₁ < b₀) (hb₁ : b₀ ≤ b₁) (hμ : 0 ≤ μ)
    (h1 : ((μ + ε - 1) ^ 2 + (σ - γ * 1) ^ 2) * 1 = lam ^ 2 * μ)
    (hdetv : (μ + ε - 1) * (μ + ε - 3 * 1) + (σ - γ * 1) * (σ - 3 * γ * 1) = d) (hd : d < 0)
    (haL : stuartLandauCubicSingularityG 0 μ σ ε lam γ ≤ 0)
    (haR : 0 ≤ stuartLandauCubicSingularityG a₁ μ σ ε lam γ)
    (hbL : stuartLandauCubicSingularityG b₀ μ σ ε lam γ ≤ 0)
    (hbR : 0 ≤ stuartLandauCubicSingularityG b₁ μ σ ε lam γ) :
    (∃ u : ℂ, stuartLandauCubicCoRotField μ σ ε lam γ u = 0 ∧ ‖u‖ ^ 2 = 1 ∧
      (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).det = d ∧
      ¬ IsLyapunovStable (stuartLandauCubicCoRotField μ σ ε lam γ) u) ∧
    (∃ u₁ u₂ : ℂ, u₁ ≠ u₂ ∧ stuartLandauCubicCoRotField μ σ ε lam γ u₁ = 0 ∧
      stuartLandauCubicCoRotField μ σ ε lam γ u₂ = 0) := by
  obtain ⟨u, hu, hn⟩ := (exists_stuartLandauCubicCoRotField_eq_zero_iff
    hμ zero_le_one σ ε lam γ).mpr h1
  have hdet : (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).det = d := by
    rw [stuartLandauCubicCoRotJacobian_det, ← complex_norm_sq_re_im, hn]; exact hdetv
  obtain ⟨u₁, hu₁, hx₁⟩ := exists_coRot_norm_sq_in_Icc ha₁ le_rfl hμ σ ε lam γ haL haR
  obtain ⟨u₂, hu₂, hx₂⟩ := exists_coRot_norm_sq_in_Icc hb₁ (ha₁.trans hb₀.le) hμ σ ε lam γ hbL hbR
  exact ⟨⟨u, hu, hn, hdet, coRot_not_lyapunov <| not_isLyapunovStable_of_contDiffAt_det_neg
      (coRot_planar_zero hu)
      ((contDiff_stuartLandauCubicCoRotPlanarField μ σ ε lam γ).of_le le_top).contDiffAt
      (hasFDerivAt_stuartLandauCubicCoRotPlanarField μ σ ε lam γ (u.re, u.im)) (hdet ▸ hd)⟩,
    ⟨u₁, u₂, fun h ↦ by linarith [congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h, hx₁.2, hx₂.1], hu₁, hu₂⟩⟩

/-- Counterexamples for `μ + ε ≤ 0` when `|γ| > √3`: at `(μ, σ, ε, lam, γ) = (1, 8, -3/2,
√73 / 2, 4)` (`μ + ε < 0`) and `(1, 4, -1, √5, 2)` (`μ + ε = 0`), there exist both an unstable
saddle equilibrium (`‖u‖^2 = 1`, `det J < 0`, `¬ IsLyapunovStable`) and multiple equilibria. -/
theorem stuartLandauCubic_coRot_nonpos_gt_sqrt_three_saddle_counterexample :
    (Real.sqrt 3 < |(4 : ℝ)| ∧ (1 : ℝ) + (-3 / 2) < 0 ∧
      (∃ u : ℂ, stuartLandauCubicCoRotField 1 8 (-3 / 2) (Real.sqrt 73 / 2) 4 u = 0 ∧
        ‖u‖ ^ 2 = 1 ∧
        (stuartLandauCubicCoRotJacobian 1 8 (-3 / 2) 4 u.re u.im).det = -43 / 4 ∧
        ¬ IsLyapunovStable (stuartLandauCubicCoRotField 1 8 (-3 / 2) (Real.sqrt 73 / 2) 4) u) ∧
      (∃ u₁ u₂ : ℂ, u₁ ≠ u₂ ∧
        stuartLandauCubicCoRotField 1 8 (-3 / 2) (Real.sqrt 73 / 2) 4 u₁ = 0 ∧
        stuartLandauCubicCoRotField 1 8 (-3 / 2) (Real.sqrt 73 / 2) 4 u₂ = 0)) ∧
    (Real.sqrt 3 < |(2 : ℝ)| ∧ (1 : ℝ) + (-1) = 0 ∧
      (∃ u : ℂ, stuartLandauCubicCoRotField 1 4 (-1) (Real.sqrt 5) 2 u = 0 ∧
        ‖u‖ ^ 2 = 1 ∧
        (stuartLandauCubicCoRotJacobian 1 4 (-1) 2 u.re u.im).det = -1 ∧
        ¬ IsLyapunovStable (stuartLandauCubicCoRotField 1 4 (-1) (Real.sqrt 5) 2) u) ∧
      (∃ u₁ u₂ : ℂ, u₁ ≠ u₂ ∧
        stuartLandauCubicCoRotField 1 4 (-1) (Real.sqrt 5) 2 u₁ = 0 ∧
        stuartLandauCubicCoRotField 1 4 (-1) (Real.sqrt 5) 2 u₂ = 0)) := by
  have hsq73 : (Real.sqrt 73 / 2) ^ 2 = 73 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by rw [sq_abs, hs3]; norm_num), by norm_num,
      coRot_saddle_and_two_at_one (a₁ := 1 / 2) (b₀ := 2) (b₁ := 4) (by norm_num) (by norm_num)
        (by norm_num) zero_le_one (by rw [hsq73]; norm_num) (by norm_num) (by norm_num)
        ?_ ?_ ?_ ?_⟩,
    ⟨lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by rw [sq_abs, hs3]; norm_num), by norm_num,
      coRot_saddle_and_two_at_one (a₁ := 4 / 5) (b₀ := 3 / 2) (b₁ := 2) (by norm_num) (by norm_num)
        (by norm_num) zero_le_one (by rw [hsq5]; norm_num) (by norm_num) (by norm_num)
        ?_ ?_ ?_ ?_⟩⟩ <;>
    (first | (rw [stuartLandauCubicSingularityG_factored, hsq73]; norm_num) |
      (rw [stuartLandauCubicSingularityG_factored, hsq5]; norm_num))

end NonpositiveExcitation

/-! ### 2. Section 4.5 Item 1 & Item 5: Maximal Amplitude and `γ` Shear Invariance -/

section MaximalAmplitudeAndShear

private lemma radialZeroGamma_strictMonoOn (μ ε : ℝ) :
    StrictMonoOn (fun x : ℝ ↦ x * (μ + ε - x) ^ 2) (Ici (max (μ + ε) 0)) := by
  rw [show (fun x : ℝ ↦ x * (μ + ε - x) ^ 2) = fun t ↦ stuartLandauCubicSingularityG t μ 0 ε 0 0
    from funext fun t ↦ by rw [stuartLandauCubicSingularityG_factored]; ring]
  refine strictMonoOn_G_Ici_of_Gx_pos μ 0 ε 0 0 _ fun x hx ↦ ?_
  rw [stuartLandauCubicSingularityGx_apply]
  nlinarith [mem_Ioi.mp hx, le_max_left (μ + ε) 0, le_max_right (μ + ε) 0]

/-- Existence and uniqueness of the maximal squared amplitude `xMax > max (μ + ε) 0` solving
`xMax * (μ + ε - xMax)^2 = lam^2 * μ` (`μ > 0`, `lam ≠ 0`). -/
theorem stuartLandauCubic_maxAmpSq_existsUnique {μ lam : ℝ} (hμ : 0 < μ) (hlam : lam ≠ 0)
    (ε : ℝ) :
    ∃! xMax : ℝ, max (μ + ε) 0 < xMax ∧ xMax * (μ + ε - xMax) ^ 2 = lam ^ 2 * μ := by
  let X₀ : ℝ := max (μ + ε) 0; let X₁ : ℝ := X₀ + 1 + lam ^ 2 * μ
  have hlm_pos : 0 < lam ^ 2 * μ := mul_pos (sq_pos_of_ne_zero hlam) hμ
  have hfX₀ : X₀ * (μ + ε - X₀) ^ 2 = 0 := by rcases le_total (μ + ε) 0 with h | h <;> simp [X₀, h]
  have hfX₁ : lam ^ 2 * μ < X₁ * (μ + ε - X₁) ^ 2 := by
    have : 1 ≤ X₁ - (μ + ε) := by dsimp [X₁, X₀]; linarith [le_max_left (μ + ε) 0]
    nlinarith [show lam ^ 2 * μ < X₁ by dsimp [X₁, X₀]; linarith [le_max_right (μ + ε) 0],
      show 1 ≤ (μ + ε - X₁) ^ 2 by nlinarith]
  obtain ⟨xMax, hx_mem, hx_eq⟩ := intermediate_value_Icc (by dsimp [X₁]; linarith : X₀ ≤ X₁)
    (by fun_prop : ContinuousOn (fun x : ℝ ↦ x * (μ + ε - x) ^ 2) (Icc X₀ X₁))
    (⟨by rw [hfX₀]; exact hlm_pos.le, hfX₁.le⟩ : (lam ^ 2 * μ) ∈ Icc _ _)
  dsimp only at hx_eq
  have hx_gt : X₀ < xMax := lt_of_le_of_ne hx_mem.1 fun h ↦ hlm_pos.ne (hfX₀ ▸ h ▸ hx_eq)
  exact ⟨xMax, ⟨hx_gt, hx_eq⟩, fun y ⟨hy_gt, hy_eq⟩ ↦
    (radialZeroGamma_strictMonoOn μ ε).injOn hy_gt.le hx_gt.le (hy_eq.trans hx_eq.symm)⟩

/-- For all `σ : ℝ`, every equilibrium `u` satisfies `‖u‖^2 ≤ xMax`, with equality `‖u‖^2 = xMax`
achieved iff `σ = γ * xMax` at the unique, asymptotically stable equilibrium `uMax = ⟨-(lam * √μ) /
(xMax - (μ + ε)), 0⟩`; when `γ = 0`, the maximum is attained uniquely at `σ = 0`. -/
theorem stuartLandauCubic_amp_sq_le_maxAmpSq {μ lam : ℝ} (hμ : 0 < μ) (hlam : lam ≠ 0)
    (ε γ xMax : ℝ) (hx_gt : max (μ + ε) 0 < xMax)
    (hx_eq : xMax * (μ + ε - xMax) ^ 2 = lam ^ 2 * μ) :
    (∀ σ : ℝ, ∀ u : ℂ, stuartLandauCubicCoRotField μ σ ε lam γ u = 0 →
      ‖u‖ ^ 2 ≤ xMax ∧ ‖u‖ ≤ Real.sqrt xMax ∧ (‖u‖ ^ 2 = xMax → σ = γ * xMax)) ∧
    (∀ σ : ℝ,
      (∃ u : ℂ, stuartLandauCubicCoRotField μ σ ε lam γ u = 0 ∧ ‖u‖ ^ 2 = xMax) ↔
        σ = γ * xMax) ∧
    (∃! u : ℂ, stuartLandauCubicCoRotField μ (γ * xMax) ε lam γ u = 0 ∧ ‖u‖ ^ 2 = xMax) ∧
    (let uMax : ℂ := ⟨-(lam * Real.sqrt μ) / (xMax - (μ + ε)), 0⟩
     stuartLandauCubicCoRotField μ (γ * xMax) ε lam γ uMax = 0 ∧
       ‖uMax‖ ^ 2 = xMax ∧
       (stuartLandauCubicCoRotJacobian μ (γ * xMax) ε γ uMax.re uMax.im).trace < 0 ∧
       0 < (stuartLandauCubicCoRotJacobian μ (γ * xMax) ε γ uMax.re uMax.im).det ∧
       IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField μ (γ * xMax) ε lam γ) uMax) ∧
    (γ = 0 → ∀ σ : ℝ,
      (∃ u : ℂ, stuartLandauCubicCoRotField μ σ ε lam 0 u = 0 ∧ ‖u‖ ^ 2 = xMax) ↔ σ = 0) := by
  have hx_pos : 0 < xMax := (le_max_right (μ + ε) 0).trans_lt hx_gt
  have hx_sub : 0 < xMax - (μ + ε) := sub_pos.mpr ((le_max_left (μ + ε) 0).trans_lt hx_gt)
  have hpart1 : ∀ σ : ℝ, ∀ u : ℂ, stuartLandauCubicCoRotField μ σ ε lam γ u = 0 →
      ‖u‖ ^ 2 ≤ xMax ∧ ‖u‖ ≤ Real.sqrt xMax ∧ (‖u‖ ^ 2 = xMax → σ = γ * xMax) := by
    intro σ u hu; have hres := coRot_norm_sq_eq hμ hlam σ ε γ hu
    have hle : ‖u‖ ^ 2 ≤ xMax := by
      rcases le_or_gt (‖u‖ ^ 2) (max (μ + ε) 0) with hsmall | hbig
      · exact hsmall.trans hx_gt.le
      · refine not_lt.mp fun hlt ↦ (not_le_of_gt ((radialZeroGamma_strictMonoOn μ ε)
            hx_gt.le hbig.le hlt)) ?_
        dsimp only; rw [hx_eq, ← hres]; nlinarith [sq_nonneg (σ - γ * ‖u‖ ^ 2), sq_nonneg ‖u‖]
    refine ⟨hle, by rw [← Real.sqrt_sq (norm_nonneg u)]; exact Real.sqrt_le_sqrt hle, fun heq ↦ ?_⟩
    rw [heq] at hres
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith :
      (σ - γ * xMax) ^ 2 * xMax = 0)).resolve_right hx_pos.ne')]
  let uMax : ℂ := ⟨-(lam * Real.sqrt μ) / (xMax - (μ + ε)), 0⟩
  have huMax_norm : ‖uMax‖ ^ 2 = xMax := by
    rw [complex_norm_sq_re_im]; dsimp [uMax]
    rw [zero_pow two_ne_zero, add_zero, div_pow, neg_sq, mul_pow, Real.sq_sqrt hμ.le]
    field_simp [hx_sub.ne']; linarith
  have huMax_eq : stuartLandauCubicCoRotField μ (γ * xMax) ε lam γ uMax = 0 := by
    rw [stuartLandauCubicCoRotField_eq_zero_iff hμ hlam, huMax_norm]
    refine ⟨by simp [mul_comm, hx_eq], ?_, by dsimp [uMax]; simp⟩
    dsimp [uMax]; rw [sub_self, zero_pow two_ne_zero, add_zero,
      show μ + ε - xMax = -(xMax - (μ + ε)) by ring]; field_simp [hx_sub.ne']
  have htr := coRot_tr_neg μ (γ * xMax) ε γ uMax (by rw [huMax_norm]; linarith)
  have hdet : 0 < (stuartLandauCubicCoRotJacobian μ (γ * xMax) ε γ uMax.re uMax.im).det := by
    rw [stuartLandauCubicCoRotJacobian_det, ← complex_norm_sq_re_im, huMax_norm, sub_self,
      zero_mul, add_zero]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  exact ⟨hpart1, fun σ ↦ ⟨fun ⟨u, hu, heq⟩ ↦ (hpart1 σ u hu).2.2 heq,
      fun hσ ↦ ⟨uMax, hσ ▸ huMax_eq, huMax_norm⟩⟩,
    ⟨uMax, ⟨huMax_eq, huMax_norm⟩, fun v ⟨hv, hv_n⟩ ↦ coRot_eq_of_norm_sq_eq hμ hlam
      (γ * xMax) ε γ huMax_eq hv (hv_n.trans huMax_norm.symm)⟩, ⟨huMax_eq, huMax_norm, htr,
      hdet, isLocallyAsymptoticallyStable_coRot_of_det_pos_trace_neg huMax_eq hdet htr⟩,
    fun h ↦ by subst h; exact fun σ ↦ ⟨fun ⟨u, hu, heq⟩ ↦ by
        simpa [zero_mul] using (hpart1 σ u hu).2.2 heq,
      fun hσ ↦ ⟨uMax, by simpa [zero_mul, hσ] using huMax_eq, huMax_norm⟩⟩⟩

/-- Shear invariance of the equilibrium amplitude graph `(σ, x) ↦ (σ - γ x, x)` reducing `γ ≠ 0`
to `γ = 0`, independence of `xMax` on `γ`, and shift of the maximizing detuning `γ * xMax` away
from the strip center `γ * (μ + ε)`. -/
theorem stuartLandauCubic_shear_equivalence {μ : ℝ} (hμ : 0 ≤ μ) (σ ε lam γ x : ℝ)
    (hx : 0 ≤ x) :
    ((∃ u : ℂ, stuartLandauCubicCoRotField μ σ ε lam γ u = 0 ∧ ‖u‖ ^ 2 = x) ↔
      (∃ u₀ : ℂ, stuartLandauCubicCoRotField μ (σ - γ * x) ε lam 0 u₀ = 0 ∧ ‖u₀‖ ^ 2 = x)) ∧
    (lam ≠ 0 → ∀ xMax : ℝ, max (μ + ε) 0 < xMax → xMax * (μ + ε - xMax) ^ 2 = lam ^ 2 * μ →
      γ * xMax - γ * (μ + ε) = γ * (xMax - (μ + ε)) ∧
      (γ ≠ 0 → γ * xMax - γ * (μ + ε) ≠ 0) ∧
      (0 < γ → 0 < γ * xMax - γ * (μ + ε))) := by
  refine ⟨?_, fun _ xMax hx_gt _ ↦ ?_⟩
  · simp only [exists_stuartLandauCubicCoRotField_eq_zero_iff hμ hx, zero_mul, sub_zero]
  · have hdiff : 0 < xMax - (μ + ε) := sub_pos.mpr ((le_max_left (μ + ε) 0).trans_lt hx_gt)
    have hid : γ * xMax - γ * (μ + ε) = γ * (xMax - (μ + ε)) := by ring
    exact ⟨hid, fun hγ ↦ hid ▸ mul_ne_zero hγ hdiff.ne', fun hγ ↦ hid ▸ mul_pos hγ hdiff⟩

end MaximalAmplitudeAndShear

/-! ### 3. Section 4.5 Item 3: Small-`μ` Scaling, `σ ≠ 0` Upper Bound, and Errata -/

section SmallMuScalingAndUpperBound

private lemma rpow_one_sixth_scaling {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : ((a ^ 2) ^ 3 * d / (b ^ 2 * c)) ^ (1 / 6 : ℝ) =
      a / (b ^ (1 / 3 : ℝ) * c ^ (1 / 6 : ℝ) * d ^ (-1 / 6 : ℝ)) := by
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hd.le,
    Real.mul_rpow (sq_nonneg b) hc.le, show (a ^ 2) ^ 3 = a ^ 6 by ring, ← Real.rpow_natCast a 6,
    ← Real.rpow_mul ha.le, ← Real.rpow_natCast b 2, ← Real.rpow_mul hb.le,
    show (-1 / 6 : ℝ) = -(1 / 6 : ℝ) by ring, Real.rpow_neg hd.le]
  norm_num [Real.rpow_one]; field_simp [(Real.rpow_pos_of_pos hd _).ne']

/-- For `σ = 0`, `ε = 0`, `lam > 0`, and `0 < μ < lam / √(1 + γ^2)`, there is a unique equilibrium
`u` with `μ < ‖u‖^2` and `IsLocallyAsymptoticallyStable`; as `μ → 0⁺`, `‖u μ‖ / (lam^(1/3) *
μ^(1/6) * (1 + γ^2)^(-1/6)) → 1`, whereas dividing by `(1 + γ^2)^(-1/3)` converges to
`(1 + γ^2)^(1/6)` (`> 1` for `γ ≠ 0`). -/
theorem tendsto_stuartLandauCubic_zero_sigma_zero_eps_scaling {lam : ℝ} (hlam : 0 < lam)
    (γ : ℝ) :
    (∀ μ : ℝ, 0 < μ → μ < lam / Real.sqrt (1 + γ ^ 2) →
      (∃! u : ℂ, stuartLandauCubicCoRotField μ 0 0 lam γ u = 0) ∧
      ∀ u : ℂ, stuartLandauCubicCoRotField μ 0 0 lam γ u = 0 →
        μ < ‖u‖ ^ 2 ∧
        (stuartLandauCubicCoRotJacobian μ 0 0 γ u.re u.im).trace < 0 ∧
        0 < (stuartLandauCubicCoRotJacobian μ 0 0 γ u.re u.im).det ∧
        IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField μ 0 0 lam γ) u) ∧
    (∀ u : ℝ → ℂ, (∀ᶠ μ in 𝓝[>] (0 : ℝ), stuartLandauCubicCoRotField μ 0 0 lam γ (u μ) = 0) →
      Tendsto (fun μ : ℝ ↦
        ‖u μ‖ / (lam ^ (1 / 3 : ℝ) * μ ^ (1 / 6 : ℝ) * (1 + γ ^ 2) ^ (-1 / 6 : ℝ)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun μ : ℝ ↦
        ‖u μ‖ / (lam ^ (1 / 3 : ℝ) * μ ^ (1 / 6 : ℝ) * (1 + γ ^ 2) ^ (-1 / 3 : ℝ)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 + γ ^ 2) ^ (1 / 6 : ℝ))) ∧
      (γ ≠ 0 → 1 < (1 + γ ^ 2) ^ (1 / 6 : ℝ))) := by
  let D : ℝ := 1 + γ ^ 2; have hD : 0 < D := by positivity
  have hpart1 : ∀ μ : ℝ, 0 < μ → μ < lam / Real.sqrt D →
      (∃! u : ℂ, stuartLandauCubicCoRotField μ 0 0 lam γ u = 0) ∧
      ∀ u : ℂ, stuartLandauCubicCoRotField μ 0 0 lam γ u = 0 →
        μ < ‖u‖ ^ 2 ∧ (stuartLandauCubicCoRotJacobian μ 0 0 γ u.re u.im).trace < 0 ∧
        0 < (stuartLandauCubicCoRotJacobian μ 0 0 γ u.re u.im).det ∧
        IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField μ 0 0 lam γ) u := by
    intro μ hμ hμ_lt
    have hsq_lt : μ ^ 2 * D < lam ^ 2 := by
      have h := (lt_div_iff₀ (Real.sqrt_pos.mpr hD)).mp hμ_lt
      nlinarith [Real.sq_sqrt hD.le, mul_nonneg hμ.le (Real.sqrt_nonneg D)]
    have hG_neg : ∀ x, 0 ≤ x → x ≤ μ → stuartLandauCubicSingularityG x μ 0 0 lam γ < 0 :=
      fun x hx0 hxμ ↦ by
        rw [stuartLandauCubicSingularityG_factored]
        have h2 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hx0 hμ.le).mpr hxμ) (sq_nonneg γ)
        nlinarith [show (μ + 0 - x) ^ 2 ≤ μ ^ 2 by nlinarith, mul_lt_mul_of_pos_right hsq_lt hμ,
          show x * ((μ + 0 - x) ^ 2 + (0 - γ * x) ^ 2) ≤ μ * (D * μ ^ 2) by
            dsimp [D]; nlinarith]
    have hmono := strictMonoOn_G_Ici_of_Gx_pos μ 0 0 lam γ μ fun x hx ↦ by
      rw [stuartLandauCubicSingularityGx_apply]; nlinarith [mem_Ioi.mp hx, sq_nonneg x]
    obtain ⟨u₀, hu₀, hμ_le⟩ := exists_coRot_norm_sq_ge hμ.le hμ.le 0 0 lam γ
      (hG_neg μ hμ.le le_rfl).le
    have hgt : ∀ u, stuartLandauCubicCoRotField μ 0 0 lam γ u = 0 → μ < ‖u‖ ^ 2 := fun u hu ↦
      not_le.mp fun hle ↦ (hG_neg (‖u‖ ^ 2) (sq_nonneg _) hle).ne
        (singularityG_eq_zero_of_coRot hμ hlam.ne' 0 0 γ hu)
    refine ⟨⟨u₀, hu₀, fun v hv ↦ coRot_eq_of_norm_sq_eq hμ hlam.ne' 0 0 γ hu₀ hv (hmono.injOn
      (hgt v hv).le hμ_le ((singularityG_eq_zero_of_coRot hμ hlam.ne' 0 0 γ hv).trans
        (singularityG_eq_zero_of_coRot hμ hlam.ne' 0 0 γ hu₀).symm))⟩, fun u hu ↦ ?_⟩
    have htr := coRot_tr_neg μ 0 0 γ u (by linarith [hgt u hu])
    have hdet : 0 < (stuartLandauCubicCoRotJacobian μ 0 0 γ u.re u.im).det := by
      rw [coRot_det_eq_Gx, stuartLandauCubicSingularityGx_apply]; nlinarith [hgt u hu]
    exact ⟨hgt u hu, htr, hdet,
      isLocallyAsymptoticallyStable_coRot_of_det_pos_trace_neg hu hdet htr⟩
  refine ⟨hpart1, fun u hu ↦ ?_⟩
  have hev : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0 < μ ∧ μ < ‖u μ‖ ^ 2 ∧
      ‖u μ‖ ^ 2 * ((μ - ‖u μ‖ ^ 2) ^ 2 + γ ^ 2 * (‖u μ‖ ^ 2) ^ 2) = lam ^ 2 * μ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_Iio_pos (div_pos hlam (Real.sqrt_pos.mpr hD)),
      hu] with μ (hμ : 0 < μ) hμ_lt heq
    exact ⟨hμ, ((hpart1 μ hμ hμ_lt).2 (u μ) heq).1,
      by rw [← coRot_norm_sq_eq hμ hlam.ne' 0 0 γ heq]; ring⟩
  have hratio_zero : Tendsto (fun μ : ℝ ↦ μ / ‖u μ‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; refine fun r hr ↦ ?_
    filter_upwards [hev, nhdsWithin_Iio_pos (lt_min one_pos
      (by positivity : 0 < r ^ 3 * lam ^ 2 / D))] with μ ⟨hμ, hlt, heq⟩ hbnd
    have hx := hμ.trans hlt
    have hlt_D : lam ^ 2 * μ ≤ D * (‖u μ‖ ^ 2) ^ 3 := by
      dsimp [D]; nlinarith [show (μ - ‖u μ‖ ^ 2) ^ 2 ≤ (‖u μ‖ ^ 2) ^ 2 by nlinarith]
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hμ hx)]
    refine lt_of_pow_lt_pow_left₀ 3 hr.le ?_; rw [div_pow, div_lt_iff₀ (pow_pos hx 3)]
    nlinarith [mul_lt_mul_of_pos_right (show D * μ ^ 2 < r ^ 3 * lam ^ 2 by
        nlinarith [lt_of_lt_of_le hbnd (min_le_left _ _),
          (lt_div_iff₀' hD).mp (lt_of_lt_of_le hbnd (min_le_right _ _)), mul_nonneg hD.le hμ.le])
      (pow_pos hx 3), mul_le_mul_of_nonneg_left hlt_D (sq_nonneg μ), sq_pos_of_pos hlam]
  have hden1 : Tendsto (fun μ : ℝ ↦ ((‖u μ‖ ^ 2) ^ 3 * D) / (lam ^ 2 * μ)) (𝓝[>] 0) (𝓝 1) := by
    have hrec := (((hratio_zero.sub_const 1).pow 2).add_const (γ ^ 2)).div_const D
    rw [show ((0 - 1 : ℝ) ^ 2 + γ ^ 2) / D = 1 by dsimp [D]; field_simp [hD.ne']; ring] at hrec
    simpa only [inv_div, inv_one] using (hrec.congr' (hev.mono fun μ ⟨hμ, hlt, heq⟩ ↦ by
      have hnorm : ‖u μ‖ ≠ 0 := fun h ↦ by simp [h] at hlt; linarith
      dsimp only; rw [← heq]; dsimp [D]; field_simp [hD.ne', hnorm]) :
      Tendsto (fun μ : ℝ ↦ (lam ^ 2 * μ) / ((‖u μ‖ ^ 2) ^ 3 * D)) (𝓝[>] 0) (𝓝 1)).inv₀ one_ne_zero
  have h16 : Tendsto (fun μ : ℝ ↦
      ‖u μ‖ / (lam ^ (1 / 3 : ℝ) * μ ^ (1 / 6 : ℝ) * D ^ (-1 / 6 : ℝ))) (𝓝[>] 0) (𝓝 1) := by
    have hpow := (Real.continuousAt_rpow_const 1 (1 / 6) (Or.inl one_ne_zero)).tendsto.comp hden1
    dsimp only [Function.comp_def] at hpow; rw [Real.one_rpow] at hpow
    refine hpow.congr' (hev.mono fun μ ⟨hμ, hlt, _⟩ ↦ rpow_one_sixth_scaling
      (norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hlt; linarith) hlam hμ hD)
  have h13 : Tendsto (fun μ : ℝ ↦ ‖u μ‖ / (lam ^ (1 / 3 : ℝ) * μ ^ (1 / 6 : ℝ) *
      D ^ (-1 / 3 : ℝ))) (𝓝[>] 0) (𝓝 (D ^ (1 / 6 : ℝ))) := by
    have hmul := h16.mul (tendsto_const_nhds (x := D ^ (1 / 6 : ℝ))); rw [one_mul] at hmul
    refine hmul.congr fun μ ↦ ?_; rw [show D ^ (-1 / 6 : ℝ) = D ^ (-1 / 3 : ℝ) * D ^ (1 / 6 : ℝ)
      by rw [← Real.rpow_add hD]; norm_num]; field_simp [(Real.rpow_pos_of_pos hD _).ne']
  exact ⟨h16, h13, fun hγ ↦ Real.one_lt_rpow (by linarith [sq_pos_of_ne_zero hγ]) (by norm_num)⟩

/-- For `σ = 0` and `lam > 0`: if `ε < 0`, for all `γ : ℝ` and `0 < μ < -ε` there is a unique,
asymptotically stable equilibrium scaling as `(lam / |ε|) * √μ`; if `0 < ε` and `γ = 0`, there exist
a large stable branch converging to `√ε` and a small branch scaling as `(lam / ε) * √μ`. -/
theorem stuartLandauCubic_eps_nonzero_small_mu_scaling {lam : ℝ} (hlam : 0 < lam) :
    (∀ {ε : ℝ}, ε < 0 → ∀ γ : ℝ,
      (∀ μ : ℝ, 0 < μ → μ < -ε →
        (∃! u : ℂ, stuartLandauCubicCoRotField μ 0 ε lam γ u = 0) ∧
        ∀ u : ℂ, stuartLandauCubicCoRotField μ 0 ε lam γ u = 0 →
          IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField μ 0 ε lam γ) u) ∧
      ∀ u : ℝ → ℂ, (∀ᶠ μ in 𝓝[>] (0 : ℝ), stuartLandauCubicCoRotField μ 0 ε lam γ (u μ) = 0) →
        Tendsto (fun μ : ℝ ↦ ‖u μ‖ / ((lam / |ε|) * Real.sqrt μ)) (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
    (∀ {ε : ℝ}, 0 < ε →
      ∃ uLg uSm : ℝ → ℂ,
        (∀ μ : ℝ, 0 < μ →
          stuartLandauCubicCoRotField μ 0 ε lam 0 (uLg μ) = 0 ∧
          μ + ε < ‖uLg μ‖ ^ 2 ∧
          IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField μ 0 ε lam 0) (uLg μ)) ∧
        Tendsto (fun μ : ℝ ↦ ‖uLg μ‖) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt ε)) ∧
        (∀ᶠ μ in 𝓝[>] (0 : ℝ), stuartLandauCubicCoRotField μ 0 ε lam 0 (uSm μ) = 0) ∧
        Tendsto (fun μ : ℝ ↦ ‖uSm μ‖ / ((lam / ε) * Real.sqrt μ)) (𝓝[>] (0 : ℝ)) (𝓝 1)) := by
  refine ⟨fun {ε} hε γ ↦ ⟨fun μ hμ hμ_lt ↦ ?_, fun u hu ↦ ?_⟩, fun {ε} hε ↦ ?_⟩
  · have hsum : μ + ε < 0 := by linarith
    refine ⟨existsUnique_coRot_of_Gx_pos hμ hlam.ne' 0 ε γ fun x hx ↦ by
      rw [stuartLandauCubicSingularityGx_apply]
      nlinarith [mem_Ioi.mp hx, sq_pos_of_neg hsum, sq_nonneg x], fun u hu ↦ ?_⟩
    exact isLocallyAsymptoticallyStable_coRot_of_det_pos_trace_neg hu (by
        rw [coRot_det_eq_Gx, stuartLandauCubicSingularityGx_apply]; nlinarith [sq_pos_of_neg hsum])
      (coRot_tr_neg μ 0 ε γ u (by linarith [coRot_norm_sq_pos hμ hlam.ne' 0 ε γ hu]))
  · refine tendsto_coRot_norm_div_sqrt (abs_pos.mpr hε.ne) hlam (by simp [sq_abs]) hu
      (tendsto_norm_sq_zero_of_mul_le (sq_pos_of_neg (by linarith : ε / 2 < 0))
        (sq_pos_of_pos hlam) <| by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_Iio_pos (by linarith :
            (0 : ℝ) < -ε / 2), hu] with μ (hμ : 0 < μ) (hμ_h : μ < -ε / 2) heq
          have : -ε / 2 ≤ -(μ + ε - ‖u μ‖ ^ 2) := by linarith [sq_nonneg ‖u μ‖]
          nlinarith [coRot_norm_sq_eq hμ hlam.ne' 0 ε γ heq, sq_nonneg ‖u μ‖,
            sq_nonneg (γ * ‖u μ‖ ^ 2), mul_self_le_mul_self (by linarith) this])
  · obtain ⟨uLg, huLg⟩ := exists_branch (P := fun μ ↦ 0 < μ)
      (Q := fun μ u ↦ stuartLandauCubicCoRotField μ 0 ε lam 0 u = 0 ∧
        μ + ε < ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 * (μ + ε - ‖u‖ ^ 2) ^ 2 = lam ^ 2 * μ ∧
        IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField μ 0 ε lam 0) u) fun μ hμ ↦ by
      obtain ⟨xM, ⟨hx_gt, hx_eq⟩, _⟩ := stuartLandauCubic_maxAmpSq_existsUnique hμ hlam.ne' ε
      have hm := (stuartLandauCubic_amp_sq_le_maxAmpSq hμ hlam.ne' ε 0 xM hx_gt hx_eq).2.2.2.1
      dsimp only at hm; rw [zero_mul] at hm
      exact ⟨_, hm.1, hm.2.1.symm ▸ (le_max_left _ _).trans_lt hx_gt, hm.2.1.symm ▸ hx_eq,
        hm.2.2.2.2⟩
    have huLg_sq_tend : Tendsto (fun μ : ℝ ↦ ‖uLg μ‖ ^ 2) (𝓝[>] 0) (𝓝 ε) := by
      rw [Metric.tendsto_nhds]; refine fun r hr ↦ ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_Iio_pos (lt_min (half_pos hr)
        (div_pos (pow_pos (half_pos hr) 3) (sq_pos_of_pos hlam)))] with μ (hμ : 0 < μ) hlt
      obtain ⟨_, hlo, hx_eq, _⟩ := huLg μ hμ
      have hcub : (‖uLg μ‖ ^ 2 - (μ + ε)) ^ 3 ≤ lam ^ 2 * μ := by
        nlinarith [show (μ + ε - ‖uLg μ‖ ^ 2) ^ 2 = (‖uLg μ‖ ^ 2 - (μ + ε)) ^ 2 by ring,
          show ‖uLg μ‖ ^ 2 - (μ + ε) ≤ ‖uLg μ‖ ^ 2 by linarith]
      have h3 := lt_of_pow_lt_pow_left₀ 3 (half_pos hr).le (hcub.trans_lt
        ((lt_div_iff₀' (sq_pos_of_pos hlam)).mp (lt_of_lt_of_le hlt (min_le_right _ _))))
      have := lt_of_lt_of_le hlt (min_le_left _ _)
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    obtain ⟨uSm, huSm⟩ := exists_branch (P := fun μ ↦ 0 < μ ∧ μ < (4 / 27) * ε ^ 3 / lam ^ 2)
      (Q := fun μ u ↦ stuartLandauCubicCoRotField μ 0 ε lam 0 u = 0 ∧ ‖u‖ ^ 2 ≤ (μ + ε) / 3)
      fun μ hμ ↦ (exists_coRot_norm_sq_in_Icc (by linarith [hμ.1] : (0 : ℝ) ≤ (μ + ε) / 3)
        le_rfl hμ.1.le 0 ε lam 0 (by
          rw [stuartLandauCubicSingularityG_factored, mul_zero, zero_sub, neg_nonpos]
          exact mul_nonneg (sq_nonneg _) hμ.1.le) (by
          rw [stuartLandauCubicSingularityG_factored]
          have h2 : ε ^ 3 < (μ + ε) ^ 3 :=
            pow_lt_pow_left₀ (by linarith [hμ.1]) hε.le (by norm_num)
          linarith [(lt_div_iff₀' (sq_pos_of_pos hlam)).mp hμ.2,
            show ((μ + ε - (μ + ε) / 3) ^ 2 + (0 - 0 * ((μ + ε) / 3)) ^ 2) *
              ((μ + ε) / 3) = (4 / 27) * (μ + ε) ^ 3 by ring])).imp fun _ h ↦ ⟨h.1, h.2.2⟩
    have huSm_spec : ∀ᶠ μ : ℝ in 𝓝[>] 0, stuartLandauCubicCoRotField μ 0 ε lam 0 (uSm μ) = 0 ∧
        ‖uSm μ‖ ^ 2 ≤ (μ + ε) / 3 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_Iio_pos (by positivity :
        0 < (4 / 27) * ε ^ 3 / lam ^ 2)] with μ hμ hlt; exact huSm μ ⟨hμ, hlt⟩
    have hsm_sq_tend : Tendsto (fun μ : ℝ ↦ ‖uSm μ‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
      tendsto_norm_sq_zero_of_mul_le (by positivity : 0 < (4 / 9) * ε ^ 2) (sq_pos_of_pos hlam) <|
        by filter_upwards [self_mem_nhdsWithin, huSm_spec] with μ (hμ : 0 < μ) ⟨heq, hle⟩
           nlinarith [coRot_norm_sq_eq hμ hlam.ne' 0 ε 0 heq, sq_nonneg ‖uSm μ‖,
             mul_self_le_mul_self (by positivity) (by linarith : (2 / 3) * ε ≤ μ + ε - ‖uSm μ‖ ^ 2)]
    exact ⟨uLg, uSm, fun μ hμ ↦ let h := huLg μ hμ; ⟨h.1, h.2.1, h.2.2.2⟩,
      by simpa only [Real.sqrt_sq (norm_nonneg _)] using huLg_sq_tend.sqrt,
      huSm_spec.mono fun _ h ↦ h.1,
      tendsto_coRot_norm_div_sqrt hε hlam (by ring) (huSm_spec.mono fun _ h ↦ h.1) hsm_sq_tend⟩

/-- For `γ = 0`, `μ > 0`, `lam ≠ 0`, `σ ≠ 0`, and `ε : ℝ`, every equilibrium `u` satisfies
`‖u‖ ≤ (|lam| / |σ|) * √μ`, and whenever `μ ≤ ‖u‖^2` the sharper bound `‖u‖ ≤ (lam^2 / σ^2) *
√μ` holds. -/
theorem stuartLandauCubic_zero_gamma_sigma_nonzero_bound {μ lam σ : ℝ} (hμ : 0 < μ)
    (hlam : lam ≠ 0) (hσ : σ ≠ 0) (ε : ℝ) {u : ℂ}
    (heq : stuartLandauCubicCoRotField μ σ ε lam 0 u = 0) :
    ‖u‖ ≤ (|lam| / |σ|) * Real.sqrt μ ∧
      (μ ≤ ‖u‖ ^ 2 → ‖u‖ ≤ (lam ^ 2 / σ ^ 2) * Real.sqrt μ) := by
  have hres := coRot_norm_sq_eq hμ hlam σ ε 0 heq
  have hsq_le : ‖u‖ ^ 2 * σ ^ 2 ≤ lam ^ 2 * μ := by nlinarith [sq_nonneg (μ + ε - ‖u‖ ^ 2)]
  have hbound : ‖u‖ ≤ (|lam| / |σ|) * Real.sqrt μ :=
    (sq_le_sq₀ (norm_nonneg u) (by positivity)).mp (by
      rw [mul_pow, div_pow, sq_abs, sq_abs, Real.sq_sqrt hμ.le, div_mul_eq_mul_div,
        le_div_iff₀ (sq_pos_of_ne_zero hσ)]; exact hsq_le)
  refine ⟨hbound, fun hge ↦ hbound.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg μ))⟩
  rw [← sq_abs lam, ← sq_abs σ, ← div_pow, sq, le_mul_iff_one_le_left (by positivity),
    one_le_div (abs_pos.mpr hσ), ← sq_le_sq₀ (abs_nonneg σ) (abs_nonneg lam), sq_abs, sq_abs]
  nlinarith

/-- Counterexamples to `‖u‖ ≤ (lam^2 / σ^2) * √μ`: (1) `(μ,ε,lam,γ,σ)=(1,0,1,0,10)` has unique
equilibrium with `1/100 < ‖u‖`; (2) `(0,1,0,2)` has small-`μ` branch with `‖u μ‖ / √μ → 1/2 >
1/4`; (3) `(1,0,1,10,10)` (`γ ≠ 0`) has an asymptotically stable equilibrium with `1 < ‖u‖`. -/
theorem stuartLandauCubic_line1162_sigma_bound_counterexamples :
    (∃! u : ℂ, stuartLandauCubicCoRotField 1 10 0 1 0 u = 0) ∧
    (∀ u : ℂ, stuartLandauCubicCoRotField 1 10 0 1 0 u = 0 →
      (1 ^ 2 / 10 ^ 2 : ℝ) * Real.sqrt 1 < ‖u‖) ∧
    (∃ u : ℝ → ℂ,
      (∀ μ : ℝ, 0 < μ → μ < 1 →
        (∃! w : ℂ, stuartLandauCubicCoRotField μ 2 0 1 0 w = 0) ∧
        stuartLandauCubicCoRotField μ 2 0 1 0 (u μ) = 0) ∧
      Tendsto (fun μ : ℝ ↦ ‖u μ‖ / Real.sqrt μ) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) ∧
      (1 ^ 2 / 2 ^ 2 : ℝ) < (1 / 2 : ℝ) ∧
      ∀ᶠ μ in 𝓝[>] (0 : ℝ), (1 ^ 2 / 2 ^ 2 : ℝ) * Real.sqrt μ < ‖u μ‖) ∧
    (∃ u : ℂ, stuartLandauCubicCoRotField 1 10 0 1 10 u = 0 ∧
      1 < ‖u‖ ∧
      (1 ^ 2 / 10 ^ 2 : ℝ) * Real.sqrt 1 < ‖u‖ ∧
      IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField 1 10 0 1 10) u) := by
  have h1_uniq := existsUnique_coRot_of_Gx_pos zero_lt_one one_ne_zero 10 0 0 fun x _ ↦ by
    rw [stuartLandauCubicSingularityGx_apply]; nlinarith [sq_nonneg (3 * x - 2)]
  have h1_gt : ∀ u : ℂ, stuartLandauCubicCoRotField 1 10 0 1 0 u = 0 →
      (1 ^ 2 / 10 ^ 2 : ℝ) * Real.sqrt 1 < ‖u‖ := fun u hu ↦ by
    have hle1 : ‖u‖ ^ 2 ≤ 1 := by
      nlinarith [coRot_norm_sq_eq zero_lt_one one_ne_zero 10 0 0 hu, sq_nonneg (1 - ‖u‖ ^ 2)]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg u) (by
      rw [Real.sqrt_one]; nlinarith [coRot_norm_sq_eq zero_lt_one one_ne_zero 10 0 0 hu])
  have h2_uniq : ∀ μ : ℝ, 0 < μ → μ < 1 →
      ∃! w : ℂ, stuartLandauCubicCoRotField μ 2 0 1 0 w = 0 := fun μ hμ _ ↦
    existsUnique_coRot_of_Gx_pos hμ one_ne_zero 2 0 0 fun x _ ↦ by
      rw [stuartLandauCubicSingularityGx_apply]; nlinarith [sq_nonneg (3 * x - 2 * μ)]
  obtain ⟨u₂, hu₂⟩ := exists_branch (P := fun μ ↦ 0 < μ ∧ μ < 1)
    (Q := fun μ u ↦ stuartLandauCubicCoRotField μ 2 0 1 0 u = 0)
    fun μ hμ ↦ (h2_uniq μ hμ.1 hμ.2).exists
  have h2_ev_eq : ∀ᶠ μ : ℝ in 𝓝[>] 0, stuartLandauCubicCoRotField μ 2 0 1 0 (u₂ μ) = 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_Iio_pos one_pos]
      with μ hμ h1; exact hu₂ μ ⟨hμ, h1⟩
  have hx_zero : Tendsto (fun μ : ℝ ↦ ‖u₂ μ‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_norm_sq_zero_of_mul_le (by norm_num : (0 : ℝ) < 4) one_pos <| by
      filter_upwards [self_mem_nhdsWithin, h2_ev_eq] with μ (hμ : 0 < μ) heq
      nlinarith [coRot_norm_sq_eq hμ one_ne_zero 2 0 0 heq, sq_nonneg (μ - ‖u₂ μ‖ ^ 2),
        sq_nonneg ‖u₂ μ‖]
  have h2_tend : Tendsto (fun μ : ℝ ↦ ‖u₂ μ‖ / Real.sqrt μ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa [mul_one, div_eq_mul_inv, mul_assoc] using
      ((tendsto_coRot_norm_div_sqrt two_pos one_pos (by norm_num) h2_ev_eq hx_zero).const_mul
        (1 / 2 : ℝ)).congr fun μ ↦ by ring
  have h2_ev : ∀ᶠ μ : ℝ in 𝓝[>] 0, (1 ^ 2 / 2 ^ 2 : ℝ) * Real.sqrt μ < ‖u₂ μ‖ := by
    filter_upwards [self_mem_nhdsWithin, h2_tend.eventually (Ioi_mem_nhds
      (by norm_num : (1 / 4 : ℝ) < 1 / 2))] with μ (hμ : 0 < μ) hgt
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr hμ)] at hgt; linarith
  obtain ⟨u₃, hu₃, hx₃⟩ := exists_coRot_norm_sq_in_Icc (by norm_num : (1 : ℝ) ≤ 2) zero_le_one
    zero_le_one 10 0 1 10 (by rw [stuartLandauCubicSingularityG_factored]; norm_num)
    (by rw [stuartLandauCubicSingularityG_factored]; norm_num)
  have hx₃_gt1 : 1 < ‖u₃‖ ^ 2 := lt_of_le_of_ne hx₃.1 fun h ↦ by
    have := singularityG_eq_zero_of_coRot zero_lt_one one_ne_zero 10 0 10 hu₃
    rw [← h, stuartLandauCubicSingularityG_factored] at this; norm_num at this
  have h3_gt : 1 < ‖u₃‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg u₃) (by simpa using hx₃_gt1)
  have h3_det : 0 < (stuartLandauCubicCoRotJacobian 1 10 0 10 u₃.re u₃.im).det := by
    rw [stuartLandauCubicCoRotJacobian_det, ← complex_norm_sq_re_im]; nlinarith [hx₃_gt1]
  exact ⟨h1_uniq, h1_gt, ⟨u₂, fun μ hμ hμ1 ↦ ⟨h2_uniq μ hμ hμ1, hu₂ μ ⟨hμ, hμ1⟩⟩,
      h2_tend, by norm_num, h2_ev⟩, ⟨u₃, hu₃, h3_gt, by rw [Real.sqrt_one]; linarith,
    isLocallyAsymptoticallyStable_coRot_of_det_pos_trace_neg hu₃ h3_det
      (coRot_tr_neg 1 10 0 10 u₃ (by linarith))⟩⟩

end SmallMuScalingAndUpperBound

/-! ### 4. Section 4.5 Item 4: Effect of `ε < 0` vs `ε > 0` and Unrestricted Counterexamples -/

section EpsilonComparisonAndCounterexamples

/-- For `γ = 0`, `μ > 0`, `lam ≠ 0`, and `ε < 0`: if `u₀` is an equilibrium at `ε = 0` with
`μ ≤ ‖u₀‖^2`, then every equilibrium `uε` at `ε < 0` strictly satisfies `‖uε‖ < ‖u₀‖`; moreover,
whenever `|σ| ≤ |lam|`, such an equilibrium `u₀` exists. -/
theorem stuartLandauCubic_eps_neg_amp_lt_zero {μ lam ε : ℝ} (hμ : 0 < μ) (hlam : lam ≠ 0)
    (hε : ε < 0) (σ : ℝ) :
    (∀ u₀ uε : ℂ,
      stuartLandauCubicCoRotField μ σ 0 lam 0 u₀ = 0 → μ ≤ ‖u₀‖ ^ 2 →
      stuartLandauCubicCoRotField μ σ ε lam 0 uε = 0 → ‖uε‖ < ‖u₀‖) ∧
    (|σ| ≤ |lam| → ∃ u₀ : ℂ, stuartLandauCubicCoRotField μ σ 0 lam 0 u₀ = 0 ∧ μ ≤ ‖u₀‖ ^ 2) := by
  refine ⟨fun u₀ uε hu₀ hge huε ↦ ?_, fun hσ_le ↦ ?_⟩
  · have hres₀ := coRot_norm_sq_eq hμ hlam σ 0 0 hu₀
    have hresε := coRot_norm_sq_eq hμ hlam σ ε 0 huε
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg u₀) (not_le.mp fun hle ↦ ?_)
    have hsq_lt : (μ + 0 - ‖u₀‖ ^ 2) ^ 2 < (μ + ε - ‖uε‖ ^ 2) ^ 2 := by
      have : ‖u₀‖ ^ 2 - μ < ‖uε‖ ^ 2 - (μ + ε) := by linarith
      nlinarith [sub_nonneg.mpr hge]
    nlinarith [pos_of_mul_pos_left (by linarith [mul_pos (sq_pos_of_ne_zero hlam) hμ] :
      0 < ((μ + 0 - ‖u₀‖ ^ 2) ^ 2 + (σ - 0 * ‖u₀‖ ^ 2) ^ 2) * ‖u₀‖ ^ 2) (hμ.trans_le hge).le]
  · have hσ2 : σ ^ 2 ≤ lam ^ 2 := by
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg σ) (abs_nonneg lam)).mpr hσ_le
    exact exists_coRot_norm_sq_ge hμ.le hμ.le σ 0 lam 0
      (by rw [stuartLandauCubicSingularityG_factored]; nlinarith)

/-- For `γ = 0`, `μ > 0`, `lam > 0`, `ε > 0`: (1) `u₀` at `ε = 0` with `μ + ε / 2 < ‖u₀‖^2`
gives `uε` with `‖u₀‖ < ‖uε‖` (stable if `μ + ε ≤ ‖u₀‖^2`); (2) at `σ = 0` a stable large
branch exists, while for `σ ≠ 0` and small `μ > 0` every equilibrium has `tr J > 0`, unstable. -/
theorem stuartLandauCubic_eps_pos_amp_gt_zero_and_small_mu {lam ε : ℝ} (hlam : 0 < lam)
    (hε : 0 < ε) (σ : ℝ) :
    (∀ μ : ℝ, 0 < μ → ∀ u₀ : ℂ,
      stuartLandauCubicCoRotField μ σ 0 lam 0 u₀ = 0 → μ + ε / 2 < ‖u₀‖ ^ 2 →
      ∃ uε : ℂ, stuartLandauCubicCoRotField μ σ ε lam 0 uε = 0 ∧ ‖u₀‖ < ‖uε‖ ∧
        (μ + ε ≤ ‖u₀‖ ^ 2 →
          IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField μ σ ε lam 0) uε)) ∧
    ((σ = 0 → ∀ μ : ℝ, 0 < μ → ∃ u : ℂ, stuartLandauCubicCoRotField μ 0 ε lam 0 u = 0 ∧
        μ + ε < ‖u‖ ^ 2 ∧
        IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField μ 0 ε lam 0) u) ∧
     (σ ≠ 0 → ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ u : ℂ,
        stuartLandauCubicCoRotField μ σ ε lam 0 u = 0 →
        2 * ‖u‖ ^ 2 < μ + ε ∧
        0 < (stuartLandauCubicCoRotJacobian μ σ ε 0 u.re u.im).trace ∧
        ¬ IsLyapunovStable (stuartLandauCubicCoRotField μ σ ε lam 0) u)) := by
  refine ⟨fun μ hμ u₀ hu₀ hgt ↦ ?_, ⟨fun hσ μ hμ ↦ ?_, fun hσ ↦ ?_⟩⟩
  · have hG₀ := singularityG_eq_zero_of_coRot hμ hlam.ne' σ 0 0 hu₀
    have hGε_neg : stuartLandauCubicSingularityG (‖u₀‖ ^ 2) μ σ ε lam 0 < 0 := by
      rw [stuartLandauCubicSingularityG_factored] at hG₀ ⊢
      nlinarith [coRot_norm_sq_pos hμ hlam.ne' σ 0 0 hu₀,
        show (μ + ε - ‖u₀‖ ^ 2) ^ 2 < (μ + 0 - ‖u₀‖ ^ 2) ^ 2 by nlinarith]
    obtain ⟨uε, huε, hxε⟩ := exists_coRot_norm_sq_ge (sq_nonneg _) hμ.le σ ε lam 0 hGε_neg.le
    have hsq_lt : ‖u₀‖ ^ 2 < ‖uε‖ ^ 2 := lt_of_le_of_ne hxε fun h ↦
      hGε_neg.ne (h ▸ singularityG_eq_zero_of_coRot hμ hlam.ne' σ ε 0 huε)
    exact ⟨uε, huε, lt_of_pow_lt_pow_left₀ 2 (norm_nonneg uε) hsq_lt, fun hge ↦
      isLocallyAsymptoticallyStable_coRot_of_det_pos_trace_neg huε
        (coRot_det_pos_zero_gamma (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
        (coRot_tr_neg μ σ ε 0 uε (by linarith))⟩
  · obtain ⟨xMax, ⟨hx_gt, hx_eq⟩, _⟩ := stuartLandauCubic_maxAmpSq_existsUnique hμ hlam.ne' ε
    have hmax := (stuartLandauCubic_amp_sq_le_maxAmpSq hμ hlam.ne' ε 0 xMax hx_gt hx_eq).2.2.2.1
    dsimp only at hmax; rw [zero_mul] at hmax
    exact ⟨_, hmax.1, by rw [hmax.2.1]; exact (le_max_left _ _).trans_lt hx_gt, hmax.2.2.2.2⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_Iio_pos (by positivity :
      0 < σ ^ 2 * ε / (3 * lam ^ 2))] with μ (hμ : 0 < μ) hlt u hu
    have h3lam := (lt_div_iff₀' (by positivity : 0 < 3 * lam ^ 2)).mp hlt
    have h3x : 3 * ‖u‖ ^ 2 < μ + ε := by
      nlinarith [coRot_norm_sq_eq hμ hlam.ne' σ ε 0 hu, sq_nonneg (μ + ε - ‖u‖ ^ 2),
        sq_nonneg ‖u‖, sq_pos_of_ne_zero hσ]
    have h2x : 2 * ‖u‖ ^ 2 < μ + ε := by nlinarith [sq_nonneg ‖u‖]
    exact ⟨h2x, coRot_tr_pos μ σ ε 0 u h2x, not_isLyapunovStable_coRot_of_source hu
      (coRot_tr_pos μ σ ε 0 u h2x)
      (coRot_det_pos_zero_gamma (mul_pos (by linarith) (by linarith)))⟩

/-- Counterexamples for `ε < 0` vs `ε > 0` without extra hypotheses: (1) `(1,1,-1/2,1/4,0)`
(`ε < 0`) is unstable (`0 < tr J`); (2) `(2,2,-1,1,0)` (`ε < 0`) has larger norm at `ε` than `0`;
(3) `(1/100,1/2,1/5,1,1)` (`ε > 0, γ ≠ 0`) has smaller norm at `ε` than `0`. -/
theorem stuartLandauCubic_item4_unrestricted_counterexamples :
    ((∃! u : ℂ, stuartLandauCubicCoRotField 1 1 (-1 / 2) (1 / 4) 0 u = 0) ∧
      ∀ u : ℂ, stuartLandauCubicCoRotField 1 1 (-1 / 2) (1 / 4) 0 u = 0 →
        0 < (stuartLandauCubicCoRotJacobian 1 1 (-1 / 2) 0 u.re u.im).trace ∧
        ¬ IsLyapunovStable (stuartLandauCubicCoRotField 1 1 (-1 / 2) (1 / 4) 0) u) ∧
    ((∃! u₀ : ℂ, stuartLandauCubicCoRotField 2 2 0 1 0 u₀ = 0) ∧
      (∃! uε : ℂ, stuartLandauCubicCoRotField 2 2 (-1) 1 0 uε = 0) ∧
      ∀ u₀ uε : ℂ,
        stuartLandauCubicCoRotField 2 2 0 1 0 u₀ = 0 →
        stuartLandauCubicCoRotField 2 2 (-1) 1 0 uε = 0 → ‖u₀‖ < ‖uε‖) ∧
    ((∃! u₀ : ℂ, stuartLandauCubicCoRotField (1 / 100) (1 / 2) 0 1 1 u₀ = 0) ∧
      (∃! uε : ℂ, stuartLandauCubicCoRotField (1 / 100) (1 / 2) (1 / 5) 1 1 uε = 0) ∧
      ∀ u₀ uε : ℂ,
        stuartLandauCubicCoRotField (1 / 100) (1 / 2) 0 1 1 u₀ = 0 →
        stuartLandauCubicCoRotField (1 / 100) (1 / 2) (1 / 5) 1 1 uε = 0 → ‖uε‖ < ‖u₀‖) := by
  have h1_mono := strictMonoOn_G_Ici_of_Gx_pos 1 1 (-1 / 2) (1 / 4) 0 0 fun x _ ↦ by
    rw [stuartLandauCubicSingularityGx_apply]; nlinarith [sq_nonneg (x - 1 / 3)]
  have h2_m0 := strictMonoOn_G_Ici_of_Gx_pos 2 2 0 1 0 0 fun x _ ↦ by
    rw [stuartLandauCubicSingularityGx_apply]; nlinarith [sq_nonneg (x - 4 / 3)]
  have h2_mε := strictMonoOn_G_Ici_of_Gx_pos 2 2 (-1) 1 0 0 fun x _ ↦ by
    rw [stuartLandauCubicSingularityGx_apply]; nlinarith [sq_nonneg (x - 2 / 3)]
  have h3_m0 := strictMonoOn_G_Ici_of_Gx_pos (1 / 100) (1 / 2) 0 1 1 0 fun x _ ↦ by
    rw [stuartLandauCubicSingularityGx_apply]; nlinarith [sq_nonneg (x - 17 / 100)]
  have h3_mε : StrictMonoOn (fun x ↦ stuartLandauCubicSingularityG x (1/100) (1/2) (1/5) 1 1)
      (Icc 0 (3 / 25)) := strictMonoOn_of_deriv_pos (convex_Icc 0 (3 / 25))
    (continuousOn_singularityG _ _ _ _ _ _) fun x hx ↦ by
      rw [(hasDerivAt_stuartLandauCubicSingularityG_x x _ _ _ _ _).deriv,
        stuartLandauCubicSingularityGx_apply]
      nlinarith [(interior_subset hx).2, sq_nonneg (3 / 25 - x)]
  have h3_pos_ge : ∀ x : ℝ, 3 / 25 ≤ x →
      0 < stuartLandauCubicSingularityG x (1 / 100) (1 / 2) (1 / 5) 1 1 := fun x hx ↦ by
    rw [stuartLandauCubicSingularityG_apply]; let t := x - 8 / 25
    rcases le_total t 1 with ht1 | ht1 <;> nlinarith [sq_nonneg (t - 1),
      mul_nonneg (sq_nonneg t) (show 0 ≤ 2 * t + 1 / 2 by dsimp [t]; linarith),
      show x ^ 3 * (1 + 1 ^ 2) - 2 * x ^ 2 * (1 / 100 + 1 / 5 + 1 / 2 * 1) + x * ((1 / 100 +
        1 / 5) ^ 2 + (1 / 2) ^ 2) - 1 ^ 2 * (1 / 100) = t ^ 2 * (2 * t + 1 / 2) -
        (3 / 10000) * t + 424 / 100000 by dsimp [t]; ring]
  have hw_le : ∀ w : ℂ, stuartLandauCubicCoRotField (1 / 100) (1 / 2) (1 / 5) 1 1 w = 0 →
      ‖w‖ ^ 2 ≤ 3 / 25 := fun w hw ↦ not_lt.mp fun hgt ↦ (h3_pos_ge (‖w‖ ^ 2) hgt.le).ne'
    (singularityG_eq_zero_of_coRot (by norm_num) one_ne_zero (1 / 2) (1 / 5) 1 hw)
  obtain ⟨uε, huε, hxε⟩ := exists_coRot_norm_sq_in_Icc (by norm_num : (0 : ℝ) ≤ 3 / 25) le_rfl
    (by norm_num) (1 / 2) (1 / 5) 1 1
    (by rw [stuartLandauCubicSingularityG_factored]; norm_num) (h3_pos_ge (3 / 25) le_rfl).le
  refine ⟨⟨existsUnique_coRot_of_strictMonoOn zero_lt_one (by norm_num) 1 (-1 / 2) 0 h1_mono,
      fun u hu ↦ by
        have hlt := norm_sq_lt_of_mono (1 / 8) zero_lt_one (by norm_num) 1 (-1 / 2) 0 h1_mono hu
          (sq_nonneg _) (by norm_num) (by rw [stuartLandauCubicSingularityG_factored]; norm_num)
        have htr := coRot_tr_pos 1 1 (-1 / 2) 0 u (by linarith)
        exact ⟨htr, not_isLyapunovStable_coRot_of_source hu htr
          (coRot_det_pos_zero_gamma (mul_pos (by linarith) (by linarith)))⟩⟩,
    ⟨existsUnique_coRot_of_strictMonoOn (by norm_num) one_ne_zero 2 0 0 h2_m0,
      existsUnique_coRot_of_strictMonoOn (by norm_num) one_ne_zero 2 (-1) 0 h2_mε,
      fun u₀ uε hu₀ huε ↦ lt_of_pow_lt_pow_left₀ 2 (norm_nonneg uε) <|
        (norm_sq_lt_of_mono (2 / 5) (by norm_num) one_ne_zero 2 0 0 h2_m0 hu₀ (sq_nonneg _)
          (by norm_num) ?_).trans (lt_norm_sq_of_mono (2 / 5) (by norm_num) one_ne_zero 2 (-1) 0
            h2_mε huε (sq_nonneg _) (by norm_num) ?_)⟩,
    ⟨existsUnique_coRot_of_strictMonoOn (by norm_num) one_ne_zero (1 / 2) 0 1 h3_m0,
      ⟨uε, huε, fun v hv ↦ coRot_eq_of_norm_sq_eq (by norm_num) one_ne_zero (1 / 2) (1 / 5) 1 huε
        hv (h3_mε.injOn ⟨sq_nonneg _, hw_le v hv⟩ hxε ((singularityG_eq_zero_of_coRot (by norm_num)
          one_ne_zero (1 / 2) (1 / 5) 1 hv).trans (singularityG_eq_zero_of_coRot (by norm_num)
          one_ne_zero (1 / 2) (1 / 5) 1 huε).symm))⟩,
      fun u₀ w hu₀ hw ↦ lt_of_pow_lt_pow_left₀ 2 (norm_nonneg u₀) <|
        (norm_sq_lt_of_mono (6 / 125) (by norm_num) one_ne_zero (1 / 2) (1 / 5) 1 h3_mε hw
          ⟨sq_nonneg _, hw_le w hw⟩ ⟨by norm_num, by norm_num⟩ ?_).trans
        (lt_norm_sq_of_mono (6 / 125) (by norm_num) one_ne_zero (1 / 2) 0 1 h3_m0 hu₀
          (sq_nonneg _) (by norm_num) ?_)⟩⟩ <;>
    (rw [stuartLandauCubicSingularityG_factored]; norm_num)

end EpsilonComparisonAndCounterexamples

end Papers.arxiv_2602_12434

end
