module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.Defs

import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Kernel `L^∞` Bounds, Monotone Extension, and Pullback `L¹` Stability

This module establishes the quantitative `L¹` translation and expanding-flow pullback bounds
for look-ahead anisotropic kernels `\eta` satisfying `\eqref{e:eta}`:

* `kernelBound η`: `L^∞` bound `(eLpNorm η ⊤ volume).toReal`, bounding `η x` pointwise on `Iio 0`.
* `kernelExt η`: global monotone bounded extension of `η` across `0` with
  `η x = kernelExt η x - (Ici 0).indicator (fun _ ↦ kernelSup η) x` for all `x ≠ 0`.
* `IsAdmissibleKernel.integral_abs_nonlocalKernel_comp_sub_le_of_expanding`:
  `∫ |η_ε(x - g₁ y) - η_ε(x - g₂ y)| dy ≤ (4 M_η / (c ε)) Δ` for `c`-expanding Lipschitz `g₁`
  and strictly monotone continuous `g₂` with `‖g₂ - g₁‖_∞ ≤ Δ`.
* `IsAdmissibleKernel.integral_nonlocalKernel_comp_bounds_of_expanding`,
  `IsAdmissibleKernel.nonlocalConv_comp_lipschitz_and_diff_le`: spatial Lipschitzness, `0..1/c`
  bounds, and `g`-stability for `x ↦ ∫ η_ε(x - g y) u₀ y dy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

section KernelExt

/-- Essential supremum norm `(eLpNorm η ⊤ volume).toReal` of an admissible kernel `η`. -/
def kernelBound (η : ℝ → ℝ) : ℝ :=
  (eLpNorm η ⊤ volume).toReal

/-- Definitional unfolding of `kernelBound`. -/
theorem kernelBound_def (η : ℝ → ℝ) :
    kernelBound η = (eLpNorm η ⊤ volume).toReal := by rfl

/-- `kernelBound η` is non-negative. -/
theorem kernelBound_nonneg (η : ℝ → ℝ) : 0 ≤ kernelBound η :=
  ENNReal.toReal_nonneg

/-- Right-limit supremum `sSup (η '' Iio 0)` of an admissible kernel at `0⁻`. -/
def kernelSup (η : ℝ → ℝ) : ℝ :=
  sSup (η '' Iio 0)

/-- Global monotone non-decreasing extension of `η` across `0`. -/
def kernelExt (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then η x else kernelSup η

/-- Definitional unfolding of `kernelExt`. -/
theorem kernelExt_def (η : ℝ → ℝ) (x : ℝ) :
    kernelExt η x = if x < 0 then η x else kernelSup η := by rfl

/-- For an admissible kernel `η`, `η x ≤ kernelBound η` holds almost everywhere. -/
theorem IsAdmissibleKernel.ae_le_kernelBound {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) :
    ∀ᵐ x ∂volume, η x ≤ kernelBound η := by
  have hlt : eLpNorm η ⊤ volume < ⊤ := hη.memLp_top.eLpNorm_lt_top
  filter_upwards [ae_le_eLpNormEssSup (f := η) (μ := volume)] with x hx
  have hle : ‖η x‖ₑ ≤ eLpNorm η ⊤ volume := hx.trans eLpNormEssSup_le_eLpNorm_top
  rw [Real.eNorm_eq_ofReal_abs] at hle
  have hreal : |η x| ≤ kernelBound η :=
    (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hle
  exact (le_abs_self (η x)).trans hreal

/-- On `(-∞, 0)`, every admissible kernel satisfies the pointwise bound `η x ≤ kernelBound η`. -/
theorem IsAdmissibleKernel.le_kernelBound_of_neg {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {x : ℝ} (hx : x < 0) : η x ≤ kernelBound η := by
  by_contra hgt
  push Not at hgt
  have hpos : 0 < volume (Ioo x 0) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)
  have hae : ∀ᵐ z ∂volume, z ∈ Ioo x 0 → η z ≤ kernelBound η :=
    hη.ae_le_kernelBound.mono fun _ hz _ ↦ hz
  have hne : (Ioo x 0 ∩ {z | η z ≤ kernelBound η}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∀ᵐ z ∂volume, z ∉ Ioo x 0 := by
      filter_upwards [hae] with z hz hmem
      have hbad : z ∈ Ioo x 0 ∩ {z | η z ≤ kernelBound η} := ⟨hmem, hz hmem⟩
      rw [hempty] at hbad
      exact hbad
    have hm0 : volume (Ioo x 0) = 0 := by
      have heq : {z : ℝ | ¬z ∉ Ioo x 0} = Ioo x 0 := by ext z; simp
      exact heq ▸ ae_iff.mp hzero
    exact hpos.ne' hm0
  obtain ⟨z, ⟨hxz, hz0⟩, hzbd⟩ := hne
  have hmono : η x ≤ η z := hη.monotoneOn hx hz0 hxz.le
  have hzle : η z ≤ kernelBound η := hzbd
  linarith

/-- `η '' Iio 0` is bounded above by `kernelBound η`. -/
theorem IsAdmissibleKernel.bddAbove_image_Iio {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) :
    BddAbove (η '' Iio 0) :=
  ⟨kernelBound η, fun _ ⟨_, hx, hy⟩ ↦ hy ▸ hη.le_kernelBound_of_neg hx⟩

/-- `0 ≤ kernelSup η ≤ kernelBound η` for any admissible kernel. -/
theorem IsAdmissibleKernel.kernelSup_nonneg {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) :
    0 ≤ kernelSup η :=
  (hη.nonneg (-1)).trans (le_csSup hη.bddAbove_image_Iio ⟨-1, by norm_num, rfl⟩)

/-- `kernelSup η ≤ kernelBound η` for any admissible kernel. -/
theorem IsAdmissibleKernel.kernelSup_le_kernelBound {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) :
    kernelSup η ≤ kernelBound η :=
  csSup_le ⟨η (-1), ⟨-1, by norm_num, rfl⟩⟩ fun _ ⟨_, hx, hy⟩ ↦
    hy ▸ hη.le_kernelBound_of_neg hx

/-- `kernelExt η` is globally monotone non-decreasing on `ℝ`. -/
theorem IsAdmissibleKernel.monotone_kernelExt {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) :
    Monotone (kernelExt η) := by
  intro a b hab
  simp only [kernelExt_def]
  split_ifs with ha hb hb
  · exact hη.monotoneOn ha hb hab
  · exact le_csSup hη.bddAbove_image_Iio ⟨a, ha, rfl⟩
  · linarith
  · exact le_rfl

/-- `0 ≤ kernelExt η x ≤ kernelBound η` everywhere on `ℝ`. -/
theorem IsAdmissibleKernel.kernelExt_bounds {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (x : ℝ) :
    0 ≤ kernelExt η x ∧ kernelExt η x ≤ kernelBound η := by
  simp only [kernelExt_def]
  split_ifs with hx
  · exact ⟨hη.nonneg x, hη.le_kernelBound_of_neg hx⟩
  · exact ⟨hη.kernelSup_nonneg, hη.kernelSup_le_kernelBound⟩

/-- Pointwise decomposition away from `0`: for all `x ≠ 0`,
`η x = kernelExt η x - (Ici 0).indicator (fun _ ↦ kernelSup η) x`. -/
theorem IsAdmissibleKernel.eq_kernelExt_sub_indicator_of_ne_zero {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {x : ℝ} (hx : x ≠ 0) :
    η x = kernelExt η x - (Ici 0).indicator (fun _ ↦ kernelSup η) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simp [kernelExt_def, hlt]
  · have hnot : x ∉ tsupport η := fun hm ↦ by
      have hle : x ≤ 0 := hη.tsupport_subset hm
      linarith
    have hzero : η x = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [kernelExt_def, not_lt.mpr hgt.le, Set.indicator_of_mem (mem_Ici.mpr hgt.le), hzero]

/-- Almost-everywhere decomposition `η = kernelExt η - (Ici 0).indicator (fun _ ↦ kernelSup η)`.
-/
theorem IsAdmissibleKernel.ae_eq_kernelExt_sub_indicator {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) :
    ∀ᵐ x ∂volume, η x = kernelExt η x - (Ici 0).indicator (fun _ ↦ kernelSup η) x := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hx
  exact hη.eq_kernelExt_sub_indicator_of_ne_zero hx

/-- Borel-measurable representative agreeing with `nonlocalKernel ε η` away from `0`. -/
def kernelMeasRep (ε : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / ε) * (kernelExt η (x / ε) - (Ici 0).indicator (fun _ ↦ kernelSup η) (x / ε))

/-- For `x ≠ 0` and `0 < ε`, `nonlocalKernel ε η x = kernelMeasRep ε η x`. -/
theorem IsAdmissibleKernel.nonlocalKernel_eq_kernelMeasRep_of_ne_zero {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ≠ 0) :
    nonlocalKernel ε η x = kernelMeasRep ε η x := by
  rw [nonlocalKernel_apply, kernelMeasRep,
    hη.eq_kernelExt_sub_indicator_of_ne_zero (div_ne_zero hx hε.ne')]

/-- `kernelMeasRep ε η` is Borel measurable for any admissible kernel `η`. -/
theorem IsAdmissibleKernel.measurable_kernelMeasRep {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) (ε : ℝ) :
    Measurable (kernelMeasRep ε η) := by
  unfold kernelMeasRep
  have hm1 : Measurable (fun x : ℝ ↦ kernelExt η (x / ε)) :=
    hη.monotone_kernelExt.measurable.comp (measurable_id.div_const ε)
  have hm2 : Measurable (fun x : ℝ ↦ (Ici (0 : ℝ)).indicator (fun _ ↦ kernelSup η) (x / ε)) :=
    (measurable_const.indicator measurableSet_Ici).comp (measurable_id.div_const ε)
  exact measurable_const.mul (hm1.sub hm2)

end KernelExt

section MonotoneTranslation

/-- For any bounded monotone non-decreasing function `m : ℝ → [0, M]` and `0 ≤ h`,
`∫ x in a..b, (m (x + h) - m x) ≤ M * h`. -/
theorem integral_monotone_add_sub_le {m : ℝ → ℝ} (hm : Monotone m) {M : ℝ}
    (hbd : ∀ x, 0 ≤ m x ∧ m x ≤ M) {h : ℝ} (hh : 0 ≤ h) (a b : ℝ) (_hab : a ≤ b) :
    ∫ x in a..b, (m (x + h) - m x) ≤ M * h := by
  have hi_shift : IntervalIntegrable (fun x ↦ m (x + h)) volume a b := by
    have hm' : Monotone (fun x ↦ m (x + h)) := fun x y hxy ↦ hm (by linarith)
    exact ((hm'.monotoneOn _).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hi_base : IntervalIntegrable m volume a b :=
    ((hm.monotoneOn _).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hi_bbh : IntervalIntegrable m volume b (b + h) :=
    ((hm.monotoneOn _).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hi_aah : IntervalIntegrable m volume a (a + h) :=
    ((hm.monotoneOn _).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hi_ahbh : IntervalIntegrable m volume (a + h) (b + h) :=
    ((hm.monotoneOn _).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  rw [intervalIntegral.integral_sub hi_shift hi_base,
    intervalIntegral.integral_comp_add_right m h]
  have h1 : ∫ x in a..(b + h), m x = (∫ x in a..b, m x) + ∫ x in b..(b + h), m x :=
    (intervalIntegral.integral_add_adjacent_intervals hi_base hi_bbh).symm
  have h2 : ∫ x in a..(b + h), m x = (∫ x in a..(a + h), m x) + ∫ x in (a + h)..(b + h), m x :=
    (intervalIntegral.integral_add_adjacent_intervals hi_aah hi_ahbh).symm
  have hsplit : (∫ x in (a + h)..(b + h), m x) - ∫ x in a..b, m x =
      (∫ x in b..(b + h), m x) - ∫ x in a..(a + h), m x := by linarith
  rw [hsplit]
  have htop : ∫ x in b..(b + h), m x ≤ M * h := by
    have hle : ∫ x in b..(b + h), m x ≤ ∫ _ in b..(b + h), M :=
      intervalIntegral.integral_mono_on (by linarith) hi_bbh intervalIntegrable_const
        fun x _ ↦ (hbd x).2
    simpa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm] using hle
  have hbot : 0 ≤ ∫ x in a..(a + h), m x := by
    have hge : ∫ _ in a..(a + h), (0 : ℝ) ≤ ∫ x in a..(a + h), m x :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi_aah
        fun x _ ↦ (hbd x).1
    simpa using hge
  linarith

/-- Rescaled kernel `nonlocalKernel ε η` is integrable for `0 < ε`. -/
theorem IsAdmissibleKernel.integrable_nonlocalKernel {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε) :
    Integrable (nonlocalKernel ε η) volume := by
  have heq : nonlocalKernel ε η = fun x ↦ (1 / ε) * η (ε⁻¹ * x) := by
    ext x; simp [nonlocalKernel_apply, div_eq_inv_mul]
  rw [heq]
  exact (hη.integrable.comp_mul_left' (inv_ne_zero hε.ne')).const_mul (1 / ε)

/-- For an admissible kernel `η` and `0 < ε`, `∫ x, nonlocalKernel ε η x = 1`. -/
theorem IsAdmissibleKernel.integral_nonlocalKernel {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, nonlocalKernel ε η x = 1 := by
  have heq : nonlocalKernel ε η = fun x ↦ (1 / ε) * η (ε⁻¹ * x) := by
    ext x; simp [nonlocalKernel_apply, div_eq_inv_mul]
  rw [heq, integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left η (ε⁻¹),
    inv_inv, abs_of_pos hε, smul_eq_mul, one_div, ← mul_assoc, inv_mul_cancel₀ hε.ne',
    one_mul, hη.integral_eq_one]

/-- For an admissible kernel `η` and `0 < ε`, `nonlocalKernel ε η` is non-negative everywhere. -/
theorem IsAdmissibleKernel.nonlocalKernel_nonneg {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ nonlocalKernel ε η x := by
  rw [nonlocalKernel_apply]
  exact mul_nonneg (one_div_nonneg.mpr hε.le) (hη.nonneg (x / ε))

/-- `kernelMeasRep ε η` is integrable with integral `1` and non-negative everywhere. -/
theorem IsAdmissibleKernel.integrable_kernelMeasRep {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε) :
    Integrable (kernelMeasRep ε η) volume ∧
      ∫ x : ℝ, kernelMeasRep ε η x = 1 ∧
      ∀ x : ℝ, 0 ≤ kernelMeasRep ε η x := by
  have hae : nonlocalKernel ε η =ᵐ[volume] kernelMeasRep ε η := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx
    exact hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε hx
  have hint := (hη.integrable_nonlocalKernel hε).congr hae
  have heq : ∫ x, kernelMeasRep ε η x = 1 := by
    rw [← integral_congr_ae hae]
    exact hη.integral_nonlocalKernel hε
  refine ⟨hint, heq, fun x ↦ ?_⟩
  unfold kernelMeasRep
  refine mul_nonneg (one_div_nonneg.mpr hε.le) ?_
  by_cases hx : x / ε < 0
  · simp [kernelExt_def, hx, not_le.mpr hx, hη.nonneg (x / ε)]
  · simp [kernelExt_def, hx, Set.indicator_of_mem (mem_Ici.mpr (not_lt.mp hx))]

end MonotoneTranslation

section ExpandingPullback

private lemma deriv_ge_of_expanding {g : ℝ → ℝ} {c : ℝ}
    (hexp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g y₂ - g y₁)
    {y : ℝ} (hd : DifferentiableAt ℝ g y) :
    c ≤ deriv g y := by
  have hlim : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (y + h) - g y)) (𝓝[>] 0) (𝓝 (deriv g y)) := by
    have h0 := hd.hasDerivAt.tendsto_slope_zero
    simpa [smul_eq_mul] using h0.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun (h : ℝ) (hh : 0 < h) ↦ ?_)
  have h1 := hexp y (y + h) (by linarith)
  rw [add_sub_cancel_left] at h1
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hh).mpr h1

private lemma ae_zero_compl_of_strictMono {g : ℝ → ℝ} (hg : StrictMono g) (x : ℝ) :
    ∀ᵐ y : ℝ ∂volume, g y ≠ x := by
  have hsub : ({y : ℝ | g y = x} : Set ℝ).Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦
    hg.injective (hy₁.trans hy₂.symm)
  simp only [ae_iff, not_not]
  exact hsub.measure_zero volume

private lemma measure_setOf_abs_sub_le_of_expanding {g : ℝ → ℝ} {c Δ : ℝ} (hc : 0 < c)
    (_hΔ : 0 ≤ Δ)
    (hexp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g y₂ - g y₁) (x : ℝ) :
    volume {y : ℝ | |x - g y| ≤ Δ} ≤ ENNReal.ofReal (2 * Δ / c) := by
  set S : Set ℝ := {y : ℝ | |x - g y| ≤ Δ}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, measure_empty]; simp
  · have hdiam : ∀ y₁ ∈ S, ∀ y₂ ∈ S, |y₂ - y₁| ≤ 2 * Δ / c := by
      intro y₁ hy₁ y₂ hy₂
      have hd1 : |g y₂ - g y₁| ≤ 2 * Δ := by
        calc |g y₂ - g y₁| = |(x - g y₁) - (x - g y₂)| := by ring_nf
          _ ≤ |x - g y₁| + |x - g y₂| := abs_sub _ _
          _ ≤ Δ + Δ := add_le_add hy₁ hy₂
          _ = 2 * Δ := by ring
      have hc_diff : c * |y₂ - y₁| ≤ |g y₂ - g y₁| := by
        rcases le_total y₁ y₂ with h12 | h21
        · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
          exact (hexp y₁ y₂ h12).trans (le_abs_self _)
        · rw [abs_of_nonpos (sub_nonpos.mpr h21), neg_sub]
          have h := hexp y₂ y₁ h21
          rw [abs_sub_comm]
          exact h.trans (le_abs_self _)
      exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hc_diff.trans hd1)
    have hSne : S.Nonempty := hS
    obtain ⟨y₀, hy₀⟩ := hS
    have hsub : S ⊆ Icc (y₀ - 2 * Δ / c) (y₀ + 2 * Δ / c) := by
      intro y hy
      have hd := abs_le.mp (hdiam y₀ hy₀ y hy)
      exact ⟨by linarith, by linarith⟩
    have hbdd_below : BddBelow S := ⟨y₀ - 2 * Δ / c, fun y hy ↦ (hsub hy).1⟩
    have htight : S ⊆ Icc (sInf S) (sInf S + 2 * Δ / c) := by
      intro y hy
      refine ⟨csInf_le hbdd_below hy, ?_⟩
      have hle_all : ∀ y' ∈ S, y - 2 * Δ / c ≤ y' := fun y' hy' ↦ by
        have hd := abs_le.mp (hdiam y' hy' y hy)
        linarith
      have hsInf : y - 2 * Δ / c ≤ sInf S := le_csInf hSne hle_all
      linarith
    exact (measure_mono htight).trans_eq (by
      rw [Real.volume_Icc, add_sub_cancel_left])

private lemma lintegral_monotone_comp_sub_le_of_expanding {m : ℝ → ℝ} (hm : Monotone m)
    {M : ℝ} (hbd : ∀ z, 0 ≤ m z ∧ m z ≤ M) {g : ℝ → ℝ} {c : ℝ} {K : NNReal}
    (hc : 0 < c) (hg_lip : LipschitzWith K g)
    (hg_exp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g y₂ - g y₁)
    (x : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∫⁻ y : ℝ, ENNReal.ofReal (m (x - g y + Δ) - m (x - g y - Δ)) ≤
      ENNReal.ofReal ((2 * M / c) * Δ) := by
  have hg_mono : Monotone g := fun y₁ y₂ h12 ↦ by
    have h := hg_exp y₁ y₂ h12
    have hnn : 0 ≤ c * (y₂ - y₁) := mul_nonneg hc.le (sub_nonneg.mpr h12)
    linarith
  have hcov : (⋃ n : ℕ, Ioc (-(n : ℝ)) (n : ℝ)) = univ := by
    ext y; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt |y|
    exact ⟨n, by linarith [neg_le_abs y], (le_abs_self y).trans hn.le⟩
  have hmono_s : Monotone (fun n : ℕ ↦ Ioc (-(n : ℝ)) (n : ℝ)) := fun i j hij ↦
    Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hij)) (Nat.cast_le.mpr hij)
  have hf_nonneg : ∀ z : ℝ, 0 ≤ m (x - z + Δ) - m (x - z - Δ) := fun z ↦
    sub_nonneg.mpr (hm (by linarith))
  have hm_meas : Measurable (fun z : ℝ ↦ m (x - z + Δ) - m (x - z - Δ)) := by
    have hm1 : Antitone (fun z : ℝ ↦ m (x - z + Δ)) := fun a b hab ↦ hm (by linarith)
    have hm2 : Antitone (fun z : ℝ ↦ m (x - z - Δ)) := fun a b hab ↦ hm (by linarith)
    exact hm1.measurable.sub hm2.measurable
  rw [← setLIntegral_univ, ← hcov,
    setLIntegral_iUnion_of_directed _ hmono_s.directed_le]
  refine iSup_le fun n ↦ ?_
  let f : ℝ → ℝ := fun z ↦ m (x - z + Δ) - m (x - z - Δ)
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦ by
    refine IntegrableOn.intervalIntegrable ?_
    refine (integrableOn_const (C := M) isCompact_uIcc.measure_lt_top.ne).mono'
      hm_meas.aestronglyMeasurable.restrict (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg z)]
    linarith [(hbd (x - z + Δ)).2, (hbd (x - z - Δ)).1]
  have hn_le : -(n : ℝ) ≤ (n : ℝ) := neg_le_self (Nat.cast_nonneg n)
  have hg_ac : AbsolutelyContinuousOnInterval g (-(n : ℝ)) n :=
    (hg_lip.lipschitzOnWith (s := uIcc (-(n : ℝ)) n)).absolutelyContinuousOnInterval
  have hsub := hg_ac.integral_deriv_smul_comp_of_monotoneOn hn_le
    (hg_mono.monotoneOn _) (hf_int (g (-(n : ℝ))) (g n))
  have hle_rhs : ∫ z in (g (-(n : ℝ)))..(g n), f z ≤ 2 * M * Δ := by
    dsimp only [f]
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ m (u + Δ) - m (u - Δ)) x]
    have heq : ∫ u in (x - g n)..(x - g (-(n : ℝ))), (m (u + Δ) - m (u - Δ)) =
        ∫ v in (x - g n - Δ)..(x - g (-(n : ℝ)) - Δ), (m (v + (2 * Δ)) - m v) := by
      rw [← intervalIntegral.integral_comp_sub_right (fun w ↦ m (w + (2 * Δ)) - m w) Δ]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      ring_nf
    rw [heq]
    have hle_ord : x - g n - Δ ≤ x - g (-(n : ℝ)) - Δ := by
      linarith [hg_mono hn_le]
    simpa [mul_left_comm, mul_assoc] using
      integral_monotone_add_sub_le hm hbd (h := 2 * Δ) (mul_nonneg zero_le_two hΔ) _ _ hle_ord
  have hcomp_int : IntervalIntegrable (fun y ↦ f (g y)) volume (-(n : ℝ)) n := by
    refine IntegrableOn.intervalIntegrable ?_
    refine (integrableOn_const (C := M) isCompact_uIcc.measure_lt_top.ne).mono'
      (hm_meas.comp hg_lip.continuous.measurable).aestronglyMeasurable.restrict
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg (g y))]
    linarith [(hbd (x - g y + Δ)).2, (hbd (x - g y - Δ)).1]
  have hcomp_deriv_int : IntervalIntegrable (fun y ↦ deriv g y * f (g y)) volume (-(n : ℝ)) n := by
    simpa [smul_eq_mul] using
      hg_ac.intervalIntegrable_deriv_smul_comp_of_monotoneOn hn_le
        (hg_mono.monotoneOn _) (hf_int (g (-(n : ℝ))) (g n))
  have hc_mul_le : c * ∫ y in (-(n : ℝ))..n, f (g y) ≤
      ∫ y in (-(n : ℝ))..n, deriv g y * f (g y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae (by linarith) (hcomp_int.const_mul c)
      hcomp_deriv_int ?_
    filter_upwards [hg_lip.ae_differentiableAt_real] with y hy
    exact mul_le_mul_of_nonneg_right (deriv_ge_of_expanding hg_exp hy) (hf_nonneg (g y))
  have hfin_int : ∫ y in (-(n : ℝ))..n, f (g y) ≤ (2 * M / c) * Δ := by
    have h1 : c * ∫ y in (-(n : ℝ))..n, f (g y) ≤ 2 * M * Δ := by
      simpa [smul_eq_mul] using hc_mul_le.trans (hsub ▸ hle_rhs)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hset : ∫⁻ y in Ioc (-(n : ℝ)) n, ENNReal.ofReal (f (g y)) =
      ENNReal.ofReal (∫ y in (-(n : ℝ))..n, f (g y)) := by
    rw [intervalIntegral.integral_of_le (by linarith : -(n : ℝ) ≤ n)]
    have hint_on : IntegrableOn (fun y ↦ f (g y)) (Ioc (-(n : ℝ)) n) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hcomp_int
    exact (ofReal_integral_eq_lintegral_ofReal hint_on
      (Eventually.of_forall fun y ↦ hf_nonneg (g y))).symm
  rw [hset]
  exact ENNReal.ofReal_le_ofReal hfin_int

/-- Quantitative `L¹` pullback difference bound for `nonlocalKernel ε η` along a `c`-expanding
Lipschitz map `g₁` and any strictly monotone continuous perturbation `g₂` with `‖g₂ - g₁‖_∞ ≤ Δ`.
-/
theorem IsAdmissibleKernel.integral_abs_nonlocalKernel_comp_sub_le_of_expanding
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    {g₁ g₂ : ℝ → ℝ} {c : ℝ} {K₁ : NNReal} (hc : 0 < c)
    (hg₁_lip : LipschitzWith K₁ g₁)
    (hg₁_exp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g₁ y₂ - g₁ y₁)
    (hg₂_strict : StrictMono g₂) (hg₂_cont : Continuous g₂)
    (x : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (hdist : ∀ y : ℝ, |g₂ y - g₁ y| ≤ Δ) :
    Integrable (fun y : ℝ ↦
      |nonlocalKernel ε η (x - g₁ y) - nonlocalKernel ε η (x - g₂ y)|) volume ∧
    ∫ y : ℝ, |nonlocalKernel ε η (x - g₁ y) - nonlocalKernel ε η (x - g₂ y)| ≤
      (4 * kernelBound η / (c * ε)) * Δ := by
  have hg₁_strict : StrictMono g₁ := fun y₁ y₂ hlt ↦ by
    have h := hg₁_exp y₁ y₂ hlt.le
    have hpos : 0 < c * (y₂ - y₁) := mul_pos hc (sub_pos.mpr hlt)
    linarith
  let repDiff : ℝ → ℝ := fun y ↦ |kernelMeasRep ε η (x - g₁ y) - kernelMeasRep ε η (x - g₂ y)|
  have hae_rep : (fun y : ℝ ↦
      |nonlocalKernel ε η (x - g₁ y) - nonlocalKernel ε η (x - g₂ y)|) =ᵐ[volume] repDiff := by
    filter_upwards [ae_zero_compl_of_strictMono hg₁_strict x,
      ae_zero_compl_of_strictMono hg₂_strict x] with y hy₁ hy₂
    have h1 : x - g₁ y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy₁)
    have h2 : x - g₂ y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy₂)
    simp only [repDiff, hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε h1,
      hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε h2]
  have hmeas_rep : Measurable repDiff := by
    have hm := hη.measurable_kernelMeasRep ε
    exact continuous_abs.measurable.comp
      ((hm.comp (measurable_const.sub hg₁_lip.continuous.measurable)).sub
        (hm.comp (measurable_const.sub hg₂_cont.measurable)))
  let m : ℝ → ℝ := fun z ↦ kernelExt η (z / ε)
  have hm_mono : Monotone m := fun a b hab ↦
    hη.monotone_kernelExt (div_le_div_of_nonneg_right hab hε.le)
  have hm_bd : ∀ z : ℝ, 0 ≤ m z ∧ m z ≤ kernelBound η := fun z ↦ hη.kernelExt_bounds (z / ε)
  let S : Set ℝ := {z : ℝ | |x - g₁ z| ≤ Δ}
  let t1 : ℝ → ℝ := fun y ↦ (1 / ε) * (m (x - g₁ y + Δ) - m (x - g₁ y - Δ))
  let t2 : ℝ → ℝ := fun y ↦ (kernelBound η / ε) * S.indicator (fun _ ↦ (1 : ℝ)) y
  have hdom : ∀ y : ℝ, repDiff y ≤ t1 y + t2 y := fun y ↦ by
    have hdiff_bd : |g₂ y - g₁ y| ≤ Δ := hdist y
    have h1_le : x - g₁ y - Δ ≤ x - g₂ y := by
      linarith [(abs_le.mp hdiff_bd).1, (abs_le.mp hdiff_bd).2]
    have h2_le : x - g₂ y ≤ x - g₁ y + Δ := by
      linarith [(abs_le.mp hdiff_bd).1, (abs_le.mp hdiff_bd).2]
    have hm_diff : |m (x - g₁ y) - m (x - g₂ y)| ≤ m (x - g₁ y + Δ) - m (x - g₁ y - Δ) := by
      have ha1 : m (x - g₁ y - Δ) ≤ m (x - g₁ y) := hm_mono (by linarith)
      have ha2 : m (x - g₁ y) ≤ m (x - g₁ y + Δ) := hm_mono (by linarith)
      have hb1 : m (x - g₁ y - Δ) ≤ m (x - g₂ y) := hm_mono h1_le
      have hb2 : m (x - g₂ y) ≤ m (x - g₁ y + Δ) := hm_mono h2_le
      rw [abs_le]; constructor <;> linarith
    have hind_diff :
        |Set.indicator (Ici 0) (fun _ ↦ kernelSup η) ((x - g₁ y) / ε) -
          Set.indicator (Ici 0) (fun _ ↦ kernelSup η) ((x - g₂ y) / ε)| ≤
        kernelBound η * S.indicator (fun _ ↦ (1 : ℝ)) y := by
      by_cases hy_in : |x - g₁ y| ≤ Δ
      · rw [Set.indicator_of_mem (mem_ofPred.mpr hy_in : y ∈ S), mul_one]
        have hs_nn : 0 ≤ kernelSup η := hη.kernelSup_nonneg
        have hs_bd : kernelSup η ≤ kernelBound η := hη.kernelSup_le_kernelBound
        by_cases h1 : 0 ≤ (x - g₁ y) / ε <;> by_cases h2 : 0 ≤ (x - g₂ y) / ε
        · simp only [Set.indicator_of_mem (mem_Ici.mpr h1), Set.indicator_of_mem (mem_Ici.mpr h2),
            sub_self, abs_zero]
          exact kernelBound_nonneg η
        · simp only [Set.indicator_of_mem (mem_Ici.mpr h1),
            Set.indicator_of_notMem (notMem_Ici.mpr (lt_of_not_ge h2)), sub_zero,
            abs_of_nonneg hs_nn]
          exact hs_bd
        · simp only [Set.indicator_of_notMem (notMem_Ici.mpr (lt_of_not_ge h1)),
            Set.indicator_of_mem (mem_Ici.mpr h2), zero_sub, abs_neg, abs_of_nonneg hs_nn]
          exact hs_bd
        · simp only [Set.indicator_of_notMem (notMem_Ici.mpr (lt_of_not_ge h1)),
            Set.indicator_of_notMem (notMem_Ici.mpr (lt_of_not_ge h2)), sub_self, abs_zero]
          exact kernelBound_nonneg η
      · have hy_gt : Δ < |x - g₁ y| := lt_of_not_ge hy_in
        have hne0 : x - g₁ y ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hy_gt
          linarith
        have hsame : (0 ≤ (x - g₁ y) / ε ↔ 0 ≤ (x - g₂ y) / ε) := by
          rcases lt_or_gt_of_ne hne0 with hneg | hpos
          · have hlt_neg : x - g₁ y < -Δ := by
              rw [abs_of_neg hneg] at hy_gt; linarith
            have h2_neg : x - g₂ y < 0 := by linarith
            simp [div_nonneg_iff, hε.le, not_le.mpr hneg, not_le.mpr h2_neg, hε.not_ge]
          · have hgt_pos : Δ < x - g₁ y := by
              rw [abs_of_pos hpos] at hy_gt; linarith
            have h2_pos : 0 < x - g₂ y := by linarith
            simp [div_nonneg_iff, hε.le, hpos.le, h2_pos.le]
        have heq_ind : Set.indicator (Ici 0) (fun _ ↦ kernelSup η) ((x - g₁ y) / ε) =
            Set.indicator (Ici 0) (fun _ ↦ kernelSup η) ((x - g₂ y) / ε) := by
          by_cases h1 : 0 ≤ (x - g₁ y) / ε
          · have h2 := hsame.mp h1
            simp [Set.indicator_of_mem (mem_Ici.mpr h1), Set.indicator_of_mem (mem_Ici.mpr h2)]
          · have h2 : ¬ 0 ≤ (x - g₂ y) / ε := fun hc2 ↦ h1 (hsame.mpr hc2)
            simp [Set.indicator_of_notMem (notMem_Ici.mpr (lt_of_not_ge h1)),
              Set.indicator_of_notMem (notMem_Ici.mpr (lt_of_not_ge h2))]
        rw [heq_ind, sub_self, abs_zero, Set.indicator_of_notMem hy_in, mul_zero]
    have hrew : repDiff y =
        (1 / ε) * |(m (x - g₁ y) - m (x - g₂ y)) -
          (Set.indicator (Ici 0) (fun _ ↦ kernelSup η) ((x - g₁ y) / ε) -
            Set.indicator (Ici 0) (fun _ ↦ kernelSup η) ((x - g₂ y) / ε))| := by
      dsimp only [repDiff, kernelMeasRep, m]
      rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hε)]
      congr 1; ring_nf
    rw [hrew]
    calc (1 / ε) * |(m (x - g₁ y) - m (x - g₂ y)) -
            (Set.indicator (Ici 0) (fun _ ↦ kernelSup η) ((x - g₁ y) / ε) -
              Set.indicator (Ici 0) (fun _ ↦ kernelSup η) ((x - g₂ y) / ε))|
        ≤ (1 / ε) * (|m (x - g₁ y) - m (x - g₂ y)| +
            |Set.indicator (Ici 0) (fun _ ↦ kernelSup η) ((x - g₁ y) / ε) -
              Set.indicator (Ici 0) (fun _ ↦ kernelSup η) ((x - g₂ y) / ε)|) := by
          gcongr; exact abs_sub _ _
      _ ≤ (1 / ε) * ((m (x - g₁ y + Δ) - m (x - g₁ y - Δ)) +
            kernelBound η * S.indicator (fun _ ↦ (1 : ℝ)) y) := by
          gcongr
      _ = t1 y + t2 y := by dsimp only [t1, t2]; ring
  have hmeas_diff : Measurable (fun y : ℝ ↦ m (x - g₁ y + Δ) - m (x - g₁ y - Δ)) := by
    have hm1 : Antitone (fun z : ℝ ↦ m (x - z + Δ)) := fun a b hab ↦ hm_mono (by linarith)
    have hm2 : Antitone (fun z : ℝ ↦ m (x - z - Δ)) := fun a b hab ↦ hm_mono (by linarith)
    exact (hm1.measurable.comp hg₁_lip.continuous.measurable).sub
      (hm2.measurable.comp hg₁_lip.continuous.measurable)
  have ht1_lint : ∫⁻ y : ℝ, ENNReal.ofReal (t1 y) ≤
      ENNReal.ofReal ((2 * kernelBound η / (c * ε)) * Δ) := by
    have hsc : (fun y ↦ ENNReal.ofReal (t1 y)) =
        fun y ↦ ENNReal.ofReal (1 / ε) * ENNReal.ofReal (m (x - g₁ y + Δ) - m (x - g₁ y - Δ)) := by
      ext y; dsimp only [t1]; rw [ENNReal.ofReal_mul (one_div_nonneg.mpr hε.le)]
    rw [hsc, lintegral_const_mul _ hmeas_diff.ennreal_ofReal]
    have hbase := lintegral_monotone_comp_sub_le_of_expanding hm_mono hm_bd hc hg₁_lip hg₁_exp x hΔ
    calc ENNReal.ofReal (1 / ε) *
            ∫⁻ y : ℝ, ENNReal.ofReal (m (x - g₁ y + Δ) - m (x - g₁ y - Δ))
        ≤ ENNReal.ofReal (1 / ε) * ENNReal.ofReal ((2 * kernelBound η / c) * Δ) := by gcongr
      _ = ENNReal.ofReal ((2 * kernelBound η / (c * ε)) * Δ) := by
          rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hε.le)]
          congr 1; ring
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun z : ℝ ↦ |x - g₁ z|) :=
      (continuous_const.sub hg₁_lip.continuous).abs
    exact (isClosed_Iic.preimage hcont).measurableSet
  have ht2_lint : ∫⁻ y : ℝ, ENNReal.ofReal (t2 y) ≤
      ENNReal.ofReal ((2 * kernelBound η / (c * ε)) * Δ) := by
    have hbd_nn : 0 ≤ kernelBound η / ε := div_nonneg (kernelBound_nonneg η) hε.le
    have hsc : (fun y ↦ ENNReal.ofReal (t2 y)) =
        fun y ↦ S.indicator (fun _ ↦ ENNReal.ofReal (kernelBound η / ε)) y := by
      ext y; dsimp only [t2]
      by_cases hy : y ∈ S <;> simp [hy, Set.indicator]
    rw [hsc, lintegral_indicator hS_meas, setLIntegral_const]
    calc ENNReal.ofReal (kernelBound η / ε) * volume S
        ≤ ENNReal.ofReal (kernelBound η / ε) * ENNReal.ofReal (2 * Δ / c) := by
          gcongr; exact measure_setOf_abs_sub_le_of_expanding hc hΔ hg₁_exp x
      _ = ENNReal.ofReal ((2 * kernelBound η / (c * ε)) * Δ) := by
          rw [← ENNReal.ofReal_mul hbd_nn]
          congr 1; ring
  have hrep_lint : ∫⁻ y : ℝ, ‖repDiff y‖ₑ ≤
      ENNReal.ofReal ((4 * kernelBound η / (c * ε)) * Δ) := by
    have hle1 : ∫⁻ y : ℝ, ‖repDiff y‖ₑ ≤
        ∫⁻ y : ℝ, (ENNReal.ofReal (t1 y) + ENNReal.ofReal (t2 y)) := by
      refine lintegral_mono fun y ↦ ?_
      have ht1_nn : 0 ≤ t1 y := mul_nonneg (one_div_nonneg.mpr hε.le)
        (sub_nonneg.mpr (hm_mono (by linarith)))
      have ht2_nn : 0 ≤ t2 y := mul_nonneg (div_nonneg (kernelBound_nonneg η) hε.le)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (abs_nonneg _),
        ← ENNReal.ofReal_add ht1_nn ht2_nn]
      exact ENNReal.ofReal_le_ofReal (hdom y)
    have ht1_meas : Measurable (fun y ↦ ENNReal.ofReal (t1 y)) :=
      (measurable_const.mul hmeas_diff).ennreal_ofReal
    refine hle1.trans ?_
    rw [lintegral_add_left ht1_meas]
    calc (∫⁻ y, ENNReal.ofReal (t1 y)) + (∫⁻ y, ENNReal.ofReal (t2 y))
        ≤ ENNReal.ofReal ((2 * kernelBound η / (c * ε)) * Δ) +
            ENNReal.ofReal ((2 * kernelBound η / (c * ε)) * Δ) := add_le_add ht1_lint ht2_lint
      _ = ENNReal.ofReal ((4 * kernelBound η / (c * ε)) * Δ) := by
          have hnn : 0 ≤ (2 * kernelBound η / (c * ε)) * Δ := by
            have := kernelBound_nonneg η
            positivity
          rw [← ENNReal.ofReal_add hnn hnn]
          congr 1; ring
  have hint_rep : Integrable repDiff volume :=
    ⟨hmeas_rep.aestronglyMeasurable, lt_of_le_of_lt hrep_lint ENNReal.ofReal_lt_top⟩
  refine ⟨hint_rep.congr hae_rep.symm, ?_⟩
  rw [integral_congr_ae hae_rep]
  have hnonneg : ∀ᵐ y ∂volume, 0 ≤ repDiff y := Eventually.of_forall fun _ ↦ abs_nonneg _
  rw [← ENNReal.ofReal_le_ofReal_iff (by
      have := kernelBound_nonneg η; positivity),
    ofReal_integral_eq_lintegral_ofReal hint_rep hnonneg]
  have heq_lint : ∫⁻ y : ℝ, ENNReal.ofReal (repDiff y) = ∫⁻ y : ℝ, ‖repDiff y‖ₑ := by
    refine lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (abs_nonneg _)]
  exact heq_lint ▸ hrep_lint

/-- Global `L¹` translation stability of `nonlocalKernel ε η`:
`∫ |η_ε(x + h) - η_ε(x)| dx ≤ (4 M_η / ε) |h|`. -/
theorem IsAdmissibleKernel.integral_abs_nonlocalKernel_add_sub_le
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε) (h : ℝ) :
    Integrable (fun x : ℝ ↦ |nonlocalKernel ε η (x + h) - nonlocalKernel ε η x|) volume ∧
    ∫ x : ℝ, |nonlocalKernel ε η (x + h) - nonlocalKernel ε η x| ≤
      (4 * kernelBound η / ε) * |h| := by
  have hg₁_lip : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id
  have hg₁_exp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → (1 : ℝ) * (y₂ - y₁) ≤ id y₂ - id y₁ := fun y₁ y₂ _ ↦ by
    simp
  have hg₂_strict : StrictMono (fun y : ℝ ↦ y - h) := fun _ _ hlt ↦ by linarith
  have hg₂_cont : Continuous (fun y : ℝ ↦ y - h) := continuous_id.sub continuous_const
  have hres := hη.integral_abs_nonlocalKernel_comp_sub_le_of_expanding hε (c := 1) one_pos
    hg₁_lip hg₁_exp hg₂_strict hg₂_cont 0 (abs_nonneg h) fun y ↦ by
      simp [abs_neg]
  have heq : (fun y : ℝ ↦
      |nonlocalKernel ε η (0 - id y) - nonlocalKernel ε η (0 - (y - h))|) =
      fun y : ℝ ↦ |nonlocalKernel ε η ((-y) + h) - nonlocalKernel ε η (-y)| := by
    ext y
    rw [abs_sub_comm, show (0 : ℝ) - id y = -y by simp, show (0 : ℝ) - (y - h) = (-y) + h by ring]
  rw [heq] at hres
  have hint_neg := hres.1.comp_neg
  have hbound : ∫ x : ℝ, |nonlocalKernel ε η (x + h) - nonlocalKernel ε η x| =
      ∫ y : ℝ, |nonlocalKernel ε η ((-y) + h) - nonlocalKernel ε η (-y)| :=
    (MeasureTheory.integral_neg_eq_self
      (fun y : ℝ ↦ |nonlocalKernel ε η (y + h) - nonlocalKernel ε η y|) volume).symm
  rw [one_mul] at hres
  refine ⟨by simpa using hint_neg, hbound ▸ hres.2⟩

/-- For a `c`-expanding Lipschitz map `g` and `0 ≤ u₀ ≤ 1` a.e.,
`y ↦ nonlocalKernel ε η (x - g y) * u₀ y` is integrable with integral in `[0, 1 / c]`. -/
theorem IsAdmissibleKernel.integral_nonlocalKernel_comp_bounds_of_expanding
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → ℝ} {c : ℝ} {K : NNReal} (hc : 0 < c)
    (hg_lip : LipschitzWith K g)
    (hg_exp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g y₂ - g y₁)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀ y ∧ u₀ y ≤ 1) (x : ℝ) :
    Integrable (fun y : ℝ ↦ nonlocalKernel ε η (x - g y) * u₀ y) volume ∧
      0 ≤ ∫ y : ℝ, nonlocalKernel ε η (x - g y) * u₀ y ∧
      ∫ y : ℝ, nonlocalKernel ε η (x - g y) * u₀ y ≤ 1 / c := by
  have hg_strict : StrictMono g := fun y₁ y₂ hlt ↦ by
    have h := hg_exp y₁ y₂ hlt.le
    have hpos : 0 < c * (y₂ - y₁) := mul_pos hc (sub_pos.mpr hlt)
    linarith
  have hg_mono : Monotone g := hg_strict.monotone
  obtain ⟨hkm_int, hkm_one, hkm_nn⟩ := hη.integrable_kernelMeasRep hε
  let kComp : ℝ → ℝ := fun y ↦ kernelMeasRep ε η (x - g y)
  have hk_ae : (fun y : ℝ ↦ nonlocalKernel ε η (x - g y)) =ᵐ[volume] kComp := by
    filter_upwards [ae_zero_compl_of_strictMono hg_strict x] with y hy
    exact hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hy))
  have hk_meas : Measurable kComp :=
    (hη.measurable_kernelMeasRep ε).comp (measurable_const.sub hg_lip.continuous.measurable)
  have hf_int_all : Integrable (fun z : ℝ ↦ kernelMeasRep ε η (x - z)) volume := by
    simpa [sub_eq_add_neg] using hkm_int.comp_sub_left x
  have hcov : (⋃ n : ℕ, Ioc (-(n : ℝ)) (n : ℝ)) = univ := by
    ext y; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt |y|
    exact ⟨n, by linarith [neg_le_abs y], (le_abs_self y).trans hn.le⟩
  have hmono_s : Monotone (fun n : ℕ ↦ Ioc (-(n : ℝ)) (n : ℝ)) := fun i j hij ↦
    Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hij)) (Nat.cast_le.mpr hij)
  have hlint : ∫⁻ y : ℝ, ‖kComp y‖ₑ ≤ ENNReal.ofReal (1 / c) := by
    rw [← setLIntegral_univ, ← hcov,
      setLIntegral_iUnion_of_directed _ hmono_s.directed_le]
    refine iSup_le fun n ↦ ?_
    have hg_ac : AbsolutelyContinuousOnInterval g (-(n : ℝ)) n :=
      (hg_lip.lipschitzOnWith (s := uIcc (-(n : ℝ)) n)).absolutelyContinuousOnInterval
    have hsub := hg_ac.integral_deriv_smul_comp_of_monotoneOn (by linarith : -(n : ℝ) ≤ n)
      (hg_mono.monotoneOn _) hf_int_all.intervalIntegrable
    have hrhs_le : ∫ z in (g (-(n : ℝ)))..(g n), kernelMeasRep ε η (x - z) ≤ 1 := by
      rw [intervalIntegral.integral_of_le (hg_mono (by linarith : -(n : ℝ) ≤ n))]
      have hset_le : ∫ z in Ioc (g (-(n : ℝ))) (g n), kernelMeasRep ε η (x - z) ≤
          ∫ z : ℝ, kernelMeasRep ε η (x - z) :=
        setIntegral_le_integral hf_int_all (Eventually.of_forall fun z ↦ hkm_nn (x - z))
      have hsub_eq : ∫ z : ℝ, kernelMeasRep ε η (x - z) = 1 := by
        simpa [sub_eq_add_neg] using
          (MeasureTheory.integral_sub_left_eq_self (kernelMeasRep ε η) volume x).trans hkm_one
      exact hset_le.trans_eq hsub_eq
    have hk_deriv : IntervalIntegrable (fun y ↦ deriv g y * kComp y) volume (-(n : ℝ)) n := by
      simpa [smul_eq_mul, kComp] using
        hg_ac.intervalIntegrable_deriv_smul_comp_of_monotoneOn (neg_le_self (Nat.cast_nonneg n))
          (hg_mono.monotoneOn _) hf_int_all.intervalIntegrable
    have hk_int_n : IntervalIntegrable kComp volume (-(n : ℝ)) n := by
      refine (hk_deriv.const_mul c⁻¹).mono_fun' hk_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae hg_lip.ae_differentiableAt_real] with y hy
      have hc_le : c ≤ deriv g y := deriv_ge_of_expanding hg_exp hy
      have hknn : 0 ≤ kComp y := hkm_nn _
      rw [Real.norm_eq_abs, abs_of_nonneg hknn]
      calc kComp y = c⁻¹ * (c * kComp y) := by field_simp
        _ ≤ c⁻¹ * (deriv g y * kComp y) := by gcongr
    have hmul_le : c * ∫ y in (-(n : ℝ))..n, kComp y ≤
        ∫ y in (-(n : ℝ))..n, deriv g y * kComp y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae (by linarith) (hk_int_n.const_mul c) hk_deriv ?_
      filter_upwards [hg_lip.ae_differentiableAt_real] with y hy
      exact mul_le_mul_of_nonneg_right (deriv_ge_of_expanding hg_exp hy) (hkm_nn _)
    have hfin_int : ∫ y in (-(n : ℝ))..n, kComp y ≤ 1 / c := by
      have h1 : c * ∫ y in (-(n : ℝ))..n, kComp y ≤ 1 := by
        simpa [smul_eq_mul, kComp] using hmul_le.trans (hsub ▸ hrhs_le)
      exact (le_div_iff₀ hc).mpr (by linarith)
    have hset : ∫⁻ y in Ioc (-(n : ℝ)) n, ‖kComp y‖ₑ =
        ENNReal.ofReal (∫ y in (-(n : ℝ))..n, kComp y) := by
      rw [intervalIntegral.integral_of_le (by linarith : -(n : ℝ) ≤ n)]
      have hint_on : IntegrableOn kComp (Ioc (-(n : ℝ)) n) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hk_int_n
      calc ∫⁻ y in Ioc (-(n : ℝ)) n, ‖kComp y‖ₑ
          = ∫⁻ y in Ioc (-(n : ℝ)) n, ENNReal.ofReal (kComp y) := by
            refine setLIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hkm_nn _)]
        _ = ENNReal.ofReal (∫ y in Ioc (-(n : ℝ)) n, kComp y) :=
            (ofReal_integral_eq_lintegral_ofReal hint_on
              (Eventually.of_forall fun y ↦ hkm_nn _)).symm
    rw [hset]
    exact ENNReal.ofReal_le_ofReal hfin_int
  have hk_int : Integrable kComp volume :=
    ⟨hk_meas.aestronglyMeasurable, lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩
  have hprod_int : Integrable (fun y : ℝ ↦ kComp y * u₀ y) volume := by
    refine hk_int.mono' (hk_meas.aestronglyMeasurable.mul hu₀_meas) ?_
    filter_upwards [hu₀_bd] with y hy
    have hknn : 0 ≤ kComp y := hkm_nn _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hknn, abs_of_nonneg hy.1]
    exact mul_le_of_le_one_right hknn hy.2
  have hprod_ae : (fun y : ℝ ↦ nonlocalKernel ε η (x - g y) * u₀ y) =ᵐ[volume]
      (fun y : ℝ ↦ kComp y * u₀ y) :=
    hk_ae.mono fun y hy ↦ by simp only [hy]
  refine ⟨hprod_int.congr hprod_ae.symm, ?_, ?_⟩
  · rw [integral_congr_ae hprod_ae]
    exact integral_nonneg_of_ae (hu₀_bd.mono fun y hy ↦ mul_nonneg (hkm_nn _) hy.1)
  · rw [integral_congr_ae hprod_ae]
    have hle1 : ∫ y : ℝ, kComp y * u₀ y ≤ ∫ y : ℝ, kComp y :=
      integral_mono_ae hprod_int hk_int
        (hu₀_bd.mono fun y hy ↦ mul_le_of_le_one_right (hkm_nn _) hy.2)
    have hle2 : ∫ y : ℝ, kComp y ≤ 1 / c := by
      have hnonneg : ∀ᵐ y ∂volume, 0 ≤ kComp y := Eventually.of_forall fun _ ↦ hkm_nn _
      rw [← ENNReal.ofReal_le_ofReal_iff (one_div_nonneg.mpr hc.le),
        ofReal_integral_eq_lintegral_ofReal hk_int hnonneg]
      refine (le_of_eq ?_).trans hlint
      refine lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hkm_nn _)]
    exact hle1.trans hle2

/-- Spatial Lipschitz bound and map-perturbation stability for
`x ↦ ∫ y, nonlocalKernel ε η (x - g y) * u₀ y`. -/
theorem IsAdmissibleKernel.nonlocalConv_comp_lipschitz_and_diff_le
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀ y ∧ u₀ y ≤ 1) :
    (∀ {g : ℝ → ℝ} {c : ℝ} {K : NNReal}, 0 < c → LipschitzWith K g →
      (∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g y₂ - g y₁) →
      ∀ x₁ x₂ : ℝ,
        |(∫ y, nonlocalKernel ε η (x₁ - g y) * u₀ y) -
          (∫ y, nonlocalKernel ε η (x₂ - g y) * u₀ y)| ≤
          (4 * kernelBound η / (c * ε)) * |x₁ - x₂|) ∧
    (∀ {g₁ g₂ : ℝ → ℝ} {c : ℝ} {K₁ : NNReal}, 0 < c → LipschitzWith K₁ g₁ →
      (∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g₁ y₂ - g₁ y₁) →
      StrictMono g₂ → Continuous g₂ →
      ∀ {Δ : ℝ}, 0 ≤ Δ → (∀ y : ℝ, |g₂ y - g₁ y| ≤ Δ) → ∀ x : ℝ,
        |(∫ y, nonlocalKernel ε η (x - g₁ y) * u₀ y) -
          (∫ y, nonlocalKernel ε η (x - g₂ y) * u₀ y)| ≤
          (4 * kernelBound η / (c * ε)) * Δ) := by
  have hdiff_bound : ∀ {g₁ g₂ : ℝ → ℝ} {c : ℝ} {K₁ : NNReal}, 0 < c → LipschitzWith K₁ g₁ →
      (∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g₁ y₂ - g₁ y₁) →
      StrictMono g₂ → Continuous g₂ →
      ∀ {Δ : ℝ}, 0 ≤ Δ → (∀ y : ℝ, |g₂ y - g₁ y| ≤ Δ) → ∀ x : ℝ,
        |(∫ y, nonlocalKernel ε η (x - g₁ y) * u₀ y) -
          (∫ y, nonlocalKernel ε η (x - g₂ y) * u₀ y)| ≤
          (4 * kernelBound η / (c * ε)) * Δ := by
    intro g₁ g₂ c K₁ hc hg₁_lip hg₁_exp hg₂_strict hg₂_cont Δ hΔ hdist x
    have hg₁_strict : StrictMono g₁ := fun y₁ y₂ hlt ↦ by
      have h := hg₁_exp y₁ y₂ hlt.le
      have hpos : 0 < c * (y₂ - y₁) := mul_pos hc (sub_pos.mpr hlt)
      linarith
    obtain ⟨hint1, _, _⟩ := hη.integral_nonlocalKernel_comp_bounds_of_expanding hε hc hg₁_lip
      hg₁_exp hu₀_meas hu₀_bd x
    obtain ⟨habs_int, habs_le⟩ := hη.integral_abs_nonlocalKernel_comp_sub_le_of_expanding hε hc
      hg₁_lip hg₁_exp hg₂_strict hg₂_cont x hΔ hdist
    have hdiff_meas : AEStronglyMeasurable
        (fun y : ℝ ↦ (nonlocalKernel ε η (x - g₁ y) - nonlocalKernel ε η (x - g₂ y)) * u₀ y)
        volume := by
      have hk_ae :
          (fun y : ℝ ↦ nonlocalKernel ε η (x - g₁ y) - nonlocalKernel ε η (x - g₂ y)) =ᵐ[volume]
            (fun y : ℝ ↦ kernelMeasRep ε η (x - g₁ y) - kernelMeasRep ε η (x - g₂ y)) := by
        filter_upwards [ae_zero_compl_of_strictMono hg₁_strict x,
          ae_zero_compl_of_strictMono hg₂_strict x] with y hy₁ hy₂
        rw [hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hy₁)),
          hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hy₂))]
      have hm_rep : Measurable
          (fun y : ℝ ↦ kernelMeasRep ε η (x - g₁ y) - kernelMeasRep ε η (x - g₂ y)) :=
        ((hη.measurable_kernelMeasRep ε).comp
          (measurable_const.sub hg₁_lip.continuous.measurable)).sub
          ((hη.measurable_kernelMeasRep ε).comp (measurable_const.sub hg₂_cont.measurable))
      exact (hm_rep.aestronglyMeasurable.congr hk_ae.symm).mul hu₀_meas
    have hdiff_int : Integrable
        (fun y : ℝ ↦ (nonlocalKernel ε η (x - g₁ y) - nonlocalKernel ε η (x - g₂ y)) * u₀ y)
        volume := by
      refine habs_int.mono' hdiff_meas ?_
      filter_upwards [hu₀_bd] with y hy
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hy.2
    have hint2 : Integrable (fun y : ℝ ↦ nonlocalKernel ε η (x - g₂ y) * u₀ y) volume := by
      have heq : (fun y : ℝ ↦ nonlocalKernel ε η (x - g₂ y) * u₀ y) =
          fun y ↦ nonlocalKernel ε η (x - g₁ y) * u₀ y -
            (nonlocalKernel ε η (x - g₁ y) - nonlocalKernel ε η (x - g₂ y)) * u₀ y := by
        ext y; ring
      rw [heq]
      exact hint1.sub hdiff_int
    rw [← integral_sub hint1 hint2]
    have hsub_eq : (fun y : ℝ ↦ nonlocalKernel ε η (x - g₁ y) * u₀ y -
          nonlocalKernel ε η (x - g₂ y) * u₀ y) =
        fun y : ℝ ↦ (nonlocalKernel ε η (x - g₁ y) - nonlocalKernel ε η (x - g₂ y)) * u₀ y := by
      ext y; ring
    rw [hsub_eq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae hdiff_int.norm habs_int ?_).trans habs_le
    filter_upwards [hu₀_bd] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hy.2
  refine ⟨fun {g c K} hc hg_lip hg_exp x₁ x₂ ↦ ?_, hdiff_bound⟩
  have hg_strict : StrictMono g := fun y₁ y₂ hlt ↦ by
    have h := hg_exp y₁ y₂ hlt.le
    have hpos : 0 < c * (y₂ - y₁) := mul_pos hc (sub_pos.mpr hlt)
    linarith
  have hg₂_strict : StrictMono (fun y : ℝ ↦ g y + (x₁ - x₂)) := fun _ _ hlt ↦ by
    linarith [hg_strict hlt]
  have hg₂_cont : Continuous (fun y : ℝ ↦ g y + (x₁ - x₂)) := hg_lip.continuous.add continuous_const
  have hres := hdiff_bound hc hg_lip hg_exp hg₂_strict hg₂_cont (abs_nonneg (x₁ - x₂))
    (fun y ↦ by simp) x₁
  simpa [sub_add_eq_sub_sub, sub_sub_cancel] using hres

end ExpandingPullback

end Papers.arxiv_2311_14528

