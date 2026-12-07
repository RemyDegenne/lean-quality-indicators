module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Minh, "Asymptotic Behavior of
   Individual Orbits of Discrete Systems", arXiv:0811.0544 (v1),
   https://arxiv.org/abs/0811.0544. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0811_0544.QuotientShift
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Complex.Laurent.Basic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.Laurent.Series

/-!
# Isolated Singularities of the Quotient Shift Resolvent

Local holomorphic extension, orbit spectrum `σ_M(x)`, Carleman `(w² + r²)` Cauchy estimates,
Lemma 2.2, and Lemma 2.3 for Nguyen Van Minh, *Asymptotic Behavior of Individual Orbits of
Discrete Systems* (`arXiv:0811.0544v1`), generalized cleanly over any `[ConditionH M]`.

## Main declarations

* `Papers.arxiv_0811_0544.IsRegularPoint`: `ξ₀ : ℂ` is a regular point of `λ ↦ R(λ, \bar S) q`
  if there exists a holomorphic function on an open neighborhood of `ξ₀` agreeing with
  `λ ↦ R(λ, \bar S) q` away from the unit circle `Γ`.
* `Papers.arxiv_0811_0544.orbitSpectrum`: the set `σ_M(x) ⊆ Γ` of non-regular (non-removable
  singular) points of `λ ↦ R(λ, \bar S) \bar x`, proved closed and contained in `Γ`.
* `Papers.arxiv_0811_0544.resolventExt`: the canonical analytic extension of `λ ↦ R(λ, \bar S) q`
  to `(orbitSpectrumQuot M q)ᶜ`, holomorphic on that open set and agreeing with the resolvent off
  `Γ`.
* `Papers.arxiv_0811_0544.TendstoRay`: the radial limit `\lim_{λ ↓ z} F(λ)` along `s • (z / ‖z‖)`
  with `s → ‖z‖⁺`.
* `Papers.arxiv_0811_0544.carleman_circleLaurentCoeff_bound`: Carleman `(w² + r²)` Cauchy estimate
  used in both Lemma 2.2 and Lemma 2.7(ii).
* `Papers.arxiv_0811_0544.isolated_singularity_pole_order_le_one`: **Lemma 2.2** — an isolated
  singularity `ξ₀ ∈ Γ` of `λ ↦ R(λ, \bar S) \bar x` is removable or a first-order pole.
* `Papers.arxiv_0811_0544.removable_singularity_of_tendstoRay`: **Lemma 2.3** — an isolated
  singularity `ξ₀ ∈ Γ` with `\lim_{λ ↓ ξ₀} (λ - ξ₀) R(λ, \bar S) \bar x = 0` is removable.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.1 (Lemma 2.2, Lemma 2.3, and Definition 2.4; lines 143–261), phrased uniformly for
  arbitrary `M` satisfying Condition H (Section 3, lines 598–611).
-/

public section

noncomputable section

open Filter Metric Set Topology Complex
open scoped ENNReal Topology Real

namespace Papers.arxiv_0811_0544

open scoped Papers.arxiv_0811_0544

section RegularPointsAndSpectrum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable (M : Submodule ℂ (lp (fun _ : ℕ ↦ X) ∞)) [hM : ConditionH M]

/-- A complex number `z₀` is a regular point of `λ ↦ R(λ, \bar S) q` if there exist an open
neighborhood `U` of `z₀` and a complex-analytic function `F : ℂ → ℓ^∞(ℕ, X) ⧸ M` on `U` agreeing
with `resolvent (shiftQuot M) · q` on `U \ Metric.sphere 0 1`. -/
def IsRegularPoint (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) (z₀ : ℂ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧
    ∃ F : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M),
      DifferentiableOn ℂ F U ∧
      ∀ z ∈ U \ Metric.sphere (0 : ℂ) 1, F z = resolvent (shiftQuot M) z q

omit [CompleteSpace X] in
theorem isRegularPoint_iff (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) (z₀ : ℂ) :
    IsRegularPoint M q z₀ ↔
      ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧
        ∃ F : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M),
          DifferentiableOn ℂ F U ∧
          ∀ z ∈ U \ Metric.sphere (0 : ℂ) 1, F z = resolvent (shiftQuot M) z q :=
  Iff.rfl

theorem isRegularPoint_of_norm_ne_one (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) {z₀ : ℂ}
    (hz : ‖z₀‖ ≠ 1) : IsRegularPoint M q z₀ := by
  refine ⟨(Metric.sphere (0 : ℂ) 1)ᶜ, isClosed_sphere.isOpen_compl, ?_,
    fun z ↦ resolvent (shiftQuot M) z q, ?_, fun z _ ↦ rfl⟩
  · simpa [Metric.mem_sphere, dist_zero_right] using hz
  · rw [← Complex.analyticOnNhd_iff_differentiableOn isClosed_sphere.isOpen_compl]
    exact (analyticOnNhd_resolvent_apply (shiftQuot M) q).mono <| by
      intro z hz'
      rcases lt_or_gt_of_ne (by simpa [Metric.mem_sphere, dist_zero_right] using hz') with
        hlt | hgt
      · exact (mem_resolventSet_shiftQuot_of_lt_one M hlt).1
      · exact (mem_resolventSet_shiftQuot_of_one_lt M hgt).1

/-- The singular set (orbit spectrum relative to `M`) of a quotient class `q : ℓ^∞(ℕ, X) ⧸ M`. -/
def orbitSpectrumQuot (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) : Set ℂ :=
  {z : ℂ | ¬ IsRegularPoint M q z}

/-- The `M`-spectrum `σ_M(x)` of a bounded sequence `x ∈ ℓ^∞(ℕ, X)` (Definition 2.4). -/
def orbitSpectrum (x : lp (fun _ : ℕ ↦ X) ∞) : Set ℂ :=
  orbitSpectrumQuot M (Submodule.Quotient.mk x)

omit [CompleteSpace X] in
@[simp]
theorem mem_orbitSpectrumQuot_iff {q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M} {z : ℂ} :
    z ∈ orbitSpectrumQuot M q ↔ ¬ IsRegularPoint M q z :=
  Iff.rfl

omit [CompleteSpace X] in
@[simp]
theorem mem_orbitSpectrum_iff {x : lp (fun _ : ℕ ↦ X) ∞} {z : ℂ} :
    z ∈ orbitSpectrum M x ↔ z ∈ orbitSpectrumQuot M (Submodule.Quotient.mk x) :=
  Iff.rfl

theorem orbitSpectrumQuot_subset_sphere (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :
    orbitSpectrumQuot M q ⊆ Metric.sphere (0 : ℂ) 1 := by
  intro z hz
  by_contra hnot
  have hne : ‖z‖ ≠ 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hnot
  exact hz (isRegularPoint_of_norm_ne_one M q hne)

theorem orbitSpectrum_subset_sphere (x : lp (fun _ : ℕ ↦ X) ∞) :
    orbitSpectrum M x ⊆ Metric.sphere (0 : ℂ) 1 :=
  orbitSpectrumQuot_subset_sphere M _

omit [CompleteSpace X] in
theorem isOpen_compl_orbitSpectrumQuot (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :
    IsOpen (orbitSpectrumQuot M q)ᶜ := by
  rw [isOpen_iff_forall_mem_open]
  intro z₀ hz₀
  have hreg : IsRegularPoint M q z₀ := by
    simpa only [Set.mem_compl_iff, mem_orbitSpectrumQuot_iff, not_not] using hz₀
  obtain ⟨U, hUopen, hz₀U, F, hFd, hFeq⟩ := hreg
  refine ⟨U, fun z hz ↦ ?_, hUopen, hz₀U⟩
  simp only [Set.mem_compl_iff, mem_orbitSpectrumQuot_iff, not_not]
  exact ⟨U, hUopen, hz, F, hFd, hFeq⟩

omit [CompleteSpace X] in
theorem isClosed_orbitSpectrumQuot (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :
    IsClosed (orbitSpectrumQuot M q) :=
  isOpen_compl_iff.mp (isOpen_compl_orbitSpectrumQuot M q)

omit [CompleteSpace X] in
theorem isClosed_orbitSpectrum (x : lp (fun _ : ℕ ↦ X) ∞) :
    IsClosed (orbitSpectrum M x) :=
  isClosed_orbitSpectrumQuot M _

theorem isCompact_orbitSpectrumQuot (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :
    IsCompact (orbitSpectrumQuot M q) :=
  (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset (isClosed_orbitSpectrumQuot M q)
    (orbitSpectrumQuot_subset_sphere M q)

/-- Canonical local holomorphic witness at a regular point `z`. -/
private def localExt (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) (z : ℂ) :
    ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) := by
  classical
  exact if h : IsRegularPoint M q z then h.choose_spec.2.2.choose else fun _ ↦ 0

omit [CompleteSpace X] in
private lemma localExt_spec (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) {z : ℂ}
    (hz : IsRegularPoint M q z) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      DifferentiableOn ℂ (localExt M q z) U ∧
      ∀ w ∈ U \ Metric.sphere (0 : ℂ) 1,
        localExt M q z w = resolvent (shiftQuot M) w q := by
  have heq : localExt M q z = hz.choose_spec.2.2.choose := by
    unfold localExt
    split_ifs
    rfl
  refine ⟨hz.choose, hz.choose_spec.1, hz.choose_spec.2.1, ?_, ?_⟩
  · rw [heq]
    exact hz.choose_spec.2.2.choose_spec.1
  · intro w hw
    rw [heq]
    exact hz.choose_spec.2.2.choose_spec.2 w hw

/-- The canonical global holomorphic extension of `λ ↦ R(λ, \bar S) q` on the complement of
`orbitSpectrumQuot M q` in `ℂ`. -/
def resolventExt (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) (z : ℂ) :
    lp (fun _ : ℕ ↦ X) ∞ ⧸ M :=
  localExt M q z z

theorem resolventExt_eq_of_norm_ne_one (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) {z : ℂ}
    (hz : ‖z‖ ≠ 1) :
    resolventExt M q z = resolvent (shiftQuot M) z q := by
  have hreg := isRegularPoint_of_norm_ne_one M q hz
  obtain ⟨U, _, hzU, _, hFeq⟩ := localExt_spec M q hreg
  refine hFeq z ⟨hzU, ?_⟩
  simpa [Metric.mem_sphere, dist_zero_right] using hz

private lemma resolventExt_eventuallyEq_localExt (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) {z₀ : ℂ}
    (hz₀ : z₀ ∉ orbitSpectrumQuot M q) :
    resolventExt M q =ᶠ[𝓝 z₀] localExt M q z₀ := by
  have hreg : IsRegularPoint M q z₀ :=
    not_not.mp ((mem_orbitSpectrumQuot_iff M).not.mp hz₀)
  obtain ⟨U, hUopen, hz₀U, Fdiff, hFeq⟩ := localExt_spec M q hreg
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hUopen z₀ hz₀U
  filter_upwards [Metric.ball_mem_nhds z₀ hrpos] with z hz
  have hzU : z ∈ U := hrsub hz
  have hzreg : IsRegularPoint M q z := ⟨U, hUopen, hzU, localExt M q z₀, Fdiff, hFeq⟩
  obtain ⟨V, hVopen, hzV, Gdiff, hGeq⟩ := localExt_spec M q hzreg
  obtain ⟨δ, hδpos, hδV⟩ := Metric.isOpen_iff.mp hVopen z hzV
  obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp hUopen z hzU
  let η : ℝ := min δ ε
  have hηpos : 0 < η := lt_min hδpos hεpos
  have hballU : Metric.ball z η ⊆ U :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hεball
  have hballV : Metric.ball z η ⊆ V :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hδV
  have hF_an : AnalyticOnNhd ℂ (localExt M q z₀) (Metric.ball z η) :=
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr (Fdiff.mono hballU)
  have hG_an : AnalyticOnNhd ℂ (localExt M q z) (Metric.ball z η) :=
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr (Gdiff.mono hballV)
  have hconn : IsPreconnected (Metric.ball z η) := (convex_ball z η).isPreconnected
  have hfreq : ∃ᶠ w in 𝓝[≠] z, localExt M q z w = localExt M q z₀ w := by
    by_cases h1 : ‖z‖ = 1
    · rw [Filter.frequently_iff]
      intro s hs
      rw [mem_nhdsWithin] at hs
      obtain ⟨t, htopen, hzt, hts⟩ := hs
      obtain ⟨ρ, hρpos, hρball⟩ := Metric.isOpen_iff.mp htopen z hzt
      let ρ' := min ρ η
      have hρ'pos : 0 < ρ' := lt_min hρpos hηpos
      have hz0 : z ≠ 0 := by
        intro hz0
        rw [hz0, norm_zero] at h1
        norm_num at h1
      let w : ℂ := ((1 + ρ' / 2 : ℝ) : ℂ) * z
      have hdist : dist w z = ρ' / 2 := by
        rw [dist_eq_norm, show w - z = (((ρ' / 2 : ℝ) : ℂ) * z) by dsimp [w]; push_cast; ring,
          norm_mul, Complex.norm_real, h1, mul_one, Real.norm_of_nonneg (by positivity)]
      have hwne : w ≠ z := by
        rw [← dist_pos, hdist]
        positivity
      have hwball_t : w ∈ t := hρball <| by
        rw [Metric.mem_ball, hdist]
        linarith [min_le_left ρ η]
      have hwball_η : w ∈ Metric.ball z η := by
        rw [Metric.mem_ball, hdist]
        linarith [min_le_right ρ η]
      have hw_norm : ‖w‖ ≠ 1 := by
        dsimp [w]
        rw [norm_mul, Complex.norm_real, h1, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith
      have hwsphere : w ∉ Metric.sphere (0 : ℂ) 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hw_norm
      refine ⟨w, hts ⟨hwball_t, hwne⟩, ?_⟩
      rw [hGeq w ⟨hballV hwball_η, hwsphere⟩, hFeq w ⟨hballU hwball_η, hwsphere⟩]
    · have hopen_comp : IsOpen ((Metric.sphere (0 : ℂ) 1)ᶜ ∩ Metric.ball z η) :=
        isClosed_sphere.isOpen_compl.inter Metric.isOpen_ball
      have hmem : z ∈ (Metric.sphere (0 : ℂ) 1)ᶜ ∩ Metric.ball z η :=
        ⟨by simpa [Metric.mem_sphere, dist_zero_right] using h1, Metric.mem_ball_self hηpos⟩
      refine Filter.Eventually.frequently ?_
      filter_upwards [nhdsWithin_le_nhds (hopen_comp.mem_nhds hmem)] with w hw
      rw [hGeq w ⟨hballV hw.2, hw.1⟩, hFeq w ⟨hballU hw.2, hw.1⟩]
  exact hG_an.eqOn_of_preconnected_of_frequently_eq hF_an hconn (Metric.mem_ball_self hηpos) hfreq
    (Metric.mem_ball_self hηpos)

theorem differentiableOn_resolventExt (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :
    DifferentiableOn ℂ (resolventExt M q) (orbitSpectrumQuot M q)ᶜ := by
  intro z₀ hz₀
  have hev := resolventExt_eventuallyEq_localExt M q hz₀
  have hreg : IsRegularPoint M q z₀ :=
    not_not.mp ((mem_orbitSpectrumQuot_iff M).not.mp hz₀)
  obtain ⟨U, hUopen, hz₀U, Fdiff, _⟩ := localExt_spec M q hreg
  have hdif_loc : DifferentiableAt ℂ (localExt M q z₀) z₀ :=
    Fdiff.differentiableAt (hUopen.mem_nhds hz₀U)
  exact (hdif_loc.congr_of_eventuallyEq hev).differentiableWithinAt

theorem analyticOnNhd_resolventExt (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :
    AnalyticOnNhd ℂ (resolventExt M q) (orbitSpectrumQuot M q)ᶜ :=
  (Complex.analyticOnNhd_iff_differentiableOn (isOpen_compl_orbitSpectrumQuot M q)).mpr
    (differentiableOn_resolventExt M q)

theorem resolventExt_eq_of_isRegularPoint (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) {z : ℂ}
    {U : Set ℂ} (hUopen : IsOpen U) (hUconn : IsPreconnected U) (hz : z ∈ U)
    {F : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M)} (hFd : DifferentiableOn ℂ F U)
    (hFeq : ∀ w ∈ U \ Metric.sphere (0 : ℂ) 1, F w = resolvent (shiftQuot M) w q) :
    resolventExt M q z = F z := by
  have hUsub : U ⊆ (orbitSpectrumQuot M q)ᶜ := by
    intro w hw
    simp only [Set.mem_compl_iff, mem_orbitSpectrumQuot_iff, not_not]
    exact ⟨U, hUopen, hw, F, hFd, hFeq⟩
  have hR_an : AnalyticOnNhd ℂ (resolventExt M q) U :=
    (analyticOnNhd_resolventExt M q).mono hUsub
  have hF_an : AnalyticOnNhd ℂ F U :=
    (Complex.analyticOnNhd_iff_differentiableOn hUopen).mpr hFd
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUopen z hz
  have hfreq : ∃ᶠ w in 𝓝[≠] z, resolventExt M q w = F w := by
    by_cases h1 : ‖z‖ = 1
    · rw [Filter.frequently_iff]
      intro s hs
      rw [mem_nhdsWithin] at hs
      obtain ⟨t, htopen, hzt, hts⟩ := hs
      obtain ⟨ρ, hρpos, hρball⟩ := Metric.isOpen_iff.mp htopen z hzt
      let ρ' := min ρ r
      have hρ'pos : 0 < ρ' := lt_min hρpos hrpos
      have hz0 : z ≠ 0 := by
        intro hz0
        rw [hz0, norm_zero] at h1
        norm_num at h1
      let w : ℂ := ((1 + ρ' / 2 : ℝ) : ℂ) * z
      have hdist : dist w z = ρ' / 2 := by
        rw [dist_eq_norm, show w - z = (((ρ' / 2 : ℝ) : ℂ) * z) by dsimp [w]; push_cast; ring,
          norm_mul, Complex.norm_real, h1, mul_one, Real.norm_of_nonneg (by positivity)]
      have hwne : w ≠ z := by
        rw [← dist_pos, hdist]
        positivity
      have hw_norm : ‖w‖ ≠ 1 := by
        dsimp [w]
        rw [norm_mul, Complex.norm_real, h1, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith
      have hwsphere : w ∉ Metric.sphere (0 : ℂ) 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hw_norm
      have hwU : w ∈ U := hrball <| by
        rw [Metric.mem_ball, hdist]
        linarith [min_le_right ρ r]
      have hwt : w ∈ t := hρball <| by
        rw [Metric.mem_ball, hdist]
        linarith [min_le_left ρ r]
      refine ⟨w, hts ⟨hwt, hwne⟩, ?_⟩
      rw [resolventExt_eq_of_norm_ne_one M q hw_norm, hFeq w ⟨hwU, hwsphere⟩]
    · have hopen_comp : IsOpen ((Metric.sphere (0 : ℂ) 1)ᶜ ∩ U) :=
        isClosed_sphere.isOpen_compl.inter hUopen
      have hmem : z ∈ (Metric.sphere (0 : ℂ) 1)ᶜ ∩ U :=
        ⟨by simpa [Metric.mem_sphere, dist_zero_right] using h1, hz⟩
      refine Filter.Eventually.frequently ?_
      filter_upwards [nhdsWithin_le_nhds (hopen_comp.mem_nhds hmem)] with w hw
      have hwn : ‖w‖ ≠ 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw.1
      rw [resolventExt_eq_of_norm_ne_one M q hwn, hFeq w ⟨hw.2, hw.1⟩]
  exact hR_an.eqOn_of_preconnected_of_frequently_eq hF_an hUconn hz hfreq hz

/-- If `ξ₀ ∈ Γ` is an isolated point of `orbitSpectrumQuot M q`, i.e., there exists `ρ > 0`
such that `ball ξ₀ ρ \ {ξ₀} ⊆ (orbitSpectrumQuot M q)ᶜ`, then `resolventExt M q` is
differentiable on `ball ξ₀ ρ \ {ξ₀}`. -/
def IsIsolatedPointInSpectrum (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) (ξ₀ : ℂ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ (Metric.ball ξ₀ ρ \ {ξ₀}) ⊆ (orbitSpectrumQuot M q)ᶜ

omit [CompleteSpace X] in
theorem isIsolatedPointInSpectrum_of_singleton_mem {q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M} {ξ₀ : ℂ}
    (hsub : orbitSpectrumQuot M q ⊆ {ξ₀}) :
    IsIsolatedPointInSpectrum M q ξ₀ := by
  refine ⟨1, zero_lt_one, fun z hz hzx ↦ ?_⟩
  exact hz.2 (hsub hzx)

/-- The radial ray limit `\lim_{λ ↓ z} F(λ) := \lim_{s ↓ |z|} F((s / |z|) • z)` for `z ≠ 0`. -/
def TendstoRay {E : Type*} [TopologicalSpace E] (F : ℂ → E) (z : ℂ) (l : E) : Prop :=
  Tendsto (fun s : ℝ ↦ F ((s / ‖z‖) • z)) (𝓝[>] ‖z‖) (𝓝 l)

theorem tendstoRay_iff {E : Type*} [TopologicalSpace E] (F : ℂ → E) (z : ℂ) (l : E) :
    TendstoRay F z l ↔ Tendsto (fun s : ℝ ↦ F ((s / ‖z‖) • z)) (𝓝[>] ‖z‖) (𝓝 l) :=
  Iff.rfl

private theorem tendsto_rayMap_nhdsNE {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun s : ℝ ↦ (s / ‖z‖) • z) (𝓝[>] ‖z‖) (𝓝[≠] z) := by
  rw [tendsto_nhdsWithin_iff]
  have hnorm0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun s : ℝ ↦ ((s / ‖z‖ : ℝ) : ℂ) * z) :=
      (Complex.continuous_ofReal.comp (continuous_id.div_const ‖z‖)).mul continuous_const
    have hval : ((‖z‖ / ‖z‖ : ℝ) : ℂ) * z = z := by
      rw [div_self hnorm0, Complex.ofReal_one, one_mul]
    have ht : Tendsto (fun s : ℝ ↦ ((s / ‖z‖ : ℝ) : ℂ) * z) (𝓝[>] ‖z‖)
        (𝓝 (((‖z‖ / ‖z‖ : ℝ) : ℂ) * z)) :=
      (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    rw [hval] at ht
    simpa only [real_smul] using ht
  · filter_upwards [self_mem_nhdsWithin] with s hs
    intro heq
    have hnorm := congrArg norm heq
    rw [real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg] at hnorm
    · have : s = ‖z‖ := by
        rw [div_mul_cancel₀ _ hnorm0] at hnorm
        exact hnorm
      exact hs.ne' this
    · exact div_nonneg (le_trans (norm_nonneg z) hs.le) (norm_nonneg z)

theorem tendstoRay_of_tendsto_nhdsNE {E : Type*} [TopologicalSpace E] {F : ℂ → E} {z : ℂ}
    (hz : z ≠ 0) {l : E} (hlim : Tendsto F (𝓝[≠] z) (𝓝 l)) :
    TendstoRay F z l :=
  hlim.comp (tendsto_rayMap_nhdsNE hz)

theorem tendstoRay_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {z₀ : ℂ} {l : E} (h : TendstoRay F z₀ l) (c : ℂ) :
    TendstoRay (fun z ↦ c • F z) z₀ (c • l) :=
  (tendsto_const_nhds.smul h)

end RegularPointsAndSpectrum

section CarlemanCauchyEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Carleman `(w² + r²)` Laurent coefficient bound on a circle `sphere 0 r`: if `f : ℂ → E` is
holomorphic on an open annulus `eball 0 R \ closedBall 0 r₀` and satisfies
`‖f w‖ ≤ C / |w.re|` whenever `w ∈ sphere 0 r` and `w.re ≠ 0` (for `r₀ < r < R`), then
`‖r^2 • circleLaurentCoeff f 0 r (-(n + 1)) + circleLaurentCoeff f 0 r (-(n + 3))‖`
is bounded by `4 * C * r ^ (n + 2)` for every `n : ℤ`.

Note the paper's proof writes `|z^n (1 + z^2 / r^2)| = 2 * r^(n - 1) * |Re z|` on `|z| = r`, which
works directly as `‖w^n * (1 + w^2 / r^2) • f w‖ ≤ 2 * C * r^(n - 1)` when `w.re ≠ 0`, and
extends to the full circle `sphere 0 r` by continuity (since `{w ∈ sphere 0 r | w.re ≠ 0}` is
dense in `sphere 0 r`). -/
theorem carleman_circleLaurentCoeff_bound {f : ℂ → E} {r₀ r C : ℝ} {R : ℝ≥0∞}
    (hr₀ : 0 ≤ r₀) (hr₀r : r₀ < r) (hrR : ENNReal.ofReal r < R) (hC : 0 ≤ C)
    (hf : DifferentiableOn ℂ f (Metric.eball 0 R \ Metric.closedBall 0 r₀))
    (hbound : ∀ w ∈ Metric.sphere (0 : ℂ) r, w.re ≠ 0 → ‖f w‖ ≤ C / |w.re|) (n : ℤ) :
    ‖(r ^ 2 : ℂ) • TauCeti.circleLaurentCoeff f 0 r (-(n + 1)) +
        TauCeti.circleLaurentCoeff f 0 r (-(n + 3))‖ ≤
      4 * C * r ^ (n + 2) := by
  have hrpos : 0 < r := hr₀.trans_lt hr₀r
  have hrne : r ≠ 0 := hrpos.ne'
  have hsph_sub : Metric.sphere (0 : ℂ) r ⊆ Metric.eball 0 R \ Metric.closedBall 0 r₀ := by
    intro w hw
    have hwnorm : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_eball, edist_dist, dist_zero_right, hwnorm]
      exact hrR
    · simpa [Metric.mem_closedBall, dist_zero_right, hwnorm] using hr₀r
  have hcont_f : ContinuousOn f (Metric.sphere (0 : ℂ) r) :=
    hf.continuousOn.mono hsph_sub
  have hint_f : CircleIntegrable f 0 r := hcont_f.circleIntegrable hrpos.le
  have h0_notMem : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) |r| := by
    simp [abs_of_pos hrpos, hrne.symm]
  have hint_n : CircleIntegrable (fun w ↦ w ^ n • f w) 0 r := by
    simpa [sub_zero] using hint_f.sub_zpow_smul n h0_notMem
  have hint_n2 : CircleIntegrable (fun w ↦ ((r : ℂ) ^ 2)⁻¹ • (w ^ (n + 2) • f w)) 0 r := by
    refine CircleIntegrable.const_smul ?_
    simpa [sub_zero] using hint_f.sub_zpow_smul (n + 2) h0_notMem
  have hcoeff1 : TauCeti.circleLaurentCoeff f 0 r (-(n + 1)) =
      (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, r), w ^ n • f w := by
    rw [TauCeti.circleLaurentCoeff_def]
    have hexp : -(-(n + 1)) - 1 = n := by ring
    simp only [sub_zero, hexp]
  have hcoeff2 : TauCeti.circleLaurentCoeff f 0 r (-(n + 3)) =
      (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, r), w ^ (n + 2) • f w := by
    rw [TauCeti.circleLaurentCoeff_def]
    have hexp : -(-(n + 3)) - 1 = n + 2 := by ring
    simp only [sub_zero, hexp]
  let G : ℂ → E := fun w ↦ (w ^ n * (1 + w ^ 2 / (r : ℂ) ^ 2)) • f w
  have hG_bound : ∀ w ∈ Metric.sphere (0 : ℂ) r, ‖G w‖ ≤ 2 * C * r ^ (n - 1) := by
    intro w hw
    have hwnorm : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hwnorm
      exact hrne hwnorm.symm
    have hw_sq : w * starRingEnd ℂ w = (r : ℂ) ^ 2 := by
      rw [Complex.mul_conj', hwnorm]
    have hfactor : w ^ n * (1 + w ^ 2 / (r : ℂ) ^ 2) =
        w ^ (n + 1) * (2 * (w.re : ℂ) / (r : ℂ) ^ 2) := by
      have hrC0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrne
      have hre : 2 * (w.re : ℂ) = w + starRingEnd ℂ w := by
        simpa [two_mul] using (Complex.add_conj w).symm
      calc
        w ^ n * (1 + w ^ 2 / (r : ℂ) ^ 2)
          = w ^ (n + 1) * (w⁻¹ + w / (r : ℂ) ^ 2) := by
              rw [zpow_add₀ hw0 n 1, zpow_one, mul_assoc]
              congr 1
              rw [mul_add, mul_inv_cancel₀ hw0]
              congr 1
              rw [sq, mul_div_assoc']
        _ = w ^ (n + 1) * ((w + starRingEnd ℂ w) / (r : ℂ) ^ 2) := by
              congr 1
              have hinv : w⁻¹ = starRingEnd ℂ w / (r : ℂ) ^ 2 := by
                rw [eq_div_iff (pow_ne_zero 2 hrC0), ← hw_sq, inv_mul_cancel_left₀ hw0]
              rw [hinv, ← add_div, add_comm]
        _ = w ^ (n + 1) * (2 * (w.re : ℂ) / (r : ℂ) ^ 2) := by rw [← hre]
    have hnorm_fac : ‖w ^ n * (1 + w ^ 2 / (r : ℂ) ^ 2)‖ = 2 * r ^ (n - 1) * |w.re| := by
      rw [hfactor, norm_mul, norm_zpow, hwnorm, norm_div, norm_mul, Complex.norm_two,
        Complex.norm_real, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        Real.norm_eq_abs]
      have hzpow : r ^ (n + 1) = r ^ (n - 1) * r ^ (2 : ℤ) := by
        rw [← zpow_add₀ hrne]
        congr 1
        ring
      rw [hzpow, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hrne
      field_simp [hr2]
    have hnorm_G : ‖G w‖ = 2 * r ^ (n - 1) * (|w.re| * ‖f w‖) := by
      change ‖(w ^ n * (1 + w ^ 2 / (r : ℂ) ^ 2)) • f w‖ = _
      rw [norm_smul, hnorm_fac, mul_assoc]
    by_cases hre0 : w.re = 0
    · rw [hnorm_G, hre0, abs_zero, zero_mul, mul_zero]
      exact mul_nonneg (mul_nonneg zero_le_two hC) (zpow_nonneg hrpos.le _)
    · rw [hnorm_G]
      have hre_pos : 0 < |w.re| := abs_pos.mpr hre0
      have hfw : |w.re| * ‖f w‖ ≤ C := by
        calc
          |w.re| * ‖f w‖ ≤ |w.re| * (C / |w.re|) :=
            mul_le_mul_of_nonneg_left (hbound w hw hre0) hre_pos.le
          _ = C := mul_div_cancel₀ _ hre_pos.ne'
      calc
        2 * r ^ (n - 1) * (|w.re| * ‖f w‖)
          ≤ 2 * r ^ (n - 1) * C :=
            mul_le_mul_of_nonneg_left hfw (mul_nonneg zero_le_two (zpow_nonneg hrpos.le _))
        _ = 2 * C * r ^ (n - 1) := by ring
  have hsum_eq :
      TauCeti.circleLaurentCoeff f 0 r (-(n + 1)) +
          ((r : ℂ) ^ 2)⁻¹ • TauCeti.circleLaurentCoeff f 0 r (-(n + 3)) =
        (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, r), G w := by
    rw [hcoeff1, hcoeff2, smul_comm ((r : ℂ) ^ 2)⁻¹ (2 * π * I : ℂ)⁻¹,
      ← smul_add, ← circleIntegral.integral_smul,
      ← circleIntegral.integral_add hint_n hint_n2]
    congr 1
    refine circleIntegral.integral_congr hrpos.le fun w hw ↦ ?_
    change w ^ n • f w + ((r : ℂ) ^ 2)⁻¹ • (w ^ (n + 2) • f w) =
      (w ^ n * (1 + w ^ 2 / (r : ℂ) ^ 2)) • f w
    have hw0 : w ≠ 0 := by
      have hwnorm : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      intro h0
      rw [h0, norm_zero] at hwnorm
      exact hrne hwnorm.symm
    rw [smul_smul, ← add_smul]
    congr 1
    rw [zpow_add₀ hw0 n 2, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    ring
  have hbound_div :
      ‖TauCeti.circleLaurentCoeff f 0 r (-(n + 1)) +
          ((r : ℂ) ^ 2)⁻¹ • TauCeti.circleLaurentCoeff f 0 r (-(n + 3))‖ ≤
        2 * C * r ^ n := by
    rw [hsum_eq]
    have hci := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hrpos.le hG_bound
    refine hci.trans_eq ?_
    have hzpow : r * r ^ (n - 1) = r ^ n := by
      calc
        r * r ^ (n - 1) = r ^ (1 : ℤ) * r ^ (n - 1) := by rw [zpow_one]
        _ = r ^ (1 + (n - 1)) := (zpow_add₀ hrne 1 (n - 1)).symm
        _ = r ^ n := by ring_nf
    calc
      r * (2 * C * r ^ (n - 1)) = 2 * C * (r * r ^ (n - 1)) := by ring
      _ = 2 * C * r ^ n := by rw [hzpow]
  have hmul :
      (r ^ 2 : ℂ) • TauCeti.circleLaurentCoeff f 0 r (-(n + 1)) +
          TauCeti.circleLaurentCoeff f 0 r (-(n + 3)) =
        (r ^ 2 : ℂ) • (TauCeti.circleLaurentCoeff f 0 r (-(n + 1)) +
          ((r : ℂ) ^ 2)⁻¹ • TauCeti.circleLaurentCoeff f 0 r (-(n + 3))) := by
    have hrC2 : (r ^ 2 : ℂ) ≠ 0 := by norm_cast; exact pow_ne_zero 2 hrne
    rw [smul_add, smul_smul, mul_inv_cancel₀ hrC2, one_smul]
  rw [hmul, norm_smul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
  calc
    r ^ 2 * ‖TauCeti.circleLaurentCoeff f 0 r (-(n + 1)) +
        ((r : ℂ) ^ 2)⁻¹ • TauCeti.circleLaurentCoeff f 0 r (-(n + 3))‖
      ≤ r ^ 2 * (2 * C * r ^ n) := mul_le_mul_of_nonneg_left hbound_div (sq_nonneg r)
    _ = 2 * C * r ^ (n + 2) := by
      have hzpow : r ^ (2 : ℤ) * r ^ n = r ^ (n + 2) := by
        rw [← zpow_add₀ hrne]
        congr 1
        ring
      rw [show r ^ (2 : ℕ) = r ^ (2 : ℤ) by norm_cast]
      calc
        r ^ (2 : ℤ) * (2 * C * r ^ n) = 2 * C * (r ^ (2 : ℤ) * r ^ n) := by ring
        _ = 2 * C * r ^ (n + 2) := by rw [hzpow]
    _ ≤ 4 * C * r ^ (n + 2) := by
      have h4 : 2 * C ≤ 4 * C := by linarith
      exact mul_le_mul_of_nonneg_right h4 (zpow_nonneg hrpos.le _)

/-- General Carleman consequence: if `f : ℂ → E` is holomorphic on `eball 0 (ofReal δ₀) \ {0}`
and satisfies `‖f w‖ ≤ C / |w.re|` on circles `‖w‖ = r` (`0 < r < δ₀`, `w.re ≠ 0`), then all
Laurent coefficients `circleLaurentCoeff f 0 r₀ (-k)` for `k ≥ 2` vanish. -/
theorem carleman_neg_coeff_eq_zero {f : ℂ → E} {δ₀ C r₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hC : 0 ≤ C) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < δ₀)
    (hf : DifferentiableOn ℂ f (Metric.eball 0 (ENNReal.ofReal δ₀) \ Metric.closedBall 0 0))
    (hbound : ∀ r : ℝ, 0 < r → r < δ₀ →
      ∀ w ∈ Metric.sphere (0 : ℂ) r, w.re ≠ 0 → ‖f w‖ ≤ C / |w.re|) :
    ∀ k : ℕ, 2 ≤ k → TauCeti.circleLaurentCoeff f 0 r₀ (-(k : ℤ)) = 0 := by
  have hlaurent :
      TauCeti.HasLaurentSeriesOnAnnulus f (TauCeti.circleLaurentCoeff f 0 r₀) 0 0
        (ENNReal.ofReal δ₀) :=
    hf.hasLaurentSeriesOnAnnulus le_rfl hr₀_pos ((ENNReal.ofReal_lt_ofReal_iff hδ₀).mpr hr₀_lt)
  set a : ℤ → E := TauCeti.circleLaurentCoeff f 0 r₀
  intro k hk
  let m : ℕ := k - 2
  have hkm : (k : ℤ) = (m : ℤ) + 2 := by omega
  rw [hkm]
  have hn_eq : -((m : ℤ) + 2) = -(((m : ℤ) - 1) + 3) := by ring
  rw [hn_eq]
  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hC_pos : 0 < 4 * C + 1 := by positivity
  let r : ℝ := min (r₀ / 2) (min (ε / (2 * (‖a (-((m : ℤ)))‖ + 1)))
    (min 1 (ε / (2 * (4 * C + 1)))))
  have hr_pos : 0 < r := by
    have ha_pos : 0 < ‖a (-((m : ℤ)))‖ + 1 := by positivity
    positivity
  have hr_lt_δ : r < δ₀ := by
    calc
      r ≤ r₀ / 2 := min_le_left _ _
      _ < r₀ := half_lt_self hr₀_pos
      _ < δ₀ := hr₀_lt
  have hr_le_one : r ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcarleman :=
    carleman_circleLaurentCoeff_bound le_rfl hr_pos ((ENNReal.ofReal_lt_ofReal_iff hδ₀).mpr hr_lt_δ)
      hC hf (hbound r hr_pos hr_lt_δ) ((m : ℤ) - 1)
  have hcoeff_r1 : TauCeti.circleLaurentCoeff f 0 r (-(((m : ℤ) - 1) + 1)) = a (-(m : ℤ)) := by
    have h1 : -(((m : ℤ) - 1) + 1) = -(m : ℤ) := by ring
    rw [h1]
    exact hlaurent.circleLaurentCoeff_eq hr_pos
      ((ENNReal.ofReal_lt_ofReal_iff hδ₀).mpr hr_lt_δ) _
  have hcoeff_r3 : TauCeti.circleLaurentCoeff f 0 r (-(((m : ℤ) - 1) + 3)) =
      a (-(((m : ℤ) - 1) + 3)) :=
    hlaurent.circleLaurentCoeff_eq hr_pos
      ((ENNReal.ofReal_lt_ofReal_iff hδ₀).mpr hr_lt_δ) _
  rw [hcoeff_r1, hcoeff_r3] at hcarleman
  have hr_sq_bound : ‖(r ^ 2 : ℂ) • a (-(m : ℤ))‖ ≤ ε / 2 := by
    rw [norm_smul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hr_le_a : r ≤ ε / (2 * (‖a (-(m : ℤ))‖ + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hr2_le : r ^ 2 ≤ r := by nlinarith
    calc
      r ^ 2 * ‖a (-(m : ℤ))‖ ≤ r * (‖a (-(m : ℤ))‖ + 1) := by
        have h1 : r ^ 2 * ‖a (-(m : ℤ))‖ ≤ r * ‖a (-(m : ℤ))‖ :=
          mul_le_mul_of_nonneg_right hr2_le (norm_nonneg _)
        have h2 : r * ‖a (-(m : ℤ))‖ ≤ r * (‖a (-(m : ℤ))‖ + 1) := by nlinarith
        exact h1.trans h2
      _ ≤ (ε / (2 * (‖a (-(m : ℤ))‖ + 1))) * (‖a (-(m : ℤ))‖ + 1) := by gcongr
      _ = ε / 2 := by
        have hnz : ‖a (-(m : ℤ))‖ + 1 ≠ 0 := by positivity
        field_simp [hnz]
  have hr_pow_bound : 4 * C * r ^ (((m : ℤ) - 1) + 2) ≤ ε / 2 := by
    have hexp : ((m : ℤ) - 1) + 2 = ((m + 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    have hrpow_le : r ^ (m + 1) ≤ r := by
      calc
        r ^ (m + 1) = r ^ m * r := pow_succ _ _
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ hr_pos.le hr_le_one) hr_pos.le
        _ = r := one_mul r
    have hr_le_eps : r ≤ ε / (2 * (4 * C + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      4 * C * r ^ (m + 1) ≤ (4 * C + 1) * r := by
        have h1 : 4 * C * r ^ (m + 1) ≤ 4 * C * r := by gcongr
        linarith
      _ ≤ (4 * C + 1) * (ε / (2 * (4 * C + 1))) := by gcongr
      _ = ε / 2 := by
        have hnz : 4 * C + 1 ≠ 0 := hC_pos.ne'
        field_simp [hnz]
  have htri : ‖a (-(((m : ℤ) - 1) + 3))‖ ≤
      ‖(r ^ 2 : ℂ) • a (-(m : ℤ)) + a (-(((m : ℤ) - 1) + 3))‖ +
        ‖(r ^ 2 : ℂ) • a (-(m : ℤ))‖ := by
    let u := (r ^ 2 : ℂ) • a (-(m : ℤ))
    let v := a (-(((m : ℤ) - 1) + 3))
    calc
      ‖v‖ = ‖(u + v) - u‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖u + v‖ + ‖u‖ := norm_sub_le _ _
  linarith [htri, hcarleman, hr_sq_bound, hr_pow_bound]

end CarlemanCauchyEstimate

section Lemmas2And3

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable (M : Submodule ℂ (lp (fun _ : ℕ ↦ X) ∞)) [hM : ConditionH M]

/-- Elementary real exponential inequality for Lemma 2.2: if `t ≠ 0` and `|t| ≤ 1`, then
`|1 - Real.exp t|⁻¹ ≤ 2 / |t|`. -/
private theorem inv_abs_one_sub_exp_le {t : ℝ} (ht0 : t ≠ 0) (ht1 : |t| ≤ 1) :
    |1 - Real.exp t|⁻¹ ≤ 2 / |t| := by
  have hpos : 0 < |t| := abs_pos.mpr ht0
  have hne : 1 - Real.exp t ≠ 0 := by
    intro h
    have h1 : Real.exp t = 1 := (sub_eq_zero.mp h).symm
    rw [Real.exp_eq_one_iff] at h1
    exact ht0 h1
  have hlower : |t| ≤ 2 * |1 - Real.exp t| := by
    by_cases hneg : 0 < t
    · have h1 : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
      rw [abs_of_pos hneg, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have hle0 : t < 0 := lt_of_le_of_ne (not_lt.mp hneg) ht0
      have hneg_t : 0 < -t := neg_pos.mpr hle0
      have hle1 : -t ≤ 1 := by simpa [abs_of_neg hle0] using ht1
      have hbound : 1 - Real.exp t ≥ (-t) / 2 := by
        have hexp_ge : 1 + (-t) ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
        have hexp_inv : Real.exp t = (Real.exp (-t))⁻¹ := by
          rw [← Real.exp_neg, neg_neg]
        rw [hexp_inv]
        have h1 : (Real.exp (-t))⁻¹ ≤ (1 + (-t))⁻¹ :=
          inv_anti₀ (by linarith) hexp_ge
        have h2 : 1 - (1 + (-t))⁻¹ = (-t) / (1 + (-t)) := by
          field_simp [show (1 + (-t) : ℝ) ≠ 0 by linarith]
          ring
        have h3 : (-t) / 2 ≤ (-t) / (1 + (-t)) :=
          div_le_div_of_nonneg_left hneg_t.le (by linarith) (by linarith)
        linarith
      rw [abs_of_neg hle0, abs_of_nonneg (by linarith)]
      linarith
  rw [← one_div, div_le_div_iff₀ (abs_pos.mpr hne) hpos]
  linarith

/-- **Lemma 2.2** of `arXiv:0811.0544v1`: If `ξ₀ ∈ Γ` is an isolated singular
point of `g(λ) := R(λ, \bar S) q`, then `ξ₀` is either a removable singularity or a pole of first
order — equivalently, `λ ↦ (λ - ξ₀) • resolventExt M q λ` extends holomorphically across `ξ₀`
to a neighborhood of `ξ₀`. -/
theorem isolated_singularity_pole_order_le_one (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) {ξ₀ : ℂ}
    (hξ₀ : ξ₀ ∈ Metric.sphere (0 : ℂ) 1) (hiso : IsIsolatedPointInSpectrum M q ξ₀) :
    ∃ G : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M), AnalyticAt ℂ G ξ₀ ∧
      ∀ᶠ lam in 𝓝[≠] ξ₀, (lam - ξ₀) • resolventExt M q lam = G lam := by
  obtain ⟨ρ, hρpos, hρsub⟩ := hiso
  have hξnorm : ‖ξ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ₀
  have hξne : ξ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξnorm]; norm_num)
  let Φ : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) := fun z ↦ resolventExt M q (ξ₀ * Complex.exp z)
  let δ₀ : ℝ := min 1 (Real.log (1 + min (ρ / 2) (1 / 2)))
  have hρhalf_pos : 0 < min (ρ / 2) (1 / 2) := lt_min (half_pos hρpos) (by norm_num)
  have hlog_pos : 0 < Real.log (1 + min (ρ / 2) (1 / 2)) :=
    Real.log_pos (by linarith)
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one hlog_pos
  have hδ₀_le_one : δ₀ ≤ 1 := min_le_left _ _
  have hexp_dist : ∀ z : ℂ, ‖z‖ < δ₀ → ‖ξ₀ * Complex.exp z - ξ₀‖ < ρ := by
    intro z hz
    have hsub : ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
      have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z 1
      simpa [Finset.sum_range_one] using h
    have hexp_lt : Real.exp ‖z‖ < 1 + min (ρ / 2) (1 / 2) := by
      have hzlog : ‖z‖ < Real.log (1 + min (ρ / 2) (1 / 2)) :=
        lt_of_lt_of_le hz (min_le_right _ _)
      have := Real.exp_lt_exp.mpr hzlog
      rwa [Real.exp_log (by linarith)] at this
    calc
      ‖ξ₀ * Complex.exp z - ξ₀‖ = ‖ξ₀ * (Complex.exp z - 1)‖ := by ring_nf
      _ = ‖ξ₀‖ * ‖Complex.exp z - 1‖ := norm_mul _ _
      _ = ‖Complex.exp z - 1‖ := by rw [hξnorm, one_mul]
      _ ≤ Real.exp ‖z‖ - 1 := hsub
      _ < min (ρ / 2) (1 / 2) := by linarith
      _ ≤ ρ / 2 := min_le_left _ _
      _ < ρ := half_lt_self hρpos
  have hΦ_diff :
      DifferentiableOn ℂ Φ (Metric.eball 0 (ENNReal.ofReal δ₀) \ Metric.closedBall 0 0) := by
    intro z hz
    have hzd : ‖z‖ < δ₀ := by
      have h := hz.1
      rw [Metric.mem_eball, edist_dist, dist_zero_right,
        ENNReal.ofReal_lt_ofReal_iff hδ₀_pos] at h
      exact h
    have hz0 : z ≠ 0 := by
      intro h0
      have h2 := hz.2
      rw [h0] at h2
      exact h2 (Metric.mem_closedBall_self le_rfl)
    have hexp_ne : ξ₀ * Complex.exp z ≠ ξ₀ := by
      intro heq
      have hexp1 : Complex.exp z = 1 := mul_left_cancel₀ hξne (by simpa using heq)
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
      by_cases hk0 : k = 0
      · rw [hk0, Int.cast_zero, zero_mul] at hk
        exact hz0 hk
      · have hnorm_z : ‖z‖ = |(k : ℝ)| * (2 * π) := by
          rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
            Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have h2pi : 2 * π ≤ ‖z‖ := by
          rw [hnorm_z]
          nlinarith [Real.pi_pos]
        linarith [Real.two_le_pi, hzd, hδ₀_le_one]
    have hmem_compl : ξ₀ * Complex.exp z ∈ (orbitSpectrumQuot M q)ᶜ :=
      hρsub ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hexp_dist z hzd, hexp_ne⟩
    have hcomp : DifferentiableAt ℂ (fun w ↦ resolventExt M q (ξ₀ * Complex.exp w)) z :=
      ((differentiableOn_resolventExt M q).differentiableAt
        ((isOpen_compl_orbitSpectrumQuot M q).mem_nhds hmem_compl)).comp z
        (differentiableAt_id.cexp.const_mul ξ₀)
    exact hcomp.differentiableWithinAt
  have hΦ_bound : ∀ r : ℝ, 0 < r → r < δ₀ →
      ∀ w ∈ Metric.sphere (0 : ℂ) r, w.re ≠ 0 → ‖Φ w‖ ≤ (2 * ‖q‖) / |w.re| := by
    intro r hrpos hrδ w hw hre0
    have hwnorm : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hw_lt : ‖w‖ < δ₀ := hwnorm.symm ▸ hrδ
    have hre_le : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans (hw_lt.le.trans hδ₀_le_one)
    have hlam_norm : ‖ξ₀ * Complex.exp w‖ = Real.exp w.re := by
      rw [norm_mul, hξnorm, one_mul, Complex.norm_exp]
    have hlam_ne : ‖ξ₀ * Complex.exp w‖ ≠ 1 := by
      rw [hlam_norm]
      intro h1
      rw [Real.exp_eq_one_iff] at h1
      exact hre0 h1
    change ‖resolventExt M q (ξ₀ * Complex.exp w)‖ ≤ _
    rw [resolventExt_eq_of_norm_ne_one M q hlam_ne]
    calc
      ‖resolvent (shiftQuot M) (ξ₀ * Complex.exp w) q‖
        ≤ |‖ξ₀ * Complex.exp w‖ - 1|⁻¹ * ‖q‖ := norm_resolvent_shiftQuot_apply_le M hlam_ne q
      _ = |1 - Real.exp w.re|⁻¹ * ‖q‖ := by rw [hlam_norm, abs_sub_comm]
      _ ≤ (2 / |w.re|) * ‖q‖ :=
        mul_le_mul_of_nonneg_right (inv_abs_one_sub_exp_le hre0 hre_le) (norm_nonneg q)
      _ = (2 * ‖q‖) / |w.re| := by ring
  let r₀ : ℝ := δ₀ / 2
  have hr₀_pos : 0 < r₀ := half_pos hδ₀_pos
  have hr₀_lt : r₀ < δ₀ := half_lt_self hδ₀_pos
  have hΦ_laurent :
      TauCeti.HasLaurentSeriesOnAnnulus Φ (TauCeti.circleLaurentCoeff Φ 0 r₀) 0 0
        (ENNReal.ofReal δ₀) :=
    hΦ_diff.hasLaurentSeriesOnAnnulus le_rfl hr₀_pos
      ((ENNReal.ofReal_lt_ofReal_iff hδ₀_pos).mpr hr₀_lt)
  have ha_neg : ∀ k : ℕ, 2 ≤ k → TauCeti.circleLaurentCoeff Φ 0 r₀ (-(k : ℤ)) = 0 :=
    carleman_neg_coeff_eq_zero hδ₀_pos (by positivity) hr₀_pos hr₀_lt hΦ_diff hΦ_bound
  let Ψ : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) := fun z ↦ z • Φ z
  let Ψext : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :=
    fun z ↦ z • TauCeti.laurentPosPart (TauCeti.circleLaurentCoeff Φ 0 r₀) 0 z +
      TauCeti.circleLaurentCoeff Φ 0 r₀ (-1)
  have hΨ_pos : AnalyticAt ℂ Ψext 0 := by
    have hpos_an : AnalyticOnNhd ℂ
        (TauCeti.laurentPosPart (TauCeti.circleLaurentCoeff Φ 0 r₀) 0)
        (Metric.eball 0 (ENNReal.ofReal δ₀)) :=
      hΦ_laurent.analyticOnNhd_laurentPosPart
    have h0mem : (0 : ℂ) ∈ Metric.eball 0 (ENNReal.ofReal δ₀) := by
      simpa [Metric.mem_eball] using ENNReal.ofReal_pos.mpr hδ₀_pos
    exact (analyticAt_id.smul (hpos_an 0 h0mem)).add analyticAt_const
  have hΨ_eq : ∀ z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal δ₀) \ Metric.closedBall 0 0,
      Ψ z = Ψext z := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h0
      exact hz.2 (by simp [h0])
    have hΦ_eq := hΦ_laurent.eq_laurentPosPart_add_laurentNegPart hz
    have hneg_eq :
        TauCeti.laurentNegPart (TauCeti.circleLaurentCoeff Φ 0 r₀) 0 z =
          z⁻¹ • TauCeti.circleLaurentCoeff Φ 0 r₀ (-1) := by
      rw [TauCeti.laurentNegPart_def]
      have hzero : ∀ n : ℕ, n ≠ 0 →
          (z - 0) ^ (-((n : ℤ) + 1)) •
            TauCeti.circleLaurentCoeff Φ 0 r₀ (-((n : ℤ) + 1)) = 0 := by
        intro n hn
        have ha0 : TauCeti.circleLaurentCoeff Φ 0 r₀ (-((n : ℤ) + 1)) = 0 := by
          exact_mod_cast ha_neg (n + 1) (by omega)
        rw [ha0, smul_zero]
      have hsum := (hasSum_single 0 hzero).tsum_eq
      simpa only [Nat.cast_zero, zero_add, sub_zero, zpow_neg_one] using hsum
    change z • Φ z = _
    rw [hΦ_eq, hneg_eq, smul_add, smul_smul, mul_inv_cancel₀ hz0, one_smul]
  have hdiv_slit : ξ₀ / ξ₀ ∈ Complex.slitPlane := by
    rw [div_self hξne]
    exact Complex.one_mem_slitPlane
  have hlog_an : AnalyticAt ℂ (fun lam : ℂ ↦ Complex.log (lam / ξ₀)) ξ₀ :=
    (analyticAt_id.div analyticAt_const hξne).clog hdiv_slit
  have hlog0 : Complex.log (ξ₀ / ξ₀) = 0 := by rw [div_self hξne, Complex.log_one]
  let H : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) := fun lam ↦ Ψext (Complex.log (lam / ξ₀))
  have hH_an : AnalyticAt ℂ H ξ₀ := by
    have hΨ_at : AnalyticAt ℂ Ψext (Complex.log (ξ₀ / ξ₀)) := by
      rwa [hlog0]
    exact AnalyticAt.comp (g := Ψext) (f := fun lam : ℂ ↦ Complex.log (lam / ξ₀)) hΨ_at hlog_an
  have hH_eq : ∀ᶠ lam in 𝓝[≠] ξ₀,
      (lam - ξ₀) • resolventExt M q lam =
        ((lam - ξ₀) / Complex.log (lam / ξ₀)) • H lam := by
    have hcont_log : ContinuousAt (fun lam : ℂ ↦ Complex.log (lam / ξ₀)) ξ₀ :=
      hlog_an.continuousAt
    have hball_log : ∀ᶠ lam in 𝓝 ξ₀, ‖Complex.log (lam / ξ₀)‖ < δ₀ := by
      have htend : Tendsto (fun lam : ℂ ↦ Complex.log (lam / ξ₀)) (𝓝 ξ₀) (𝓝 0) := by
        simpa [hlog0] using hcont_log.tendsto
      have h := htend.eventually (Metric.ball_mem_nhds 0 hδ₀_pos)
      filter_upwards [h] with lam hlam
      simpa [Metric.mem_ball, dist_zero_right] using hlam
    have hball_ξ : ∀ᶠ lam in 𝓝 ξ₀, ‖lam - ξ₀‖ < ‖ξ₀‖ := by
      have hpos : 0 < ‖ξ₀‖ := by rw [hξnorm]; exact zero_lt_one
      filter_upwards [Metric.ball_mem_nhds ξ₀ hpos] with lam hlam
      simpa [Metric.mem_ball, dist_eq_norm] using hlam
    filter_upwards [nhdsWithin_le_nhds hball_log, nhdsWithin_le_nhds hball_ξ,
      self_mem_nhdsWithin] with lam hlamδ hlamξ hlamne
    have hlam0 : lam ≠ 0 := by
      intro h0
      rw [h0, zero_sub, norm_neg] at hlamξ
      exact lt_irrefl _ hlamξ
    have hlog_ne0 : Complex.log (lam / ξ₀) ≠ 0 := by
      intro h0
      have hexp := congrArg Complex.exp h0
      rw [Complex.exp_log (div_ne_zero hlam0 hξne), Complex.exp_zero,
        div_eq_one_iff_eq hξne] at hexp
      exact hlamne hexp
    have hmem_ann : Complex.log (lam / ξ₀) ∈
        Metric.eball (0 : ℂ) (ENNReal.ofReal δ₀) \ Metric.closedBall 0 0 := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_eball, edist_dist, dist_zero_right,
          ENNReal.ofReal_lt_ofReal_iff hδ₀_pos]
        exact hlamδ
      · simpa [Metric.mem_closedBall, dist_zero_right] using hlog_ne0
    have hΨlam := hΨ_eq (Complex.log (lam / ξ₀)) hmem_ann
    have hlam_exp : ξ₀ * Complex.exp (Complex.log (lam / ξ₀)) = lam := by
      rw [Complex.exp_log (div_ne_zero hlam0 hξne), mul_div_cancel₀ _ hξne]
    have hΦlam : Φ (Complex.log (lam / ξ₀)) = resolventExt M q lam := by
      change resolventExt M q (ξ₀ * Complex.exp (Complex.log (lam / ξ₀))) = _
      rw [hlam_exp]
    have hΨval : H lam = Complex.log (lam / ξ₀) • resolventExt M q lam := by
      change Ψext (Complex.log (lam / ξ₀)) = _
      rw [← hΨlam]
      change Complex.log (lam / ξ₀) • Φ (Complex.log (lam / ξ₀)) = _
      rw [hΦlam]
    rw [hΨval, smul_smul, div_mul_cancel₀ _ hlog_ne0]
  have hlog_deriv : HasDerivAt (fun lam : ℂ ↦ Complex.log (lam / ξ₀)) (1 / ξ₀) ξ₀ := by
    have hd := ((hasDerivAt_id ξ₀).div_const ξ₀).clog hdiv_slit
    simpa [div_self hξne] using hd
  let Q : ℂ → ℂ := dslope (fun lam : ℂ ↦ Complex.log (lam / ξ₀)) ξ₀
  have hQ_an : AnalyticAt ℂ Q ξ₀ := hlog_an.dslope ξ₀
  have hQ_ξ₀ : Q ξ₀ ≠ 0 := by
    change dslope (fun lam : ℂ ↦ Complex.log (lam / ξ₀)) ξ₀ ξ₀ ≠ 0
    rw [dslope_same, hlog_deriv.deriv]
    exact one_div_ne_zero hξne
  let G : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) := fun lam ↦ (Q lam)⁻¹ • H lam
  refine ⟨G, (hQ_an.inv hQ_ξ₀).smul hH_an, ?_⟩
  filter_upwards [hH_eq, self_mem_nhdsWithin] with lam hlam hne
  have hQval : Q lam = Complex.log (lam / ξ₀) / (lam - ξ₀) := by
    change dslope (fun w ↦ Complex.log (w / ξ₀)) ξ₀ lam = _
    rw [dslope_of_ne _ hne, slope_def_field, div_self hξne, Complex.log_one, sub_zero]
  rw [hlam]
  change _ = (Q lam)⁻¹ • H lam
  rw [hQval, inv_div]

/-- **Lemma 2.3** of `arXiv:0811.0544v1`: If `ξ₀ ∈ Γ` is an isolated singular
point of `λ ↦ R(λ, \bar S) q` satisfying `\lim_{λ ↓ ξ₀} (λ - ξ₀) R(λ, \bar S) q = 0`, then
`ξ₀` is a removable singularity (so `ξ₀ ∉ orbitSpectrumQuot M q`). -/
theorem removable_singularity_of_tendstoRay (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) {ξ₀ : ℂ}
    (hξ₀ : ξ₀ ∈ Metric.sphere (0 : ℂ) 1) (hiso : IsIsolatedPointInSpectrum M q ξ₀)
    (hray : TendstoRay (fun lam ↦ (lam - ξ₀) • resolvent (shiftQuot M) lam q) ξ₀ 0) :
    ξ₀ ∉ orbitSpectrumQuot M q := by
  have hξnorm : ‖ξ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ₀
  have hξne : ξ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξnorm]; norm_num)
  obtain ⟨G, hGan, hGeq⟩ := isolated_singularity_pole_order_le_one M q hξ₀ hiso
  have hG0 : G ξ₀ = 0 := by
    have hcont : ContinuousAt G ξ₀ := hGan.continuousAt
    have hlim1 : TendstoRay G ξ₀ (G ξ₀) :=
      tendstoRay_of_tendsto_nhdsNE hξne (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    have hray_ext : TendstoRay (fun lam ↦ (lam - ξ₀) • resolventExt M q lam) ξ₀ 0 := by
      refine hray.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs1 : 1 < s := by simpa [hξnorm] using hs
      have hsnorm : ‖(s / ‖ξ₀‖) • ξ₀‖ ≠ 1 := by
        rw [real_smul, norm_mul, Complex.norm_real, hξnorm, div_one, mul_one,
          Real.norm_of_nonneg (zero_le_one.trans hs1.le)]
        exact hs1.ne'
      rw [resolventExt_eq_of_norm_ne_one M q hsnorm]
    have hray_G : TendstoRay G ξ₀ 0 := by
      refine hray_ext.congr' ?_
      exact (tendsto_rayMap_nhdsNE hξne).eventually hGeq
    exact tendsto_nhds_unique hlim1 hray_G
  let F : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) := dslope G ξ₀
  have hFan : AnalyticAt ℂ F ξ₀ := hGan.dslope ξ₀
  have hFdif : ∀ᶠ lam in 𝓝 ξ₀, DifferentiableAt ℂ F lam :=
    Complex.analyticAt_iff_eventually_differentiableAt.mp hFan
  obtain ⟨r, hrpos, hrball⟩ := Metric.eventually_nhds_iff_ball.mp hFdif
  obtain ⟨r', hr'pos, hr'eq⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hGeq)
  let ρ := min r r'
  have hρpos : 0 < ρ := lt_min hrpos hr'pos
  have hFdiffOn : DifferentiableOn ℂ F (Metric.ball ξ₀ ρ) := by
    intro w hw
    exact (hrball w (Metric.ball_subset_ball (min_le_left _ _) hw)).differentiableWithinAt
  have hFeq : ∀ w ∈ Metric.ball ξ₀ ρ \ Metric.sphere (0 : ℂ) 1,
      F w = resolvent (shiftQuot M) w q := by
    intro w hw
    have hwne : w ≠ ξ₀ := by
      intro h0
      exact hw.2 (h0.symm ▸ hξ₀)
    have hwnorm : ‖w‖ ≠ 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw.2
    have hG := hr'eq w (Metric.ball_subset_ball (min_le_right _ _) hw.1) hwne
    have hFval : F w = (w - ξ₀)⁻¹ • G w := by
      change dslope G ξ₀ w = _
      rw [dslope_of_ne _ hwne, slope_def_module, hG0, sub_zero]
    rw [hFval, ← hG, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hwne), one_smul,
      resolventExt_eq_of_norm_ne_one M q hwnorm]
  simp only [mem_orbitSpectrumQuot_iff, not_not]
  exact ⟨Metric.ball ξ₀ ρ, Metric.isOpen_ball, Metric.mem_ball_self hρpos, F, hFdiffOn, hFeq⟩

end Lemmas2And3

end Papers.arxiv_0811_0544
