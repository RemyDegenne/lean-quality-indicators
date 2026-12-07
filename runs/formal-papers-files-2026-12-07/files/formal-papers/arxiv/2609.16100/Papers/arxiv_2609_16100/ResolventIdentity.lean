module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Yunbum Kook, "A simpler
   proof of the Matrix Spencer Theorem", arXiv:2609.16100, https://arxiv.org/abs/2609.16100.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2609_16100.TiltedDensity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Resolvent Identities, Spectral Properties, Continuity, and Quartic Dirichlet Trace Bounds

Pointwise and expected resolvent identities, positive-definiteness and spectral bounds for
$S_t = \mathbb{E}_{\mu_t}[(I - t X)^{-1}]$, continuity of $t \mapsto S_t$, and fourth-moment
Dirichlet-form trace estimates $T_1, T_2$ from Section 2.3 of Nikhil Bansal and Yunbum Kook,
*A Simpler Proof of the Matrix Spencer Theorem* (`arXiv:2609.16100`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2609.16100».barrierResolvent_mul_rescaled`, `rescaled_mul_barrierResolvent`,
  `rescaled_mul_barrierResolvent_mul_rescaled`, `barrierResolvent_mul_sq_rescaled`,
  `sq_rescaled_mul_barrierResolvent_mul_sq_rescaled`: pointwise resolvent identities.
- `Papers.«arxiv-2609.16100».integral_rescaledMatrix_tiltedMeasure_eq_zero`,
  `integral_rescaled_mul_resolvent_mul_rescaled_eq`,
  `integral_sq_le_integral_rescaled_mul_resolvent_mul_rescaled`: expectation identities.
- `Papers.«arxiv-2609.16100».posDef_resolventExpectation`, `isHermitian_resolventExpectation`,
  `one_le_resolventExpectation`, `one_le_eigenvalues_resolventExpectation`,
  `resolventExpectation_le_opNorm_smul_one`, `exists_unit_eigenvector_opNorm_resolventExpectation`,
  `continuous_resolventExpectation`: spectral bounds and continuity of $t \mapsto S_t$.
- `Papers.«arxiv-2609.16100».quartic_dirichlet_T2_le`, `quartic_dirichlet_T1_le`: trace bounds.

## Source correspondence
- Nikhil Bansal and Yunbum Kook (`arXiv:2609.16100`), Section 2.3, Lemma `\label{lem:identity}`
  and Sections 2.3.1--2.3.2 (`S_t` spectral/continuity properties and trace bounds $T_1, T_2$).

## Formalization notes
None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2609_16100

/-! ### 1. Pointwise Resolvent Identities on the Barrier Domain -/

private lemma isHermitian_smul_rescaled (r : ℝ) {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsHermitian)
    (t : ℝ) (g : EuclideanSpace ℝ (Fin n)) : (t • rescaledMatrix r A g).IsHermitian := by
  have h := isHermitian_rescaledMatrix (r := r) hA g
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, h.eq]

private lemma isUnit_det_one_sub_rescaled {r : ℝ} {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsHermitian)
    {t : ℝ} {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ barrierDomain r A t) :
    IsUnit (1 - t • rescaledMatrix r A g).det :=
  isUnit_iff_ne_zero.mpr (posDef_one_sub_of_norm_lt_one (isHermitian_smul_rescaled r hA t g)
    (mem_barrierDomain_iff.mp hg)).1.det_pos.ne'

/-- Right resolvent identity `R_t(g) (t X(g)) = R_t(g) - 1` on `barrierDomain r A t`. -/
theorem barrierResolvent_mul_rescaled {r : ℝ} {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i, (A i).IsHermitian) {t : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ∈ barrierDomain r A t) :
    barrierResolvent r A t g * (t • rescaledMatrix r A g) = barrierResolvent r A t g - 1 := by
  rw [← show barrierResolvent r A t g - barrierResolvent r A t g * (t • rescaledMatrix r A g) = 1
    by simpa [Matrix.mul_sub] using Matrix.nonsing_inv_mul _ (isUnit_det_one_sub_rescaled hA hg)]
  abel

/-- Left resolvent identity `(t X(g)) R_t(g) = R_t(g) - 1` on `barrierDomain r A t`. -/
theorem rescaled_mul_barrierResolvent {r : ℝ} {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i, (A i).IsHermitian) {t : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ∈ barrierDomain r A t) :
    (t • rescaledMatrix r A g) * barrierResolvent r A t g = barrierResolvent r A t g - 1 := by
  rw [← show barrierResolvent r A t g - (t • rescaledMatrix r A g) * barrierResolvent r A t g = 1
    by simpa [Matrix.sub_mul] using Matrix.mul_nonsing_inv _ (isUnit_det_one_sub_rescaled hA hg)]
  abel

/-- Quadratic resolvent identity `(t X) R_t (t X) = R_t - 1 - t X` on `barrierDomain r A t`. -/
theorem rescaled_mul_barrierResolvent_mul_rescaled {r : ℝ} {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsHermitian)
    {t : ℝ} {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ barrierDomain r A t) :
    (t • rescaledMatrix r A g) * barrierResolvent r A t g * (t • rescaledMatrix r A g) =
      barrierResolvent r A t g - 1 - t • rescaledMatrix r A g := by
  rw [rescaled_mul_barrierResolvent hA hg, Matrix.sub_mul, Matrix.one_mul,
    barrierResolvent_mul_rescaled hA hg]

/-- Right-square resolvent identity `R_t (t X)^2 = R_t - 1 - t X` on `barrierDomain r A t`. -/
theorem barrierResolvent_mul_sq_rescaled {r : ℝ} {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsHermitian)
    {t : ℝ} {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ barrierDomain r A t) :
    barrierResolvent r A t g * (t • rescaledMatrix r A g) ^ 2 =
      barrierResolvent r A t g - 1 - t • rescaledMatrix r A g := by
  rw [sq, ← Matrix.mul_assoc, barrierResolvent_mul_rescaled hA hg, Matrix.sub_mul, Matrix.one_mul,
    barrierResolvent_mul_rescaled hA hg]

/-- Quartic resolvent commutation `(t X)^2 R_t (t X)^2 = (t X)^4 R_t` on `barrierDomain r A t`. -/
theorem sq_rescaled_mul_barrierResolvent_mul_sq_rescaled {r : ℝ} {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsHermitian)
    {t : ℝ} {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ barrierDomain r A t) :
    (t • rescaledMatrix r A g) ^ 2 * barrierResolvent r A t g * (t • rescaledMatrix r A g) ^ 2 =
      (t • rescaledMatrix r A g) ^ 4 * barrierResolvent r A t g := by
  rw [Matrix.mul_assoc, show barrierResolvent r A t g * (t • rescaledMatrix r A g) ^ 2 =
      (t • rescaledMatrix r A g) ^ 2 * barrierResolvent r A t g by
    rw [barrierResolvent_mul_sq_rescaled hA hg, sq, Matrix.mul_assoc,
      rescaled_mul_barrierResolvent hA hg, Matrix.mul_sub, Matrix.mul_one,
      rescaled_mul_barrierResolvent hA hg], ← Matrix.mul_assoc, ← pow_add]

/-! ### 2. Expectation Identities and Loewner Comparison -/

private lemma norm_mul₃_le {R : Type*} [NormedRing R] (a b c : R) :
    ‖a * b * c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

private lemma continuous_smul_rescaled (r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦ t • rescaledMatrix r A g) :=
  continuous_subtype_val.comp ((rescaledSelfAdjointCLM r A hA).continuous.const_smul t)

private def matrixEntryCLM {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_iff_continuousAt.mpr fun M ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {N} hNM ↦ by
        rw [Real.dist_eq, dist_eq_norm] at *
        exact (Matrix.norm_apply_le_l2_opNorm (N - M) i j).trans_lt hNM⟩ }
@[simp] private lemma matrixEntryCLM_apply {d : ℕ} (i j : Fin d) (M : Matrix (Fin d) (Fin d) ℝ) :
    matrixEntryCLM i j M = M i j := rfl

private def matrixTraceCLM (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  { toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := Matrix.trace_smul,
    cont := continuous_id.matrix_trace }
@[simp] private lemma matrixTraceCLM_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    matrixTraceCLM d M = M.trace := rfl

private def traceMulRightCLM {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, K j i • matrixEntryCLM i j
@[simp] private lemma traceMulRightCLM_apply {d : ℕ} (K M : Matrix (Fin d) (Fin d) ℝ) :
    traceMulRightCLM K M = (M * K).trace := by
  simp only [traceMulRightCLM, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    matrixEntryCLM_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private def matrixQuadCLM {d : ℕ} (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (x i * x j) • matrixEntryCLM i j
@[simp] private lemma matrixQuadCLM_apply {d : ℕ} (x : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    matrixQuadCLM x M = x ⬝ᵥ (M *ᵥ x) := by
  simp only [matrixQuadCLM, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    matrixEntryCLM_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def negMeasurableEquiv (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
  (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toHomeomorph.toMeasurableEquiv

private lemma integral_comp_neg_tiltedMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b α r : ℝ} {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) (t : ℝ) (F : EuclideanSpace ℝ (Fin n) → E) :
    (∫ g, F (-g) ∂(tiltedMeasure b α r A hA t)) = ∫ g, F g ∂(tiltedMeasure b α r A hA t) :=
  ((negMeasurableEquiv n).measurableEmbedding.integral_map F).symm.trans
    (by rw [show (negMeasurableEquiv n : EuclideanSpace ℝ (Fin n) → _) = fun g ↦ -g from rfl,
      tiltedMeasure_even (b := b) (α := α) (r := r) A hA t])

private lemma integrable_comp_neg_tiltedMeasure {E : Type*} [NormedAddCommGroup E]
    {b α r : ℝ} {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) (t : ℝ) {F : EuclideanSpace ℝ (Fin n) → E}
    (hF : Integrable F (tiltedMeasure b α r A hA t)) :
    Integrable (fun g ↦ F (-g)) (tiltedMeasure b α r A hA t) := by
  rwa [← tiltedMeasure_even (b := b) (α := α) (r := r) A hA t,
    ← show (negMeasurableEquiv n : EuclideanSpace ℝ (Fin n) → _) = fun g ↦ -g from rfl,
    (negMeasurableEquiv n).measurableEmbedding.integrable_map_iff] at hF

private lemma integral_odd_tiltedMeasure_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b α r : ℝ} {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) (t : ℝ) {F : EuclideanSpace ℝ (Fin n) → E}
    (hodd : ∀ g, F (-g) = -F g) : (∫ g, F g ∂(tiltedMeasure b α r A hA t)) = 0 := by
  have h := integral_comp_neg_tiltedMeasure (b := b) (α := α) (r := r) A hA t F
  simp_rw [hodd] at h; rw [integral_neg] at h
  have h2 : (2 : ℝ) • ∫ g, F g ∂(tiltedMeasure b α r A hA t) = 0 := by
    rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Expectation of `t • rescaledMatrix r A g` under `tiltedMeasure` vanishes by symmetry. -/
theorem integral_rescaledMatrix_tiltedMeasure_eq_zero {b α r : ℝ} {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    (∫ g, (t • rescaledMatrix r A g) ∂(tiltedMeasure b α r A hA t)) = 0 :=
  integral_odd_tiltedMeasure_eq_zero A hA t fun g ↦ by simp [smul_neg]

private lemma integral_tiltedMeasure_congr_barrierDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b α r : ℝ} {n d : ℕ} (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ)
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → E} (h : ∀ g ∈ barrierDomain r A t, F₁ g = F₂ g) :
    ∫ g, F₁ g ∂(tiltedMeasure b α r A hA t) = ∫ g, F₂ g ∂(tiltedMeasure b α r A hA t) := by
  rw [integral_tiltedMeasure_eq_setIntegral hα A hA t F₁,
    integral_tiltedMeasure_eq_setIntegral hα A hA t F₂]
  exact setIntegral_congr_fun (isOpen_barrierDomain r A t).measurableSet fun g hg ↦ by rw [h g hg]

private lemma integrable_tiltedMeasure_of_dom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b α r : ℝ} {n d : ℕ} (hα : 1 < α) (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) (t : ℝ) {F : EuclideanSpace ℝ (Fin n) → E}
    (hcont : ContinuousOn F (barrierDomain r A t)) {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : Integrable G (tiltedMeasure b α r A hA t))
    (hbd : ∀ g ∈ barrierDomain r A t, ‖F g‖ ≤ G g) :
    Integrable F (tiltedMeasure b α r A hA t) := by
  rw [integrable_tiltedMeasure_iff_integrableOn hα A hA t] at hG ⊢
  refine hG.norm.mono' ((((contDiffOn_tiltedDensity b α r A hA t).continuousOn).smul
    hcont).aestronglyMeasurable (μ := volume) (isOpen_barrierDomain r A t).measurableSet)
    (ae_restrict_of_forall_mem (isOpen_barrierDomain r A t).measurableSet fun g hg ↦ ?_)
  have hρ := (tiltedDensity_pos (b := b) (r := r) hα A hA t g).le
  rw [norm_smul, Real.norm_of_nonneg hρ, norm_smul, Real.norm_of_nonneg hρ, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hbd g hg).trans (le_abs_self _)) hρ

private lemma integrable_tiltedMeasure_of_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b α r : ℝ} {n d : ℕ} (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ)
    {F : EuclideanSpace ℝ (Fin n) → E} (hcont : ContinuousOn F (barrierDomain r A t))
    (C : ℝ) (hbd : ∀ g ∈ barrierDomain r A t, ‖F g‖ ≤ C) :
    Integrable F (tiltedMeasure b α r A hA t) := by
  have : IsProbabilityMeasure (tiltedMeasure b α r A hA t) :=
    isProbabilityMeasure_tiltedMeasure hb hbα hα A hA t
  exact integrable_tiltedMeasure_of_dom hα A hA t hcont (integrable_const C) hbd

private lemma integrable_tiltedMeasure_of_le_resolvent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b α r : ℝ} {n d : ℕ} (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ)
    {F : EuclideanSpace ℝ (Fin n) → E} (hcont : ContinuousOn F (barrierDomain r A t))
    (C : ℝ) (hbd : ∀ g ∈ barrierDomain r A t, ‖F g‖ ≤ C * ‖barrierResolvent r A t g‖) :
    Integrable F (tiltedMeasure b α r A hA t) :=
  integrable_tiltedMeasure_of_dom hα A hA t hcont ((((integrable_tiltedMeasure_iff_integrableOn
    hα A hA t _).mpr (integrableOn_tiltedDensity_smul_barrierResolvent (r := r) hb hbα hα A hA
      t)).norm).const_mul C) hbd

private lemma posSemidef_rescaled_mul_resolvent_mul_rescaled {r : ℝ} {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsHermitian)
    {t : ℝ} {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ barrierDomain r A t) :
    ((t • rescaledMatrix r A g) * barrierResolvent r A t g *
      (t • rescaledMatrix r A g)).PosSemidef := by
  have h := (posDef_barrierResolvent hA hg).posSemidef.conjTranspose_mul_mul_same
    (t • rescaledMatrix r A g)
  rwa [(isHermitian_smul_rescaled r hA t g).eq] at h

private lemma integrable_rescaled_mul_resolvent_mul_rescaled {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    Integrable (fun g ↦ (t • rescaledMatrix r A g) * barrierResolvent r A t g *
      (t • rescaledMatrix r A g)) (tiltedMeasure b α r A hA t) := by
  have hX := (continuous_smul_rescaled r A hA t).continuousOn (s := barrierDomain r A t)
  refine integrable_tiltedMeasure_of_le_resolvent hb hbα hα A hA t
    ((hX.mul (contDiffOn_barrierResolvent hA t).continuousOn).mul hX) 1 fun g hg ↦ ?_
  have hg1 := (mem_barrierDomain_iff.mp hg).le
  exact (norm_mul₃_le _ _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_right hg1 (norm_nonneg _))
    hg1 (norm_nonneg _) (by positivity)).trans_eq (by ring))

private lemma integrable_sq_rescaled {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    Integrable (fun g ↦ (t • rescaledMatrix r A g) ^ 2) (tiltedMeasure b α r A hA t) :=
  integrable_tiltedMeasure_of_bounded hb hbα hα A hA t
    ((continuous_smul_rescaled r A hA t).pow 2).continuousOn 1 fun _ hg ↦
    (norm_pow_le' _ two_pos).trans
      ((pow_le_pow_left₀ (norm_nonneg _) (mem_barrierDomain_iff.mp hg).le 2).trans_eq (one_pow 2))

private lemma posSemidef_integral_tiltedMeasure {b α r : ℝ} {n d : ℕ}
    (hα : 1 < α) (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hInt : Integrable F (tiltedMeasure b α r A hA t))
    (hPSD : ∀ g ∈ barrierDomain r A t, (F g).PosSemidef) :
    (∫ g, F g ∂(tiltedMeasure b α r A hA t)).PosSemidef := by
  have hIntOn := (integrable_tiltedMeasure_iff_integrableOn hα A hA t F).mp hInt
  rw [integral_tiltedMeasure_eq_setIntegral hα A hA t F]
  have hΩ : MeasurableSet (barrierDomain r A t) := (isOpen_barrierDomain r A t).measurableSet
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]
    have hi := (matrixEntryCLM j i).integral_comp_comm hIntOn
    have hj := (matrixEntryCLM i j).integral_comp_comm hIntOn
    simp only [matrixEntryCLM_apply] at hi hj; rw [← hi, ← hj]
    exact setIntegral_congr_fun hΩ fun g hg ↦ by
      simp [show F g j i = F g i j by
        simpa [Matrix.conjTranspose_apply] using congrFun₂ (hPSD g hg).isHermitian.eq i j]
  · simp only [star_trivial]
    rw [← matrixQuadCLM_apply, ← (matrixQuadCLM x).integral_comp_comm hIntOn]
    refine setIntegral_nonneg hΩ fun g hg ↦ ?_
    rw [matrixQuadCLM_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (tiltedDensity_pos (b := b) (r := r) hα A hA t g).le
      ((hPSD g hg).dotProduct_mulVec_nonneg x)

/-- Expectation identity `∫ (t X) R_t (t X) ∂μ_t = S_t - 1`. -/
theorem integral_rescaled_mul_resolvent_mul_rescaled_eq {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    (∫ g, (t • rescaledMatrix r A g) * barrierResolvent r A t g * (t • rescaledMatrix r A g)
        ∂(tiltedMeasure b α r A hA t)) = resolventExpectation b α r A hA t - 1 := by
  have : IsProbabilityMeasure (tiltedMeasure b α r A hA t) :=
    isProbabilityMeasure_tiltedMeasure hb hbα hα A hA t
  have hIntR : Integrable (barrierResolvent r A t) (tiltedMeasure b α r A hA t) :=
    (integrable_tiltedMeasure_iff_integrableOn hα A hA t _).mpr
      (integrableOn_tiltedDensity_smul_barrierResolvent (r := r) hb hbα hα A hA t)
  have hIntX : Integrable (fun g ↦ t • rescaledMatrix r A g) (tiltedMeasure b α r A hA t) :=
    integrable_tiltedMeasure_of_bounded hb hbα hα A hA t
      (continuous_smul_rescaled r A hA t).continuousOn 1 fun _ hg ↦ (mem_barrierDomain_iff.mp hg).le
  rw [integral_tiltedMeasure_congr_barrierDomain hα A hA t fun g hg ↦
      rescaled_mul_barrierResolvent_mul_rescaled hA hg,
    integral_sub (f := fun g ↦ barrierResolvent r A t g - 1)
      (g := fun g ↦ t • rescaledMatrix r A g) (hIntR.sub (integrable_const 1)) hIntX,
    integral_sub hIntR (integrable_const 1), integral_const, probReal_univ, one_smul,
    integral_rescaledMatrix_tiltedMeasure_eq_zero, sub_zero, ← resolventExpectation_def]

/-- Loewner comparison `∫ (t X)^2 ∂μ_t ≤ ∫ (t X) R_t (t X) ∂μ_t` under the even tilted measure. -/
theorem integral_sq_le_integral_rescaled_mul_resolvent_mul_rescaled {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    (∫ g, (t • rescaledMatrix r A g) ^ 2 ∂(tiltedMeasure b α r A hA t)) ≤
      ∫ g, (t • rescaledMatrix r A g) * barrierResolvent r A t g * (t • rescaledMatrix r A g)
        ∂(tiltedMeasure b α r A hA t) := by
  let F : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ :=
    fun g ↦ (t • rescaledMatrix r A g) * barrierResolvent r A t g * (t • rescaledMatrix r A g)
  have hIntF : Integrable F (tiltedMeasure b α r A hA t) :=
    integrable_rescaled_mul_resolvent_mul_rescaled (r := r) hb hbα hα A hA t
  have hIntFn := integrable_comp_neg_tiltedMeasure A hA t hIntF
  have hIntAvg : Integrable (fun g ↦ (1 / 2 : ℝ) • (F g + F (-g)))
      (tiltedMeasure b α r A hA t) := (hIntF.add hIntFn).smul (1 / 2 : ℝ)
  have hIntSq := integrable_sq_rescaled (r := r) hb hbα hα A hA t
  rw [Matrix.le_iff]
  change ((∫ g, F g ∂(tiltedMeasure b α r A hA t)) -
    ∫ g, (t • rescaledMatrix r A g) ^ 2 ∂(tiltedMeasure b α r A hA t)).PosSemidef
  have havg : (∫ g, F g ∂(tiltedMeasure b α r A hA t)) =
      ∫ g, (1 / 2 : ℝ) • (F g + F (-g)) ∂(tiltedMeasure b α r A hA t) := by
    rw [integral_smul, integral_add hIntF hIntFn, integral_comp_neg_tiltedMeasure]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [havg, ← integral_sub hIntAvg hIntSq]
  refine posSemidef_integral_tiltedMeasure hα A hA t (hIntAvg.sub hIntSq) fun g hg ↦ ?_
  set Y := t • rescaledMatrix r A g
  have hYH : Y.IsHermitian := isHermitian_smul_rescaled r hA t g
  obtain ⟨h1m, h1p, h1sq, -⟩ := posDef_one_sub_of_norm_lt_one hYH (mem_barrierDomain_iff.mp hg)
  have hhalf : (1 / 2 : ℝ) • (F g + F (-g)) = Y * (1 - Y * Y)⁻¹ * Y := by
    rw [show F g = Y * (1 - Y)⁻¹ * Y by simp [F, Y],
      show F (-g) = Y * (1 + Y)⁻¹ * Y by simp [F, smul_neg, sub_neg_eq_add, Y],
      inv_one_sub_sq_eq_half_add Y h1m h1p, Matrix.mul_smul Y (1 / 2 : ℝ),
      Matrix.smul_mul (1 / 2 : ℝ), Matrix.mul_add, Matrix.add_mul]
  have hu : IsUnit (1 - Y * Y).det := isUnit_iff_ne_zero.mpr h1sq.det_pos.ne'
  have hcomm : Y * (1 - Y * Y)⁻¹ = (1 - Y * Y)⁻¹ * Y := by
    calc Y * (1 - Y * Y)⁻¹ = ((1 - Y * Y)⁻¹ * (1 - Y * Y)) * Y * (1 - Y * Y)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = (1 - Y * Y)⁻¹ * Y * ((1 - Y * Y) * (1 - Y * Y)⁻¹) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (1 - Y * Y) Y, show (1 - Y * Y) * Y = Y * (1 - Y * Y) by
            noncomm_ring, Matrix.mul_assoc]
      _ = (1 - Y * Y)⁻¹ * Y := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have h2 : (1 - Y * Y)⁻¹ - 1 = (1 - Y * Y)⁻¹ * (Y * Y) := by
    have hm : (1 - Y * Y)⁻¹ - (1 - Y * Y)⁻¹ * (Y * Y) = 1 := by
      simpa [Matrix.mul_sub, Matrix.mul_one] using Matrix.nonsing_inv_mul _ hu
    nth_rw 2 [← hm]; abel
  have hY2H : (Y ^ 2).IsHermitian := by
    simp only [Matrix.IsHermitian, sq, Matrix.conjTranspose_mul, hYH.eq]
  rw [hhalf, show Y * (1 - Y * Y)⁻¹ * Y - Y ^ 2 = (Y ^ 2)ᴴ * (1 - Y * Y)⁻¹ * (Y ^ 2) by
    calc Y * (1 - Y * Y)⁻¹ * Y - Y ^ 2
        = Y * ((1 - Y * Y)⁻¹ * Y) - Y * Y * 1 := by rw [Matrix.mul_assoc, sq, Matrix.mul_one]
      _ = Y ^ 2 * ((1 - Y * Y)⁻¹ - 1) := by rw [← hcomm, ← Matrix.mul_assoc, sq, Matrix.mul_sub]
      _ = (Y ^ 2)ᴴ * (1 - Y * Y)⁻¹ * (Y ^ 2) := by
          rw [hY2H.eq, h2, sq]; simp only [Matrix.mul_assoc]]
  exact h1sq.inv.posSemidef.conjTranspose_mul_mul_same (Y ^ 2)

/-! ### 3. Spectral Properties of `resolventExpectation` -/

/-- Positive definiteness of the expected resolvent `resolventExpectation b α r A hA t`. -/
theorem posDef_resolventExpectation {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    (resolventExpectation b α r A hA t).PosDef := by
  rw [resolventExpectation_eq_setIntegral hα A hA t, ← ProbabilityTheory.matrixWeightTotal_def]
  refine ProbabilityTheory.posDef_matrixWeightTotal _ _
    (barrierDomain_nonempty r A t) (isOpen_barrierDomain r A t)
    (((contDiffOn_tiltedDensity b α r A hA t).continuousOn).smul
      (contDiffOn_barrierResolvent hA t).continuousOn)
    (integrableOn_tiltedDensity_smul_barrierResolvent (r := r) hb hbα hα A hA t) fun g hg ↦ ?_
  have hR := posDef_barrierResolvent hA hg
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hR.isHermitian.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (tiltedDensity_pos (b := b) (r := r) hα A hA t g) (hR.dotProduct_mulVec_pos hx)

/-- Symmetry of the expected resolvent `resolventExpectation b α r A hA t`. -/
theorem isHermitian_resolventExpectation {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    (resolventExpectation b α r A hA t).IsHermitian :=
  (posDef_resolventExpectation hb hbα hα A hA t).isHermitian

/-- Loewner lower bound `1 ≤ resolventExpectation b α r A hA t`. -/
theorem one_le_resolventExpectation {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    (1 : Matrix (Fin d) (Fin d) ℝ) ≤ resolventExpectation b α r A hA t := by
  rw [Matrix.le_iff, ← integral_rescaled_mul_resolvent_mul_rescaled_eq hb hbα hα A hA t]
  exact posSemidef_integral_tiltedMeasure hα A hA t
    (integrable_rescaled_mul_resolvent_mul_rescaled hb hbα hα A hA t)
    fun _ hg ↦ posSemidef_rescaled_mul_resolvent_mul_rescaled hA hg

/-- Every eigenvalue of `resolventExpectation b α r A hA t` is at least `1`. -/
theorem one_le_eigenvalues_resolventExpectation {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) (a : Fin d) :
    1 ≤ (isHermitian_resolventExpectation (r := r) hb hbα hα A hA t).eigenvalues a := by
  set hS := isHermitian_resolventExpectation (r := r) hb hbα hα A hA t
  let v : EuclideanSpace ℝ (Fin d) := hS.eigenvectorBasis a
  have hv_eig : resolventExpectation b α r A hA t *ᵥ v.ofLp = hS.eigenvalues a • v.ofLp := by
    simpa [v] using hS.mulVec_eigenvectorBasis a
  have hv_norm : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hsq := EuclideanSpace.real_norm_sq_eq v
    rw [hS.eigenvectorBasis.orthonormal.1 a, one_pow] at hsq; simpa [dotProduct, sq] using hsq.symm
  have hnn := (Matrix.le_iff.mp
    (one_le_resolventExpectation (r := r) hb hbα hα A hA t)).dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hnn; linarith

/-- Loewner upper bound `S_t ≤ ‖S_t‖ • 1` for the expected resolvent. -/
theorem resolventExpectation_le_opNorm_smul_one {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    resolventExpectation b α r A hA t ≤
      ‖resolventExpectation b α r A hA t‖ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  set S := resolventExpectation b α r A hA t
  set hS := isHermitian_resolventExpectation (r := r) hb hbα hα A hA t
  rw [Matrix.le_iff, show ‖S‖ • (1 : Matrix (Fin d) (Fin d) ℝ) - S =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hS.eigenvectorUnitary
        (‖S‖ • 1 - Matrix.diagonal hS.eigenvalues) by
      rw [map_sub, map_smul, map_one]; congr 1; exact hS.spectral_theorem,
    Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    show ‖S‖ • (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal hS.eigenvalues =
      Matrix.diagonal (fun i ↦ ‖S‖ - hS.eigenvalues i) by
      ext i j; by_cases hij : i = j <;> simp [hij]]
  refine (Matrix.PosSemidef.diagonal ?_).mul_mul_conjTranspose_same _
  intro i; simp only [Pi.zero_apply]; linarith [(abs_le.mp (abs_eigenvalue_le_l2_opNorm hS i)).2]

/-- Existence of an eigenbasis index realizing `‖resolventExpectation b α r A hA t‖` for `1 ≤ d`. -/
theorem exists_unit_eigenvector_opNorm_resolventExpectation {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α) (hd : 1 ≤ d)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    ∃ a : Fin d, (isHermitian_resolventExpectation (r := r) hb hbα hα A hA t).eigenvalues a =
      ‖resolventExpectation b α r A hA t‖ := by
  set hS := isHermitian_resolventExpectation (r := r) hb hbα hα A hA t
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    (fun i : Fin d ↦ ‖hS.eigenvalues i‖₊)
  refine ⟨a, ?_⟩
  have hsup : ‖hS.eigenvalues‖ = ‖hS.eigenvalues a‖ := by
    rw [Pi.norm_def]; exact congrArg NNReal.toReal ha
  have hpos := zero_le_one.trans
    (one_le_eigenvalues_resolventExpectation (r := r) hb hbα hα A hA t a)
  rw [hS.l2_opNorm_eq_norm_eigenvalues, hsup, Real.norm_of_nonneg hpos]

/-! ### 4. Continuity of `t ↦ resolventExpectation b α r A hA t` -/

private lemma continuousAt_matrix_inv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det) :
    ContinuousAt (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) M := by
  have heq : (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) = Ring.inverse := by
    ext N : 1; by_cases hN : IsUnit N
    · obtain ⟨u, rfl⟩ := hN; rw [Ring.inverse_unit]; exact Matrix.inv_eq_right_inv u.mul_inv
    · rw [Ring.inverse_non_unit _ hN, Matrix.nonsing_inv_apply_not_isUnit N
        (mt (Matrix.isUnit_iff_isUnit_det (A := N)).mpr hN)]
  rw [heq]
  exact NormedRing.inverse_continuousAt ((Matrix.isUnit_iff_isUnit_det (A := M)).mpr hM).unit

private lemma continuous_smoothBarrierWeight_smul_inv_one_sub {b α : ℝ} {d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 2 < α) :
    Continuous (fun Y : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) ↦
      smoothBarrierWeight b α Y • (1 - (Y : Matrix (Fin d) (Fin d) ℝ))⁻¹) := by
  have hα1 : 1 < α := by linarith
  have hα_half : 1 < α / 2 := by linarith
  refine continuous_iff_continuousAt.mpr fun Y ↦ ?_
  rcases lt_or_ge ‖(Y : Matrix (Fin d) (Fin d) ℝ)‖ 1 with hlt | hge
  · have hu : IsUnit (1 - (Y : Matrix (Fin d) (Fin d) ℝ)).det :=
      isUnit_iff_ne_zero.mpr (posDef_one_sub_of_norm_lt_one
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2) hlt).1.det_pos.ne'
    exact ((differentiable_smoothBarrierWeight d hα1).continuous.continuousAt).smul
      (ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv hu)
        (continuous_const.sub continuous_subtype_val).continuousAt)
  · rw [ContinuousAt, smoothBarrierWeight_eq_zero_of_one_le_norm hge, zero_smul,
      tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    let g : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) → ℝ := fun Z ↦
      smoothBarrierWeight (b / 2) (α / 2) Z *
        (Real.exp (α / 2 - b / 2) * (2 ^ (α / 2 - 1) * 2 ^ (α / 2)))
    have hg_cont : Continuous g :=
      ((differentiable_smoothBarrierWeight d hα_half).continuous).mul continuous_const
    have h0 : g Y = 0 := by simp [g, smoothBarrierWeight_eq_zero_of_one_le_norm hge]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun Z ↦ ?_)
      (by rw [← h0]; exact hg_cont.continuousAt)
    have hmul : smoothBarrierWeight b α Z =
        smoothBarrierWeight (b / 2) (α / 2) Z * smoothBarrierWeight (b / 2) (α / 2) Z := by
      rcases lt_or_ge ‖(Z : Matrix (Fin d) (Fin d) ℝ)‖ 1 with hz | hz
      · rw [smoothBarrierWeight_eq_exp_neg_barrierPotential hz,
          smoothBarrierWeight_eq_exp_neg_barrierPotential hz, ← Real.exp_add]
        congr 1; simp only [barrierPotential_def]; ring
      · simp [smoothBarrierWeight_eq_zero_of_one_le_norm hz]
    rw [hmul, mul_smul, norm_smul, Real.norm_of_nonneg (smoothBarrierWeight_nonneg _ _ Z)]
    exact mul_le_mul_of_nonneg_left
      (norm_smoothBarrierWeight_smul_inv_one_sub_le (by linarith) (by linarith) hα_half Z)
      (smoothBarrierWeight_nonneg _ _ Z)

/-- Continuity of `t ↦ resolventExpectation b α r A hA t` for `0 ≤ b ≤ α` and `2 < α`. -/
theorem continuous_resolventExpectation {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 2 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) :
    Continuous (resolventExpectation b α r A hA) := by
  have hα1 : 1 < α := by linarith
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let Ψ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun Y ↦ smoothBarrierWeight b α Y • (1 - (Y : Matrix (Fin d) (Fin d) ℝ))⁻¹
  have hΨ_cont : Continuous Ψ := continuous_smoothBarrierWeight_smul_inv_one_sub hb hbα hα
  let num : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ ∫ g, Ψ (t • rescaledSelfAdjoint r A hA g) ∂γ
  have hnum_cont : Continuous num := continuous_of_dominated
    (fun t ↦ (hΨ_cont.comp
      ((rescaledSelfAdjointCLM r A hA).continuous.const_smul t)).aestronglyMeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦
      norm_smoothBarrierWeight_smul_inv_one_sub_le hb hbα hα1 _) (integrable_const _)
    (Filter.Eventually.of_forall fun _ ↦ hΨ_cont.comp (continuous_id.smul continuous_const))
  have heq : resolventExpectation b α r A hA =
      fun t ↦ (partitionZ b α r A hA t)⁻¹ • num t := funext fun t ↦ by
    have hZ_pos : 0 < partitionZ b α r A hA t := partitionZ_pos hα1 A hA t
    let wt := fun g ↦ smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g)
    have hwt_meas : Measurable (fun g ↦ ENNReal.ofReal (wt g / partitionZ b α r A hA t)) :=
      (((differentiable_smoothBarrierWeight d hα1).continuous.comp
        ((rescaledSelfAdjointCLM r A hA).continuous.const_smul t)).div_const _).measurable
        |>.ennreal_ofReal
    rw [resolventExpectation_def, tiltedMeasure_def]
    change (∫ g, barrierResolvent r A t g ∂(γ.withDensity fun g ↦
        ENNReal.ofReal (wt g / partitionZ b α r A hA t))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hwt_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (div_nonneg (smoothBarrierWeight_nonneg b α _) hZ_pos.le),
      barrierResolvent_apply, div_eq_mul_inv, mul_comm (wt g), ← smul_smul]; rfl
  rw [heq]; exact ((continuous_partitionZ hb hbα hα1 A hA).inv₀
    fun t ↦ (partitionZ_pos hα1 A hA t).ne').smul hnum_cont

/-! ### 5. Quartic Dirichlet-Form Trace Bounds $T_1$ and $T_2$ -/

private lemma posSemidef_finset_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (M : ι → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ i ∈ s, (M i).PosSemidef) :
    (∑ i ∈ s, M i).PosSemidef := by
  induction s using Finset.cons_induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hM a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hM i (Finset.mem_cons_of_mem hi))

private lemma trace_mul_nonneg_of_posSemidef {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace := by
  set U := (hP.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hspec : P = U * Matrix.diagonal hP.isHermitian.eigenvalues * star U := by
    simpa [Unitary.conjStarAlgAut_apply] using hP.isHermitian.spectral_theorem
  have htr : (P * Q).trace = (Matrix.diagonal hP.isHermitian.eigenvalues * (Uᴴ * Q * U)).trace := by
    nth_rw 1 [hspec]
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  have hN : (Uᴴ * Q * U).PosSemidef := hQ.conjTranspose_mul_mul_same U
  have heig := hP.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hP
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul]; refine mul_nonneg (heig i) ?_
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
    hN.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))

private lemma trace_mul_le_of_posSemidef_of_le_smul_one {d : ℕ}
    {P Q : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hP : P.PosSemidef) (hQ : Q ≤ c • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    (P * Q).trace ≤ c * P.trace := by
  have hnn := trace_mul_nonneg_of_posSemidef hP (Matrix.le_iff.mp hQ)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at hnn; linarith

private lemma sum_sq_le_card_smul_one {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) (hA_norm : ∀ i, ‖A i‖ ≤ 1) :
    (∑ i : Fin n, A i ^ 2) ≤ (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Matrix.le_iff, show (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - ∑ i : Fin n, A i ^ 2 =
      ∑ i : Fin n, (1 - A i ^ 2) by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ n (1 : Matrix (Fin d) (Fin d) ℝ)]]
  exact posSemidef_finset_sum Finset.univ _ fun i _ ↦ by
    rw [sq]; exact Matrix.le_iff.mp (posSemidef_one_sub_sq_of_norm_le_one (hA i) (hA_norm i))

private lemma integral_sum_trace_conj_le {b α r : ℝ} {n d : ℕ} (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1) (t : ℝ)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hInt : Integrable M (tiltedMeasure b α r A hA t))
    (hPSD : ∀ g ∈ barrierDomain r A t, (M g).PosSemidef) :
    (∫ g, ∑ i : Fin n, (A i * M g * A i).trace ∂(tiltedMeasure b α r A hA t)) ≤
      (n : ℝ) * (∫ g, M g ∂(tiltedMeasure b α r A hA t)).trace := by
  have hsum : ∀ g, (∑ i : Fin n, (A i * M g * A i).trace) =
      traceMulRightCLM (∑ i : Fin n, A i ^ 2) (M g) := fun g ↦ by
    rw [traceMulRightCLM_apply, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.trace_mul_comm (A i * M g) (A i), ← Matrix.mul_assoc, ← sq,
      Matrix.trace_mul_comm (A i ^ 2) (M g)]
  simp_rw [hsum]; rw [(traceMulRightCLM (∑ i : Fin n, A i ^ 2)).integral_comp_comm hInt,
    traceMulRightCLM_apply]
  exact trace_mul_le_of_posSemidef_of_le_smul_one
    (posSemidef_integral_tiltedMeasure hα A hA t hInt hPSD) (sum_sq_le_card_smul_one A hA hA_norm)

/-- Upper bound `T₂ ≤ n * (S_t - 1).trace` on the second fourth-moment Dirichlet-form sum. -/
theorem quartic_dirichlet_T2_le {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1) (t : ℝ) :
    (∫ g, ∑ i : Fin n,
        (A i * (t • rescaledMatrix r A g) * barrierResolvent r A t g *
          (t • rescaledMatrix r A g) * A i).trace ∂(tiltedMeasure b α r A hA t)) ≤
      (n : ℝ) * (resolventExpectation b α r A hA t - 1).trace := by
  have h := integral_sum_trace_conj_le hα A hA hA_norm t
    (integrable_rescaled_mul_resolvent_mul_rescaled (r := r) hb hbα hα A hA t)
    (fun _ hg ↦ posSemidef_rescaled_mul_resolvent_mul_rescaled hA hg)
  rw [integral_rescaled_mul_resolvent_mul_rescaled_eq hb hbα hα A hA t] at h
  simpa only [Matrix.mul_assoc] using h

/-- Upper bound `T₁ ≤ 2 * n * (S_t - 1).trace` on the first fourth-moment Dirichlet-form sum. -/
theorem quartic_dirichlet_T1_le {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1) (t : ℝ) :
    (∫ g, ∑ i : Fin n,
        ((t • rescaledMatrix r A g) * A i * barrierResolvent r A t g *
          A i * (t • rescaledMatrix r A g)).trace ∂(tiltedMeasure b α r A hA t)) ≤
      2 * (n : ℝ) * (resolventExpectation b α r A hA t - 1).trace := by
  let X := fun g ↦ t • rescaledMatrix r A g
  let R := barrierResolvent r A t
  let B : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ :=
    fun g ↦ ∑ i : Fin n, A i * X g ^ 2 * A i
  have hX_cont : Continuous X := continuous_smul_rescaled r A hA t
  have hB_cont : Continuous B := by dsimp [B]; fun_prop
  have hB_norm : ∀ g ∈ barrierDomain r A t, ‖B g‖ ≤ n := fun g hg ↦ by
    have hg1 := (mem_barrierDomain_iff.mp hg).le
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp))
    have hX2 : ‖X g ^ 2‖ ≤ 1 := (norm_pow_le' _ two_pos).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hg1 2).trans_eq (one_pow 2))
    exact (norm_mul₃_le _ _ _).trans ((mul_le_mul (mul_le_mul (hA_norm i) hX2 (norm_nonneg _)
      zero_le_one) (hA_norm i) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hB_le : ∀ g ∈ barrierDomain r A t, B g ≤ (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    intro g hg; refine (Matrix.le_iff.mpr ?_).trans (sum_sq_le_card_smul_one A hA hA_norm)
    rw [show (∑ i : Fin n, A i ^ 2) - B g = ∑ i : Fin n, (A i)ᴴ * (1 - X g ^ 2) * A i by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hA i).eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, sq]]
    refine posSemidef_finset_sum Finset.univ _ fun i _ ↦ ?_
    have h1X2 : (1 - X g ^ 2).PosSemidef := by
      rw [sq]; exact Matrix.le_iff.mp (posSemidef_one_sub_sq_of_norm_le_one
        (isHermitian_smul_rescaled r hA t g) (mem_barrierDomain_iff.mp hg).le)
    exact h1X2.conjTranspose_mul_mul_same (A i)
  have hIntB : Integrable (fun g ↦ (B g).trace) (tiltedMeasure b α r A hA t) :=
    (matrixTraceCLM d).integrable_comp
      (integrable_tiltedMeasure_of_bounded hb hbα hα A hA t hB_cont.continuousOn n hB_norm)
  have hIntBX : Integrable (fun g ↦ (B g * X g).trace) (tiltedMeasure b α r A hA t) :=
    (matrixTraceCLM d).integrable_comp (integrable_tiltedMeasure_of_bounded hb hbα hα A hA t
      (hB_cont.mul hX_cont).continuousOn n fun g hg ↦ (norm_mul_le _ _).trans
      ((mul_le_mul (hB_norm g hg) (mem_barrierDomain_iff.mp hg).le (norm_nonneg _)
        (Nat.cast_nonneg n)).trans_eq (mul_one _)))
  have hIntBXRX : Integrable (fun g ↦ (B g * (X g * R g * X g)).trace)
      (tiltedMeasure b α r A hA t) :=
    (matrixTraceCLM d).integrable_comp (integrable_tiltedMeasure_of_le_resolvent hb hbα hα A hA t
      (hB_cont.continuousOn.mul ((hX_cont.continuousOn.mul
        (contDiffOn_barrierResolvent hA t).continuousOn).mul hX_cont.continuousOn)) n fun g hg ↦ by
      have hg1 := (mem_barrierDomain_iff.mp hg).le
      have hXRX : ‖X g * R g * X g‖ ≤ ‖R g‖ := (norm_mul₃_le _ _ _).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_right hg1 (norm_nonneg _)) hg1 (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hB_norm g hg) hXRX (norm_nonneg _) (Nat.cast_nonneg n)))
  have hcongr : (∫ g, ∑ i : Fin n, (X g * A i * R g * A i * X g).trace
        ∂(tiltedMeasure b α r A hA t)) =
      ∫ g, (((B g).trace + (B g * X g).trace) + (B g * (X g * R g * X g)).trace)
        ∂(tiltedMeasure b α r A hA t) := by
    refine integral_tiltedMeasure_congr_barrierDomain hα A hA t fun g hg ↦ ?_
    have hsum : ∑ i : Fin n, (X g * A i * R g * A i * X g).trace = (B g * R g).trace := by
      rw [Matrix.sum_mul, Matrix.trace_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.trace_mul_comm (X g * A i * R g * A i) (X g),
        show X g * (X g * A i * R g * A i) = (X g ^ 2 * A i * R g) * A i by
          rw [sq]; simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm (X g ^ 2 * A i * R g) (A i)]
      simp only [Matrix.mul_assoc]
    have hR_eq : R g = 1 + X g + X g * R g * X g := by
      have hid := rescaled_mul_barrierResolvent_mul_rescaled hA hg
      change X g * R g * X g = R g - 1 - X g at hid; rw [hid]; abel
    rw [hsum]; nth_rw 1 [hR_eq]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, Matrix.trace_add]
  have hBX_zero : (∫ g, (B g * X g).trace ∂(tiltedMeasure b α r A hA t)) = 0 :=
    integral_odd_tiltedMeasure_eq_zero A hA t fun g ↦ by
      simp [B, X, rescaledMatrix_neg, smul_neg, Matrix.trace_neg]
  have hterm1 : (∫ g, (B g).trace ∂(tiltedMeasure b α r A hA t)) ≤
      (n : ℝ) * (resolventExpectation b α r A hA t - 1).trace := by
    have h1 := integral_sum_trace_conj_le hα A hA hA_norm t
      (integrable_sq_rescaled (r := r) hb hbα hα A hA t) fun g _ ↦ by
        have hp := Matrix.PosSemidef.one.conjTranspose_mul_mul_same (X g)
        rwa [Matrix.mul_one, (isHermitian_smul_rescaled r hA t g).eq, ← sq] at hp
    simp_rw [← Matrix.trace_sum] at h1
    have hsq_le := integral_sq_le_integral_rescaled_mul_resolvent_mul_rescaled
      (r := r) hb hbα hα A hA t
    rw [integral_rescaled_mul_resolvent_mul_rescaled_eq hb hbα hα A hA t] at hsq_le
    have hnn := (Matrix.le_iff.mp hsq_le).trace_nonneg; rw [Matrix.trace_sub] at hnn
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
  have hterm3 : (∫ g, (B g * (X g * R g * X g)).trace ∂(tiltedMeasure b α r A hA t)) ≤
      (n : ℝ) * (resolventExpectation b α r A hA t - 1).trace := by
    have hIntXRX := integrable_rescaled_mul_resolvent_mul_rescaled (r := r) hb hbα hα A hA t
    have hIntRHS := ((matrixTraceCLM d).integrable_comp hIntXRX).const_mul (n : ℝ)
    have hmono : (∫ g, (B g * (X g * R g * X g)).trace ∂(tiltedMeasure b α r A hA t)) ≤
        ∫ g, (n : ℝ) * (X g * R g * X g).trace ∂(tiltedMeasure b α r A hA t) := by
      rw [integral_tiltedMeasure_eq_setIntegral hα A hA t,
        integral_tiltedMeasure_eq_setIntegral hα A hA t]
      refine setIntegral_mono_on
        ((integrable_tiltedMeasure_iff_integrableOn hα A hA t _).mp hIntBXRX)
        ((integrable_tiltedMeasure_iff_integrableOn hα A hA t _).mp hIntRHS)
        (isOpen_barrierDomain r A t).measurableSet fun g hg ↦ ?_
      simp only [smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (tiltedDensity_pos (b := b) (r := r) hα A hA t g).le
      rw [Matrix.trace_mul_comm]
      exact trace_mul_le_of_posSemidef_of_le_smul_one
        (posSemidef_rescaled_mul_resolvent_mul_rescaled hA hg) (hB_le g hg)
    have htr := (matrixTraceCLM d).integral_comp_comm hIntXRX
    rw [matrixTraceCLM_apply,
      integral_rescaled_mul_resolvent_mul_rescaled_eq hb hbα hα A hA t] at htr
    exact hmono.trans_eq ((integral_const_mul _ _).trans (congrArg _ htr))
  rw [hcongr, integral_add (f := fun g ↦ (B g).trace + (B g * X g).trace)
      (g := fun g ↦ (B g * (X g * R g * X g)).trace) (hIntB.add hIntBX) hIntBXRX,
    integral_add hIntB hIntBX, hBX_zero, add_zero]
  linarith

end Papers.arxiv_2609_16100
