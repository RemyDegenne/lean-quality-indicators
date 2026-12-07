module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Leung, "Shifted Lévy's Dragon
   Curve and Directed Graph", arXiv:2605.02988 (v1), https://arxiv.org/abs/2605.02988. Original
   paper copyright (c) 2026 Jonathan Leung, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2605_02988.BinaryAndGraphs
public import Papers.arxiv_2605_02988.SelfSimilarDeRham

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Shifted Lévy's Dragon Curve, Power Series Formula, and Directed Graph $\mathcal{G}_2$

This module formalizes the $s$-shifted Lévy's dragon curve $L_s$, its de Rham functional equation,
the complex power series representation of its continuous parameterization, the directed graph
$\mathcal{G}_2$ characterization, and the scaled-and-translated family $L_{\lambda, \tau}$ from
Sections 4 and 5 of Jonathan Leung, *Shifted Lévy's Dragon Curve and Directed Graph*
(`arXiv:2605.02988v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_02988.levyShift`, `Papers.arxiv_2605_02988.levyShiftHomeomorph`,
  `Papers.arxiv_2605_02988.shiftedPhi₀`, `Papers.arxiv_2605_02988.shiftedPhi₁`,
  `Papers.arxiv_2605_02988.shiftedLevyIFS`, `Papers.arxiv_2605_02988.shiftedLevyDragon`,
  `Papers.arxiv_2605_02988.shiftedLevyDragon_eq_image_shift`: shift $s = -1/2 + i/2$, conjugate
  similarities, and shifted attractor $L_s = L + s$.
- `Papers.arxiv_2605_02988.IsShiftedDeRhamSolution`,
  `Papers.arxiv_2605_02988.existsUnique_continuous_shiftedDeRham`,
  `Papers.arxiv_2605_02988.shiftedLevyCurve`,
  `Papers.arxiv_2605_02988.shiftedLevyCurve_eq_sum_of_dyadic`,
  `Papers.arxiv_2605_02988.shiftedTailSeries_eq_zero`,
  `Papers.arxiv_2605_02988.shiftedSeriesTerm`,
  `Papers.arxiv_2605_02988.hasSum_shiftedLevyCurve`,
  `Papers.arxiv_2605_02988.shiftedLevyCurve_eq_tsum`: shifted de Rham curve $G : [0, 1] \to
  \mathbb{C}$, dyadic finite-sum formula, tail cancellation, and main power series theorem.
- `Papers.arxiv_2605_02988.shiftedLevyCurve_eq_tsum_levyDigitSeq₂`,
  `Papers.arxiv_2605_02988.satisfiesGRC_pi_div_two_levyDigitSeq₂_iff`,
  `Papers.arxiv_2605_02988.not_satisfiesGRC_levyDigitSeq₂_of_lt_one`,
  `Papers.arxiv_2605_02988.revolvingSeriesMap₂`,
  `Papers.arxiv_2605_02988.shiftedLevyDragon_eq_setOf_followsGraphG₂`,
  `Papers.arxiv_2605_02988.tsum_levyGraphLabel₂_eq_add_shift`: revolving series, sharp GRC
  characterization, $\mathcal{G}_2$ characterization of $L_s$, and shared-quiver shift identity.
- `Papers.arxiv_2605_02988.scaledShiftedG₀`, `Papers.arxiv_2605_02988.scaledShiftedG₁`,
  `Papers.arxiv_2605_02988.scaledShiftedIFS`,
  `Papers.arxiv_2605_02988.scaledShiftedLevyDragon`,
  `Papers.arxiv_2605_02988.existsUnique_scaledShiftedLevyDragon`: scaled and translated dragon
  curve $L_{\lambda, \tau}$ and its self-similar IFS characterization.

## Source correspondence

Corresponds to `main.tex`:
- Section 4, `\label{eq:s-levy}` (lines 391–404): `levyShift`, `levyShiftHomeomorph`,
  `shiftedPhi₀`, `shiftedPhi₁`, `shiftedLevyIFS`, `shiftedPhi₀_eq_conj`, `shiftedPhi₁_eq_conj`,
  `shiftedPhi₀_eq_shift_formula`, `shiftedPhi₁_eq_shift_formula`, `shiftedLevyDragon`,
  `shiftedLevyDragon_eq_union`, `existsUnique_shiftedLevyDragon`,
  `shiftedLevyDragon_eq_image_shift`.
- Section 4, `\label{eq:s-functional}` (lines 408–442): `fixedPoint_shiftedPhi₀`,
  `fixedPoint_shiftedPhi₁`, `shiftedPhi₁_fixedPoint_eq_zero`, `shiftedPhi₀_fixedPoint_eq_zero`,
  `IsShiftedDeRhamSolution`, `existsUnique_continuous_shiftedDeRham`, `shiftedLevyCurve`,
  `shiftedLevyCurve_zero`, `shiftedLevyCurve_one`, `shiftedLevyCurve_half`,
  `shiftedLevyCurve_quarter`, `shiftedLevyCurve_threeQuarters`.
- Section 4, and `\label{Main-Result}`
  (lines 444–544): `shiftedLevyCurve_eq_sum_of_dyadic`, `shiftedTailSeries_eq_zero`,
  `shiftedSeriesTerm`, `hasSum_shiftedLevyCurve`, `shiftedLevyCurve_eq_tsum`.
- Section 4, `\label{eq: L2 expression}` (lines 549–602):
  `shiftedLevyCurve_eq_tsum_levyDigitSeq₂`, `satisfiesGRC_pi_div_two_levyDigitSeq₂_iff`,
  `not_satisfiesGRC_levyDigitSeq₂_of_lt_one`, `levyDigitSeq₂_step_cases`,
  `levyDigitSeq₂_example_nine`, `levyDigitSeq₂_example_eleven`, `revolvingSeriesMap₂`,
  `shiftedLevyDragon_eq_setOf_followsGraphG₂`, `tsum_levyGraphLabel₂_eq_add_shift`.
- Section 5, `\label{eq:general shifted levy}` (lines 608–618): `scaledShiftedG₀`,
  `scaledShiftedG₁`, `scaledShiftedIFS`, `scaledShiftedLevyDragon`,
  `isContractingSimilarity_scaledShiftedIFS`, `scaledShiftedLevyDragon_eq_union`,
  `existsUnique_scaledShiftedLevyDragon`, `scaledShiftedLevyDragon_one_zero`,
  `scaledShiftedLevyDragon_one_shift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_02988

open Filter Set TopologicalSpace
open scoped NNReal Topology

/-! ### 1. Shift $s = -1/2 + i/2$, Shifted IFS $\{\phi_0, \phi_1\}$, and Shifted Dragon $L_s$ -/

/-- Complex translation vector $s = -1/2 + i/2$ defining the shifted Lévy's dragon curve $L_s$. -/
noncomputable def levyShift : ℂ := -1 / 2 + Complex.I / 2
/-- Definitional equality for `levyShift`. -/
lemma levyShift_def : levyShift = -1 / 2 + Complex.I / 2 := by rfl
/-- Real part of `levyShift`. -/
@[simp, grind =] lemma levyShift_re : levyShift.re = -1 / 2 := by rw [levyShift_def]; simp
/-- Imaginary part of `levyShift`. -/
@[simp, grind =] lemma levyShift_im : levyShift.im = 1 / 2 := by rw [levyShift_def]; simp
/-- Compact fraction form $s = (-1 + i) / 2$ of `levyShift`. -/
lemma levyShift_eq_div : levyShift = (-1 + Complex.I) / 2 := by rw [levyShift_def]; ring
/-- Relation $s = -\alpha$ between `levyShift` and `levyAlpha`. -/
lemma levyShift_eq_neg_levyAlpha : levyShift = -levyAlpha := by
  rw [levyShift_def, levyAlpha_def]; ring
/-- Translation homeomorphism $S(z) = z + s$ on $\mathbb{C}$ mapping $L$ onto $L_s$. -/
noncomputable def levyShiftHomeomorph : ℂ ≃ₜ ℂ := Homeomorph.addRight levyShift
/-- Definitional equality for `levyShiftHomeomorph`. -/
lemma levyShiftHomeomorph_def : levyShiftHomeomorph = Homeomorph.addRight levyShift := by rfl
/-- Pointwise evaluation $S(z) = z + s$ of `levyShiftHomeomorph`. -/
@[simp, grind =] lemma levyShiftHomeomorph_apply (z : ℂ) :
    levyShiftHomeomorph z = z + levyShift := by rfl
/-- Explicit subtraction form $S(z) = z - (1 - i)/2$ of `levyShiftHomeomorph`. -/
lemma levyShiftHomeomorph_eq_sub (z : ℂ) : levyShiftHomeomorph z = z - (1 - Complex.I) / 2 := by
  rw [levyShiftHomeomorph_apply, levyShift_def]; ring
/-- Pointwise evaluation $S^{-1}(z) = z - s$ of `levyShiftHomeomorph.symm`. -/
@[simp, grind =] lemma levyShiftHomeomorph_symm_apply (z : ℂ) :
    levyShiftHomeomorph.symm z = z - levyShift :=
  levyShiftHomeomorph.injective
    (by rw [levyShiftHomeomorph.apply_symm_apply, levyShiftHomeomorph_apply, sub_add_cancel])

/-- First contracting similarity $\phi_0(z) = \alpha z - 1/2$ of the shifted Lévy IFS. -/
noncomputable def shiftedPhi₀ (z : ℂ) : ℂ := levyAlpha * z - 1 / 2
/-- Definitional equality for `shiftedPhi₀`. -/
lemma shiftedPhi₀_def : shiftedPhi₀ = fun z : ℂ ↦ levyAlpha * z - 1 / 2 := by rfl
/-- Pointwise evaluation of `shiftedPhi₀`. -/
@[simp, grind =] lemma shiftedPhi₀_apply (z : ℂ) : shiftedPhi₀ z = levyAlpha * z - 1 / 2 := by rfl
/-- Second contracting similarity $\phi_1(z) = (1 - \alpha) z + 1/2$ of the shifted Lévy IFS. -/
noncomputable def shiftedPhi₁ (z : ℂ) : ℂ := (1 - levyAlpha) * z + 1 / 2
/-- Definitional equality for `shiftedPhi₁`. -/
lemma shiftedPhi₁_def : shiftedPhi₁ = fun z : ℂ ↦ (1 - levyAlpha) * z + 1 / 2 := by rfl
/-- Pointwise evaluation of `shiftedPhi₁`. -/
@[simp, grind =] lemma shiftedPhi₁_apply (z : ℂ) :
    shiftedPhi₁ z = (1 - levyAlpha) * z + 1 / 2 := by rfl
/-- Indexed two-branch shifted iterated function system `shiftedLevyIFS` $= (\phi_0, \phi_1)$. -/
noncomputable def shiftedLevyIFS : Fin 2 → ℂ → ℂ :=
  fun i ↦ if i = 0 then shiftedPhi₀ else shiftedPhi₁
/-- Definitional equality for `shiftedLevyIFS`. -/
lemma shiftedLevyIFS_def :
    shiftedLevyIFS = fun i : Fin 2 ↦ if i = 0 then shiftedPhi₀ else shiftedPhi₁ := by rfl
/-- Pointwise branch evaluation of `shiftedLevyIFS`. -/
lemma shiftedLevyIFS_apply (i : Fin 2) (z : ℂ) :
    shiftedLevyIFS i z = if i = 0 then shiftedPhi₀ z else shiftedPhi₁ z := by
  simp only [shiftedLevyIFS_def]; split_ifs <;> rfl
/-- Branch $0$ of `shiftedLevyIFS` is `shiftedPhi₀`. -/
@[simp, grind =] lemma shiftedLevyIFS_zero : shiftedLevyIFS 0 = shiftedPhi₀ := by rfl
/-- Branch $1$ of `shiftedLevyIFS` is `shiftedPhi₁`. -/
@[simp, grind =] lemma shiftedLevyIFS_one : shiftedLevyIFS 1 = shiftedPhi₁ := by rfl

/-- Algebraic shift identity $\alpha(z - s) + s = \phi_0(z)$ for the first branch. -/
theorem shiftedPhi₀_eq_shift_formula (z : ℂ) :
    levyAlpha * (z - levyShift) + levyShift = shiftedPhi₀ z := by
  rw [shiftedPhi₀_apply, levyShift_eq_neg_levyAlpha]; linear_combination -levyAlpha_mul_one_sub
/-- Algebraic shift identity $(1 - \alpha)(z - s) + \alpha + s = \phi_1(z)$ for branch $1$. -/
theorem shiftedPhi₁_eq_shift_formula (z : ℂ) :
    (1 - levyAlpha) * (z - levyShift) + levyAlpha + levyShift = shiftedPhi₁ z := by
  rw [shiftedPhi₁_apply, levyShift_eq_neg_levyAlpha]; linear_combination levyAlpha_mul_one_sub
/-- Topological conjugation identity $\phi_0(z) = (S \circ \psi_0 \circ S^{-1})(z)$. -/
theorem shiftedPhi₀_eq_conj (z : ℂ) :
    shiftedPhi₀ z = levyShiftHomeomorph (levyPsi₀ (levyShiftHomeomorph.symm z)) := by
  rw [levyShiftHomeomorph_apply, levyPsi₀_apply, levyShiftHomeomorph_symm_apply,
    shiftedPhi₀_eq_shift_formula]
/-- Topological conjugation identity $\phi_1(z) = (S \circ \psi_1 \circ S^{-1})(z)$. -/
theorem shiftedPhi₁_eq_conj (z : ℂ) :
    shiftedPhi₁ z = levyShiftHomeomorph (levyPsi₁ (levyShiftHomeomorph.symm z)) := by
  rw [levyShiftHomeomorph_apply, levyPsi₁_apply, levyShiftHomeomorph_symm_apply,
    shiftedPhi₁_eq_shift_formula]
/-- Indexed conjugation identity $\phi_i(z) = (S \circ \psi_i \circ S^{-1})(z)$. -/
theorem shiftedLevyIFS_eq_conj (i : Fin 2) (z : ℂ) :
    shiftedLevyIFS i z = levyShiftHomeomorph (levyIFS i (levyShiftHomeomorph.symm z)) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simpa only [shiftedLevyIFS_zero, levyIFS_zero] using shiftedPhi₀_eq_conj z
  · simpa only [shiftedLevyIFS_one, levyIFS_one] using shiftedPhi₁_eq_conj z
/-- `shiftedPhi₀` is a contracting similarity on $\mathbb{C}$ with ratio $\sqrt{2}/2$. -/
theorem isContractingSimilarity_shiftedPhi₀ :
    Dynamics.IsContractingSimilarity (Real.sqrt 2 / 2) shiftedPhi₀ := by
  rw [Dynamics.isContractingSimilarity_iff]
  refine ⟨by positivity, by rw [← norm_levyAlpha]; exact norm_levyAlpha_lt_one, fun x y ↦ ?_⟩
  simp only [shiftedPhi₀_apply, dist_eq_norm]
  rw [show levyAlpha * x - 1 / 2 - (levyAlpha * y - 1 / 2) = levyAlpha * (x - y) by ring,
    norm_mul, norm_levyAlpha]
/-- `shiftedPhi₁` is a contracting similarity on $\mathbb{C}$ with ratio $\sqrt{2}/2$. -/
theorem isContractingSimilarity_shiftedPhi₁ :
    Dynamics.IsContractingSimilarity (Real.sqrt 2 / 2) shiftedPhi₁ := by
  rw [Dynamics.isContractingSimilarity_iff]
  refine ⟨by positivity, by rw [← norm_one_sub_levyAlpha]; exact norm_one_sub_levyAlpha_lt_one,
    fun x y ↦ ?_⟩
  simp only [shiftedPhi₁_apply, dist_eq_norm]
  rw [show (1 - levyAlpha) * x + 1 / 2 - ((1 - levyAlpha) * y + 1 / 2) = (1 - levyAlpha) * (x - y)
    by ring, norm_mul, norm_one_sub_levyAlpha]
/-- Every branch of `shiftedLevyIFS` is a contracting similarity with ratio $\sqrt{2}/2$. -/
theorem isContractingSimilarity_shiftedLevyIFS (i : Fin 2) :
    Dynamics.IsContractingSimilarity (Real.sqrt 2 / 2) (shiftedLevyIFS i) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact isContractingSimilarity_shiftedPhi₀
  · exact isContractingSimilarity_shiftedPhi₁
/-- `shiftedLevyIFS` is a hyperbolic iterated function system on $\mathbb{C}$. -/
theorem isHyperbolicIFS_shiftedLevyIFS : Dynamics.IsHyperbolicIFS shiftedLevyIFS :=
  Dynamics.isHyperbolicIFS_of_isContractingSimilarity isContractingSimilarity_shiftedLevyIFS
/-- The unique Banach fixed point of `shiftedPhi₀` is $(-1 + i) / 2$. -/
@[simp, grind =] theorem fixedPoint_shiftedPhi₀ {K : ℝ≥0} (h : ContractingWith K shiftedPhi₀) :
    h.fixedPoint shiftedPhi₀ = (-1 + Complex.I) / 2 := by
  refine (h.fixedPoint_unique ?_).symm
  change shiftedPhi₀ ((-1 + Complex.I) / 2) = (-1 + Complex.I) / 2
  rw [shiftedPhi₀_apply, levyAlpha_def]; ring_nf; rw [Complex.I_sq]; ring
/-- The unique Banach fixed point of `shiftedPhi₁` is $(1 + i) / 2$. -/
@[simp, grind =] theorem fixedPoint_shiftedPhi₁ {K : ℝ≥0} (h : ContractingWith K shiftedPhi₁) :
    h.fixedPoint shiftedPhi₁ = (1 + Complex.I) / 2 := by
  refine (h.fixedPoint_unique ?_).symm
  change shiftedPhi₁ ((1 + Complex.I) / 2) = (1 + Complex.I) / 2
  rw [shiftedPhi₁_apply, levyAlpha_def]; ring_nf; rw [Complex.I_sq]; ring
/-- Cross-branch compatibility $\phi_1(\mathrm{Fix}(\phi_0)) = \phi_1((-1 + i)/2) = 0$. -/
theorem shiftedPhi₁_fixedPoint_eq_zero : shiftedPhi₁ ((-1 + Complex.I) / 2) = 0 := by
  rw [shiftedPhi₁_apply, levyAlpha_def]; ring_nf; rw [Complex.I_sq]; ring
/-- Cross-branch compatibility $\phi_0(\mathrm{Fix}(\phi_1)) = \phi_0((1 + i)/2) = 0$. -/
theorem shiftedPhi₀_fixedPoint_eq_zero : shiftedPhi₀ ((1 + Complex.I) / 2) = 0 := by
  rw [shiftedPhi₀_apply, levyAlpha_def]; ring_nf; rw [Complex.I_sq]; ring

/-- The $s$-shifted Lévy's dragon curve bundled in `TopologicalSpace.NonemptyCompacts ℂ`. -/
noncomputable def shiftedLevyDragonCompacts : NonemptyCompacts ℂ :=
  isHyperbolicIFS_shiftedLevyIFS.attractor
/-- Definitional equality for `shiftedLevyDragonCompacts`. -/
lemma shiftedLevyDragonCompacts_def :
    shiftedLevyDragonCompacts = isHyperbolicIFS_shiftedLevyIFS.attractor := by rfl
/-- The $s$-shifted Lévy's dragon curve $L_s \subseteq \mathbb{C}$. -/
noncomputable def shiftedLevyDragon : Set ℂ := (shiftedLevyDragonCompacts : Set ℂ)
/-- Definitional equality for `shiftedLevyDragon`. -/
lemma shiftedLevyDragon_def : shiftedLevyDragon = (shiftedLevyDragonCompacts : Set ℂ) := by rfl
/-- Coercion of `shiftedLevyDragonCompacts` to `Set ℂ` is `shiftedLevyDragon`. -/
@[simp, norm_cast, grind =] lemma coe_shiftedLevyDragonCompacts :
    (shiftedLevyDragonCompacts : Set ℂ) = shiftedLevyDragon := by rfl
/-- `shiftedLevyDragon` is nonempty. -/
theorem shiftedLevyDragon_nonempty : shiftedLevyDragon.Nonempty :=
  shiftedLevyDragonCompacts.nonempty
/-- `shiftedLevyDragon` is compact. -/
theorem isCompact_shiftedLevyDragon : IsCompact shiftedLevyDragon :=
  shiftedLevyDragonCompacts.isCompact
private lemma iUnion_shiftedLevyIFS_image (S : Set ℂ) :
    (⋃ i : Fin 2, shiftedLevyIFS i '' S) = shiftedPhi₀ '' S ∪ shiftedPhi₁ '' S := by
  ext z; simp only [mem_iUnion, mem_union]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> [exact Or.inl hi; exact Or.inr hi]
/-- Self-similarity equation $L_s = \phi_0(L_s) \cup \phi_1(L_s)$ for `shiftedLevyDragon`. -/
theorem shiftedLevyDragon_eq_union :
    shiftedLevyDragon = shiftedPhi₀ '' shiftedLevyDragon ∪ shiftedPhi₁ '' shiftedLevyDragon := by
  rw [← iUnion_shiftedLevyIFS_image, shiftedLevyDragon_def, shiftedLevyDragonCompacts_def]
  exact (Dynamics.iUnion_image_attractor isHyperbolicIFS_shiftedLevyIFS).symm
/-- `shiftedLevyDragon` is the unique nonempty compact subset $K \subseteq \mathbb{C}$ satisfying
$K = \phi_0(K) \cup \phi_1(K)$. -/
theorem existsUnique_shiftedLevyDragon :
    ∃! K : Set ℂ, K.Nonempty ∧ IsCompact K ∧ K = shiftedPhi₀ '' K ∪ shiftedPhi₁ '' K := by
  refine ⟨shiftedLevyDragon,
    ⟨shiftedLevyDragon_nonempty, isCompact_shiftedLevyDragon, shiftedLevyDragon_eq_union⟩, ?_⟩
  rintro K ⟨hK_ne, hK_comp, hK_eq⟩
  let B : NonemptyCompacts ℂ := ⟨⟨K, hK_comp⟩, hK_ne⟩
  have hB_union : (⋃ i : Fin 2, shiftedLevyIFS i '' (B : Set ℂ)) = (B : Set ℂ) := by
    change (⋃ i : Fin 2, shiftedLevyIFS i '' K) = K
    rw [iUnion_shiftedLevyIFS_image]; exact hK_eq.symm
  exact congr_arg (fun C : NonemptyCompacts ℂ ↦ (C : Set ℂ))
    (Dynamics.eq_attractor_of_iUnion_image_eq isHyperbolicIFS_shiftedLevyIFS hB_union)
/-- Hyperspace equivariance `shiftedLevyDragonCompacts = levyDragonCompacts.map S`. -/
theorem shiftedLevyDragonCompacts_eq_map : shiftedLevyDragonCompacts =
    levyDragonCompacts.map levyShiftHomeomorph levyShiftHomeomorph.continuous := by
  rw [shiftedLevyDragonCompacts_def, levyDragonCompacts_def]
  exact (Dynamics.map_homeomorph_attractor_eq levyShiftHomeomorph
    (Dynamics.iUnion_image_attractor isHyperbolicIFS_levyIFS)
    shiftedLevyIFS_eq_conj isHyperbolicIFS_shiftedLevyIFS).symm
/-- The shifted dragon curve $L_s$ equals the translate $L + s$ of Lévy's dragon curve $L$. -/
theorem shiftedLevyDragon_eq_image_shift : shiftedLevyDragon = (· + levyShift) '' levyDragon := by
  simpa only [coe_shiftedLevyDragonCompacts, NonemptyCompacts.coe_map, coe_levyDragonCompacts,
    levyShiftHomeomorph_apply] using
    congr_arg (fun C : NonemptyCompacts ℂ ↦ (C : Set ℂ)) shiftedLevyDragonCompacts_eq_map
/-- Symbolic coding representation of `shiftedLevyDragon`. -/
theorem shiftedLevyDragon_eq_range_codingLimit :
    shiftedLevyDragon = Set.range (ifsCodingLimit isHyperbolicIFS_shiftedLevyIFS 0) :=
  attractor_eq_range_ifsCodingLimit isHyperbolicIFS_shiftedLevyIFS
/-- The origin $0$ lies on `shiftedLevyDragon`. -/
theorem zero_mem_shiftedLevyDragon : (0 : ℂ) ∈ shiftedLevyDragon := by
  rw [shiftedLevyDragon_eq_image_shift]; refine ⟨levyAlpha, levyAlpha_mem_levyDragon, ?_⟩
  dsimp; rw [levyShift_eq_neg_levyAlpha, add_neg_cancel]

/-! ### 2. Shifted Functional Equation and Explicit Dyadic Evaluations -/

/-- Predicate stating that $G : [0, 1] \to \mathbb{C}$ satisfies the shifted de Rham functional
equation $G(x) = \alpha G(2x) - 1/2$ on $[0, 1/2)$ and $G(x) = (1 - \alpha) G(2x - 1) + 1/2$ on
$[1/2, 1]$. -/
def IsShiftedDeRhamSolution (G : unitInterval → ℂ) : Prop :=
  IsDeRhamSolution shiftedPhi₀ shiftedPhi₁ G
/-- Definitional equality for `IsShiftedDeRhamSolution`. -/
lemma isShiftedDeRhamSolution_def (G : unitInterval → ℂ) :
    IsShiftedDeRhamSolution G = IsDeRhamSolution shiftedPhi₀ shiftedPhi₁ G := by rfl
/-- Simp characterization of `IsShiftedDeRhamSolution`. -/
@[simp, grind =] lemma isShiftedDeRhamSolution_iff {G : unitInterval → ℂ} :
    IsShiftedDeRhamSolution G ↔ IsDeRhamSolution shiftedPhi₀ shiftedPhi₁ G := by rfl
/-- Existence and uniqueness of a continuous solution $G : [0, 1] \to \mathbb{C}$ to the shifted
de Rham functional equation. -/
theorem existsUnique_continuous_shiftedDeRham :
    ∃! G : unitInterval → ℂ, Continuous G ∧ IsShiftedDeRhamSolution G := by
  simp only [isShiftedDeRhamSolution_iff]
  rw [existsUnique_continuous_deRham_iff isContractingSimilarity_shiftedPhi₀.contractingWith
      isContractingSimilarity_shiftedPhi₁.contractingWith,
    fixedPoint_shiftedPhi₀, fixedPoint_shiftedPhi₁, shiftedPhi₁_fixedPoint_eq_zero,
    shiftedPhi₀_fixedPoint_eq_zero]
/-- The unique continuous complex-valued curve $G : [0, 1] \to \mathbb{C}$ solving the shifted
de Rham functional equation. -/
noncomputable def shiftedLevyCurve : unitInterval → ℂ :=
  existsUnique_continuous_shiftedDeRham.exists.choose
/-- Definitional equality for `shiftedLevyCurve`. -/
lemma shiftedLevyCurve_def :
    shiftedLevyCurve = existsUnique_continuous_shiftedDeRham.exists.choose := by rfl
/-- `shiftedLevyCurve` is continuous on $[0, 1]$. -/
theorem continuous_shiftedLevyCurve : Continuous shiftedLevyCurve :=
  existsUnique_continuous_shiftedDeRham.exists.choose_spec.1
/-- `shiftedLevyCurve` satisfies `IsShiftedDeRhamSolution`. -/
theorem isShiftedDeRhamSolution_shiftedLevyCurve : IsShiftedDeRhamSolution shiftedLevyCurve :=
  existsUnique_continuous_shiftedDeRham.exists.choose_spec.2
/-- Any bounded solution $G : [0, 1] \to \mathbb{C}$ of `IsShiftedDeRhamSolution` equals
`shiftedLevyCurve`. -/
theorem eq_shiftedLevyCurve_of_isBounded_solution {G : unitInterval → ℂ}
    (hG : IsShiftedDeRhamSolution G) (hbdd : Bornology.IsBounded (Set.range G)) :
    G = shiftedLevyCurve :=
  eq_of_isDeRhamSolution_of_isBounded isContractingSimilarity_shiftedPhi₀.contractingWith
    isContractingSimilarity_shiftedPhi₁.contractingWith hG
    isShiftedDeRhamSolution_shiftedLevyCurve hbdd
    (isCompact_range continuous_shiftedLevyCurve).isBounded
/-- Any continuous solution $G : [0, 1] \to \mathbb{C}$ of `IsShiftedDeRhamSolution` equals
`shiftedLevyCurve`. -/
theorem eq_shiftedLevyCurve_of_continuous_solution {G : unitInterval → ℂ}
    (hG_cont : Continuous G) (hG : IsShiftedDeRhamSolution G) : G = shiftedLevyCurve :=
  eq_shiftedLevyCurve_of_isBounded_solution hG (isCompact_range hG_cont).isBounded
/-- Pointwise translation relation $G(x) = f(x) + s$ between `shiftedLevyCurve` and `levyCurve`. -/
theorem shiftedLevyCurve_eq_levyCurve_add_shift (x : unitInterval) :
    shiftedLevyCurve x = levyCurve x + levyShift := by
  have hlevy := isLevyDeRhamSolution_iff.mp isLevyDeRhamSolution_levyCurve
  have hsol : IsShiftedDeRhamSolution (fun u : unitInterval ↦ levyCurve u + levyShift) := by
    rw [isShiftedDeRhamSolution_iff, isDeRhamSolution_iff]; refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rw [hlevy.left_branch u hu, levyPsi₀_apply,
        ← shiftedPhi₀_eq_shift_formula (levyCurve (deRhamLeft hu.le) + levyShift),
        add_sub_cancel_right]
    · rw [hlevy.right_branch u hu, levyPsi₁_apply,
        ← shiftedPhi₁_eq_shift_formula (levyCurve (deRhamRight hu) + levyShift),
        add_sub_cancel_right]
  exact (congr_fun (eq_shiftedLevyCurve_of_continuous_solution
    (continuous_levyCurve.add continuous_const) hsol) x).symm
/-- The image $G([0, 1])$ of `shiftedLevyCurve` equals `shiftedLevyDragon`. -/
theorem range_shiftedLevyCurve_eq_shiftedLevyDragon :
    Set.range shiftedLevyCurve = shiftedLevyDragon :=
  range_deRhamSolution_eq_attractor isHyperbolicIFS_shiftedLevyIFS continuous_shiftedLevyCurve
    isShiftedDeRhamSolution_shiftedLevyCurve
/-- Endpoint evaluation $G(0) = (-1 + i)/2$. -/
@[simp, grind =] theorem shiftedLevyCurve_zero : shiftedLevyCurve 0 = (-1 + Complex.I) / 2 := by
  simpa using isShiftedDeRhamSolution_shiftedLevyCurve.map_zero_eq_fixedPoint
    isContractingSimilarity_shiftedPhi₀.contractingWith
/-- Endpoint evaluation $G(1) = (1 + i)/2$. -/
@[simp, grind =] theorem shiftedLevyCurve_one : shiftedLevyCurve 1 = (1 + Complex.I) / 2 := by
  simpa using isShiftedDeRhamSolution_shiftedLevyCurve.map_one_eq_fixedPoint
    isContractingSimilarity_shiftedPhi₁.contractingWith
/-- Midpoint evaluation $G(1/2) = 0$. -/
theorem shiftedLevyCurve_half : shiftedLevyCurve ⟨1 / 2, by norm_num⟩ = 0 := by
  rw [isShiftedDeRhamSolution_shiftedLevyCurve.map_half_eq, shiftedLevyCurve_zero,
    shiftedPhi₁_fixedPoint_eq_zero]
/-- Quarter-point evaluation $G(1/4) = -1/2$. -/
theorem shiftedLevyCurve_quarter : shiftedLevyCurve ⟨1 / 4, by norm_num⟩ = -1 / 2 := by
  have hlt : ((⟨1 / 4, by norm_num⟩ : unitInterval) : ℝ) < 1 / 2 := by norm_num
  have hleft : deRhamLeft hlt.le = ⟨1 / 2, by norm_num⟩ := by
    apply Subtype.ext; rw [coe_deRhamLeft]; norm_num
  rw [isShiftedDeRhamSolution_shiftedLevyCurve.left_branch ⟨1 / 4, by norm_num⟩ hlt, hleft,
    shiftedLevyCurve_half, shiftedPhi₀_apply]; ring
/-- Three-quarters evaluation $G(3/4) = 1/2$. -/
theorem shiftedLevyCurve_threeQuarters : shiftedLevyCurve ⟨3 / 4, by norm_num⟩ = 1 / 2 := by
  have hge : 1 / 2 ≤ ((⟨3 / 4, by norm_num⟩ : unitInterval) : ℝ) := by norm_num
  have hright : deRhamRight hge = ⟨1 / 2, by norm_num⟩ := by
    apply Subtype.ext; rw [coe_deRhamRight]; norm_num
  rw [isShiftedDeRhamSolution_shiftedLevyCurve.right_branch ⟨3 / 4, by norm_num⟩ hge, hright,
    shiftedLevyCurve_half, shiftedPhi₁_apply]; ring

/-! ### 3. Dyadic Finite-Sum Formula, Tail Cancellation, and Main Power Series Theorem -/

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, f n = ∑ j ∈ Finset.range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Finset.sum_range_succ, ih]
private lemma eq_half_of_binaryDigit_one {x : unitInterval} (hω1 : binaryDigit x 1 = 1)
    (hω_gt : ∀ n : ℕ, 1 < n → binaryDigit x n = 0) : x = ⟨1 / 2, by norm_num⟩ := by
  have hfin : HasSum (fun m : ℕ ↦ (binaryDigit x (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1)) (1 / 2) := by
    convert hasSum_ite_eq (0 : ℕ) ((1 / 2 : ℝ)) using 1
    ext m; rcases eq_or_ne m 0 with rfl | hm <;>
      [simp [hω1]; simp [hm, hω_gt (m + 1) (by omega)]]
  exact Subtype.ext ((hasSum_binaryDigit x).unique hfin)

/-- Explicit finite-sum representation of `shiftedLevyCurve x` at any open dyadic rational
$x = (0.\omega_1 \dots \omega_{k-1} 1)_2 \in (0, 1)$ with $\omega_k(x) = 1$ and $\omega_n(x) = 0$
for all $n > k$. -/
theorem shiftedLevyCurve_eq_sum_of_dyadic {x : unitInterval} {k : ℕ}
    (hk : 1 ≤ k) (hωk : binaryDigit x k = 1)
    (hω_gt : ∀ n : ℕ, k < n → binaryDigit x n = 0) :
    shiftedLevyCurve x =
      (1 / 2 : ℂ) * ∑ n ∈ Finset.Icc 1 (k - 1),
        (-1 : ℂ) ^ (1 - binaryDigit x n) *
          levyAlpha ^ (n - 1 - onesCount x (n - 1)) *
          (1 - levyAlpha) ^ onesCount x (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  induction m generalizing x with
  | zero => rw [eq_half_of_binaryDigit_one hωk hω_gt, shiftedLevyCurve_half]; simp
  | succ d ih =>
    have hl1 : 1 ≤ d + 1 := Nat.le_add_left 1 d
    rw [Nat.add_sub_cancel, sum_Icc_one_eq_sum_range, Finset.sum_range_succ']
    rcases lt_or_ge (x : ℝ) (1 / 2) with hx | hx
    · let y : unitInterval := deRhamLeft hx.le
      have hy_coe : (y : ℝ) = 2 * (x : ℝ) := coe_deRhamLeft hx.le
      have hy_k : binaryDigit y (d + 1) = 1 := by
        rw [← binaryDigit_succ_of_lt_half hx hy_coe hl1]; exact hωk
      have hy_gt : ∀ n : ℕ, d + 1 < n → binaryDigit y n = 0 := fun n hn ↦ by
        rw [← binaryDigit_succ_of_lt_half hx hy_coe (by omega)]; exact hω_gt (n + 1) (by omega)
      have hrec := ih hl1 hy_k hy_gt
      rw [Nat.add_sub_cancel, sum_Icc_one_eq_sum_range] at hrec
      have hterm0 : (-1 : ℂ) ^ (1 - binaryDigit x (0 + 1)) *
          levyAlpha ^ (0 + 1 - 1 - onesCount x (0 + 1 - 1)) *
          (1 - levyAlpha) ^ onesCount x (0 + 1 - 1) = -1 := by simp [binaryDigit_one_of_lt_half hx]
      have hsum : (∑ j ∈ Finset.range d, (-1 : ℂ) ^ (1 - binaryDigit x (j + 1 + 1)) *
            levyAlpha ^ (j + 1 + 1 - 1 - onesCount x (j + 1 + 1 - 1)) *
            (1 - levyAlpha) ^ onesCount x (j + 1 + 1 - 1)) =
          levyAlpha * ∑ j ∈ Finset.range d, (-1 : ℂ) ^ (1 - binaryDigit y (j + 1)) *
            levyAlpha ^ (j + 1 - 1 - onesCount y (j + 1 - 1)) *
            (1 - levyAlpha) ^ onesCount y (j + 1 - 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdig := binaryDigit_succ_of_lt_half hx hy_coe (Nat.le_add_left 1 j)
        have hones := onesCount_succ_of_lt_half hx hy_coe j
        have hexp : j + 1 - onesCount y j = (j - onesCount y j) + 1 := by
          have := onesCount_le y j; omega
        simp only [Nat.add_sub_cancel]; rw [hdig, hones, hexp, pow_succ]; ring
      rw [isShiftedDeRhamSolution_shiftedLevyCurve.left_branch x hx, shiftedPhi₀_apply,
        show deRhamLeft hx.le = y from rfl, hrec, hterm0, hsum]; ring
    · let y : unitInterval := deRhamRight hx
      have hy_coe : (y : ℝ) = 2 * (x : ℝ) - 1 := coe_deRhamRight hx
      have hy_k : binaryDigit y (d + 1) = 1 := by
        rw [← binaryDigit_succ_of_half_le hx hy_coe hl1]; exact hωk
      have hy_gt : ∀ n : ℕ, d + 1 < n → binaryDigit y n = 0 := fun n hn ↦ by
        rw [← binaryDigit_succ_of_half_le hx hy_coe (by omega)]; exact hω_gt (n + 1) (by omega)
      have hrec := ih hl1 hy_k hy_gt
      rw [Nat.add_sub_cancel, sum_Icc_one_eq_sum_range] at hrec
      have hterm0 : (-1 : ℂ) ^ (1 - binaryDigit x (0 + 1)) *
          levyAlpha ^ (0 + 1 - 1 - onesCount x (0 + 1 - 1)) *
          (1 - levyAlpha) ^ onesCount x (0 + 1 - 1) = 1 := by simp [binaryDigit_one_of_half_le hx]
      have hsum : (∑ j ∈ Finset.range d, (-1 : ℂ) ^ (1 - binaryDigit x (j + 1 + 1)) *
            levyAlpha ^ (j + 1 + 1 - 1 - onesCount x (j + 1 + 1 - 1)) *
            (1 - levyAlpha) ^ onesCount x (j + 1 + 1 - 1)) =
          (1 - levyAlpha) * ∑ j ∈ Finset.range d, (-1 : ℂ) ^ (1 - binaryDigit y (j + 1)) *
            levyAlpha ^ (j + 1 - 1 - onesCount y (j + 1 - 1)) *
            (1 - levyAlpha) ^ onesCount y (j + 1 - 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdig := binaryDigit_succ_of_half_le hx hy_coe (Nat.le_add_left 1 j)
        have hones := onesCount_succ_of_half_le hx hy_coe j
        simp only [Nat.add_sub_cancel]; rw [hdig, hones, Nat.add_sub_add_right, pow_succ]; ring
      rw [isShiftedDeRhamSolution_shiftedLevyCurve.right_branch x hx, shiftedPhi₁_apply,
        show deRhamRight hx = y from rfl, hrec, hterm0, hsum]; ring

/-- Individual unscaled summand $(-1)^{1 - \omega_{m+1}(x)} \alpha^{m - q(x, m)} (1 -
\alpha)^{q(x, m)}$ of the shifted Lévy power series at $x \in [0, 1]$. -/
noncomputable def shiftedSeriesTerm (x : unitInterval) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ (1 - binaryDigit x (m + 1)) *
    levyAlpha ^ (m - onesCount x m) * (1 - levyAlpha) ^ onesCount x m
/-- Definitional equality for `shiftedSeriesTerm`. -/
lemma shiftedSeriesTerm_def (x : unitInterval) (m : ℕ) :
    shiftedSeriesTerm x m = (-1 : ℂ) ^ (1 - binaryDigit x (m + 1)) *
      levyAlpha ^ (m - onesCount x m) * (1 - levyAlpha) ^ onesCount x m := by rfl
/-- Pointwise evaluation of `shiftedSeriesTerm`. -/
@[simp, grind =] lemma shiftedSeriesTerm_apply (x : unitInterval) (m : ℕ) :
    shiftedSeriesTerm x m = (-1 : ℂ) ^ (1 - binaryDigit x (m + 1)) *
      levyAlpha ^ (m - onesCount x m) * (1 - levyAlpha) ^ onesCount x m := by rfl
/-- Exact geometric norm identity $\|\text{`shiftedSeriesTerm`}\ x\ m\| = (\sqrt{2}/2)^m$. -/
@[grind =] theorem norm_shiftedSeriesTerm (x : unitInterval) (m : ℕ) :
    ‖shiftedSeriesTerm x m‖ = (Real.sqrt 2 / 2) ^ m := by
  rw [shiftedSeriesTerm_def, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_pow, norm_levyAlpha, norm_one_sub_levyAlpha, ← pow_add,
    Nat.sub_add_cancel (onesCount_le x m)]
/-- `shiftedSeriesTerm x` is absolutely summable for every $x \in [0, 1]$. -/
theorem summable_shiftedSeriesTerm (x : unitInterval) : Summable (shiftedSeriesTerm x) := by
  refine Summable.of_norm ?_; simp only [norm_shiftedSeriesTerm]
  exact summable_geometric_of_lt_one (by positivity)
    (by rw [← norm_levyAlpha]; exact norm_levyAlpha_lt_one)
/-- Tail cancellation $H(x) = 0$ at any open dyadic rational $x \in (0, 1)$ with last $1$-digit at
index $k \ge 1$: the series from $n = k$ to $\infty$ vanishes identically. -/
theorem shiftedTailSeries_eq_zero {x : unitInterval} {k : ℕ}
    (hk : 1 ≤ k) (hωk : binaryDigit x k = 1)
    (hω_gt : ∀ n : ℕ, k < n → binaryDigit x n = 0) :
    (1 / 2 : ℂ) * (∑' j : ℕ, (-1 : ℂ) ^ (1 - binaryDigit x (k + j)) *
      levyAlpha ^ (k + j - 1 - onesCount x (k + j - 1)) *
      (1 - levyAlpha) ^ onesCount x (k + j - 1)) = 0 := by
  set t : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ (1 - binaryDigit x (k + j)) *
    levyAlpha ^ (k + j - 1 - onesCount x (k + j - 1)) * (1 - levyAlpha) ^ onesCount x (k + j - 1)
  have ht_eq : ∀ j : ℕ, t j = shiftedSeriesTerm x (j + (k - 1)) := fun j ↦ by
    have h1 : k + j = j + (k - 1) + 1 := by omega
    dsimp [t]; rw [shiftedSeriesTerm_def, h1, Nat.add_sub_cancel]
  have ht_sum : Summable t := by
    rw [show t = fun j ↦ shiftedSeriesTerm x (j + (k - 1)) from funext ht_eq]
    exact (summable_nat_add_iff (k - 1)).mpr (summable_shiftedSeriesTerm x)
  rw [ht_sum.tsum_eq_zero_add]
  set q := onesCount x (k - 1)
  have hq_le : q ≤ k - 1 := onesCount_le x (k - 1)
  have ht0 : t 0 = levyAlpha ^ (k - 1 - q) * (1 - levyAlpha) ^ q := by dsimp [t]; simp [hωk, q]
  have htsucc : ∀ l : ℕ,
      t (l + 1) = -(levyAlpha ^ (k - 1 - q) * (1 - levyAlpha) ^ (q + 1)) * levyAlpha ^ l :=
    fun l ↦ by
      dsimp [t]
      have hdig : binaryDigit x (k + (l + 1)) = 0 := hω_gt (k + (l + 1)) (by omega)
      have hones : onesCount x (k + l) = q + 1 := onesCount_eq_of_gt_last_one hk hωk hω_gt l
      have hexp : k + l - (q + 1) = (k - 1 - q) + l := by omega
      rw [hdig, hones, hexp, pow_add]; ring
  simp_rw [htsucc]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one norm_levyAlpha_lt_one, ht0, pow_succ,
    neg_mul, mul_assoc, mul_assoc, mul_inv_cancel₀ one_sub_levyAlpha_ne_zero, mul_one,
    add_neg_cancel, mul_zero]
/-- Direct deduction of the infinite series formula at open dyadic points from the finite dyadic
sum formula and tail cancellation $H(x) = 0$. -/
theorem shiftedLevyCurve_eq_tsum_of_isOpenDyadic {x : unitInterval} (hx : IsOpenDyadic x) :
    shiftedLevyCurve x = (1 / 2 : ℂ) * ∑' m : ℕ, shiftedSeriesTerm x m := by
  obtain ⟨k, hk, hωk, hω_gt⟩ := isOpenDyadic_iff.mp hx
  rw [shiftedLevyCurve_eq_sum_of_dyadic hk hωk hω_gt,
    ← (summable_shiftedSeriesTerm x).sum_add_tsum_nat_add (k - 1), mul_add]
  have hfin : ∑ n ∈ Finset.Icc 1 (k - 1), (-1 : ℂ) ^ (1 - binaryDigit x n) *
        levyAlpha ^ (n - 1 - onesCount x (n - 1)) * (1 - levyAlpha) ^ onesCount x (n - 1) =
      ∑ m ∈ Finset.range (k - 1), shiftedSeriesTerm x m := by
    rw [sum_Icc_one_eq_sum_range]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [shiftedSeriesTerm_def, Nat.add_sub_cancel]
  have htail : (1 / 2 : ℂ) * (∑' j : ℕ, shiftedSeriesTerm x (j + (k - 1))) = 0 := by
    convert shiftedTailSeries_eq_zero hk hωk hω_gt using 3
    ext j; have h1 : k + j = j + (k - 1) + 1 := by omega
    rw [shiftedSeriesTerm_def, h1, Nat.add_sub_cancel]
  rw [hfin, htail, add_zero]

private lemma isShiftedDeRhamSolution_tsum_shiftedSeriesTerm :
    IsShiftedDeRhamSolution
      (fun x : unitInterval ↦ (1 / 2 : ℂ) * ∑' m : ℕ, shiftedSeriesTerm x m) := by
  rw [isShiftedDeRhamSolution_iff, isDeRhamSolution_iff]; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · let y : unitInterval := deRhamLeft hx.le
    have hy_coe : (y : ℝ) = 2 * (x : ℝ) := coe_deRhamLeft hx.le
    have h0 : shiftedSeriesTerm x 0 = -1 := by
      rw [shiftedSeriesTerm_def]; simp [binaryDigit_one_of_lt_half hx]
    have hstep : ∀ m : ℕ, shiftedSeriesTerm x (m + 1) = levyAlpha * shiftedSeriesTerm y m := by
      intro m; rw [shiftedSeriesTerm_def, shiftedSeriesTerm_def,
        binaryDigit_succ_of_lt_half hx hy_coe (Nat.le_add_left 1 m),
        onesCount_succ_of_lt_half hx hy_coe m,
        show m + 1 - onesCount y m = (m - onesCount y m) + 1 by
          have := onesCount_le y m; omega, pow_succ]; ring
    rw [(summable_shiftedSeriesTerm x).tsum_eq_zero_add, h0]
    simp_rw [hstep]; rw [tsum_mul_left, shiftedPhi₀_apply]; ring
  · let y : unitInterval := deRhamRight hx
    have hy_coe : (y : ℝ) = 2 * (x : ℝ) - 1 := coe_deRhamRight hx
    have h0 : shiftedSeriesTerm x 0 = 1 := by
      rw [shiftedSeriesTerm_def]; simp [binaryDigit_one_of_half_le hx]
    have hstep :
        ∀ m : ℕ, shiftedSeriesTerm x (m + 1) = (1 - levyAlpha) * shiftedSeriesTerm y m := by
      intro m; rw [shiftedSeriesTerm_def, shiftedSeriesTerm_def,
        binaryDigit_succ_of_half_le hx hy_coe (Nat.le_add_left 1 m),
        onesCount_succ_of_half_le hx hy_coe m, Nat.add_sub_add_right, pow_succ]; ring
    rw [(summable_shiftedSeriesTerm x).tsum_eq_zero_add, h0]
    simp_rw [hstep]; rw [tsum_mul_left, shiftedPhi₁_apply]; ring
private lemma isBounded_range_tsum_shiftedSeriesTerm :
    Bornology.IsBounded
      (Set.range fun x : unitInterval ↦ (1 / 2 : ℂ) * ∑' m : ℕ, shiftedSeriesTerm x m) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨(1 / 2 : ℝ) * ∑' m : ℕ, (Real.sqrt 2 / 2) ^ m, ?_⟩
  rintro _ ⟨x, rfl⟩; rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]; gcongr
  exact (norm_tsum_le_tsum_norm (summable_shiftedSeriesTerm x).norm).trans_eq
    (by simp only [norm_shiftedSeriesTerm])

/-- Explicit complex power series formula for the unique continuous solution $G : [0, 1] \to
\mathbb{C}$ of the shifted de Rham functional equation across the entire interval $[0, 1]$. -/
theorem shiftedLevyCurve_eq_tsum (x : unitInterval) :
    shiftedLevyCurve x =
      (1 / 2 : ℂ) * ∑' m : ℕ,
        (-1 : ℂ) ^ (1 - binaryDigit x (m + 1)) *
          levyAlpha ^ (m - onesCount x m) *
          (1 - levyAlpha) ^ onesCount x m := by
  simpa only [shiftedSeriesTerm_def] using (congr_fun (eq_shiftedLevyCurve_of_isBounded_solution
    isShiftedDeRhamSolution_tsum_shiftedSeriesTerm isBounded_range_tsum_shiftedSeriesTerm) x).symm
/-- `HasSum` formulation of the shifted Lévy power series representation for `shiftedLevyCurve`. -/
theorem hasSum_shiftedLevyCurve (x : unitInterval) :
    HasSum (fun m : ℕ ↦ (1 / 2 : ℂ) * shiftedSeriesTerm x m) (shiftedLevyCurve x) := by
  rw [shiftedLevyCurve_eq_tsum]
  simpa only [shiftedSeriesTerm_def] using (summable_shiftedSeriesTerm x).hasSum.mul_left (1 / 2)

/-! ### 4. Revolving Sequence $\gamma_n$, GRC Failure, Directed Graph $\mathcal{G}_2$, and Shift -/

private lemma half_mul_shiftedSeriesTerm_eq (x : unitInterval) (m : ℕ) :
    (1 / 2 : ℂ) * shiftedSeriesTerm x m =
      (1 - levyAlpha) * (levyAlpha ^ (m + 1) * levyDigitSeq₂ x m) := by
  set q := onesCount x m
  have hpow_alpha : levyAlpha ^ (m + 1) = levyAlpha * (levyAlpha ^ (m - q) * levyAlpha ^ q) := by
    rw [← pow_add, Nat.sub_add_cancel (onesCount_le x m), pow_succ']
  have hpow_sub : (1 - levyAlpha) ^ q = Complex.I ^ q * levyAlpha ^ q := by
    rw [← mul_pow, mul_I_levyAlpha]
  rw [shiftedSeriesTerm_def, levyDigitSeq₂_def]
  change (1 / 2 : ℂ) * ((-1 : ℂ) ^ (1 - binaryDigit x (m + 1)) * levyAlpha ^ (m - q) *
      (1 - levyAlpha) ^ q) = (1 - levyAlpha) * (levyAlpha ^ (m + 1) *
      ((-1 : ℂ) ^ (1 - binaryDigit x (m + 1)) * Complex.I ^ q))
  rw [hpow_alpha, hpow_sub, ← levyAlpha_mul_one_sub]; ring
/-- Revolving power series representation $G(x) = (1 - \alpha) \sum_{m=0}^{\infty} \alpha^{m+1}
\gamma_{m+1}(x)$ in terms of `levyDigitSeq₂`. -/
theorem shiftedLevyCurve_eq_tsum_levyDigitSeq₂ (x : unitInterval) :
    shiftedLevyCurve x = (1 - levyAlpha) * ∑' m : ℕ, levyAlpha ^ (m + 1) * levyDigitSeq₂ x m := by
  have hsum := hasSum_shiftedLevyCurve x; simp_rw [half_mul_shiftedSeriesTerm_eq] at hsum
  rw [← hsum.tsum_eq, tsum_mul_left]
/-- Sharp characterization of $\mathrm{GRC}(\pi/2)$ for `levyDigitSeq₂ x`: it holds iff $x = 1$. -/
theorem satisfiesGRC_pi_div_two_levyDigitSeq₂_iff (x : unitInterval) :
    SatisfiesGRC (Real.pi / 2) (levyDigitSeq₂ x) ↔ x = 1 := by
  refine ⟨fun hgrc ↦ ?_, ?_⟩
  · by_contra hx1; exact not_satisfiesGRC_pi_div_two_levyDigitSeq₂_of_lt_one
      (lt_of_le_of_ne x.2.2 fun h ↦ hx1 (Subtype.ext h)) hgrc
  · rintro rfl
    have heq : levyDigitSeq₂ 1 = levyDigitSeq₁ 1 := by
      ext m
      rw [levyDigitSeq₂_def, levyDigitSeq₁_def, binaryDigit_one_point (Nat.le_add_left 1 m)]; simp
    rw [heq]; exact satisfiesGRC_pi_div_two_levyDigitSeq₁ 1
private lemma levyDigitSeq₂_ne_zero (x : unitInterval) (m : ℕ) : levyDigitSeq₂ x m ≠ 0 := by
  intro h0; have hnorm : ‖levyDigitSeq₂ x m‖ = 1 := by simp [levyDigitSeq₂_def]
  simp [h0] at hnorm
private lemma eq_pi_div_two_of_exp_mul_I_eq_I {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ ≤ Real.pi)
    (hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.I) : θ = Real.pi / 2 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hexp
  have hsin : Real.sin θ = 1 := by
    have him := congr_arg Complex.im hexp
    rwa [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add] at him
  obtain ⟨k, hk⟩ := Real.sin_eq_one_iff.mp hsin
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by nlinarith)
    have h2 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < (1 : ℝ) by nlinarith)
    omega
  subst hk0; push_cast at hk; linarith
/-- For every $x \in [0, 1)$ and rational angle $\theta \in (-\pi, \pi]$, `levyDigitSeq₂ x` does
*not* satisfy $\mathrm{GRC}(\theta)$. -/
theorem not_satisfiesGRC_levyDigitSeq₂_of_lt_one {x : unitInterval} (hx : (x : ℝ) < 1)
    {θ : ℝ} (hθ : IsRationalAngle θ) : ¬ SatisfiesGRC θ (levyDigitSeq₂ x) := by
  intro hgrc; obtain ⟨hlo, hhi, _⟩ := isRationalAngle_iff.mp hθ
  obtain ⟨hfirst, hstep⟩ := satisfiesGRC_iff_consecutive.mp hgrc
  have h0_eq : levyDigitSeq₂ x 0 = 1 :=
    hfirst 0 (levyDigitSeq₂_ne_zero x 0) (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
  have hb1 : binaryDigit x 1 = 1 := by
    rcases binaryDigit_eq_zero_or_one x 1 with hb0 | hb1
    · rw [levyDigitSeq₂_def, onesCount_zero, hb0] at h0_eq
      have hre := congr_arg Complex.re h0_eq; norm_num at hre
    · exact hb1
  have hones1 : onesCount x 1 = 1 := by rw [onesCount_succ, onesCount_zero, hb1]
  have hconsec : ∀ m : ℕ,
      levyDigitSeq₂ x (m + 1) = Complex.exp ((θ : ℂ) * Complex.I) * levyDigitSeq₂ x m :=
    fun m ↦ hstep m (m + 1) (Nat.lt_succ_self m) (levyDigitSeq₂_ne_zero x m)
      (levyDigitSeq₂_ne_zero x (m + 1)) (fun k h1 h2 ↦ by omega)
  rcases binaryDigit_eq_zero_or_one x 2 with hb2 | hb2
  · have h1_val : levyDigitSeq₂ x 1 = -Complex.I := by rw [levyDigitSeq₂_def, hb2, hones1]; ring
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = -Complex.I := by
      have h := hconsec 0; rw [h0_eq, mul_one, h1_val] at h; exact h.symm
    have hones2 : onesCount x 2 = 1 := by rw [onesCount_succ, hones1, hb2]
    have h2_val : levyDigitSeq₂ x 2 = -1 := by
      rw [hconsec 1, hexp, h1_val]; ring_nf; rw [Complex.I_sq]
    rcases binaryDigit_eq_zero_or_one x 3 with hb3 | hb3 <;>
      { rw [levyDigitSeq₂_def, hb3, hones2] at h2_val
        have hre := congr_arg Complex.re h2_val; simp at hre }
  · have h1_val : levyDigitSeq₂ x 1 = Complex.I := by rw [levyDigitSeq₂_def, hb2, hones1]; ring
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.I := by
      have h := hconsec 0; rw [h0_eq, mul_one, h1_val] at h; exact h.symm
    rw [eq_pi_div_two_of_exp_mul_I_eq_I hlo hhi hexp] at hgrc
    exact not_satisfiesGRC_pi_div_two_levyDigitSeq₂_of_lt_one hx hgrc
/-- Unit-circle step transition law for `levyDigitSeq₂`: each subsequent term either stays in
place, moves one step counterclockwise (`* I`), moves two steps (`* (-1)`), or moves one step
clockwise (`* (-I)`). -/
theorem levyDigitSeq₂_step_cases (x : unitInterval) (m : ℕ) :
    levyDigitSeq₂ x (m + 1) = levyDigitSeq₂ x m ∨
      levyDigitSeq₂ x (m + 1) = Complex.I * levyDigitSeq₂ x m ∨
      levyDigitSeq₂ x (m + 1) = -levyDigitSeq₂ x m ∨
      levyDigitSeq₂ x (m + 1) = -Complex.I * levyDigitSeq₂ x m := by
  obtain ⟨π, _, hπ⟩ := followsGraphG₂_iff.mp (followsGraphG₂_levyDigitSeq₂ x)
  rw [hπ (m + 1), hπ m]; exact levyGraphLabel₂_arrow_step (π.arrow m)

private lemma nat_floor_div_natCast (p q : ℕ) : ⌊(p : ℝ) / (q : ℝ)⌋₊ = p / q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    rw [Nat.floor_eq_iff (by positivity)]
    have hdiv_mod := Nat.div_add_mod p q
    have hmod_lt : p % q < q := Nat.mod_lt p (Nat.pos_of_ne_zero hq)
    refine ⟨(le_div_iff₀ hq_pos).mpr (by exact_mod_cast Nat.div_mul_le_self p q),
      (div_lt_iff₀ hq_pos).mpr ?_⟩
    exact_mod_cast (show p < (p / q + 1) * q by
      calc p = q * (p / q) + p % q := hdiv_mod.symm
        _ < q * (p / q) + q := by omega
        _ = (p / q + 1) * q := by ring)
private lemma binaryDigit_dyadic_fraction {a k n : ℕ} (ha : a < 2 ^ k) (hn : 1 ≤ n) :
    binaryDigit ⟨(a : ℝ) / (2 : ℝ) ^ k, ⟨by positivity,
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha.le)⟩⟩ n =
      (a * 2 ^ n / 2 ^ k) % 2 := by
  have hlt : ((⟨(a : ℝ) / (2 : ℝ) ^ k, ⟨by positivity,
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha.le)⟩⟩ : unitInterval) : ℝ) < 1 := by
    change (a : ℝ) / (2 : ℝ) ^ k < 1; rw [div_lt_one (by positivity)]; exact_mod_cast ha
  rw [binaryDigit_of_lt_one hlt hn,
    show (a : ℝ) / (2 : ℝ) ^ k * (2 : ℝ) ^ n = ((a * 2 ^ n : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) by
      push_cast; ring, nat_floor_div_natCast]
/-- First worked binary example $x = 155/256 = (0.100110110)_2$, producing the 9-term shifted
digit prefix $(1, -i, -i, i, -1, i, -i, 1, -i)$. -/
theorem levyDigitSeq₂_example_nine :
    List.ofFn (fun i : Fin 9 ↦ levyDigitSeq₂ ⟨155 / 256, by norm_num⟩ i.val) =
      [1, -Complex.I, -Complex.I, Complex.I, -1, Complex.I, -Complex.I, 1, -Complex.I] := by
  have hx : (⟨155 / 256, by norm_num⟩ : unitInterval) =
      ⟨(155 : ℝ) / (2 : ℝ) ^ 8, ⟨by positivity, by norm_num⟩⟩ := by apply Subtype.ext; norm_num
  have hdig : ∀ n : ℕ, 1 ≤ n →
      binaryDigit ⟨155 / 256, by norm_num⟩ n = (155 * 2 ^ n / 2 ^ 8) % 2 := fun n hn ↦ by
    rw [hx]; exact binaryDigit_dyadic_fraction (by norm_num) hn
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, levyDigitSeq₂_def,
    onesCount_eq_sum_range]
  simp only [Finset.sum_range_zero, Finset.sum_range_succ, hdig _ (Nat.le_add_left 1 _)]
  norm_num [pow_succ, Complex.I_sq]
/-- Second worked binary example $x = 717/2048 = (0.01011001101)_2$, producing the 11-term shifted
digit prefix $(-1, 1, -i, i, -1, i, i, -i, 1, -i, i)$ along $\mathcal{G}_2$. -/
theorem levyDigitSeq₂_example_eleven :
    List.ofFn (fun i : Fin 11 ↦ levyDigitSeq₂ ⟨717 / 2048, by norm_num⟩ i.val) =
      [-1, 1, -Complex.I, Complex.I, -1, Complex.I, Complex.I, -Complex.I, 1, -Complex.I,
        Complex.I] := by
  have hx : (⟨717 / 2048, by norm_num⟩ : unitInterval) =
      ⟨(717 : ℝ) / (2 : ℝ) ^ 11, ⟨by positivity, by norm_num⟩⟩ := by apply Subtype.ext; norm_num
  have hdig : ∀ n : ℕ, 1 ≤ n →
      binaryDigit ⟨717 / 2048, by norm_num⟩ n = (717 * 2 ^ n / 2 ^ 11) % 2 := fun n hn ↦ by
    rw [hx]; exact binaryDigit_dyadic_fraction (by norm_num) hn
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, levyDigitSeq₂_def,
    onesCount_eq_sum_range]
  simp only [Finset.sum_range_zero, Finset.sum_range_succ, hdig _ (Nat.le_add_left 1 _)]
  norm_num [pow_succ, Complex.I_sq]

/-- Any sequence $\gamma : \mathbb{N} \to \mathbb{C}$ following $\mathcal{G}_2$ yields an
absolutely summable power series $\sum_{m=0}^{\infty} \gamma_m \alpha^{m+1}$. -/
theorem summable_of_followsGraphG₂ {γ : ℕ → ℂ} (hγ : FollowsGraphG₂ γ) :
    Summable (fun m : ℕ ↦ γ m * levyAlpha ^ (m + 1)) := by
  obtain ⟨π, _, hπ⟩ := followsGraphG₂_iff.mp hγ; refine Summable.of_norm ?_
  have hnorm : (fun m : ℕ ↦ ‖γ m * levyAlpha ^ (m + 1)‖) = fun m : ℕ ↦ ‖levyAlpha‖ ^ (m + 1) := by
    ext m; rw [hπ m, norm_mul, norm_levyGraphLabel₂, one_mul, norm_pow]
  rw [hnorm]
  exact (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (norm_nonneg _) norm_levyAlpha_lt_one)
/-- Symbolic shifted revolving series evaluation map $\omega \mapsto (1 - \alpha) \sum_{m=0}^\infty
(-1)^{1 - \omega_m} i^{\sum_{k < m} \omega_k} \alpha^{m+1}$ on $\{0, 1\}^{\mathbb{N}}$. -/
noncomputable def revolvingSeriesMap₂ (ω : ℕ → Fin 2) : ℂ :=
  (1 - levyAlpha) * ∑' m : ℕ, (-1 : ℂ) ^ (1 - (ω m).val) *
    Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1)
/-- Definitional equality for `revolvingSeriesMap₂`. -/
lemma revolvingSeriesMap₂_def (ω : ℕ → Fin 2) :
    revolvingSeriesMap₂ ω = (1 - levyAlpha) * ∑' m : ℕ, (-1 : ℂ) ^ (1 - (ω m).val) *
      Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1) := by rfl
/-- Pointwise evaluation of `revolvingSeriesMap₂`. -/
@[simp, grind =] lemma revolvingSeriesMap₂_apply (ω : ℕ → Fin 2) :
    revolvingSeriesMap₂ ω = (1 - levyAlpha) * ∑' m : ℕ, (-1 : ℂ) ^ (1 - (ω m).val) *
      Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1) := by rfl
private lemma summable_revolvingSeriesMap₂_term (ω : ℕ → Fin 2) :
    Summable (fun m : ℕ ↦ (-1 : ℂ) ^ (1 - (ω m).val) *
      Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1)) :=
  summable_of_followsGraphG₂ (followsGraphG₂_iff_exists_binarySeq.mpr ⟨ω, fun _ ↦ rfl⟩)
/-- `seqCons` equivariance $\text{`revolvingSeriesMap₂`}(i :: \omega) =
\phi_i(\text{`revolvingSeriesMap₂`}(\omega))$ for $i \in \mathrm{Fin}\, 2$. -/
@[grind =] theorem revolvingSeriesMap₂_seqCons (i : Fin 2) (ω : ℕ → Fin 2) :
    revolvingSeriesMap₂ (seqCons i ω) = shiftedLevyIFS i (revolvingSeriesMap₂ ω) := by
  rw [revolvingSeriesMap₂_def, (summable_revolvingSeriesMap₂_term (seqCons i ω)).tsum_eq_zero_add]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · have hstep : ∀ m : ℕ, (-1 : ℂ) ^ (1 - (seqCons (0 : Fin 2) ω (m + 1)).val) *
          Complex.I ^ (∑ k ∈ Finset.range (m + 1), (seqCons (0 : Fin 2) ω k).val) *
          levyAlpha ^ (m + 1 + 1) = levyAlpha * ((-1 : ℂ) ^ (1 - (ω m).val) *
          Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1)) := fun m ↦ by
      simp only [Finset.sum_range_succ', seqCons_succ, seqCons_zero, Fin.val_zero, add_zero]
      rw [pow_succ]; ring
    simp_rw [hstep]
    rw [tsum_mul_left, seqCons_zero, Fin.val_zero, Finset.sum_range_zero, shiftedLevyIFS_zero,
      shiftedPhi₀_apply, revolvingSeriesMap₂_def]
    simp only [Nat.sub_zero, pow_one, pow_zero, mul_one, zero_add]
    linear_combination -levyAlpha_mul_one_sub
  · have hstep : ∀ m : ℕ, (-1 : ℂ) ^ (1 - (seqCons (1 : Fin 2) ω (m + 1)).val) *
          Complex.I ^ (∑ k ∈ Finset.range (m + 1), (seqCons (1 : Fin 2) ω k).val) *
          levyAlpha ^ (m + 1 + 1) = (1 - levyAlpha) * ((-1 : ℂ) ^ (1 - (ω m).val) *
          Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1)) := fun m ↦ by
      simp only [Finset.sum_range_succ', seqCons_succ, seqCons_zero, Fin.val_one]
      rw [pow_add, pow_one, pow_succ, ← mul_I_levyAlpha]; ring
    simp_rw [hstep]
    rw [tsum_mul_left, seqCons_zero, Fin.val_one, Finset.sum_range_zero, shiftedLevyIFS_one,
      shiftedPhi₁_apply, revolvingSeriesMap₂_def]
    simp only [Nat.sub_self, pow_zero, one_mul, zero_add, pow_one]
    linear_combination levyAlpha_mul_one_sub
private lemma norm_revolvingSeriesMap₂_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω : ℕ → Fin 2, ‖revolvingSeriesMap₂ ω‖ ≤ M := by
  refine ⟨‖1 - levyAlpha‖ * ∑' m : ℕ, ‖levyAlpha‖ ^ (m + 1),
    mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ by positivity), fun ω ↦ ?_⟩
  rw [revolvingSeriesMap₂_def, norm_mul]; gcongr
  calc ‖∑' m : ℕ, (-1 : ℂ) ^ (1 - (ω m).val) *
          Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1)‖
      ≤ ∑' m : ℕ, ‖(-1 : ℂ) ^ (1 - (ω m).val) *
          Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_revolvingSeriesMap₂_term ω).norm
    _ = ∑' m : ℕ, ‖levyAlpha‖ ^ (m + 1) := by congr 1; ext m; simp
/-- `revolvingSeriesMap₂` agrees identically with the symbolic coding limit of `shiftedLevyIFS`. -/
theorem revolvingSeriesMap₂_eq_ifsCodingLimit (ω : ℕ → Fin 2) :
    revolvingSeriesMap₂ ω = ifsCodingLimit isHyperbolicIFS_shiftedLevyIFS 0 ω := by
  have hword : ∀ k : ℕ, revolvingSeriesMap₂ ω =
      ifsWordMap shiftedLevyIFS ω k (revolvingSeriesMap₂ (fun n ↦ ω (n + k))) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hshift : (fun n ↦ ω (n + k)) = seqCons (ω k) (fun n ↦ ω (n + (k + 1))) := by
        ext (_ | n) <;> [simp; simp [Nat.add_left_comm, Nat.add_comm]]
      rw [ih, hshift, revolvingSeriesMap₂_seqCons, ← ifsWordMap_succ]
  obtain ⟨r, hr⟩ := id isHyperbolicIFS_shiftedLevyIFS
  obtain ⟨M, _, hM⟩ := norm_revolvingSeriesMap₂_le
  have hzero : Tendsto (fun k : ℕ ↦ (r : ℝ) ^ k * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg r)
        (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const M
  have hdist : ∀ k : ℕ,
      dist (revolvingSeriesMap₂ ω) (ifsWordMap shiftedLevyIFS ω k 0) ≤ (r : ℝ) ^ k * M := by
    intro k; rw [hword k]
    calc dist (ifsWordMap shiftedLevyIFS ω k (revolvingSeriesMap₂ (fun n ↦ ω (n + k))))
            (ifsWordMap shiftedLevyIFS ω k 0)
        ≤ (r : ℝ) ^ k * dist (revolvingSeriesMap₂ (fun n ↦ ω (n + k))) 0 :=
          dist_ifsWordMap_le hr ω k _ 0
      _ ≤ (r : ℝ) ^ k * M := by gcongr; rw [dist_zero_right]; exact hM _
  have htend : Tendsto (fun k : ℕ ↦ ifsWordMap shiftedLevyIFS ω k 0) atTop
      (𝓝 (revolvingSeriesMap₂ ω)) :=
    tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ by rw [dist_comm]; exact hdist k) hzero
  exact tendsto_nhds_unique htend (tendsto_ifsCodingLimit isHyperbolicIFS_shiftedLevyIFS 0 ω)
/-- `revolvingSeriesMap₂` is continuous on the Cantor space `ℕ → Fin 2`. -/
theorem continuous_revolvingSeriesMap₂ : Continuous revolvingSeriesMap₂ := by
  rw [show revolvingSeriesMap₂ = ifsCodingLimit isHyperbolicIFS_shiftedLevyIFS 0 from
    funext revolvingSeriesMap₂_eq_ifsCodingLimit]
  exact continuous_ifsCodingLimit isHyperbolicIFS_shiftedLevyIFS 0
/-- The shifted dragon curve $L_s$ equals the range of `revolvingSeriesMap₂`. -/
theorem shiftedLevyDragon_eq_range_revolvingSeriesMap₂ :
    shiftedLevyDragon = Set.range revolvingSeriesMap₂ := by
  rw [shiftedLevyDragon_eq_range_codingLimit]; congr 1
  exact (funext revolvingSeriesMap₂_eq_ifsCodingLimit).symm
/-- Directed-graph characterization of the shifted Lévy's dragon curve:
$L_s = \{(1 - \alpha) \sum_{m=0}^{\infty} \gamma_m \alpha^{m+1} : \gamma \text{ follows }
\mathcal{G}_2\}$. -/
theorem shiftedLevyDragon_eq_setOf_followsGraphG₂ :
    shiftedLevyDragon = {z : ℂ | ∃ γ : ℕ → ℂ, FollowsGraphG₂ γ ∧
      z = (1 - levyAlpha) * ∑' m : ℕ, γ m * levyAlpha ^ (m + 1)} := by
  ext z; simp only [Set.mem_ofPred_eq]; constructor
  · intro hz; rw [← range_shiftedLevyCurve_eq_shiftedLevyDragon] at hz; obtain ⟨x, rfl⟩ := hz
    refine ⟨levyDigitSeq₂ x, followsGraphG₂_levyDigitSeq₂ x, ?_⟩
    rw [shiftedLevyCurve_eq_tsum_levyDigitSeq₂ x]; congr 1; apply tsum_congr; intro m; ring
  · rintro ⟨γ, hγ, rfl⟩; obtain ⟨ω, hω⟩ := followsGraphG₂_iff_exists_binarySeq.mp hγ
    rw [shiftedLevyDragon_eq_range_revolvingSeriesMap₂]; refine ⟨ω, ?_⟩
    rw [revolvingSeriesMap₂_def]; congr 1; apply tsum_congr; intro m; rw [hω m]
/-- `HasSum` directed-graph characterization of `shiftedLevyDragon` via $\mathcal{G}_2$. -/
theorem shiftedLevyDragon_eq_setOf_hasSum_followsGraphG₂ :
    shiftedLevyDragon = {z : ℂ | ∃ γ : ℕ → ℂ, FollowsGraphG₂ γ ∧
      HasSum (fun m : ℕ ↦ (1 - levyAlpha) * (γ m * levyAlpha ^ (m + 1))) z} := by
  rw [shiftedLevyDragon_eq_setOf_followsGraphG₂]; ext z; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨γ, hγ, hz⟩ ↦ ⟨γ, hγ, ?_⟩, fun ⟨γ, hγ, hsum⟩ ↦ ⟨γ, hγ, ?_⟩⟩
  · rw [hz]; exact (summable_of_followsGraphG₂ hγ).hasSum.mul_left (1 - levyAlpha)
  · rw [← hsum.tsum_eq, tsum_mul_left]

private lemma I_pow_zmodFour_add_bit (ph : ZMod 4) (b : Fin 2) :
    Complex.I ^ (ph + (b.val : ZMod 4)).val = Complex.I ^ ph.val * Complex.I ^ b.val := by
  have hmod : ∀ n : ℕ, Complex.I ^ (n % 4) = Complex.I ^ n := fun n ↦ by
    conv_rhs => rw [(Nat.div_add_mod n 4).symm]
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [ZMod.val_add, hmod, pow_add, ZMod.val_natCast, hmod]
/-- Shared-quiver ray shift identity: along *every* infinite directed ray $\pi$ in the common
underlying quiver `RevolvingVertex` starting in `initialRevolvingVertices`, the $\mathcal{G}_2$
series evaluation equals the $\mathcal{G}_1$ series evaluation translated by
$s = \text{`levyShift`}$. -/
theorem tsum_levyGraphLabel₂_eq_add_shift {π : Quiver.InfinitePath RevolvingVertex}
    (hπ : π.head ∈ initialRevolvingVertices) :
    (1 - levyAlpha) * (∑' m : ℕ, levyGraphLabel₂ (π.vertex m) * levyAlpha ^ (m + 1)) =
      (∑' m : ℕ, levyGraphLabel₁ (π.vertex m) * levyAlpha ^ (m + 1)) + levyShift := by
  have hsum₂ : Summable (fun m : ℕ ↦ levyGraphLabel₂ (π.vertex m) * levyAlpha ^ (m + 1)) :=
    summable_of_followsGraphG₂ (followsGraphG₂_iff.mpr ⟨π, hπ, fun _ ↦ rfl⟩)
  have hsum₁ : Summable (fun m : ℕ ↦ levyGraphLabel₁ (π.vertex m) * levyAlpha ^ (m + 1)) := by
    refine Summable.of_norm_bounded
      ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (norm_nonneg _) norm_levyAlpha_lt_one)) fun m ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (norm_levyGraphLabel₁_le_one (π.vertex m))
  have hphase_step : ∀ m : ℕ,
      (π.vertex (m + 1)).phase = (π.vertex m).phase + ((π.vertex m).bit.val : ZMod 4) := fun m ↦ by
    rw [infinitePath_phase_eq_sum_range hπ (m + 1), Finset.sum_range_succ, Nat.cast_add,
      ← infinitePath_phase_eq_sum_range hπ m]
  let Φ : ℕ → ℂ := fun m ↦ Complex.I ^ (π.vertex m).phase.val * levyAlpha ^ (m + 1)
  have htele : ∀ m : ℕ,
      (1 - levyAlpha) * (levyGraphLabel₂ (π.vertex m) * levyAlpha ^ (m + 1)) -
          levyGraphLabel₁ (π.vertex m) * levyAlpha ^ (m + 1) = Φ (m + 1) - Φ m := fun m ↦ by
    dsimp [Φ]; rw [levyGraphLabel₂_def, levyGraphLabel₁_def, hphase_step m, I_pow_zmodFour_add_bit]
    rcases Fin.exists_fin_two.mp ⟨(π.vertex m).bit, rfl⟩ with hb | hb
    · rw [hb, Fin.val_zero]
      simp only [Nat.sub_zero, pow_one, pow_zero, mul_one, Nat.cast_zero, zero_mul]
      rw [pow_succ]; ring
    · rw [hb, Fin.val_one]; simp only [Nat.sub_self, pow_zero, one_mul, pow_one, Nat.cast_one]
      rw [pow_succ _ (m + 1), show Complex.I ^ (π.vertex m).phase.val * Complex.I *
          (levyAlpha ^ (m + 1) * levyAlpha) =
        (Complex.I * levyAlpha) * Complex.I ^ (π.vertex m).phase.val * levyAlpha ^ (m + 1) by ring,
        mul_I_levyAlpha]; ring
  have hΦ_tendsto : Tendsto Φ atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m : ℕ ↦ ‖levyAlpha‖ ^ (m + 1)) (fun m ↦ ?_) ?_
    · dsimp [Φ]; rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_pow]
    · simpa using (tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_levyAlpha_lt_one)
  have hΦ0 : Φ 0 = levyAlpha := by
    dsimp [Φ]
    have hp0 : (π.vertex 0).phase = 0 := by
      simpa [Finset.sum_range_zero] using infinitePath_phase_eq_sum_range hπ 0
    rw [hp0, ZMod.val_zero, pow_zero, one_mul, pow_one]
  have hhasSum_diff : HasSum (fun m : ℕ ↦
      (1 - levyAlpha) * (levyGraphLabel₂ (π.vertex m) * levyAlpha ^ (m + 1)) -
        levyGraphLabel₁ (π.vertex m) * levyAlpha ^ (m + 1)) levyShift := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · simp_rw [htele, Finset.sum_range_sub Φ]
      rw [hΦ0, levyShift_eq_neg_levyAlpha, ← zero_sub]; exact hΦ_tendsto.sub tendsto_const_nhds
    · exact ((hsum₂.mul_left (1 - levyAlpha)).sub hsum₁).norm
  have hdiff_eq := ((hsum₂.hasSum.mul_left (1 - levyAlpha)).sub hsum₁.hasSum).unique hhasSum_diff
  linear_combination hdiff_eq

/-! ### 5. General Scaled and Translated Lévy's Dragon Curve $L_{\lambda, \tau}$ -/

/-- First contracting similarity $g_0(z) = \alpha z + (1 - \alpha)\tau$ for $L_{\lambda, \tau}$. -/
noncomputable def scaledShiftedG₀ (τ : ℂ) (z : ℂ) : ℂ := levyAlpha * z + (1 - levyAlpha) * τ
/-- Definitional equality for `scaledShiftedG₀`. -/
lemma scaledShiftedG₀_def (τ : ℂ) :
    scaledShiftedG₀ τ = fun z : ℂ ↦ levyAlpha * z + (1 - levyAlpha) * τ := by rfl
/-- Pointwise evaluation of `scaledShiftedG₀`. -/
@[simp, grind =] lemma scaledShiftedG₀_apply (τ z : ℂ) :
    scaledShiftedG₀ τ z = levyAlpha * z + (1 - levyAlpha) * τ := by rfl
/-- Second contracting similarity $g_1(z) = (1 - \alpha) z + \alpha(\tau + \lambda)$ for
$L_{\lambda, \tau}$. -/
noncomputable def scaledShiftedG₁ (scale τ : ℂ) (z : ℂ) : ℂ :=
  (1 - levyAlpha) * z + levyAlpha * (τ + scale)
/-- Definitional equality for `scaledShiftedG₁`. -/
lemma scaledShiftedG₁_def (scale τ : ℂ) :
    scaledShiftedG₁ scale τ = fun z : ℂ ↦ (1 - levyAlpha) * z + levyAlpha * (τ + scale) := by rfl
/-- Pointwise evaluation of `scaledShiftedG₁`. -/
@[simp, grind =] lemma scaledShiftedG₁_apply (scale τ z : ℂ) :
    scaledShiftedG₁ scale τ z = (1 - levyAlpha) * z + levyAlpha * (τ + scale) := by rfl
/-- Indexed two-branch iterated function system $\{g_0, g_1\}$ for $L_{\lambda, \tau}$. -/
noncomputable def scaledShiftedIFS (scale τ : ℂ) : Fin 2 → ℂ → ℂ :=
  fun i ↦ if i = 0 then scaledShiftedG₀ τ else scaledShiftedG₁ scale τ
/-- Definitional equality for `scaledShiftedIFS`. -/
lemma scaledShiftedIFS_def (scale τ : ℂ) : scaledShiftedIFS scale τ =
    fun i : Fin 2 ↦ if i = 0 then scaledShiftedG₀ τ else scaledShiftedG₁ scale τ := by rfl
/-- Pointwise branch evaluation of `scaledShiftedIFS`. -/
lemma scaledShiftedIFS_apply (scale τ : ℂ) (i : Fin 2) (z : ℂ) :
    scaledShiftedIFS scale τ i z =
      if i = 0 then scaledShiftedG₀ τ z else scaledShiftedG₁ scale τ z := by
  simp only [scaledShiftedIFS_def]; split_ifs <;> rfl
/-- Branch $0$ of `scaledShiftedIFS scale τ` is `scaledShiftedG₀ τ`. -/
@[simp, grind =] lemma scaledShiftedIFS_zero (scale τ : ℂ) :
    scaledShiftedIFS scale τ 0 = scaledShiftedG₀ τ := by rfl
/-- Branch $1$ of `scaledShiftedIFS scale τ` is `scaledShiftedG₁ scale τ`. -/
@[simp, grind =] lemma scaledShiftedIFS_one (scale τ : ℂ) :
    scaledShiftedIFS scale τ 1 = scaledShiftedG₁ scale τ := by rfl
/-- Scaled and translated dragon curve $L_{\lambda, \tau} = \{\lambda w + \tau : w \in L\}$. -/
noncomputable def scaledShiftedLevyDragon (scale τ : ℂ) : Set ℂ :=
  (fun w : ℂ ↦ scale * w + τ) '' levyDragon
/-- Definitional equality for `scaledShiftedLevyDragon`. -/
lemma scaledShiftedLevyDragon_def (scale τ : ℂ) :
    scaledShiftedLevyDragon scale τ = (fun w : ℂ ↦ scale * w + τ) '' levyDragon := by rfl
/-- `scaledShiftedG₀ τ` is a contracting similarity with ratio $\sqrt{2}/2$. -/
theorem isContractingSimilarity_scaledShiftedG₀ (τ : ℂ) :
    Dynamics.IsContractingSimilarity (Real.sqrt 2 / 2) (scaledShiftedG₀ τ) := by
  rw [Dynamics.isContractingSimilarity_iff]
  refine ⟨by positivity, by rw [← norm_levyAlpha]; exact norm_levyAlpha_lt_one, fun x y ↦ ?_⟩
  simp only [scaledShiftedG₀_apply, dist_eq_norm]
  rw [show levyAlpha * x + (1 - levyAlpha) * τ - (levyAlpha * y + (1 - levyAlpha) * τ) =
    levyAlpha * (x - y) by ring, norm_mul, norm_levyAlpha]
/-- `scaledShiftedG₁ scale τ` is a contracting similarity with ratio $\sqrt{2}/2$. -/
theorem isContractingSimilarity_scaledShiftedG₁ (scale τ : ℂ) :
    Dynamics.IsContractingSimilarity (Real.sqrt 2 / 2) (scaledShiftedG₁ scale τ) := by
  rw [Dynamics.isContractingSimilarity_iff]
  refine ⟨by positivity, by rw [← norm_one_sub_levyAlpha]; exact norm_one_sub_levyAlpha_lt_one,
    fun x y ↦ ?_⟩
  simp only [scaledShiftedG₁_apply, dist_eq_norm]
  rw [show (1 - levyAlpha) * x + levyAlpha * (τ + scale) -
      ((1 - levyAlpha) * y + levyAlpha * (τ + scale)) = (1 - levyAlpha) * (x - y) by ring,
    norm_mul, norm_one_sub_levyAlpha]
/-- Each branch of `scaledShiftedIFS scale τ` is a contracting similarity of ratio $\sqrt{2}/2$. -/
theorem isContractingSimilarity_scaledShiftedIFS (scale τ : ℂ) (i : Fin 2) :
    Dynamics.IsContractingSimilarity (Real.sqrt 2 / 2) (scaledShiftedIFS scale τ i) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact isContractingSimilarity_scaledShiftedG₀ τ
  · exact isContractingSimilarity_scaledShiftedG₁ scale τ
/-- `scaledShiftedIFS scale τ` is a hyperbolic iterated function system for all $\lambda, \tau$. -/
theorem isHyperbolicIFS_scaledShiftedIFS (scale τ : ℂ) :
    Dynamics.IsHyperbolicIFS (scaledShiftedIFS scale τ) :=
  Dynamics.isHyperbolicIFS_of_isContractingSimilarity
    (isContractingSimilarity_scaledShiftedIFS scale τ)
/-- `scaledShiftedLevyDragon scale τ` is nonempty for all $\lambda, \tau \in \mathbb{C}$. -/
theorem scaledShiftedLevyDragon_nonempty (scale τ : ℂ) :
    (scaledShiftedLevyDragon scale τ).Nonempty := levyDragon_nonempty.image _
/-- `scaledShiftedLevyDragon scale τ` is compact for all $\lambda, \tau \in \mathbb{C}$. -/
theorem isCompact_scaledShiftedLevyDragon (scale τ : ℂ) :
    IsCompact (scaledShiftedLevyDragon scale τ) :=
  isCompact_levyDragon.image ((continuous_const.mul continuous_id).add continuous_const)
private lemma iUnion_scaledShiftedIFS_image (scale τ : ℂ) (S : Set ℂ) :
    (⋃ i : Fin 2, scaledShiftedIFS scale τ i '' S) =
      scaledShiftedG₀ τ '' S ∪ scaledShiftedG₁ scale τ '' S := by
  ext z; simp only [mem_iUnion, mem_union]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> [exact Or.inl hi; exact Or.inr hi]
/-- Self-similarity equation $L_{\lambda, \tau} = g_0(L_{\lambda, \tau}) \cup
g_1(L_{\lambda, \tau})$ for `scaledShiftedLevyDragon`. -/
theorem scaledShiftedLevyDragon_eq_union (scale τ : ℂ) :
    scaledShiftedLevyDragon scale τ =
      scaledShiftedG₀ τ '' scaledShiftedLevyDragon scale τ ∪
        scaledShiftedG₁ scale τ '' scaledShiftedLevyDragon scale τ := by
  rw [scaledShiftedLevyDragon_def]; conv_lhs => rw [levyDragon_eq_union]
  rw [Set.image_union, Set.image_image, Set.image_image, Set.image_image, Set.image_image]; congr 1
  · refine Set.image_congr fun w _ ↦ ?_; rw [levyPsi₀_apply, scaledShiftedG₀_apply]; ring
  · refine Set.image_congr fun w _ ↦ ?_; rw [levyPsi₁_apply, scaledShiftedG₁_apply]; ring
/-- `scaledShiftedLevyDragon scale τ` is the unique nonempty compact subset $K \subseteq \mathbb{C}$
satisfying $K = g_0(K) \cup g_1(K)$, for all $\lambda, \tau \in \mathbb{C}$. -/
theorem existsUnique_scaledShiftedLevyDragon (scale τ : ℂ) :
    ∃! K : Set ℂ, K.Nonempty ∧ IsCompact K ∧
      K = scaledShiftedG₀ τ '' K ∪ scaledShiftedG₁ scale τ '' K := by
  let hw := isHyperbolicIFS_scaledShiftedIFS scale τ
  have hattr : ∀ {K : Set ℂ} (hK_ne : K.Nonempty) (hK_comp : IsCompact K),
      K = scaledShiftedG₀ τ '' K ∪ scaledShiftedG₁ scale τ '' K → K = (hw.attractor : Set ℂ) := by
    intro K hK_ne hK_comp hK_eq
    let B : NonemptyCompacts ℂ := ⟨⟨K, hK_comp⟩, hK_ne⟩
    have hB_union : (⋃ i : Fin 2, scaledShiftedIFS scale τ i '' (B : Set ℂ)) = (B : Set ℂ) := by
      change (⋃ i : Fin 2, scaledShiftedIFS scale τ i '' K) = K
      rw [iUnion_scaledShiftedIFS_image]; exact hK_eq.symm
    exact congr_arg (fun C : NonemptyCompacts ℂ ↦ (C : Set ℂ))
      (Dynamics.eq_attractor_of_iUnion_image_eq hw hB_union)
  have hself := hattr (scaledShiftedLevyDragon_nonempty scale τ)
    (isCompact_scaledShiftedLevyDragon scale τ) (scaledShiftedLevyDragon_eq_union scale τ)
  refine ⟨scaledShiftedLevyDragon scale τ,
    ⟨scaledShiftedLevyDragon_nonempty scale τ, isCompact_scaledShiftedLevyDragon scale τ,
      scaledShiftedLevyDragon_eq_union scale τ⟩, ?_⟩
  rintro K ⟨hK_ne, hK_comp, hK_eq⟩; exact (hattr hK_ne hK_comp hK_eq).trans hself.symm
/-- At $\lambda = 1$ and $\tau = 0$, `scaledShiftedLevyDragon 1 0` recovers `levyDragon`. -/
@[simp, grind =] theorem scaledShiftedLevyDragon_one_zero :
    scaledShiftedLevyDragon 1 0 = levyDragon := by rw [scaledShiftedLevyDragon_def]; simp
/-- At $\lambda = 1$ and $\tau = s$, `scaledShiftedLevyDragon 1 levyShift` recovers
`shiftedLevyDragon`. -/
@[simp, grind =] theorem scaledShiftedLevyDragon_one_shift :
    scaledShiftedLevyDragon 1 levyShift = shiftedLevyDragon := by
  rw [scaledShiftedLevyDragon_def, shiftedLevyDragon_eq_image_shift]; simp

end Papers.arxiv_2605_02988
