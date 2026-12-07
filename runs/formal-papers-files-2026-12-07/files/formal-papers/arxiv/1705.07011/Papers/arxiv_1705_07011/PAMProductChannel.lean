module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Sheikh, Alexandre Graell i Amat,
   Gianluigi Liva, "Achievable Information Rates for Coded Modulation with Hard Decision
   Decoding for Coherent Fiber-Optic Systems", arXiv:1705.07011 (v1),
   https://arxiv.org/abs/1705.07011, DOI: https://doi.org/10.1109/JLT.2017.2766978. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.SigmaDeltaQuantization.TravelingSalesman
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_1705_07011.BitWiseAIR

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gray Labeling and Cartesian AWGN Factorization of Square $4^k$-QAM

This module formalizes the binary reflected Gray labeling of unit-energy square $4^k$-QAM
constellations and the exact Cartesian factorization of the 2D Voronoi hard-decision channel
`hardDecisionDMC (squareQAMEmbedding k) σ hσ` into two independent 1D $2^k$-PAM decision channels:

1. **Product Gray Labeling (`finTwoMulEquiv`, `squareQAMGrayLabel`)**: stacks the in-phase (I)
   and quadrature (Q) `InformationTheory.grayCodeEquiv k` bit vectors on
   `Fin (2 ^ k) × Fin (2 ^ k) ≃ (Fin (2 * k) → Bool)`.
2. **1D PAM Decision Channel (`pamHalfDist`, `pamMid`, `pamOpenCell`, `pamUpperTail`,
   `pamDecisionProb`, `pamDecisionDMC`)**: defines the exact Gaussian-tail interval probabilities
   for hard detection of $2^k$-PAM over real AWGN with standard deviation `σ > 0`.
3. **Cartesian Factorization (`toReal_hardDecisionDMC_squareQAM_eq_mul`)**: proves that
   `hardDecisionDMC (squareQAMEmbedding k) σ hσ` factors pointwise as the product of two 1D
   `pamDecisionProb` kernels, yielding exact formulas for PAM/QAM symbol error probabilities and
   bit-level error probabilities `inducedBitErrorProb`.

## Main declarations

* `Papers.arxiv_1705_07011.finTwoMulEquiv`,
  `Papers.arxiv_1705_07011.squareQAMGrayLabel`.
* `Papers.arxiv_1705_07011.pamHalfDist`, `Papers.arxiv_1705_07011.pamMid`,
  `Papers.arxiv_1705_07011.pamOpenCell`, `Papers.arxiv_1705_07011.pamUpperTail`,
  `Papers.arxiv_1705_07011.pamDecisionProb`, `Papers.arxiv_1705_07011.pamDecisionDMC`.
* `Papers.arxiv_1705_07011.toReal_hardDecisionDMC_squareQAM_eq_mul`,
  `Papers.arxiv_1705_07011.symbolErrorProb_pamDecisionDMC`,
  `Papers.arxiv_1705_07011.symbolErrorProb_hardDecisionDMC_squareQAM`,
  `Papers.arxiv_1705_07011.inducedBitErrorProb_squareQAM_fst`,
  `Papers.arxiv_1705_07011.inducedBitErrorProb_squareQAM_snd`,
  `Papers.arxiv_1705_07011.avgBitErrorProb_squareQAM_eq_pam`.

## Source correspondence

Corresponds to Section IV and Section V-A (constellation labeling and Cartesian AWGN product
reduction, lines 320–381) of `CMH_finalversion_v02_arxive.tex` (`arXiv:1705.07011v1`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory Set PaperLib

namespace Papers.arxiv_1705_07011

/-! ### 1. Product Gray Labeling of Square $4^k$-QAM -/

section GrayLabeling

/-- Canonical equivalence `Fin k ⊕ Fin k ≃ Fin (2 * k)` stacking the in-phase bit indices
`0, …, k - 1` followed by the quadrature bit indices `k, …, 2 * k - 1`. -/
@[expose] def finTwoMulEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨k + j.1, by omega⟩
  invFun i := if h : i.1 < k then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - k, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.2]
    | inr j =>
      have h : ¬ k + j.1 < k := by omega
      simp [h]
  right_inv i := by
    by_cases h : i.1 < k
    · simp [h]
    · dsimp only
      rw [dite_eq_right h]
      ext; dsimp; omega

/-- Value of `finTwoMulEquiv k` on `Sum.inl`. -/
@[simp]
theorem finTwoMulEquiv_inl (k : ℕ) (i : Fin k) :
    finTwoMulEquiv k (Sum.inl i) = ⟨i.1, by omega⟩ := rfl

/-- Value of `finTwoMulEquiv k` on `Sum.inr`. -/
@[simp]
theorem finTwoMulEquiv_inr (k : ℕ) (j : Fin k) :
    finTwoMulEquiv k (Sum.inr j) = ⟨k + j.1, by omega⟩ := rfl

private def boolPairEquivFinTwoMul (k : ℕ) :
    ((Fin k → Bool) × (Fin k → Bool)) ≃ (Fin (2 * k) → Bool) where
  toFun p i := if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩
  invFun b := (fun i ↦ b ⟨i.1, by omega⟩, fun j ↦ b ⟨k + j.1, by omega⟩)
  left_inv p := Prod.ext
    (funext fun i ↦ by simp [i.2])
    (funext fun j ↦ by
      have h : ¬ k + j.1 < k := by omega
      simp [h])
  right_inv b := funext fun i ↦ by
    by_cases h : i.1 < k
    · simp [h]
    · dsimp only; rw [dite_eq_right h]; congr 1; exact Fin.ext (by dsimp; omega)

/-- Product binary reflected Gray labeling on square $4^k$-QAM:
`Fin (2 ^ k) × Fin (2 ^ k) ≃ (Fin (2 * k) → Bool)`, applying `InformationTheory.grayCodeEquiv k`
independently to the in-phase (I) and quadrature (Q) coordinates. -/
def squareQAMGrayLabel (k : ℕ) : (Fin (2 ^ k) × Fin (2 ^ k)) ≃ (Fin (2 * k) → Bool) :=
  (Equiv.prodCongr (InformationTheory.grayCodeEquiv k)
    (InformationTheory.grayCodeEquiv k)).trans (boolPairEquivFinTwoMul k)

/-- In-phase bit evaluation (`0 ≤ r < k`) of `squareQAMGrayLabel k`. -/
@[simp]
theorem squareQAMGrayLabel_apply_fst (k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) (r : Fin k) :
    squareQAMGrayLabel k p ⟨r.1, by omega⟩ = InformationTheory.grayCodeEquiv k p.1 r := by
  simp [squareQAMGrayLabel, boolPairEquivFinTwoMul, r.2]

/-- Quadrature bit evaluation (`k + r`) of `squareQAMGrayLabel k`. -/
@[simp]
theorem squareQAMGrayLabel_apply_snd (k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) (r : Fin k) :
    squareQAMGrayLabel k p ⟨k + r.1, by omega⟩ = InformationTheory.grayCodeEquiv k p.2 r := by
  have h : ¬ k + r.1 < k := by omega
  simp [squareQAMGrayLabel, boolPairEquivFinTwoMul, h]

end GrayLabeling

/-! ### 2. 1D PAM Decision Channels and Cartesian Factorization of Square $4^k$-QAM -/

section PAMAndQAMFactorization

/-- Normalized half-distance $d_k = 1 / \sqrt{2 (4^k - 1) / 3}$ between neighboring $2^k$-PAM
levels in the unit-energy square $4^k$-QAM constellation. -/
@[expose] def pamHalfDist (k : ℕ) : ℝ :=
  (Real.sqrt (2 * ((4 : ℝ) ^ k - 1) / 3))⁻¹

/-- Definitional unfolding of `pamHalfDist`. -/
theorem pamHalfDist_def (k : ℕ) :
    pamHalfDist k = (Real.sqrt (2 * ((4 : ℝ) ^ k - 1) / 3))⁻¹ := rfl

/-- Strict positivity of `pamHalfDist k` for `1 ≤ k`. -/
theorem pamHalfDist_pos {k : ℕ} (hk : 1 ≤ k) : 0 < pamHalfDist k := by
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk
  have hrad : 0 < 2 * ((4 : ℝ) ^ k - 1) / 3 := by linarith
  rw [pamHalfDist_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr hrad)

/-- Exact product form `pamCoord k i = (2 * i + 1 - 2 ^ k) * pamHalfDist k`. -/
theorem pamCoord_eq_mul_pamHalfDist (k : ℕ) (i : Fin (2 ^ k)) :
    pamCoord k i = (2 * (i : ℝ) + 1 - (2 ^ k : ℝ)) * pamHalfDist k := by
  rw [pamCoord_def, pamHalfDist_def, div_eq_mul_inv]

/-- Decision boundary coordinate `(2 * m - 2 ^ k) * pamHalfDist k` separating PAM levels
`m - 1` and `m`. -/
@[expose] def pamMid (k m : ℕ) : ℝ :=
  (2 * (m : ℝ) - (2 ^ k : ℝ)) * pamHalfDist k

/-- Definitional unfolding of `pamMid`. -/
theorem pamMid_def (k m : ℕ) :
    pamMid k m = (2 * (m : ℝ) - (2 ^ k : ℝ)) * pamHalfDist k := rfl

/-- Strict monotonicity of `pamMid k` when `1 ≤ k`. -/
theorem pamMid_lt_pamMid_of_lt {k m₁ m₂ : ℕ} (hk : 1 ≤ k) (h : m₁ < m₂) :
    pamMid k m₁ < pamMid k m₂ := by
  rw [pamMid_def, pamMid_def]
  have hd : 0 < pamHalfDist k := pamHalfDist_pos hk
  have hcast : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr h
  nlinarith

/-- Difference `pamMid k m - pamCoord k i = (2 * m - 2 * i - 1) * pamHalfDist k`. -/
theorem pamMid_sub_pamCoord (k : ℕ) (m : ℕ) (i : Fin (2 ^ k)) :
    pamMid k m - pamCoord k i = (2 * (m : ℝ) - 2 * (i : ℝ) - 1) * pamHalfDist k := by
  rw [pamMid_def, pamCoord_eq_mul_pamHalfDist]
  ring

/-- Open 1D decision cell assigned to PAM symbol `i : Fin (2 ^ k)`. -/
def pamOpenCell (k : ℕ) (i : Fin (2 ^ k)) : Set ℝ :=
  {t : ℝ | (i.1 = 0 ∨ pamMid k i.1 < t) ∧ (i.1 + 1 = 2 ^ k ∨ t < pamMid k (i.1 + 1))}

/-- Measurability of `pamOpenCell k i`. -/
theorem measurableSet_pamOpenCell (k : ℕ) (i : Fin (2 ^ k)) :
    MeasurableSet (pamOpenCell k i) := by
  have heq : pamOpenCell k i =
      {t : ℝ | i.1 = 0 ∨ pamMid k i.1 < t} ∩
        {t : ℝ | i.1 + 1 = 2 ^ k ∨ t < pamMid k (i.1 + 1)} := rfl
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · by_cases h : i.1 = 0
    · simp [h]
    · have hs : {t : ℝ | i.1 = 0 ∨ pamMid k i.1 < t} = Set.Ioi (pamMid k i.1) := by
        ext t; simp [h]
      rw [hs]; exact measurableSet_Ioi
  · by_cases h : i.1 + 1 = 2 ^ k
    · simp [h]
    · have hs : {t : ℝ | i.1 + 1 = 2 ^ k ∨ t < pamMid k (i.1 + 1)} =
          Set.Iio (pamMid k (i.1 + 1)) := by
        ext t; simp [h]
      rw [hs]; exact measurableSet_Iio

private lemma pamOpenCell_eq_Iio {k : ℕ} (hk : 1 ≤ k) {i : Fin (2 ^ k)} (hi : i.1 = 0) :
    pamOpenCell k i = Set.Iio (pamMid k 1) := by
  have hpow : 1 < 2 ^ k := by
    have : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
    omega
  ext t
  simp [pamOpenCell, hi, hpow.ne]

private lemma pamOpenCell_eq_Ioi {k : ℕ} (hk : 1 ≤ k) {i : Fin (2 ^ k)} (hi : i.1 + 1 = 2 ^ k) :
    pamOpenCell k i = Set.Ioi (pamMid k i.1) := by
  have hpow : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  have hi0 : i.1 ≠ 0 := by omega
  ext t
  simp [pamOpenCell, hi, hi0]

private lemma pamOpenCell_eq_Ioo {k : ℕ} {i : Fin (2 ^ k)} (hi0 : i.1 ≠ 0)
    (hi1 : i.1 + 1 ≠ 2 ^ k) :
    pamOpenCell k i = Set.Ioo (pamMid k i.1) (pamMid k (i.1 + 1)) := by
  ext t
  simp [pamOpenCell, hi0, hi1, Set.mem_Ioo]

private lemma sq_sub_pamCoord_lt_of_mem_pamOpenCell {k : ℕ} (hk : 1 ≤ k)
    {i j : Fin (2 ^ k)} (hij : j ≠ i) {t : ℝ} (ht : t ∈ pamOpenCell k i) :
    (t - pamCoord k i) ^ 2 < (t - pamCoord k j) ^ 2 := by
  have hd : 0 < pamHalfDist k := pamHalfDist_pos hk
  have hdiff_sq : (t - pamCoord k j) ^ 2 - (t - pamCoord k i) ^ 2 =
      (pamCoord k i - pamCoord k j) * (2 * t - (pamCoord k i + pamCoord k j)) := by ring
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hi0 : i.1 ≠ 0 := by omega
    have ht_lo : pamMid k i.1 < t := by
      rcases ht.1 with h0 | h1
      · exact absurd h0 hi0
      · exact h1
    have hci_pos : 0 < pamCoord k i - pamCoord k j := by
      rw [pamCoord_eq_mul_pamHalfDist, pamCoord_eq_mul_pamHalfDist]
      have hij_real : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith
    have hmid_le : pamCoord k i + pamCoord k j ≤ 2 * pamMid k i.1 := by
      rw [pamCoord_eq_mul_pamHalfDist, pamCoord_eq_mul_pamHalfDist, pamMid_def]
      have hij_real : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith
    nlinarith
  · have hi1 : i.1 + 1 ≠ 2 ^ k := by omega
    have ht_hi : t < pamMid k (i.1 + 1) := by
      rcases ht.2 with h0 | h1
      · exact absurd h0 hi1
      · exact h1
    have hci_neg : pamCoord k i - pamCoord k j < 0 := by
      rw [pamCoord_eq_mul_pamHalfDist, pamCoord_eq_mul_pamHalfDist]
      have hij_real : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      nlinarith
    have hmid_ge : 2 * pamMid k (i.1 + 1) ≤ pamCoord k i + pamCoord k j := by
      rw [pamCoord_eq_mul_pamHalfDist, pamCoord_eq_mul_pamHalfDist, pamMid_def]
      push_cast
      have hij_real : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      nlinarith
    nlinarith

private lemma mem_voronoiCell_squareQAM_of_mem_pamOpenCell {k : ℕ} (hk : 1 ≤ k)
    {p : Fin (2 ^ k) × Fin (2 ^ k)} {y : ℂ} (hy1 : y.re ∈ pamOpenCell k p.1)
    (hy2 : y.im ∈ pamOpenCell k p.2) :
    y ∈ voronoiCell (squareQAMEmbedding k) p := by
  have hstrict : ∀ q : Fin (2 ^ k) × Fin (2 ^ k), q ≠ p →
      ‖y - squareQAMEmbedding k p‖ ^ 2 < ‖y - squareQAMEmbedding k q‖ ^ 2 := by
    intro q hqp
    have hnorm : ∀ r : Fin (2 ^ k) × Fin (2 ^ k),
        ‖y - squareQAMEmbedding k r‖ ^ 2 =
          (y.re - pamCoord k r.1) ^ 2 + (y.im - pamCoord k r.2) ^ 2 := fun r ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        squareQAMEmbedding_apply, squareQAMPoint_re, squareQAMPoint_im, sq, sq]
    rw [hnorm p, hnorm q]
    by_cases h1 : q.1 = p.1
    · have h2 : q.2 ≠ p.2 := fun h ↦ hqp (Prod.ext h1 h)
      have hlt2 := sq_sub_pamCoord_lt_of_mem_pamOpenCell hk h2 hy2
      rw [h1]
      linarith
    · have hlt1 := sq_sub_pamCoord_lt_of_mem_pamOpenCell hk h1 hy1
      by_cases h2 : q.2 = p.2
      · rw [h2]; linarith
      · have hlt2 := sq_sub_pamCoord_lt_of_mem_pamOpenCell hk h2 hy2
        linarith
  rw [mem_voronoiCell_iff]
  by_contra hne
  have hmin := mlHardDetector_norm_sq_le (squareQAMEmbedding k) y p
  have hlt := hstrict (mlHardDetector (squareQAMEmbedding k) y) hne
  linarith

/-- Upper-tail probability boundary function at partition threshold `m : ℕ` for PAM symbol
`x : Fin (2 ^ k)` over real AWGN with noise standard deviation `σ`. -/
@[expose] def pamUpperTail (k : ℕ) (σ : ℝ) (x : Fin (2 ^ k)) (m : ℕ) : ℝ :=
  if m = 0 then 1
  else if m = 2 ^ k then 0
  else ProbabilityTheory.gaussianQ ((pamMid k m - pamCoord k x) / σ)

/-- Definitional unfolding of `pamUpperTail`. -/
theorem pamUpperTail_def (k : ℕ) (σ : ℝ) (x : Fin (2 ^ k)) (m : ℕ) :
    pamUpperTail k σ x m =
      if m = 0 then 1
      else if m = 2 ^ k then 0
      else ProbabilityTheory.gaussianQ ((pamMid k m - pamCoord k x) / σ) :=
  rfl

@[simp]
theorem pamUpperTail_zero (k : ℕ) (σ : ℝ) (x : Fin (2 ^ k)) :
    pamUpperTail k σ x 0 = 1 := by
  simp [pamUpperTail]

@[simp]
theorem pamUpperTail_pow (k : ℕ) (σ : ℝ) (x : Fin (2 ^ k)) :
    pamUpperTail k σ x (2 ^ k) = 0 := by
  simp [pamUpperTail]

theorem pamUpperTail_of_pos_of_lt {k : ℕ} {σ : ℝ} (x : Fin (2 ^ k)) {m : ℕ}
    (hm0 : 0 < m) (hm1 : m < 2 ^ k) :
    pamUpperTail k σ x m =
      ProbabilityTheory.gaussianQ ((pamMid k m - pamCoord k x) / σ) := by
  simp [pamUpperTail, hm0.ne', hm1.ne]

theorem pamUpperTail_nonneg {k : ℕ} (σ : ℝ) (x : Fin (2 ^ k)) (m : ℕ) :
    0 ≤ pamUpperTail k σ x m := by
  rw [pamUpperTail_def]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact ProbabilityTheory.gaussianQ_nonneg _

theorem pamUpperTail_le_one {k : ℕ} (σ : ℝ) (x : Fin (2 ^ k)) (m : ℕ) :
    pamUpperTail k σ x m ≤ 1 := by
  rw [pamUpperTail_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact (ProbabilityTheory.gaussianQ_lt_one _).le

theorem pamUpperTail_succ_le {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (x : Fin (2 ^ k)) {m : ℕ} (hm : m < 2 ^ k) :
    pamUpperTail k σ x (m + 1) ≤ pamUpperTail k σ x m := by
  by_cases hm0 : m = 0
  · subst hm0; rw [pamUpperTail_zero]; exact pamUpperTail_le_one σ x 1
  · by_cases hm1 : m + 1 = 2 ^ k
    · rw [hm1, pamUpperTail_pow]; exact pamUpperTail_nonneg σ x m
    · rw [pamUpperTail_of_pos_of_lt x (Nat.pos_of_ne_zero hm0) hm,
        pamUpperTail_of_pos_of_lt x (Nat.succ_pos m) (by omega)]
      refine ProbabilityTheory.antitone_gaussianQ ?_
      refine div_le_div_of_nonneg_right ?_ hσ.le
      linarith [pamMid_lt_pamMid_of_lt hk (Nat.lt_succ_self m)]

/-- 1D $2^k$-PAM transition probability $P_{\hat{X}|X}(\hat{x} \mid x)$ under per-dimension AWGN
noise `σ`, expressed explicitly as a telescoping difference of `ProbabilityTheory.gaussianQ`
tails. -/
@[expose] def pamDecisionProb (k : ℕ) (σ : ℝ) (x xHat : Fin (2 ^ k)) : ℝ :=
  pamUpperTail k σ x xHat.1 - pamUpperTail k σ x (xHat.1 + 1)

/-- Definitional unfolding of `pamDecisionProb`. -/
theorem pamDecisionProb_def (k : ℕ) (σ : ℝ) (x xHat : Fin (2 ^ k)) :
    pamDecisionProb k σ x xHat =
      pamUpperTail k σ x xHat.1 - pamUpperTail k σ x (xHat.1 + 1) :=
  rfl

/-- Nonnegativity of `pamDecisionProb k σ x xHat` for `1 ≤ k` and `0 < σ`. -/
theorem pamDecisionProb_nonneg {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (x xHat : Fin (2 ^ k)) :
    0 ≤ pamDecisionProb k σ x xHat :=
  sub_nonneg.mpr (pamUpperTail_succ_le hk hσ x xHat.2)

/-- Exact normalization `∑ xHat : Fin (2 ^ k), pamDecisionProb k σ x xHat = 1`. -/
theorem sum_pamDecisionProb (k : ℕ) (σ : ℝ) (x : Fin (2 ^ k)) :
    (∑ xHat : Fin (2 ^ k), pamDecisionProb k σ x xHat) = 1 := by
  simp_rw [pamDecisionProb_def]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ pamUpperTail k σ x m - pamUpperTail k σ x (m + 1)),
    Finset.sum_range_sub' (fun m ↦ pamUpperTail k σ x m) (2 ^ k),
    pamUpperTail_zero, pamUpperTail_pow, sub_zero]

/-- Induced 1D $2^k$-PAM hard-detection discrete memoryless channel
`pamDecisionDMC k σ hσ : InformationTheory.DiscreteChannel (Fin (2 ^ k)) (Fin (2 ^ k))`. -/
def pamDecisionDMC {k : ℕ} (hk : 1 ≤ k) (σ : ℝ) (hσ : 0 < σ) :
    InformationTheory.DiscreteChannel (Fin (2 ^ k)) (Fin (2 ^ k)) :=
  fun x ↦ PMF.ofFintype
    (fun xHat : Fin (2 ^ k) ↦ ENNReal.ofReal (pamDecisionProb k σ x xHat))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun xHat _ ↦ pamDecisionProb_nonneg hk hσ x xHat,
        sum_pamDecisionProb, ENNReal.ofReal_one])

/-- Real-valued pointwise transition probability of `pamDecisionDMC`. -/
@[simp]
theorem toReal_pamDecisionDMC_apply {k : ℕ} (hk : 1 ≤ k) (σ : ℝ) (hσ : 0 < σ)
    (x xHat : Fin (2 ^ k)) :
    (pamDecisionDMC hk σ hσ x xHat).toReal = pamDecisionProb k σ x xHat :=
  ENNReal.toReal_ofReal (pamDecisionProb_nonneg hk hσ x xHat)

private lemma awgnDensity_eq_gaussianPDFReal_mul (σ : ℝ) (hσ : 0 < σ) (x y : ℂ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    awgnDensity σ x y =
      gaussianPDFReal x.re v y.re * gaussianPDFReal x.im v y.im := by
  intro v
  rw [awgnDensity_def, ProbabilityTheory.gaussianPDFReal_def,
    ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  have hv_val : (v : ℝ) = σ ^ 2 := rfl
  have hv_pos : (0 : ℝ) < (v : ℝ) := sq_pos_of_pos hσ
  have hpi_nn : 0 ≤ 2 * Real.pi * (v : ℝ) := by positivity
  have hinv_sqrt :
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ =
        (2 * Real.pi * σ ^ 2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpi_nn, hv_val]
  have hnorm : ‖y - x‖ ^ 2 = (y.re - x.re) ^ 2 + (y.im - x.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  simp only [hv_val]
  rw [show -(y.re - x.re) ^ 2 / (2 * σ ^ 2) = -((y.re - x.re) ^ 2 / (2 * σ ^ 2)) by ring,
    show -(y.im - x.im) ^ 2 / (2 * σ ^ 2) = -((y.im - x.im) ^ 2 / (2 * σ ^ 2)) by ring]
  calc (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-(‖y - x‖ ^ 2) / (2 * σ ^ 2))
      = ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) *
          (Real.exp (-((y.re - x.re) ^ 2 / (2 * σ ^ 2))) *
            Real.exp (-((y.im - x.im) ^ 2 / (2 * σ ^ 2)))) := by
        rw [← hv_val, hinv_sqrt, ← Real.exp_add, hnorm]
        congr 2
        ring
    _ = ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp (-((y.re - x.re) ^ 2 / (2 * σ ^ 2)))) *
        ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp (-((y.im - x.im) ^ 2 / (2 * σ ^ 2)))) := by ring

private lemma setIntegral_pamOpenCell_gaussianPDFReal {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (x xHat : Fin (2 ^ k)) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    (∫ t in pamOpenCell k xHat, gaussianPDFReal (pamCoord k x) v t) =
      pamDecisionProb k σ x xHat := by
  intro v
  have hv_ne : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change σ ^ 2 = 0 at this
    exact (sq_pos_of_pos hσ).ne' this
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have hpow : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  by_cases h0 : xHat.1 = 0
  · rw [pamOpenCell_eq_Iio hk h0, Measure.restrict_congr_set Iio_ae_eq_Iic,
      TauCeti.Probability.integral_Iic_gaussianPDFReal (pamCoord k x) hv_ne,
      show √(2 * (v : ℝ)) = √(v : ℝ) * √2 by
        rw [mul_comm, Real.sqrt_mul (by positivity), mul_comm],
      hsqrt, ← div_div,
      ← TauCeti.Probability.cdf_gaussianReal_zero_one,
      pamDecisionProb_def, h0, pamUpperTail_zero,
      pamUpperTail_of_pos_of_lt x Nat.one_pos (by omega : 1 < 2 ^ k),
      ProbabilityTheory.gaussianQ_eq_one_sub_cdf, sub_sub_cancel]
  · by_cases hlast : xHat.1 + 1 = 2 ^ k
    · have h0_pos : 0 < xHat.1 := Nat.pos_of_ne_zero h0
      rw [pamOpenCell_eq_Ioi hk hlast,
        TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf (pamCoord k x) hv_ne,
        hsqrt,
        show (pamCoord k x - pamMid k xHat.1) / σ =
          -((pamMid k xHat.1 - pamCoord k x) / σ) by ring,
        ← ProbabilityTheory.gaussianQ_eq_cdf_neg, pamDecisionProb_def, hlast,
        pamUpperTail_pow, sub_zero, pamUpperTail_of_pos_of_lt x h0_pos xHat.2]
    · have h0_pos : 0 < xHat.1 := Nat.pos_of_ne_zero h0
      have h1_lt : xHat.1 + 1 < 2 ^ k := by omega
      have hle : pamMid k xHat.1 ≤ pamMid k (xHat.1 + 1) :=
        (pamMid_lt_pamMid_of_lt hk (Nat.lt_succ_self xHat.1)).le
      rw [pamOpenCell_eq_Ioo h0 hlast, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hle,
        TauCeti.Probability.intervalIntegral_gaussianPDFReal (pamCoord k x),
        show √(2 * (v : ℝ)) = √(v : ℝ) * √2 by
          rw [mul_comm, Real.sqrt_mul (by positivity), mul_comm],
        hsqrt, ← div_div, ← div_div]
      have herf :
          (TauCeti.Real.erf ((pamMid k (xHat.1 + 1) - pamCoord k x) / σ / √2) -
            TauCeti.Real.erf ((pamMid k xHat.1 - pamCoord k x) / σ / √2)) / 2 =
          cdf (gaussianReal 0 1) ((pamMid k (xHat.1 + 1) - pamCoord k x) / σ) -
            cdf (gaussianReal 0 1) ((pamMid k xHat.1 - pamCoord k x) / σ) := by
        rw [TauCeti.Probability.cdf_gaussianReal_zero_one,
          TauCeti.Probability.cdf_gaussianReal_zero_one]
        ring
      rw [herf, pamDecisionProb_def, pamUpperTail_of_pos_of_lt x h0_pos xHat.2,
        pamUpperTail_of_pos_of_lt x (Nat.succ_pos _) h1_lt,
        ProbabilityTheory.gaussianQ_eq_one_sub_cdf,
        ProbabilityTheory.gaussianQ_eq_one_sub_cdf]
      ring

/-- **Exact Cartesian factorization of square $4^k$-QAM hard detection**: for every `1 ≤ k`,
`0 < σ`, and QAM symbols `x = (x₁, x₂)` and `xHat = (xHat₁, xHat₂)`,
$$P_{\hat{X}|X}^{\mathsf{QAM}}(\hat{x}_1, \hat{x}_2 \mid x_1, x_2) =
  P_{\hat{X}_1|X_1}^{\mathsf{PAM}}(\hat{x}_1 \mid x_1) \cdot
  P_{\hat{X}_2|X_2}^{\mathsf{PAM}}(\hat{x}_2 \mid x_2).$$ -/
theorem toReal_hardDecisionDMC_squareQAM_eq_mul {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (x xHat : Fin (2 ^ k) × Fin (2 ^ k)) :
    (hardDecisionDMC (squareQAMEmbedding k) σ hσ x xHat).toReal =
      pamDecisionProb k σ x.1 xHat.1 * pamDecisionProb k σ x.2 xHat.2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hlb : ∀ q : Fin (2 ^ k) × Fin (2 ^ k),
      pamDecisionProb k σ x.1 q.1 * pamDecisionProb k σ x.2 q.2 ≤
        (hardDecisionDMC (squareQAMEmbedding k) σ hσ x q).toReal := fun q ↦ by
    let rect : Set ℂ := {y : ℂ | y.re ∈ pamOpenCell k q.1 ∧ y.im ∈ pamOpenCell k q.2}
    have hrect_meas : MeasurableSet rect := by
      have heq : rect = Complex.measurableEquivRealProd ⁻¹'
          (pamOpenCell k q.1 ×ˢ pamOpenCell k q.2) := by
        ext y; rfl
      rw [heq]
      exact (Complex.measurableEquivRealProd.measurable)
        ((measurableSet_pamOpenCell k q.1).prod (measurableSet_pamOpenCell k q.2))
    have hrect_sub : rect ⊆ voronoiCell (squareQAMEmbedding k) q :=
      fun _ hy ↦ mem_voronoiCell_squareQAM_of_mem_pamOpenCell hk hy.1 hy.2
    have hpre : Complex.measurableEquivRealProd ⁻¹' (pamOpenCell k q.1 ×ˢ pamOpenCell k q.2) =
        rect := by ext y; rfl
    have hint_rect :
        (∫ y in rect, awgnDensity σ (squareQAMEmbedding k x) y) =
          pamDecisionProb k σ x.1 q.1 * pamDecisionProb k σ x.2 q.2 := by
      have hcongr : (∫ y in rect, awgnDensity σ (squareQAMEmbedding k x) y) =
          ∫ y in rect,
            (fun p : ℝ × ℝ ↦
              gaussianPDFReal (pamCoord k x.1) v p.1 *
                gaussianPDFReal (pamCoord k x.2) v p.2)
              (Complex.measurableEquivRealProd y) := by
        refine setIntegral_congr_fun hrect_meas fun y _ ↦ ?_
        simpa [squareQAMEmbedding_apply, squareQAMPoint_re, squareQAMPoint_im] using
          awgnDensity_eq_gaussianPDFReal_mul σ hσ (squareQAMEmbedding k x) y
      rw [hcongr, ← hpre, Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
          Complex.measurableEquivRealProd.measurableEmbedding
          (fun p : ℝ × ℝ ↦
            gaussianPDFReal (pamCoord k x.1) v p.1 * gaussianPDFReal (pamCoord k x.2) v p.2)
          (pamOpenCell k q.1 ×ˢ pamOpenCell k q.2),
        Measure.volume_eq_prod, setIntegral_prod_mul,
        setIntegral_pamOpenCell_gaussianPDFReal hk hσ x.1 q.1,
        setIntegral_pamOpenCell_gaussianPDFReal hk hσ x.2 q.2]
    rw [toReal_hardDecisionDMC_apply, ← hint_rect]
    exact setIntegral_mono_set (integrable_awgnDensity hσ (squareQAMEmbedding k x)).integrableOn
      (Filter.Eventually.of_forall (awgnDensity_nonneg σ (squareQAMEmbedding k x)))
      (Filter.Eventually.of_forall fun _ hy ↦ hrect_sub hy)
  have hsum_pmf :
      (∑ q : Fin (2 ^ k) × Fin (2 ^ k),
        (hardDecisionDMC (squareQAMEmbedding k) σ hσ x q).toReal) = 1 := by
    simp_rw [toReal_hardDecisionDMC_apply]
    exact sum_setIntegral_voronoiCell_awgnDensity hσ (squareQAMEmbedding k)
      (squareQAMEmbedding k x)
  have hsum_eq :
      (∑ q : Fin (2 ^ k) × Fin (2 ^ k),
        pamDecisionProb k σ x.1 q.1 * pamDecisionProb k σ x.2 q.2) =
        ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
          (hardDecisionDMC (squareQAMEmbedding k) σ hσ x q).toReal := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_pamDecisionProb, mul_one, sum_pamDecisionProb, hsum_pmf]
  exact ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun q _ ↦ hlb q)).mp hsum_eq xHat (Finset.mem_univ xHat)).symm

/-- Exact symbol error probability of the 1D $2^k$-PAM hard-detection DMC (`1 ≤ k`, `0 < σ`):
$$\delta_{\mathsf{PAM}} = 2 (1 - 2^{-k}) Q\left(\frac{d_k}{\sigma}\right).$$ -/
theorem symbolErrorProb_pamDecisionDMC {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    symbolErrorProb (pamDecisionDMC hk σ hσ) =
      2 * (1 - ((2 : ℝ) ^ k)⁻¹) * ProbabilityTheory.gaussianQ (pamHalfDist k / σ) := by
  set u : ℝ := pamHalfDist k / σ
  have hdiag : ∀ x : Fin (2 ^ k),
      1 - pamDecisionProb k σ x x =
        (if x.1 = 0 then 0 else ProbabilityTheory.gaussianQ u) +
          (if x.1 + 1 = 2 ^ k then 0 else ProbabilityTheory.gaussianQ u) := fun x ↦ by
    rw [pamDecisionProb_def]
    have hleft : 1 - pamUpperTail k σ x x.1 =
        if x.1 = 0 then 0 else ProbabilityTheory.gaussianQ u := by
      by_cases hx0 : x.1 = 0
      · simp [hx0]
      · have hx_pos : 0 < x.1 := Nat.pos_of_ne_zero hx0
        have heq : (pamMid k x.1 - pamCoord k x) / σ = -u := by
          rw [pamMid_sub_pamCoord]; dsimp [u]; ring
        rw [ite_eq_right hx0, pamUpperTail_of_pos_of_lt x hx_pos x.2, heq,
          ProbabilityTheory.gaussianQ_neg, sub_sub_cancel]
    have hright : pamUpperTail k σ x (x.1 + 1) =
        if x.1 + 1 = 2 ^ k then 0 else ProbabilityTheory.gaussianQ u := by
      by_cases hx1 : x.1 + 1 = 2 ^ k
      · simp [hx1]
      · have hx_lt : x.1 + 1 < 2 ^ k := by omega
        have heq : (pamMid k (x.1 + 1) - pamCoord k x) / σ = u := by
          rw [pamMid_sub_pamCoord]; push_cast; dsimp [u]; ring
        rw [ite_eq_right hx1, pamUpperTail_of_pos_of_lt x (Nat.succ_pos _) hx_lt, heq]
    linarith
  have hcard : (Fintype.card (Fin (2 ^ k)) : ℝ) = (2 : ℝ) ^ k := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsum_left :
      (∑ x : Fin (2 ^ k), if x.1 = 0 then (0 : ℝ) else ProbabilityTheory.gaussianQ u) =
        ((2 : ℝ) ^ k - 1) * ProbabilityTheory.gaussianQ u := by
    let x₀ : Fin (2 ^ k) := ⟨0, Nat.pow_pos (by decide)⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
    have hx₀ : (if x₀.1 = 0 then (0 : ℝ) else ProbabilityTheory.gaussianQ u) = 0 := by simp [x₀]
    have hrest :
        (∑ x ∈ Finset.univ.erase x₀,
          if x.1 = 0 then (0 : ℝ) else ProbabilityTheory.gaussianQ u) =
          ∑ _x ∈ Finset.univ.erase x₀, ProbabilityTheory.gaussianQ u :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_right fun h ↦
        (Finset.mem_erase.mp hx).1 (Fin.ext h)
    rw [hx₀, zero_add, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hsum_right :
      (∑ x : Fin (2 ^ k), if x.1 + 1 = 2 ^ k then (0 : ℝ) else ProbabilityTheory.gaussianQ u) =
        ((2 : ℝ) ^ k - 1) * ProbabilityTheory.gaussianQ u := by
    let xL : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt (Nat.pow_pos (by decide)) Nat.one_pos⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xL)]
    have hxL_eq : xL.1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
    have hxL : (if xL.1 + 1 = 2 ^ k then (0 : ℝ) else ProbabilityTheory.gaussianQ u) = 0 := by
      simp [hxL_eq]
    have hrest :
        (∑ x ∈ Finset.univ.erase xL,
          if x.1 + 1 = 2 ^ k then (0 : ℝ) else ProbabilityTheory.gaussianQ u) =
          ∑ _x ∈ Finset.univ.erase xL, ProbabilityTheory.gaussianQ u :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_right fun h ↦
        (Finset.mem_erase.mp hx).1 (Fin.ext (by dsimp [xL]; omega))
    rw [hxL, zero_add, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ xL),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [symbolErrorProb_def, hcard]
  have hrewrite :
      1 - ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin (2 ^ k), (pamDecisionDMC hk σ hσ x x).toReal =
        ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin (2 ^ k), (1 - pamDecisionProb k σ x x) := by
    simp only [toReal_pamDecisionDMC_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat, mul_sub, inv_mul_cancel₀ h2k_pos.ne']
  rw [hrewrite]
  simp_rw [hdiag, Finset.sum_add_distrib]
  rw [hsum_left, hsum_right]
  field_simp [h2k_pos.ne']
  ring

/-- Exact symbol error probability of square $4^k$-QAM over complex AWGN (`1 ≤ k`, `0 < σ`):
$$\delta_{\mathsf{QAM}} = 2 \delta_{\mathsf{PAM}} - \delta_{\mathsf{PAM}}^2.$$ -/
theorem symbolErrorProb_hardDecisionDMC_squareQAM {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    let δPAM : ℝ := symbolErrorProb (pamDecisionDMC hk σ hσ)
    symbolErrorProb (hardDecisionDMC (squareQAMEmbedding k) σ hσ) = 2 * δPAM - δPAM ^ 2 := by
  intro δPAM
  have hcard_qam : (Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) : ℝ) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hcard_pam : (Fintype.card (Fin (2 ^ k)) : ℝ) = (2 : ℝ) ^ k := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hsum_diag :
      (∑ x : Fin (2 ^ k) × Fin (2 ^ k),
        (hardDecisionDMC (squareQAMEmbedding k) σ hσ x x).toReal) =
        (∑ x₁ : Fin (2 ^ k), (pamDecisionDMC hk σ hσ x₁ x₁).toReal) ^ 2 := by
    simp_rw [toReal_hardDecisionDMC_squareQAM_eq_mul hk hσ, Fintype.sum_prod_type,
      ← Finset.mul_sum, ← Finset.sum_mul, toReal_pamDecisionDMC_apply, sq]
  rw [symbolErrorProb_def, hcard_qam, hsum_diag]
  have hpam_eq : ((2 : ℝ) ^ k)⁻¹ * ∑ x₁ : Fin (2 ^ k), (pamDecisionDMC hk σ hσ x₁ x₁).toReal =
      1 - δPAM := by
    dsimp [δPAM]
    rw [symbolErrorProb_def, hcard_pam]
    ring
  calc 1 - ((2 : ℝ) ^ k * (2 : ℝ) ^ k)⁻¹ *
        (∑ x₁ : Fin (2 ^ k), (pamDecisionDMC hk σ hσ x₁ x₁).toReal) ^ 2
      = 1 - (((2 : ℝ) ^ k)⁻¹ * ∑ x₁ : Fin (2 ^ k), (pamDecisionDMC hk σ hσ x₁ x₁).toReal) ^ 2 := by
        ring
    _ = 1 - (1 - δPAM) ^ 2 := by rw [hpam_eq]
    _ = 2 * δPAM - δPAM ^ 2 := by ring

/-- Every in-phase bit error probability of `hardDecisionDMC (squareQAMEmbedding k) σ hσ` under
`squareQAMGrayLabel k` equals the corresponding 1D `pamDecisionDMC` bit error probability. -/
theorem inducedBitErrorProb_squareQAM_fst {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) (r : Fin k) :
    inducedBitErrorProb (hardDecisionDMC (squareQAMEmbedding k) σ hσ)
        (squareQAMGrayLabel k) ⟨r.1, by omega⟩ =
      inducedBitErrorProb (pamDecisionDMC hk σ hσ) (InformationTheory.grayCodeEquiv k) r := by
  classical
  have hcard_qam : (Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) : ℝ) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hcard_pam : (Fintype.card (Fin (2 ^ k)) : ℝ) = (2 : ℝ) ^ k := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [inducedBitErrorProb_def, inducedBitErrorProb_def, hcard_qam, hcard_pam]
  simp_rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hinner : ∀ x₁ x₂ : Fin (2 ^ k),
      (∑ xHat₁ : Fin (2 ^ k), ∑ xHat₂ : Fin (2 ^ k),
        if squareQAMGrayLabel k (xHat₁, xHat₂) ⟨r.1, by omega⟩ ≠
            squareQAMGrayLabel k (x₁, x₂) ⟨r.1, by omega⟩
        then (hardDecisionDMC (squareQAMEmbedding k) σ hσ (x₁, x₂) (xHat₁, xHat₂)).toReal
        else 0) =
      ∑ xHat₁ : Fin (2 ^ k),
        if InformationTheory.grayCodeEquiv k xHat₁ r ≠ InformationTheory.grayCodeEquiv k x₁ r
        then (pamDecisionDMC hk σ hσ x₁ xHat₁).toReal
        else 0 := fun x₁ x₂ ↦ by
    refine Finset.sum_congr rfl fun xHat₁ _ ↦ ?_
    simp_rw [squareQAMGrayLabel_apply_fst, toReal_hardDecisionDMC_squareQAM_eq_mul hk hσ,
      toReal_pamDecisionDMC_apply]
    by_cases hne :
        InformationTheory.grayCodeEquiv k xHat₁ r ≠ InformationTheory.grayCodeEquiv k x₁ r
    · simp_rw [ite_eq_left hne, ← Finset.mul_sum, sum_pamDecisionProb, mul_one]
    · simp [hne]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum, Finset.sum_comm]
  field_simp [h2k_ne]

/-- Every quadrature bit error probability of `hardDecisionDMC (squareQAMEmbedding k) σ hσ` under
`squareQAMGrayLabel k` equals the corresponding 1D `pamDecisionDMC` bit error probability. -/
theorem inducedBitErrorProb_squareQAM_snd {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) (r : Fin k) :
    inducedBitErrorProb (hardDecisionDMC (squareQAMEmbedding k) σ hσ)
        (squareQAMGrayLabel k) ⟨k + r.1, by omega⟩ =
      inducedBitErrorProb (pamDecisionDMC hk σ hσ) (InformationTheory.grayCodeEquiv k) r := by
  classical
  have hcard_qam : (Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) : ℝ) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hcard_pam : (Fintype.card (Fin (2 ^ k)) : ℝ) = (2 : ℝ) ^ k := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [inducedBitErrorProb_def, inducedBitErrorProb_def, hcard_qam, hcard_pam]
  simp_rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hinner : ∀ x₁ x₂ : Fin (2 ^ k),
      (∑ xHat₁ : Fin (2 ^ k), ∑ xHat₂ : Fin (2 ^ k),
        if squareQAMGrayLabel k (xHat₁, xHat₂) ⟨k + r.1, by omega⟩ ≠
            squareQAMGrayLabel k (x₁, x₂) ⟨k + r.1, by omega⟩
        then (hardDecisionDMC (squareQAMEmbedding k) σ hσ (x₁, x₂) (xHat₁, xHat₂)).toReal
        else 0) =
      ∑ xHat₂ : Fin (2 ^ k),
        if InformationTheory.grayCodeEquiv k xHat₂ r ≠ InformationTheory.grayCodeEquiv k x₂ r
        then (pamDecisionDMC hk σ hσ x₂ xHat₂).toReal
        else 0 := fun x₁ x₂ ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xHat₂ _ ↦ ?_
    simp_rw [squareQAMGrayLabel_apply_snd, toReal_hardDecisionDMC_squareQAM_eq_mul hk hσ,
      toReal_pamDecisionDMC_apply]
    by_cases hne :
        InformationTheory.grayCodeEquiv k xHat₂ r ≠ InformationTheory.grayCodeEquiv k x₂ r
    · simp_rw [ite_eq_left hne, ← Finset.sum_mul, sum_pamDecisionProb, one_mul]
    · simp [hne]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  field_simp [h2k_ne]

/-- The average bit error probability of Gray-labeled square $4^k$-QAM equals that of its 1D
Gray-labeled $2^k$-PAM component channel. -/
theorem avgBitErrorProb_squareQAM_eq_pam {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    avgBitErrorProb (2 * k)
        (inducedBitErrorProb (hardDecisionDMC (squareQAMEmbedding k) σ hσ)
          (squareQAMGrayLabel k)) =
      avgBitErrorProb k
        (inducedBitErrorProb (pamDecisionDMC hk σ hσ) (InformationTheory.grayCodeEquiv k)) := by
  have hsum :
      (∑ i : Fin (2 * k),
        inducedBitErrorProb (hardDecisionDMC (squareQAMEmbedding k) σ hσ)
          (squareQAMGrayLabel k) i) =
      2 * ∑ r : Fin k,
        inducedBitErrorProb (pamDecisionDMC hk σ hσ) (InformationTheory.grayCodeEquiv k) r := by
    rw [← Equiv.sum_comp (finTwoMulEquiv k), Fintype.sum_sum_type]
    have h1 :
        (∑ r : Fin k,
          inducedBitErrorProb (hardDecisionDMC (squareQAMEmbedding k) σ hσ)
            (squareQAMGrayLabel k) (finTwoMulEquiv k (Sum.inl r))) =
        ∑ r : Fin k,
          inducedBitErrorProb (pamDecisionDMC hk σ hσ) (InformationTheory.grayCodeEquiv k) r :=
      Finset.sum_congr rfl fun r _ ↦ inducedBitErrorProb_squareQAM_fst hk hσ r
    have h2 :
        (∑ r : Fin k,
          inducedBitErrorProb (hardDecisionDMC (squareQAMEmbedding k) σ hσ)
            (squareQAMGrayLabel k) (finTwoMulEquiv k (Sum.inr r))) =
        ∑ r : Fin k,
          inducedBitErrorProb (pamDecisionDMC hk σ hσ) (InformationTheory.grayCodeEquiv k) r :=
      Finset.sum_congr rfl fun r _ ↦ inducedBitErrorProb_squareQAM_snd hk hσ r
    rw [h1, h2, two_mul]
  rw [avgBitErrorProb_def, avgBitErrorProb_def, hsum, Nat.cast_mul, Nat.cast_ofNat]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk_ne]

end PAMAndQAMFactorization

end Papers.arxiv_1705_07011
