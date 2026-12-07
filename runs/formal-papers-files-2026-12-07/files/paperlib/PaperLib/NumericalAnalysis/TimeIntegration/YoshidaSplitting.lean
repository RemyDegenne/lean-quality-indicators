/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Three-Operator Trotter, Strang, and Yoshida Splitting in Banach and C*-Algebras

This module develops unitary C*-algebra perturbation utilities, three-operator Lie–Trotter,
symmetric Strang–Marchuk, and fourth-order Yoshida splitting schemes in arbitrary real Banach
algebras and unital C*-algebras, sharp explicit local error bounds, and a non-commuting `2 × 2`
skew-Hermitian witness.

## Main declarations

* `NumericalAnalysis.norm_mem_unitary_le_one`, `NumericalAnalysis.exp_mem_unitary_of_skew`,
  `NumericalAnalysis.exp_sub_exp_eq_integral`, `NumericalAnalysis.norm_exp_sub_exp_le_of_skew`.
* `NumericalAnalysis.yoshidaX`, `NumericalAnalysis.yoshidaY`,
  `NumericalAnalysis.two_mul_yoshidaX_add_yoshidaY`,
  `NumericalAnalysis.two_mul_yoshidaX_cube_add_yoshidaY_cube`, `NumericalAnalysis.yoshidaX_pos`,
  `NumericalAnalysis.yoshidaY_neg`, `NumericalAnalysis.trotterThreeStep`,
  `NumericalAnalysis.strangThreeStep`, `NumericalAnalysis.yoshidaThreeStep`,
  `NumericalAnalysis.yoshidaThreeStep_eq_thirteen_factors`,
  `NumericalAnalysis.strangThreeStep_neg_mul`, `NumericalAnalysis.strangThreeStep_mul_neg`,
  `NumericalAnalysis.yoshidaThreeStep_neg_mul`, `NumericalAnalysis.yoshidaThreeStep_mul_neg`,
  `NumericalAnalysis.trotterThreeStep_mem_unitary`,
  `NumericalAnalysis.strangThreeStep_mem_unitary`,
  `NumericalAnalysis.yoshidaThreeStep_mem_unitary`.
* `NumericalAnalysis.norm_exp_sub_sum_le`,
  `NumericalAnalysis.norm_exp_sub_trotterThreeStep_le`,
  `NumericalAnalysis.norm_exp_sub_strangThreeStep_le`,
  `NumericalAnalysis.norm_exp_sub_yoshidaThreeStep_le`,
  `NumericalAnalysis.norm_exp_sub_trotterThreeStep_le_of_skew`,
  `NumericalAnalysis.norm_exp_sub_strangThreeStep_le_of_skew`,
  `NumericalAnalysis.norm_exp_sub_yoshidaThreeStep_le_of_skew`.
* `NumericalAnalysis.trotterThreeStep_noncomm_witness`.
-/

@[expose] public section

noncomputable section

open Finset intervalIntegral

namespace NumericalAnalysis

/-! ### 1. Unitary C*-Algebra Utilities and Duhamel Bound -/

section UnitaryCStar

/-- Every unitary element in a unital C*-algebra has norm at most `1` (without assuming
`[Nontrivial B]`). -/
theorem norm_mem_unitary_le_one {B : Type*} [NormedRing B] [StarRing B] [CStarRing B] {u : B}
    (hu : u ∈ unitary B) : ‖u‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial B with h | h
  · rw [Subsingleton.elim u 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hu).le

/-- The exponential of a skew-adjoint element (`star a = -a`) in a real Banach star-algebra with
continuous involution is unitary. -/
theorem exp_mem_unitary_of_skew {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    [StarRing B] [ContinuousStar B] {a : B} (ha : star a = -a) :
    NormedSpace.exp a ∈ unitary B := by
  let _ : NormedAlgebra ℚ B := TauCeti.normedAlgebraRatOfReal
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr ha)

private lemma star_real_smul {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [StarRing B] [ContinuousStar B] (r : ℝ) (a : B) : star (r • a) = r • star a := by
  simpa using map_real_smul (starAddEquiv : B ≃+ B) continuous_star r a

private lemma exp_smul_mem_unitary_of_skew {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] [StarRing B] [ContinuousStar B] {a : B} (ha : star a = -a) (r : ℝ) :
    NormedSpace.exp (r • a) ∈ unitary B :=
  exp_mem_unitary_of_skew (by rw [star_real_smul, ha, smul_neg])

/-- **Duhamel integral identity for exponentials.** For any `a, b` in a real Banach algebra `B`,
`NormedSpace.exp a - NormedSpace.exp b =
  ∫ s in (0 : ℝ)..1, NormedSpace.exp (s • a) * (a - b) * NormedSpace.exp ((1 - s) • b)`. -/
theorem exp_sub_exp_eq_integral {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (a b : B) :
    NormedSpace.exp a - NormedSpace.exp b =
      ∫ s in (0 : ℝ)..1, NormedSpace.exp (s • a) * (a - b) * NormedSpace.exp ((1 - s) • b) := by
  let _ : NormedAlgebra ℚ B := TauCeti.normedAlgebraRatOfReal
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • a) * NormedSpace.exp ((1 - t) • b))
        (NormedSpace.exp (s • a) * (a - b) * NormedSpace.exp ((1 - s) • b)) s := fun s _ ↦ by
    have h1 := hasDerivAt_exp_smul_const a s
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((1 - t) • b))
        (-(b * NormedSpace.exp ((1 - s) • b))) s := by
      simpa [Function.comp_def, neg_smul, one_smul] using
        (hasDerivAt_exp_smul_const' b (1 - s)).scomp s hsub
    refine (h1.mul h2).congr_deriv ?_
    rw [mul_neg, ← sub_eq_add_neg, mul_sub, sub_mul, mul_assoc, mul_assoc]
  have hcont : Continuous
      (fun s : ℝ ↦ NormedSpace.exp (s • a) * (a - b) * NormedSpace.exp ((1 - s) • b)) :=
    ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
      continuous_const).mul
      (NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const))
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 1)).symm

/-- **Unitary Duhamel Lipschitz bound.** In a unital C*-algebra with continuous involution, the
exponential map is `1`-Lipschitz on skew-adjoint elements: `‖exp a - exp b‖ ≤ ‖a - b‖`. -/
theorem norm_exp_sub_exp_le_of_skew {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] [StarRing B] [ContinuousStar B] [CStarRing B] {a b : B}
    (ha : star a = -a) (hb : star b = -b) :
    ‖NormedSpace.exp a - NormedSpace.exp b‖ ≤ ‖a - b‖ := by
  rw [exp_sub_exp_eq_integral a b]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖NormedSpace.exp (s • a) * (a - b) * NormedSpace.exp ((1 - s) • b)‖ ≤ ‖a - b‖ :=
    fun s _ ↦ by
      rw [CStarRing.norm_mul_mem_unitary _ (exp_smul_mem_unitary_of_skew hb (1 - s)),
        CStarRing.norm_mem_unitary_mul _ (exp_smul_mem_unitary_of_skew ha s)]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

end UnitaryCStar

/-! ### 2. Three-Operator Trotter, Strang, and Yoshida Splitting -/

section YoshidaCoeffs

/-- First triple-jump coefficient `x₁ = 1 / (2 - 2 ^ (1 / 3))` of Yoshida's fourth-order
composition method. -/
def yoshidaX : ℝ := 1 / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3))

/-- Unfolded formula for `NumericalAnalysis.yoshidaX`. -/
theorem yoshidaX_def : yoshidaX = 1 / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3)) := rfl

/-- Central negative-step coefficient `y₁ = 1 - 2 * yoshidaX` of Yoshida's fourth-order
composition method. -/
def yoshidaY : ℝ := 1 - 2 * yoshidaX

/-- Unfolded formula for `NumericalAnalysis.yoshidaY`. -/
theorem yoshidaY_def : yoshidaY = 1 - 2 * yoshidaX := rfl

private lemma cbrtTwo_cube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num

private lemma cbrtTwo_lt : (2 : ℝ) ^ ((1 : ℝ) / 3) < 63 / 50 := by
  by_contra h; push Not at h
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 63 / 50) h 3
  rw [cbrtTwo_cube] at h3; norm_num at h3

private lemma cbrtTwo_gt : (5 / 4 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  by_contra h; push Not at h
  have h3 := pow_le_pow_left₀ (Real.rpow_nonneg zero_le_two _) h 3
  rw [cbrtTwo_cube] at h3; norm_num at h3

/-- First-order consistency identity `2 * yoshidaX + yoshidaY = 1`. -/
theorem two_mul_yoshidaX_add_yoshidaY : 2 * yoshidaX + yoshidaY = 1 := by
  rw [yoshidaY_def]; ring

/-- Positivity of the outer Yoshida coefficient `yoshidaX`. -/
theorem yoshidaX_pos : 0 < yoshidaX := by
  rw [yoshidaX_def]
  have hden : 0 < 2 - (2 : ℝ) ^ ((1 : ℝ) / 3) := by linarith [cbrtTwo_lt]
  positivity

private lemma yoshidaX_lt : yoshidaX < 50 / 37 := by
  rw [yoshidaX_def, div_lt_iff₀ (by linarith [cbrtTwo_lt])]; linarith [cbrtTwo_lt]

/-- Negativity of the central Yoshida coefficient `yoshidaY`. -/
theorem yoshidaY_neg : yoshidaY < 0 := by
  have hx : (4 / 3 : ℝ) < yoshidaX := by
    rw [yoshidaX_def, lt_div_iff₀ (by linarith [cbrtTwo_lt])]; linarith [cbrtTwo_gt]
  rw [yoshidaY_def]; linarith

/-- Third-order cancellation identity `2 * yoshidaX ^ 3 + yoshidaY ^ 3 = 0`. -/
theorem two_mul_yoshidaX_cube_add_yoshidaY_cube : 2 * yoshidaX ^ 3 + yoshidaY ^ 3 = 0 := by
  set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hden : 2 - r ≠ 0 := by linarith [cbrtTwo_lt]
  have hy : yoshidaY = -r * yoshidaX := by
    rw [yoshidaY_def, yoshidaX_def]
    change 1 - 2 * (1 / (2 - r)) = -r * (1 / (2 - r))
    field_simp [hden]; ring
  rw [hy]
  calc 2 * yoshidaX ^ 3 + (-r * yoshidaX) ^ 3 = (2 - r ^ 3) * yoshidaX ^ 3 := by ring
    _ = 0 := by rw [cbrtTwo_cube]; ring

end YoshidaCoeffs

section SplittingDefs

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- Three-operator first-order Lie–Trotter splitting step
`exp (h • a) * exp (h • b) * exp (h • c)`. -/
def trotterThreeStep (a b c : B) (h : ℝ) : B :=
  NormedSpace.exp (h • a) * NormedSpace.exp (h • b) * NormedSpace.exp (h • c)

/-- Unfolded formula for `NumericalAnalysis.trotterThreeStep`. -/
theorem trotterThreeStep_def (a b c : B) (h : ℝ) :
    trotterThreeStep a b c h =
      NormedSpace.exp (h • a) * NormedSpace.exp (h • b) * NormedSpace.exp (h • c) := rfl

/-- At zero step size, `trotterThreeStep` reduces to the identity `1`. -/
@[simp, grind =]
theorem trotterThreeStep_zero (a b c : B) : trotterThreeStep a b c 0 = 1 := by
  simp [trotterThreeStep_def]

/-- Three-operator symmetric second-order Strang–Marchuk splitting step
`exp ((h / 2) • a) * exp ((h / 2) • b) * exp (h • c) * exp ((h / 2) • b) * exp ((h / 2) • a)`. -/
def strangThreeStep (a b c : B) (h : ℝ) : B :=
  NormedSpace.exp ((h / 2) • a) * NormedSpace.exp ((h / 2) • b) *
    NormedSpace.exp (h • c) * NormedSpace.exp ((h / 2) • b) *
    NormedSpace.exp ((h / 2) • a)

/-- Unfolded formula for `NumericalAnalysis.strangThreeStep`. -/
theorem strangThreeStep_def (a b c : B) (h : ℝ) :
    strangThreeStep a b c h =
      NormedSpace.exp ((h / 2) • a) * NormedSpace.exp ((h / 2) • b) *
        NormedSpace.exp (h • c) * NormedSpace.exp ((h / 2) • b) *
        NormedSpace.exp ((h / 2) • a) := rfl

/-- At zero step size, `strangThreeStep` reduces to the identity `1`. -/
@[simp, grind =]
theorem strangThreeStep_zero (a b c : B) : strangThreeStep a b c 0 = 1 := by
  simp [strangThreeStep_def]

/-- Three-operator fourth-order Yoshida triple-jump splitting step
`strangThreeStep a b c (yoshidaX * h) * strangThreeStep a b c (yoshidaY * h) *
  strangThreeStep a b c (yoshidaX * h)`. -/
def yoshidaThreeStep (a b c : B) (h : ℝ) : B :=
  strangThreeStep a b c (yoshidaX * h) * strangThreeStep a b c (yoshidaY * h) *
    strangThreeStep a b c (yoshidaX * h)

/-- Unfolded formula for `NumericalAnalysis.yoshidaThreeStep`. -/
theorem yoshidaThreeStep_def (a b c : B) (h : ℝ) :
    yoshidaThreeStep a b c h =
      strangThreeStep a b c (yoshidaX * h) * strangThreeStep a b c (yoshidaY * h) *
        strangThreeStep a b c (yoshidaX * h) := rfl

/-- At zero step size, `yoshidaThreeStep` reduces to the identity `1`. -/
@[simp, grind =]
theorem yoshidaThreeStep_zero (a b c : B) : yoshidaThreeStep a b c 0 = 1 := by
  simp [yoshidaThreeStep_def]

section CompleteSplitting

variable [CompleteSpace B]

private lemma exp_smul_mul_exp_smul (x : B) (r s : ℝ) :
    NormedSpace.exp (r • x) * NormedSpace.exp (s • x) = NormedSpace.exp ((r + s) • x) := by
  let _ : NormedAlgebra ℚ B := TauCeti.normedAlgebraRatOfReal
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl x).smul_left r).smul_right s), add_smul]

/-- **Exact 13-factor representation of `yoshidaThreeStep`.** Merging the two adjacent pairs of
outer `a`-exponentials contracts the 15-factor triple Strang product to 13 exponentials. -/
theorem yoshidaThreeStep_eq_thirteen_factors (a b c : B) (h : ℝ) :
    yoshidaThreeStep a b c h =
      NormedSpace.exp ((yoshidaX * h / 2) • a) *
      NormedSpace.exp ((yoshidaX * h / 2) • b) *
      NormedSpace.exp ((yoshidaX * h) • c) *
      NormedSpace.exp ((yoshidaX * h / 2) • b) *
      NormedSpace.exp (((yoshidaX + yoshidaY) * h / 2) • a) *
      NormedSpace.exp ((yoshidaY * h / 2) • b) *
      NormedSpace.exp ((yoshidaY * h) • c) *
      NormedSpace.exp ((yoshidaY * h / 2) • b) *
      NormedSpace.exp (((yoshidaX + yoshidaY) * h / 2) • a) *
      NormedSpace.exp ((yoshidaX * h / 2) • b) *
      NormedSpace.exp ((yoshidaX * h) • c) *
      NormedSpace.exp ((yoshidaX * h / 2) • b) *
      NormedSpace.exp ((yoshidaX * h / 2) • a) := by
  have hm1 : NormedSpace.exp ((yoshidaX * h / 2) • a) *
      NormedSpace.exp ((yoshidaY * h / 2) • a) =
      NormedSpace.exp (((yoshidaX + yoshidaY) * h / 2) • a) := by
    rw [exp_smul_mul_exp_smul]; congr 2; ring
  have hm2 : NormedSpace.exp ((yoshidaY * h / 2) • a) *
      NormedSpace.exp ((yoshidaX * h / 2) • a) =
      NormedSpace.exp (((yoshidaX + yoshidaY) * h / 2) • a) := by
    rw [exp_smul_mul_exp_smul]; congr 2; ring
  rw [yoshidaThreeStep_def, strangThreeStep_def, strangThreeStep_def]
  simp only [mul_assoc]
  rw [← mul_assoc (NormedSpace.exp ((yoshidaX * h / 2) • a))
    (NormedSpace.exp ((yoshidaY * h / 2) • a)), hm1]
  rw [← mul_assoc (NormedSpace.exp ((yoshidaY * h / 2) • a))
    (NormedSpace.exp ((yoshidaX * h / 2) • a)), hm2]

private lemma exp_neg_smul_mul (x : B) (r : ℝ) :
    NormedSpace.exp ((-r) • x) * NormedSpace.exp (r • x) = 1 := by
  rw [exp_smul_mul_exp_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

/-- Exact time-reversibility of `strangThreeStep` (left inverse):
`strangThreeStep a b c (-h) * strangThreeStep a b c h = 1`. -/
theorem strangThreeStep_neg_mul (a b c : B) (h : ℝ) :
    strangThreeStep a b c (-h) * strangThreeStep a b c h = 1 := by
  rw [strangThreeStep_def, strangThreeStep_def, neg_div]; simp only [mul_assoc]
  rw [← mul_assoc (NormedSpace.exp ((-(h / 2)) • a)) (NormedSpace.exp ((h / 2) • a)),
    exp_neg_smul_mul, one_mul,
    ← mul_assoc (NormedSpace.exp ((-(h / 2)) • b)) (NormedSpace.exp ((h / 2) • b)),
    exp_neg_smul_mul, one_mul,
    ← mul_assoc (NormedSpace.exp ((-h) • c)) (NormedSpace.exp (h • c)),
    exp_neg_smul_mul, one_mul,
    ← mul_assoc (NormedSpace.exp ((-(h / 2)) • b)) (NormedSpace.exp ((h / 2) • b)),
    exp_neg_smul_mul, one_mul]
  exact exp_neg_smul_mul a (h / 2)

/-- Exact time-reversibility of `strangThreeStep` (right inverse):
`strangThreeStep a b c h * strangThreeStep a b c (-h) = 1`. -/
theorem strangThreeStep_mul_neg (a b c : B) (h : ℝ) :
    strangThreeStep a b c h * strangThreeStep a b c (-h) = 1 := by
  simpa using strangThreeStep_neg_mul a b c (-h)

/-- Exact time-reversibility of `yoshidaThreeStep` (left inverse):
`yoshidaThreeStep a b c (-h) * yoshidaThreeStep a b c h = 1`. -/
theorem yoshidaThreeStep_neg_mul (a b c : B) (h : ℝ) :
    yoshidaThreeStep a b c (-h) * yoshidaThreeStep a b c h = 1 := by
  rw [yoshidaThreeStep_def, yoshidaThreeStep_def, mul_neg, mul_neg]; simp only [mul_assoc]
  rw [← mul_assoc (strangThreeStep a b c (-(yoshidaX * h)))
    (strangThreeStep a b c (yoshidaX * h)), strangThreeStep_neg_mul, one_mul,
    ← mul_assoc (strangThreeStep a b c (-(yoshidaY * h)))
    (strangThreeStep a b c (yoshidaY * h)), strangThreeStep_neg_mul, one_mul]
  exact strangThreeStep_neg_mul a b c (yoshidaX * h)

/-- Exact time-reversibility of `yoshidaThreeStep` (right inverse):
`yoshidaThreeStep a b c h * yoshidaThreeStep a b c (-h) = 1`. -/
theorem yoshidaThreeStep_mul_neg (a b c : B) (h : ℝ) :
    yoshidaThreeStep a b c h * yoshidaThreeStep a b c (-h) = 1 := by
  simpa using yoshidaThreeStep_neg_mul a b c (-h)

section UnitarySplitting

variable [StarRing B] [ContinuousStar B]

/-- `trotterThreeStep` preserves unitarity for skew-adjoint generators `a, b, c`. -/
theorem trotterThreeStep_mem_unitary {a b c : B} (ha : star a = -a) (hb : star b = -b)
    (hc : star c = -c) (h : ℝ) : trotterThreeStep a b c h ∈ unitary B := by
  rw [trotterThreeStep_def]
  exact (unitary B).mul_mem ((unitary B).mul_mem (exp_smul_mem_unitary_of_skew ha h)
    (exp_smul_mem_unitary_of_skew hb h)) (exp_smul_mem_unitary_of_skew hc h)

/-- `strangThreeStep` preserves unitarity for skew-adjoint generators `a, b, c`. -/
theorem strangThreeStep_mem_unitary {a b c : B} (ha : star a = -a) (hb : star b = -b)
    (hc : star c = -c) (h : ℝ) : strangThreeStep a b c h ∈ unitary B := by
  rw [strangThreeStep_def]
  exact (unitary B).mul_mem ((unitary B).mul_mem ((unitary B).mul_mem
    ((unitary B).mul_mem (exp_smul_mem_unitary_of_skew ha (h / 2))
      (exp_smul_mem_unitary_of_skew hb (h / 2)))
    (exp_smul_mem_unitary_of_skew hc h)) (exp_smul_mem_unitary_of_skew hb (h / 2)))
    (exp_smul_mem_unitary_of_skew ha (h / 2))

/-- `yoshidaThreeStep` preserves unitarity for skew-adjoint generators `a, b, c`. -/
theorem yoshidaThreeStep_mem_unitary {a b c : B} (ha : star a = -a) (hb : star b = -b)
    (hc : star c = -c) (h : ℝ) : yoshidaThreeStep a b c h ∈ unitary B := by
  rw [yoshidaThreeStep_def]
  exact (unitary B).mul_mem ((unitary B).mul_mem
    (strangThreeStep_mem_unitary ha hb hc (yoshidaX * h))
    (strangThreeStep_mem_unitary ha hb hc (yoshidaY * h)))
    (strangThreeStep_mem_unitary ha hb hc (yoshidaX * h))

end UnitarySplitting

end CompleteSplitting

end SplittingDefs

/-! ### 3. Exponential Taylor Remainder and Sharp Local Error Bounds -/

section SeriesTools

private lemma summable_pow_div_factorial (r : ℝ) :
    Summable (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) r)

private lemma tsum_pow_div_factorial (r : ℝ) :
    (∑' n : ℕ, r ^ n / (n.factorial : ℝ)) = Real.exp r := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]; dsimp only
  congr 1; ext n; rw [smul_eq_mul, div_eq_inv_mul]

private lemma sum_antidiagonal_pow_div_factorial (r s : ℝ) (n : ℕ) :
    ∑ kl ∈ Finset.antidiagonal n, (r ^ kl.1 / (kl.1.factorial : ℝ)) *
      (s ^ kl.2 / (kl.2.factorial : ℝ)) = (r + s) ^ n / (n.factorial : ℝ) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (r ^ i / (i.factorial : ℝ)) * (s ^ j / (j.factorial : ℝ))),
    add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hk)
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2, hn]; rw [← hchoose]; ring

private lemma exp_three_lt_25 : Real.exp 3 < 25 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  exact (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)

private lemma exp_fourteen_lt : Real.exp 14 < 1250000 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h14 : Real.exp 14 = (Real.exp 1) ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h14]
  exact (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)

private def expCoeff {B : Type*} [Ring B] [Module ℝ B] (x : B) (k : ℕ) : B :=
  (k.factorial : ℝ)⁻¹ • x ^ k

private def cauchyProd {B : Type*} [NonUnitalNonAssocSemiring B] (f g : ℕ → B) (n : ℕ) : B :=
  ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2

private def scaleSeq {B : Type*} [SMul ℝ B] (α : ℝ) (f : ℕ → B) (n : ℕ) : B := α ^ n • f n

private def IsExpBounded {B : Type*} [NormedRing B] (R : ℝ) (f : ℕ → B) : Prop :=
  f 0 = 1 ∧ ∀ n, 1 ≤ n → ‖f n‖ ≤ R ^ n / (n.factorial : ℝ)

private lemma expCoeff_zero {B : Type*} [Ring B] [Module ℝ B] (x : B) : expCoeff x 0 = 1 := by
  simp [expCoeff]

private lemma expCoeff_one {B : Type*} [Ring B] [Module ℝ B] (x : B) : expCoeff x 1 = x := by
  simp [expCoeff]

private lemma expCoeff_two {B : Type*} [Ring B] [Module ℝ B] (x : B) :
    expCoeff x 2 = (2 : ℝ)⁻¹ • x ^ 2 := by simp [expCoeff]

private lemma expCoeff_three {B : Type*} [Ring B] [Module ℝ B] (x : B) :
    expCoeff x 3 = (6 : ℝ)⁻¹ • x ^ 3 := by simp [expCoeff, Nat.factorial]

private lemma expCoeff_four {B : Type*} [Ring B] [Module ℝ B] (x : B) :
    expCoeff x 4 = (24 : ℝ)⁻¹ • x ^ 4 := by simp [expCoeff, Nat.factorial]

private lemma cauchyProd_zero {B : Type*} [Semiring B] {f g : ℕ → B} (hf : f 0 = 1)
    (hg : g 0 = 1) : cauchyProd f g 0 = 1 := by simp [cauchyProd, hf, hg]

private lemma cauchyProd_one {B : Type*} [Semiring B] {f g : ℕ → B} (hf : f 0 = 1)
    (hg : g 0 = 1) : cauchyProd f g 1 = g 1 + f 1 := by
  simp [cauchyProd, Finset.Nat.antidiagonal_succ, hf, hg]

private lemma cauchyProd_two {B : Type*} [Semiring B] {f g : ℕ → B} (hf : f 0 = 1)
    (hg : g 0 = 1) : cauchyProd f g 2 = g 2 + f 1 * g 1 + f 2 := by
  simp [cauchyProd, Finset.Nat.antidiagonal_succ, hf, hg, add_assoc]

private lemma cauchyProd_three {B : Type*} [Semiring B] {f g : ℕ → B} (hf : f 0 = 1)
    (hg : g 0 = 1) : cauchyProd f g 3 = g 3 + f 1 * g 2 + f 2 * g 1 + f 3 := by
  simp [cauchyProd, Finset.Nat.antidiagonal_succ, hf, hg, add_assoc]

private lemma cauchyProd_four {B : Type*} [Semiring B] {f g : ℕ → B} (hf : f 0 = 1)
    (hg : g 0 = 1) : cauchyProd f g 4 = g 4 + f 1 * g 3 + f 2 * g 2 + f 3 * g 1 + f 4 := by
  simp [cauchyProd, Finset.Nat.antidiagonal_succ, hf, hg, add_assoc]

private lemma isExpBounded_expCoeff {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {x : B} {R : ℝ} (hx : ‖x‖ ≤ R) : IsExpBounded R (expCoeff x) :=
  ⟨expCoeff_zero x, fun n hn ↦ by
    rw [expCoeff, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    gcongr
    exact (norm_pow_le' x hn).trans (pow_le_pow_left₀ (norm_nonneg x) hx n)⟩

private lemma IsExpBounded.mono {B : Type*} [NormedRing B] {r s : ℝ} {f : ℕ → B}
    (hr : 0 ≤ r) (hrs : r ≤ s) (hf : IsExpBounded r f) : IsExpBounded s f :=
  ⟨hf.1, fun n hn ↦ (hf.2 n hn).trans (by gcongr)⟩

private lemma IsExpBounded.scale {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {R : ℝ} {f : ℕ → B} (α : ℝ) (hf : IsExpBounded R f) :
    IsExpBounded (|α| * R) (scaleSeq α f) :=
  ⟨by simp [scaleSeq, hf.1], fun n hn ↦ by
    rw [scaleSeq, norm_smul, Real.norm_eq_abs, abs_pow, mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hf.2 n hn) (by positivity)⟩

private lemma IsExpBounded.mul {B : Type*} [NormedRing B] {r s : ℝ} {f g : ℕ → B}
    (hr : 0 ≤ r) (hf : IsExpBounded r f) (hg : IsExpBounded s g) :
    IsExpBounded (r + s) (cauchyProd f g) := by
  refine ⟨cauchyProd_zero hf.1 hg.1, fun n hn ↦ ?_⟩
  rw [cauchyProd, ← sum_antidiagonal_pow_div_factorial r s n]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl hkl ↦ ?_)
  have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
  rcases Nat.eq_zero_or_pos kl.1 with h1 | h1
  · rw [h1, hf.1, one_mul, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact hg.2 kl.2 (by omega)
  · rcases Nat.eq_zero_or_pos kl.2 with h2 | h2
    · rw [h2, hg.1, mul_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact hf.2 kl.1 h1
    · exact (norm_mul_le _ _).trans
        (mul_le_mul (hf.2 kl.1 h1) (hg.2 kl.2 h2) (norm_nonneg _) (by positivity))

private lemma IsExpBounded.summable_norm {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {R : ℝ} {f : ℕ → B} (hf : IsExpBounded R f) (h : ℝ) :
    Summable (fun n : ℕ ↦ ‖h ^ n • f n‖) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_nat_add_iff 1).mpr (summable_pow_div_factorial (R * |h|)))
  rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_pow, mul_comm (R ^ _), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 (m + 1) (Nat.succ_pos m)) (by positivity)

private lemma IsExpBounded.tsum_mul {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {r s : ℝ} {f g : ℕ → B}
    (hf : IsExpBounded r f) (hg : IsExpBounded s g) (h : ℝ) :
    (∑' n : ℕ, h ^ n • f n) * (∑' n : ℕ, h ^ n • g n) =
      ∑' n : ℕ, h ^ n • cauchyProd f g n := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (hf.summable_norm h) (hg.summable_norm h)]
  congr 1; ext n
  rw [cauchyProd, Finset.smul_sum]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hkl]

private lemma tsum_scaleSeq {B : Type*} [AddCommMonoid B] [Module ℝ B] [TopologicalSpace B]
    (α : ℝ) (f : ℕ → B) (h : ℝ) :
    (∑' n : ℕ, (α * h) ^ n • f n) = ∑' n : ℕ, h ^ n • scaleSeq α f n := by
  congr 1; ext n; rw [scaleSeq, mul_pow, mul_comm (α ^ n), mul_smul]

private lemma exp_smul_eq_tsum {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (x : B) (h : ℝ) : NormedSpace.exp (h • x) = ∑' n : ℕ, h ^ n • expCoeff x n := by
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  congr 1; ext n; rw [expCoeff, smul_pow, smul_comm]

private lemma IsExpBounded.norm_tsum_sub_sum_le {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {R : ℝ} {c : ℕ → B} (hR : 0 ≤ R) (hc : IsExpBounded R c)
    {N : ℕ} (hN : 0 < N) (h : ℝ) :
    ‖(∑' n : ℕ, h ^ n • c n) - ∑ k ∈ Finset.range N, h ^ k • c k‖ ≤
      (R * |h|) ^ N / (N.factorial : ℝ) * Real.exp (R * |h|) := by
  have hnsum := hc.summable_norm h
  rw [← hnsum.of_norm.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have htail : Summable (fun m : ℕ ↦ ‖h ^ (m + N) • c (m + N)‖) :=
    (summable_nat_add_iff N).mpr hnsum
  have hrhs : Summable (fun m : ℕ ↦ ((R * |h|) ^ N / (N.factorial : ℝ)) *
      ((R * |h|) ^ m / (m.factorial : ℝ))) := (summable_pow_div_factorial (R * |h|)).mul_left _
  calc ‖∑' m : ℕ, h ^ (m + N) • c (m + N)‖
      ≤ ∑' m : ℕ, ‖h ^ (m + N) • c (m + N)‖ := norm_tsum_le_tsum_norm htail
    _ ≤ ∑' m : ℕ, ((R * |h|) ^ N / (N.factorial : ℝ)) * ((R * |h|) ^ m / (m.factorial : ℝ)) := by
        refine htail.tsum_le_tsum (fun m ↦ ?_) hrhs
        have hfac : (N.factorial : ℝ) * (m.factorial : ℝ) ≤ ((m + N).factorial : ℝ) := by
          have hdvd := Nat.factorial_mul_factorial_dvd_factorial_add m N
          exact_mod_cast (mul_comm N.factorial m.factorial).le.trans
            (Nat.le_of_dvd (Nat.factorial_pos _) hdvd)
        have hfp : (0 : ℝ) < (N.factorial : ℝ) * (m.factorial : ℝ) := by positivity
        calc ‖h ^ (m + N) • c (m + N)‖
            = |h| ^ (m + N) * ‖c (m + N)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_pow]
          _ ≤ |h| ^ (m + N) * (R ^ (m + N) / ((m + N).factorial : ℝ)) := by
              gcongr; exact hc.2 (m + N) (by omega)
          _ = (R * |h|) ^ (m + N) / ((m + N).factorial : ℝ) := by
              rw [mul_pow, mul_comm (R ^ _), mul_div_assoc]
          _ ≤ (R * |h|) ^ (m + N) / ((N.factorial : ℝ) * (m.factorial : ℝ)) := by gcongr
          _ = ((R * |h|) ^ N / (N.factorial : ℝ)) * ((R * |h|) ^ m / (m.factorial : ℝ)) := by
              rw [pow_add, mul_comm ((R * |h|) ^ m), div_mul_div_comm]
    _ = (R * |h|) ^ N / (N.factorial : ℝ) * Real.exp (R * |h|) := by
        rw [tsum_mul_left, tsum_pow_div_factorial]

private lemma IsExpBounded.norm_tsum_sub_sum_le_exp_pow {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {R₀ M : ℝ} {c : ℕ → B} (hR₀ : 0 ≤ R₀) (hM : 0 ≤ M)
    (hc : IsExpBounded (R₀ * M) c) {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : M * |h| ≤ 1) :
    ‖(∑' n : ℕ, h ^ n • c n) - ∑ k ∈ Finset.range N, h ^ k • c k‖ ≤
      Real.exp R₀ * (M * |h|) ^ N := by
  have hnsum := hc.summable_norm h
  rw [← hnsum.of_norm.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have htail : Summable (fun m : ℕ ↦ ‖h ^ (m + N) • c (m + N)‖) :=
    (summable_nat_add_iff N).mpr hnsum
  have hrexp : Summable (fun m : ℕ ↦ R₀ ^ (m + N) / ((m + N).factorial : ℝ)) :=
    (summable_nat_add_iff N).mpr (summable_pow_div_factorial R₀)
  calc ‖∑' m : ℕ, h ^ (m + N) • c (m + N)‖
      ≤ ∑' m : ℕ, ‖h ^ (m + N) • c (m + N)‖ := norm_tsum_le_tsum_norm htail
    _ ≤ ∑' m : ℕ, (R₀ ^ (m + N) / ((m + N).factorial : ℝ)) * (M * |h|) ^ N := by
        refine htail.tsum_le_tsum (fun m ↦ ?_) (hrexp.mul_right _)
        have hpow : (M * |h|) ^ m ≤ 1 := pow_le_one₀ (by positivity) hh
        calc ‖h ^ (m + N) • c (m + N)‖
            = |h| ^ (m + N) * ‖c (m + N)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_pow]
          _ ≤ |h| ^ (m + N) * ((R₀ * M) ^ (m + N) / ((m + N).factorial : ℝ)) := by
              gcongr; exact hc.2 (m + N) (by omega)
          _ = (R₀ ^ (m + N) / ((m + N).factorial : ℝ)) * ((M * |h|) ^ m * (M * |h|) ^ N) := by
              rw [mul_pow, mul_pow, pow_add]; ring
          _ ≤ (R₀ ^ (m + N) / ((m + N).factorial : ℝ)) * (1 * (M * |h|) ^ N) := by gcongr
          _ = (R₀ ^ (m + N) / ((m + N).factorial : ℝ)) * (M * |h|) ^ N := by rw [one_mul]
    _ = (∑' m : ℕ, R₀ ^ (m + N) / ((m + N).factorial : ℝ)) * (M * |h|) ^ N := tsum_mul_right
    _ ≤ Real.exp R₀ * (M * |h|) ^ N := by
        gcongr
        have htot := (summable_pow_div_factorial R₀).sum_add_tsum_nat_add N
        have hpart : 0 ≤ ∑ k ∈ Finset.range N, R₀ ^ k / (k.factorial : ℝ) :=
          Finset.sum_nonneg fun k _ ↦ by positivity
        rw [tsum_pow_div_factorial] at htot; linarith

private lemma norm_add_three_le {B : Type*} [NormedRing B] {a b c : B} {M : ℝ} (ha : ‖a‖ ≤ M)
    (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) : ‖a + b + c‖ ≤ 3 * M := by
  calc ‖a + b + c‖ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
    _ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by gcongr; exact norm_add_le a b
    _ ≤ 3 * M := by linarith

private def trotterSeq {B : Type*} [Ring B] [Module ℝ B] (a b c : B) : ℕ → B :=
  cauchyProd (cauchyProd (expCoeff a) (expCoeff b)) (expCoeff c)

private lemma isExpBounded_trotterSeq {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {a b c : B} {M : ℝ} (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) :
    IsExpBounded (3 * M) (trotterSeq a b c) := by
  have h := ((isExpBounded_expCoeff ha).mul hM (isExpBounded_expCoeff hb)).mul
    (by positivity) (isExpBounded_expCoeff hc)
  have h3 : M + M + M = 3 * M := by ring
  simpa only [trotterSeq, h3] using h

private lemma trotterSeq_zero {B : Type*} [Ring B] [Module ℝ B] (a b c : B) :
    trotterSeq a b c 0 = 1 :=
  cauchyProd_zero (cauchyProd_zero (expCoeff_zero a) (expCoeff_zero b)) (expCoeff_zero c)

private lemma trotterSeq_one {B : Type*} [Ring B] [Module ℝ B] (a b c : B) :
    trotterSeq a b c 1 = a + b + c := by
  rw [trotterSeq, cauchyProd_one (cauchyProd_zero (expCoeff_zero a) (expCoeff_zero b))
    (expCoeff_zero c), cauchyProd_one (expCoeff_zero a) (expCoeff_zero b),
    expCoeff_one, expCoeff_one, expCoeff_one]; abel

private lemma trotterSeq_two {B : Type*} [Ring B] [Module ℝ B] (a b c : B) :
    trotterSeq a b c 2 =
      (2 : ℝ)⁻¹ • a ^ 2 + (2 : ℝ)⁻¹ • b ^ 2 + (2 : ℝ)⁻¹ • c ^ 2 + a * b + a * c + b * c := by
  rw [trotterSeq, cauchyProd_two (cauchyProd_zero (expCoeff_zero a) (expCoeff_zero b))
    (expCoeff_zero c), cauchyProd_one (expCoeff_zero a) (expCoeff_zero b),
    cauchyProd_two (expCoeff_zero a) (expCoeff_zero b),
    expCoeff_one, expCoeff_one, expCoeff_one, expCoeff_two, expCoeff_two, expCoeff_two, add_mul]
  abel

private def strangSeq {B : Type*} [Ring B] [Module ℝ B] (a b c : B) : ℕ → B :=
  cauchyProd (cauchyProd (cauchyProd (cauchyProd (expCoeff ((1 / 2 : ℝ) • a))
    (expCoeff ((1 / 2 : ℝ) • b))) (expCoeff c)) (expCoeff ((1 / 2 : ℝ) • b)))
    (expCoeff ((1 / 2 : ℝ) • a))

private lemma isExpBounded_strangSeq {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {a b c : B} {M : ℝ} (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) :
    IsExpBounded (3 * M) (strangSeq a b c) := by
  have ha2 : IsExpBounded (M / 2) (expCoeff ((1 / 2 : ℝ) • a)) :=
    isExpBounded_expCoeff (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)
  have hb2 : IsExpBounded (M / 2) (expCoeff ((1 / 2 : ℝ) • b)) :=
    isExpBounded_expCoeff (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)
  have h := (((ha2.mul (by positivity) hb2).mul (by positivity) (isExpBounded_expCoeff hc)).mul
    (by positivity) hb2).mul (by positivity) ha2
  have h3 : M / 2 + M / 2 + M + M / 2 + M / 2 = 3 * M := by ring
  simpa only [strangSeq, h3] using h

private lemma strangSeq_zero {B : Type*} [Ring B] [Module ℝ B] (a b c : B) :
    strangSeq a b c 0 = 1 :=
  cauchyProd_zero
    (cauchyProd_zero
      (cauchyProd_zero (cauchyProd_zero (expCoeff_zero _) (expCoeff_zero _)) (expCoeff_zero _))
      (expCoeff_zero _))
    (expCoeff_zero _)

private lemma strangSeq_one {B : Type*} [Ring B] [Module ℝ B] (a b c : B) :
    strangSeq a b c 1 = a + b + c := by
  have h01 := cauchyProd_zero (expCoeff_zero ((1 / 2 : ℝ) • a)) (expCoeff_zero ((1 / 2 : ℝ) • b))
  have h02 := cauchyProd_zero h01 (expCoeff_zero c)
  have h03 := cauchyProd_zero h02 (expCoeff_zero ((1 / 2 : ℝ) • b))
  rw [strangSeq, cauchyProd_one h03 (expCoeff_zero _), cauchyProd_one h02 (expCoeff_zero _),
    cauchyProd_one h01 (expCoeff_zero _), cauchyProd_one (expCoeff_zero _) (expCoeff_zero _)]
  simp only [expCoeff_one]; module

private lemma strangSeq_two {B : Type*} [Ring B] [Algebra ℝ B] (a b c : B) :
    strangSeq a b c 2 = (2 : ℝ)⁻¹ • (a + b + c) ^ 2 := by
  have h01 := cauchyProd_zero (expCoeff_zero ((1 / 2 : ℝ) • a)) (expCoeff_zero ((1 / 2 : ℝ) • b))
  have h02 := cauchyProd_zero h01 (expCoeff_zero c)
  have h03 := cauchyProd_zero h02 (expCoeff_zero ((1 / 2 : ℝ) • b))
  rw [strangSeq, cauchyProd_two h03 (expCoeff_zero _), cauchyProd_one h02 (expCoeff_zero _),
    cauchyProd_two h02 (expCoeff_zero _), cauchyProd_one h01 (expCoeff_zero _),
    cauchyProd_two h01 (expCoeff_zero _), cauchyProd_one (expCoeff_zero _) (expCoeff_zero _),
    cauchyProd_two (expCoeff_zero _) (expCoeff_zero _)]
  simp only [expCoeff_one, expCoeff_two, sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_smul]; module

private def yoshidaSeq {B : Type*} [Ring B] [Module ℝ B] (a b c : B) : ℕ → B :=
  cauchyProd (cauchyProd (scaleSeq yoshidaX (strangSeq a b c))
    (scaleSeq yoshidaY (strangSeq a b c))) (scaleSeq yoshidaX (strangSeq a b c))

private lemma isExpBounded_yoshidaSeq {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {a b c : B} {M : ℝ} (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) :
    IsExpBounded (14 * M) (yoshidaSeq a b c) := by
  have hs := isExpBounded_strangSeq hM ha hb hc
  have htot := ((hs.scale yoshidaX).mul (by positivity) (hs.scale yoshidaY)).mul
    (by positivity) (hs.scale yoshidaX)
  refine htot.mono (by positivity) ?_
  rw [abs_of_pos yoshidaX_pos, abs_of_neg yoshidaY_neg, yoshidaY_def]
  nlinarith [yoshidaX_lt]

end SeriesTools

section LocalErrorBounds

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- **Banach-algebra exponential Taylor remainder bound.** For any `x` in a real Banach algebra `B`
and any positive truncation order `N > 0`,
`‖NormedSpace.exp x - ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • x ^ k‖ ≤
  ‖x‖ ^ N / (N.factorial : ℝ) * Real.exp ‖x‖`. -/
theorem norm_exp_sub_sum_le (x : B) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp x - ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • x ^ k‖ ≤
      ‖x‖ ^ N / (N.factorial : ℝ) * Real.exp ‖x‖ := by
  have h := (isExpBounded_expCoeff (x := x) le_rfl).norm_tsum_sub_sum_le (norm_nonneg x) hN 1
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  simpa only [one_pow, one_smul, abs_one, mul_one, expCoeff] using h

private lemma norm_exp_sub_tsum_le {a b c : B} {seq : ℕ → B} {M R₀ C : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hR₀ : 0 ≤ R₀) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M)
    (hseq : IsExpBounded (R₀ * M) seq) (hN : 0 < N)
    (hmatch : ∀ k ∈ Finset.range N, seq k = expCoeff (a + b + c) k)
    (hC : Real.exp 3 + Real.exp R₀ ≤ C) {h : ℝ} (hh : M * |h| ≤ 1) :
    ‖NormedSpace.exp (h • (a + b + c)) - ∑' n : ℕ, h ^ n • seq n‖ ≤ C * (M * |h|) ^ N := by
  have hpoly : ∑ k ∈ Finset.range N, h ^ k • expCoeff (a + b + c) k =
      ∑ k ∈ Finset.range N, h ^ k • seq k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hmatch k hk]
  rw [exp_smul_eq_tsum]
  have hdiff : (∑' n : ℕ, h ^ n • expCoeff (a + b + c) n) - (∑' n : ℕ, h ^ n • seq n) =
      ((∑' n : ℕ, h ^ n • expCoeff (a + b + c) n) -
        ∑ k ∈ Finset.range N, h ^ k • expCoeff (a + b + c) k) -
      ((∑' n : ℕ, h ^ n • seq n) - ∑ k ∈ Finset.range N, h ^ k • seq k) := by
    rw [hpoly]; abel
  rw [hdiff]
  have he := (isExpBounded_expCoeff (norm_add_three_le ha hb hc)).norm_tsum_sub_sum_le_exp_pow
    (by norm_num) hM hN hh
  have hs := hseq.norm_tsum_sub_sum_le_exp_pow hR₀ hM hN hh
  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ Real.exp 3 * (M * |h|) ^ N + Real.exp R₀ * (M * |h|) ^ N := add_le_add he hs
    _ = (Real.exp 3 + Real.exp R₀) * (M * |h|) ^ N := by ring
    _ ≤ C * (M * |h|) ^ N := by gcongr

private lemma trotterThreeStep_eq_tsum (a b c : B) (h : ℝ) :
    trotterThreeStep a b c h = ∑' n : ℕ, h ^ n • trotterSeq a b c n := by
  have ha := isExpBounded_expCoeff (x := a) le_rfl
  have hb := isExpBounded_expCoeff (x := b) le_rfl
  have hc := isExpBounded_expCoeff (x := c) le_rfl
  rw [trotterThreeStep_def, exp_smul_eq_tsum, exp_smul_eq_tsum, exp_smul_eq_tsum,
    ha.tsum_mul hb, (ha.mul (norm_nonneg a) hb).tsum_mul hc, trotterSeq]

/-- **First-order local error bound for three-operator Lie–Trotter splitting.** Whenever
`‖a‖, ‖b‖, ‖c‖ ≤ M` with `0 ≤ M` and `M * |h| ≤ 1`,
`‖NormedSpace.exp (h • (a + b + c)) - trotterThreeStep a b c h‖ ≤ 50 * (M * |h|) ^ 2`. -/
theorem norm_exp_sub_trotterThreeStep_le {a b c : B} {M : ℝ} (hM : 0 ≤ M)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) {h : ℝ} (hh : M * |h| ≤ 1) :
    ‖NormedSpace.exp (h • (a + b + c)) - trotterThreeStep a b c h‖ ≤ 50 * (M * |h|) ^ 2 := by
  rw [trotterThreeStep_eq_tsum]
  refine norm_exp_sub_tsum_le hM (by norm_num) ha hb hc (isExpBounded_trotterSeq hM ha hb hc)
    (by decide) (fun k hk ↦ ?_) (by linarith [exp_three_lt_25]) hh
  rw [Finset.mem_range] at hk
  interval_cases k
  · rw [trotterSeq_zero, expCoeff_zero]
  · rw [trotterSeq_one, expCoeff_one]

private lemma strangThreeStep_eq_tsum (a b c : B) (h : ℝ) :
    strangThreeStep a b c h = ∑' n : ℕ, h ^ n • strangSeq a b c n := by
  set a2 : B := (1 / 2 : ℝ) • a; set b2 : B := (1 / 2 : ℝ) • b
  have ha2 : (h / 2) • a = h • a2 := by rw [smul_smul]; ring_nf
  have hb2 : (h / 2) • b = h • b2 := by rw [smul_smul]; ring_nf
  have ha := isExpBounded_expCoeff (x := a2) le_rfl
  have hb := isExpBounded_expCoeff (x := b2) le_rfl
  have hc := isExpBounded_expCoeff (x := c) le_rfl
  have h1 := ha.mul (norm_nonneg _) hb
  have h2 := h1.mul (by positivity) hc
  have h3 := h2.mul (by positivity) hb
  rw [strangThreeStep_def, ha2, hb2, strangSeq]
  simp only [exp_smul_eq_tsum]
  rw [ha.tsum_mul hb, h1.tsum_mul hc, h2.tsum_mul hb, h3.tsum_mul ha]

/-- **Second-order local error bound for three-operator symmetric Strang–Marchuk splitting.**
Whenever `‖a‖, ‖b‖, ‖c‖ ≤ M` with `0 ≤ M` and `M * |h| ≤ 1`,
`‖NormedSpace.exp (h • (a + b + c)) - strangThreeStep a b c h‖ ≤ 50 * (M * |h|) ^ 3`. -/
theorem norm_exp_sub_strangThreeStep_le {a b c : B} {M : ℝ} (hM : 0 ≤ M)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) {h : ℝ} (hh : M * |h| ≤ 1) :
    ‖NormedSpace.exp (h • (a + b + c)) - strangThreeStep a b c h‖ ≤ 50 * (M * |h|) ^ 3 := by
  rw [strangThreeStep_eq_tsum]
  refine norm_exp_sub_tsum_le hM (by norm_num) ha hb hc (isExpBounded_strangSeq hM ha hb hc)
    (by decide) (fun k hk ↦ ?_) (by linarith [exp_three_lt_25]) hh
  rw [Finset.mem_range] at hk
  interval_cases k
  · rw [strangSeq_zero, expCoeff_zero]
  · rw [strangSeq_one, expCoeff_one]
  · rw [strangSeq_two, expCoeff_two]

/-! #### Fourth-Order Cancellation via Time-Reversibility for Yoshida Splitting -/

private lemma strangSeq_four_eq (a b c : B) :
    strangSeq a b c 4 =
      (2 : ℝ)⁻¹ • ((a + b + c) * strangSeq a b c 3 + strangSeq a b c 3 * (a + b + c)) -
        (8 : ℝ)⁻¹ • (a + b + c) ^ 4 := by
  set D : B := a + b + c
  set s : ℕ → B := strangSeq a b c
  set M : ℝ := max (max ‖a‖ ‖b‖) ‖c‖
  have hM : 0 ≤ M := le_trans (norm_nonneg a) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hs : IsExpBounded (3 * M) s :=
    isExpBounded_strangSeq hM (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hsm : IsExpBounded (3 * M) (scaleSeq (-1) s) := by
    simpa only [abs_neg, abs_one, one_mul] using hs.scale (-1)
  have hp : IsExpBounded (6 * M) (cauchyProd (scaleSeq (-1) s) s) := by
    have := hsm.mul (by positivity) hs
    have h6 : 3 * M + 3 * M = 6 * M := by ring
    simpa only [h6] using this
  have hp_one : ∀ h : ℝ, (∑' n : ℕ, h ^ n • cauchyProd (scaleSeq (-1) s) s n) = 1 := fun h ↦ by
    have hmul := strangThreeStep_neg_mul a b c h
    rw [strangThreeStep_eq_tsum, strangThreeStep_eq_tsum] at hmul
    have hneg : (∑' n : ℕ, (-h) ^ n • s n) = ∑' n : ℕ, h ^ n • scaleSeq (-1) s n := by
      simpa only [neg_one_mul] using tsum_scaleSeq (-1) s h
    rwa [hneg, hsm.tsum_mul hs h] at hmul
  have hp0 : cauchyProd (scaleSeq (-1) s) s 0 = 1 := hp.1
  have hp1 : cauchyProd (scaleSeq (-1) s) s 1 = 0 := by
    rw [cauchyProd_one hsm.1 hs.1]; simp [scaleSeq]
  have hp2 : cauchyProd (scaleSeq (-1) s) s 2 = 0 := by
    rw [cauchyProd_two hsm.1 hs.1]
    simp only [scaleSeq, s, strangSeq_one, strangSeq_two, pow_one, one_smul, neg_smul, neg_mul, sq]
    module
  have hp3 : cauchyProd (scaleSeq (-1) s) s 3 = 0 := by
    rw [cauchyProd_three hsm.1 hs.1]
    have hD3 : D * D ^ 2 = D ^ 2 * D := by rw [← pow_succ', ← pow_succ]
    simp only [scaleSeq, s, strangSeq_one, strangSeq_two, neg_one_pow_eq_pow_mod_two,
      Nat.reduceMod, pow_one, pow_zero, one_smul, neg_smul, smul_mul_assoc, mul_smul_comm,
      neg_mul, D, hD3]; module
  have hp4_zero : cauchyProd (scaleSeq (-1) s) s 4 = 0 := by
    by_contra hne
    have hpos : 0 < ‖cauchyProd (scaleSeq (-1) s) s 4‖ := norm_pos_iff.mpr hne
    set C : ℝ := (6 * M) ^ 5 / (Nat.factorial 5 : ℝ) * Real.exp (6 * M)
    set h : ℝ := min 1 (‖cauchyProd (scaleSeq (-1) s) s 4‖ / (2 * (C + 1)))
    have hC : 0 ≤ C := by positivity
    have hh_pos : 0 < h := lt_min zero_lt_one (by positivity)
    have hh_le1 : h ≤ 1 := min_le_left _ _
    have hsum5 : ∑ k ∈ Finset.range 5, h ^ k • cauchyProd (scaleSeq (-1) s) s k =
        1 + h ^ 4 • cauchyProd (scaleSeq (-1) s) s 4 := by
      simp [Finset.sum_range_succ, hp0, hp1, hp2, hp3]
    have hbnd := hp.norm_tsum_sub_sum_le (by positivity) (by decide : 0 < 5) h
    rw [hp_one h, hsum5, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_pow, abs_of_pos hh_pos] at hbnd
    have h4 : h ^ 4 * ‖cauchyProd (scaleSeq (-1) s) s 4‖ ≤ C * h ^ 5 := by
      calc h ^ 4 * ‖cauchyProd (scaleSeq (-1) s) s 4‖
          ≤ (6 * M * h) ^ 5 / (Nat.factorial 5 : ℝ) * Real.exp (6 * M * h) := hbnd
        _ = ((6 * M) ^ 5 / (Nat.factorial 5 : ℝ) * Real.exp (6 * M * h)) * h ^ 5 := by
            rw [mul_pow]; ring
        _ ≤ C * h ^ 5 := by
            dsimp only [C]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
              (by positivity)
    have hle : ‖cauchyProd (scaleSeq (-1) s) s 4‖ ≤ C * h := by
      have hpow4 : 0 < h ^ 4 := pow_pos hh_pos 4
      nlinarith [show C * h ^ 5 = h ^ 4 * (C * h) by ring]
    have hCh : C * h ≤ C * (‖cauchyProd (scaleSeq (-1) s) s 4‖ / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC
    have hlt : C * (‖cauchyProd (scaleSeq (-1) s) s 4‖ / (2 * (C + 1))) <
        ‖cauchyProd (scaleSeq (-1) s) s 4‖ := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hp4_exp : cauchyProd (scaleSeq (-1) s) s 4 =
      (2 : ℝ) • s 4 - D * s 3 - s 3 * D + (4 : ℝ)⁻¹ • D ^ 4 := by
    rw [cauchyProd_four hsm.1 hs.1]
    have hD4 : D ^ 2 * D ^ 2 = D ^ 4 := by rw [← pow_add]
    simp only [scaleSeq, s, strangSeq_one, strangSeq_two, neg_one_pow_eq_pow_mod_two,
      Nat.reduceMod, pow_one, pow_zero, one_smul, neg_smul, neg_mul, smul_mul_assoc,
      mul_smul_comm, smul_smul, D, hD4]; norm_num; module
  rw [hp4_exp] at hp4_zero
  have h2s4 : (2 : ℝ) • s 4 = D * s 3 + s 3 * D - (4 : ℝ)⁻¹ • D ^ 4 := by
    calc (2 : ℝ) • s 4 = ((2 : ℝ) • s 4 - D * s 3 - s 3 * D + (4 : ℝ)⁻¹ • D ^ 4) +
          (D * s 3 + s 3 * D - (4 : ℝ)⁻¹ • D ^ 4) := by abel
      _ = D * s 3 + s 3 * D - (4 : ℝ)⁻¹ • D ^ 4 := by rw [hp4_zero, zero_add]
  calc s 4 = (2 : ℝ)⁻¹ • ((2 : ℝ) • s 4) := by rw [smul_smul]; norm_num
    _ = (2 : ℝ)⁻¹ • (D * s 3 + s 3 * D) - (8 : ℝ)⁻¹ • D ^ 4 := by
        rw [h2s4, smul_sub, smul_smul]; norm_num

private lemma yoshidaThreeStep_eq_tsum (a b c : B) (h : ℝ) :
    yoshidaThreeStep a b c h = ∑' n : ℕ, h ^ n • yoshidaSeq a b c n := by
  set M : ℝ := max (max ‖a‖ ‖b‖) ‖c‖
  have hM : 0 ≤ M := le_trans (norm_nonneg a) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hs := isExpBounded_strangSeq hM (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hsx := hs.scale yoshidaX
  have hsy := hs.scale yoshidaY
  rw [yoshidaThreeStep_def, strangThreeStep_eq_tsum, strangThreeStep_eq_tsum,
    tsum_scaleSeq, tsum_scaleSeq, hsx.tsum_mul hsy, (hsx.mul (by positivity) hsy).tsum_mul hsx,
    yoshidaSeq]

private lemma yoshidaSeq_eq_expCoeff_lt_five (a b c : B) :
    ∀ k ∈ Finset.range 5, yoshidaSeq a b c k = expCoeff (a + b + c) k := by
  set D : B := a + b + c
  set s : ℕ → B := strangSeq a b c
  set x : ℝ := yoshidaX; set y : ℝ := yoshidaY
  have h1 : 2 * x + y = 1 := two_mul_yoshidaX_add_yoshidaY
  have h3 : 2 * x ^ 3 + y ^ 3 = 0 := two_mul_yoshidaX_cube_add_yoshidaY_cube
  have hs0 : s 0 = 1 := strangSeq_zero a b c
  have hs1 : s 1 = D := strangSeq_one a b c
  have hs2 : s 2 = (2 : ℝ)⁻¹ • D ^ 2 := strangSeq_two a b c
  have hs4 : s 4 = (2 : ℝ)⁻¹ • (D * s 3 + s 3 * D) - (8 : ℝ)⁻¹ • D ^ 4 :=
    strangSeq_four_eq a b c
  have hx0 : scaleSeq x s 0 = 1 := by simp [scaleSeq, hs0]
  have hy0 : scaleSeq y s 0 = 1 := by simp [scaleSeq, hs0]
  have hxy0 : cauchyProd (scaleSeq x s) (scaleSeq y s) 0 = 1 := cauchyProd_zero hx0 hy0
  have hD2 : D * D = D ^ 2 := (sq D).symm
  have hD3l : D * D ^ 2 = D ^ 3 := by rw [← pow_succ']
  have hD3r : D ^ 2 * D = D ^ 3 := by rw [← pow_succ]
  have hD4_22 : D ^ 2 * D ^ 2 = D ^ 4 := by rw [← pow_add]
  have hD4_31 : D ^ 3 * D = D ^ 4 := by rw [← pow_succ]
  have hpow2 : (2 * x + y) ^ 2 = 1 := by rw [h1]; norm_num
  have hpow3 : (2 * x + y) ^ 3 = 1 := by rw [h1]; norm_num
  have hpow4 : (2 * x + y) ^ 4 = 1 := by rw [h1]; norm_num
  have hprod : (2 * x + y) * (2 * x ^ 3 + y ^ 3) = 0 := by rw [h3, mul_zero]
  intro k hk; rw [Finset.mem_range] at hk; interval_cases k
  · rw [yoshidaSeq, cauchyProd_zero hxy0 hx0, expCoeff_zero]
  · rw [yoshidaSeq, cauchyProd_one hxy0 hx0, cauchyProd_one hx0 hy0, expCoeff_one]
    simp only [scaleSeq, hs1, pow_one]
    have hsm : x • D + (y • D + x • D) = (2 * x + y) • D := by module
    rw [hsm, h1, one_smul]
  · rw [yoshidaSeq, cauchyProd_two hxy0 hx0, cauchyProd_one hx0 hy0, cauchyProd_two hx0 hy0,
      expCoeff_two]
    simp only [scaleSeq, hs1, hs2, pow_one, add_mul, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, hD2]
    have : (x ^ 2 * (2 : ℝ)⁻¹ + (y * x + x * x) +
        (y ^ 2 * (2 : ℝ)⁻¹ + x * y + x ^ 2 * (2 : ℝ)⁻¹)) = (2 : ℝ)⁻¹ := by linarith
    calc _ = (x ^ 2 * (2 : ℝ)⁻¹ + (y * x + x * x) +
          (y ^ 2 * (2 : ℝ)⁻¹ + x * y + x ^ 2 * (2 : ℝ)⁻¹)) • D ^ 2 := by module
      _ = (2 : ℝ)⁻¹ • D ^ 2 := by rw [this]
  · rw [yoshidaSeq, cauchyProd_three hxy0 hx0, cauchyProd_one hx0 hy0, cauchyProd_two hx0 hy0,
      cauchyProd_three hx0 hy0, expCoeff_three]
    simp only [scaleSeq, hs1, hs2, pow_one, add_mul, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, hD2, hD3l, hD3r]
    have hcs : x ^ 3 + y ^ 3 + x ^ 3 = 0 := by linarith
    have hcD : x ^ 2 * (2 : ℝ)⁻¹ * y + x ^ 2 * (2 : ℝ)⁻¹ * x +
        x * (y ^ 2 * (2 : ℝ)⁻¹) + x * (y * x) + x * (x ^ 2 * (2 : ℝ)⁻¹) +
        y ^ 2 * (2 : ℝ)⁻¹ * x + y * (x ^ 2 * (2 : ℝ)⁻¹) = (6 : ℝ)⁻¹ := by linarith
    calc _ = (x ^ 3 + y ^ 3 + x ^ 3) • s 3 +
          (x ^ 2 * (2 : ℝ)⁻¹ * y + x ^ 2 * (2 : ℝ)⁻¹ * x + x * (y ^ 2 * (2 : ℝ)⁻¹) +
            x * (y * x) + x * (x ^ 2 * (2 : ℝ)⁻¹) + y ^ 2 * (2 : ℝ)⁻¹ * x +
            y * (x ^ 2 * (2 : ℝ)⁻¹)) • D ^ 3 := by module
      _ = (6 : ℝ)⁻¹ • D ^ 3 := by rw [hcs, hcD, zero_smul, zero_add]
  · rw [yoshidaSeq, cauchyProd_four hxy0 hx0, cauchyProd_one hx0 hy0, cauchyProd_two hx0 hy0,
      cauchyProd_three hx0 hy0, cauchyProd_four hx0 hy0, expCoeff_four]
    simp only [scaleSeq, hs1, hs2, hs4, pow_one, add_mul, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_sub, smul_smul, hD2, hD3l, hD3r, hD4_22, hD4_31]
    have hc1 : x ^ 4 * (2 : ℝ)⁻¹ + x ^ 3 * y + x ^ 3 * x + y ^ 4 * (2 : ℝ)⁻¹ +
        y ^ 3 * x + x ^ 4 * (2 : ℝ)⁻¹ = 0 := by linarith
    have hc2 : x ^ 4 * (2 : ℝ)⁻¹ + x * y ^ 3 + x * x ^ 3 + y ^ 4 * (2 : ℝ)⁻¹ +
        y * x ^ 3 + x ^ 4 * (2 : ℝ)⁻¹ = 0 := by linarith
    have hc3 : -(x ^ 4 * (8 : ℝ)⁻¹) + x ^ 2 * (2 : ℝ)⁻¹ * (y ^ 2 * (2 : ℝ)⁻¹) +
        x ^ 2 * (2 : ℝ)⁻¹ * (y * x) + x ^ 2 * (2 : ℝ)⁻¹ * (x ^ 2 * (2 : ℝ)⁻¹) +
        x * (y ^ 2 * (2 : ℝ)⁻¹ * x) + x * (y * (x ^ 2 * (2 : ℝ)⁻¹)) -
        y ^ 4 * (8 : ℝ)⁻¹ + y ^ 2 * (2 : ℝ)⁻¹ * (x ^ 2 * (2 : ℝ)⁻¹) -
        x ^ 4 * (8 : ℝ)⁻¹ = (24 : ℝ)⁻¹ := by linarith
    calc _ = (x ^ 4 * (2 : ℝ)⁻¹ + x ^ 3 * y + x ^ 3 * x + y ^ 4 * (2 : ℝ)⁻¹ +
            y ^ 3 * x + x ^ 4 * (2 : ℝ)⁻¹) • (D * s 3) +
          (x ^ 4 * (2 : ℝ)⁻¹ + x * y ^ 3 + x * x ^ 3 + y ^ 4 * (2 : ℝ)⁻¹ +
            y * x ^ 3 + x ^ 4 * (2 : ℝ)⁻¹) • (s 3 * D) +
          (-(x ^ 4 * (8 : ℝ)⁻¹) + x ^ 2 * (2 : ℝ)⁻¹ * (y ^ 2 * (2 : ℝ)⁻¹) +
            x ^ 2 * (2 : ℝ)⁻¹ * (y * x) + x ^ 2 * (2 : ℝ)⁻¹ * (x ^ 2 * (2 : ℝ)⁻¹) +
            x * (y ^ 2 * (2 : ℝ)⁻¹ * x) + x * (y * (x ^ 2 * (2 : ℝ)⁻¹)) -
            y ^ 4 * (8 : ℝ)⁻¹ + y ^ 2 * (2 : ℝ)⁻¹ * (x ^ 2 * (2 : ℝ)⁻¹) -
            x ^ 4 * (8 : ℝ)⁻¹) • D ^ 4 := by module
      _ = (24 : ℝ)⁻¹ • D ^ 4 := by rw [hc1, hc2, hc3, zero_smul, zero_smul, zero_add, zero_add]

/-- **Fourth-order local error bound for three-operator Yoshida splitting.** Whenever
`‖a‖, ‖b‖, ‖c‖ ≤ M` with `0 ≤ M` and `M * |h| ≤ 1`,
`‖NormedSpace.exp (h • (a + b + c)) - yoshidaThreeStep a b c h‖ ≤ 1300000 * (M * |h|) ^ 5`. -/
theorem norm_exp_sub_yoshidaThreeStep_le {a b c : B} {M : ℝ} (hM : 0 ≤ M)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) {h : ℝ} (hh : M * |h| ≤ 1) :
    ‖NormedSpace.exp (h • (a + b + c)) - yoshidaThreeStep a b c h‖ ≤
      1300000 * (M * |h|) ^ 5 := by
  rw [yoshidaThreeStep_eq_tsum]
  exact norm_exp_sub_tsum_le hM (by norm_num) ha hb hc (isExpBounded_yoshidaSeq hM ha hb hc)
    (by decide) (yoshidaSeq_eq_expCoeff_lt_five a b c)
    (by linarith [exp_three_lt_25, exp_fourteen_lt]) hh

section UnconditionalSkewBounds

variable [StarRing B] [ContinuousStar B] [CStarRing B]

private lemma norm_exp_sub_unitary_le_of_skew {a b c S : B} {M C h : ℝ} {p : ℕ}
    (ha : star a = -a) (hb : star b = -b) (hc : star c = -c)
    (hS : S ∈ unitary B) (hC : 2 ≤ C)
    (hsmall : M * |h| ≤ 1 → ‖NormedSpace.exp (h • (a + b + c)) - S‖ ≤ C * (M * |h|) ^ p) :
    ‖NormedSpace.exp (h • (a + b + c)) - S‖ ≤ C * (M * |h|) ^ p := by
  by_cases hh : M * |h| ≤ 1
  · exact hsmall hh
  · push Not at hh
    have hsum : star (a + b + c) = -(a + b + c) := by
      rw [star_add, star_add, ha, hb, hc]; abel
    have h1 := norm_mem_unitary_le_one (exp_smul_mem_unitary_of_skew hsum h)
    have h2 := norm_mem_unitary_le_one hS
    have hpow : (1 : ℝ) ≤ (M * |h|) ^ p := one_le_pow₀ hh.le
    calc ‖NormedSpace.exp (h • (a + b + c)) - S‖
        ≤ ‖NormedSpace.exp (h • (a + b + c))‖ + ‖S‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ ≤ C * (M * |h|) ^ p := by nlinarith

/-- **Unconditional all-step-size Trotter error bound in a C*-algebra.** For skew-adjoint
generators `a, b, c` with `‖a‖, ‖b‖, ‖c‖ ≤ M` (`0 ≤ M`) and any step size `h : ℝ`,
`‖NormedSpace.exp (h • (a + b + c)) - trotterThreeStep a b c h‖ ≤ 50 * (M * |h|) ^ 2`. -/
theorem norm_exp_sub_trotterThreeStep_le_of_skew {a b c : B} {M : ℝ} (hM : 0 ≤ M)
    (ha : star a = -a) (hb : star b = -b) (hc : star c = -c)
    (hna : ‖a‖ ≤ M) (hnb : ‖b‖ ≤ M) (hnc : ‖c‖ ≤ M) (h : ℝ) :
    ‖NormedSpace.exp (h • (a + b + c)) - trotterThreeStep a b c h‖ ≤ 50 * (M * |h|) ^ 2 :=
  norm_exp_sub_unitary_le_of_skew ha hb hc (trotterThreeStep_mem_unitary ha hb hc h)
    (by norm_num) (norm_exp_sub_trotterThreeStep_le hM hna hnb hnc)

/-- **Unconditional all-step-size Strang error bound in a C*-algebra.** For skew-adjoint
generators `a, b, c` with `‖a‖, ‖b‖, ‖c‖ ≤ M` (`0 ≤ M`) and any step size `h : ℝ`,
`‖NormedSpace.exp (h • (a + b + c)) - strangThreeStep a b c h‖ ≤ 50 * (M * |h|) ^ 3`. -/
theorem norm_exp_sub_strangThreeStep_le_of_skew {a b c : B} {M : ℝ} (hM : 0 ≤ M)
    (ha : star a = -a) (hb : star b = -b) (hc : star c = -c)
    (hna : ‖a‖ ≤ M) (hnb : ‖b‖ ≤ M) (hnc : ‖c‖ ≤ M) (h : ℝ) :
    ‖NormedSpace.exp (h • (a + b + c)) - strangThreeStep a b c h‖ ≤ 50 * (M * |h|) ^ 3 :=
  norm_exp_sub_unitary_le_of_skew ha hb hc (strangThreeStep_mem_unitary ha hb hc h)
    (by norm_num) (norm_exp_sub_strangThreeStep_le hM hna hnb hnc)

/-- **Unconditional all-step-size Yoshida error bound in a C*-algebra.** For skew-adjoint
generators `a, b, c` with `‖a‖, ‖b‖, ‖c‖ ≤ M` (`0 ≤ M`) and any step size `h : ℝ`,
`‖NormedSpace.exp (h • (a + b + c)) - yoshidaThreeStep a b c h‖ ≤ 1300000 * (M * |h|) ^ 5`. -/
theorem norm_exp_sub_yoshidaThreeStep_le_of_skew {a b c : B} {M : ℝ} (hM : 0 ≤ M)
    (ha : star a = -a) (hb : star b = -b) (hc : star c = -c)
    (hna : ‖a‖ ≤ M) (hnb : ‖b‖ ≤ M) (hnc : ‖c‖ ≤ M) (h : ℝ) :
    ‖NormedSpace.exp (h • (a + b + c)) - yoshidaThreeStep a b c h‖ ≤
      1300000 * (M * |h|) ^ 5 :=
  norm_exp_sub_unitary_le_of_skew ha hb hc (yoshidaThreeStep_mem_unitary ha hb hc h)
    (by norm_num) (norm_exp_sub_yoshidaThreeStep_le hM hna hnb hnc)

end UnconditionalSkewBounds

end LocalErrorBounds

/-! ### 4. Nontrivial Non-Commuting `2 × 2` Skew-Hermitian Witness -/

section ConcreteWitness

open scoped Matrix.Norms.L2Operator

/-- **Non-commuting `2 × 2` skew-Hermitian matrix witness.** The three generators
`-i σ_x`, `-i σ_y`, `-i σ_z` in `Matrix (Fin 2) (Fin 2) ℂ` (equipped with the L2 operator C*-norm)
are skew-Hermitian, pairwise non-commuting, and satisfy
`NormedSpace.exp ((1 / 100 : ℝ) • (a + b + c)) ≠ trotterThreeStep a b c (1 / 100)`. -/
theorem trotterThreeStep_noncomm_witness :
    ∃ a b c : Matrix (Fin 2) (Fin 2) ℂ,
      star a = -a ∧ star b = -b ∧ star c = -c ∧
      a * b ≠ b * a ∧ b * c ≠ c * b ∧ c * a ≠ a * c ∧
      NormedSpace.exp ((1 / 100 : ℝ) • (a + b + c)) ≠ trotterThreeStep a b c (1 / 100) := by
  let a : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then -Complex.I else 0
  let b : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  let c : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -Complex.I else
      if i = 1 ∧ j = 1 then Complex.I else 0
  have ha_star : star a = -a := by ext i j; fin_cases i <;> fin_cases j <;> simp [a]
  have hb_star : star b = -b := by ext i j; fin_cases i <;> fin_cases j <;> simp [b]
  have hc_star : star c = -c := by ext i j; fin_cases i <;> fin_cases j <;> simp [c]
  have hab : a * b = c := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, Matrix.mul_apply]
  have hba : b * a = -c := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, Matrix.mul_apply, Fin.sum_univ_two]
  have hbc : b * c = a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, Matrix.mul_apply]
  have hcb : c * b = -a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, Matrix.mul_apply]
  have hca : c * a = b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, Matrix.mul_apply, Fin.sum_univ_two]
  have hac : a * c = -b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, Matrix.mul_apply]
  have ha2 : a * a = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, Matrix.mul_apply, Fin.sum_univ_two]
  have hb2 : b * b = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [b, Matrix.mul_apply]
  have hc2 : c * c = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [c, Matrix.mul_apply]
  have hna : ‖a‖ ≤ 1 := norm_mem_unitary_le_one
    (by rw [Unitary.mem_iff, ha_star, neg_mul, mul_neg, ha2, neg_neg]; exact ⟨rfl, rfl⟩)
  have hnb : ‖b‖ ≤ 1 := norm_mem_unitary_le_one
    (by rw [Unitary.mem_iff, hb_star, neg_mul, mul_neg, hb2, neg_neg]; exact ⟨rfl, rfl⟩)
  have hnc : ‖c‖ ≤ 1 := norm_mem_unitary_le_one
    (by rw [Unitary.mem_iff, hc_star, neg_mul, mul_neg, hc2, neg_neg]; exact ⟨rfl, rfl⟩)
  refine ⟨a, b, c, ha_star, hb_star, hc_star, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) heq
    rw [hab, hba] at h00; simp [c] at h00; norm_num at h00
  · intro heq
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) heq
    rw [hbc, hcb] at h01; simp [a] at h01; norm_num at h01
  · intro heq
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heq
    rw [hca, hac] at h01; simp [b] at h01; norm_num at h01
  · set h : ℝ := 1 / 100
    set D : Matrix (Fin 2) (Fin 2) ℂ := a + b + c
    have hh : (1 : ℝ) * |h| ≤ 1 := by norm_num [h]
    have hlead : expCoeff D 2 - trotterSeq a b c 2 = -a + b - c := by
      rw [expCoeff_two, trotterSeq_two]
      have hD2 : D ^ 2 = -(3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [sq]; simp only [D, add_mul, mul_add, ha2, hb2, hc2, hab, hba, hbc, hcb, hca, hac]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      rw [hD2, show a ^ 2 = -1 by rw [sq, ha2], show b ^ 2 = -1 by rw [sq, hb2],
        show c ^ 2 = -1 by rw [sq, hc2], hab, hac, hbc]
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c] <;> ring
    have hnorm_lead : 1 ≤ ‖-a + b - c‖ := by
      set u : Matrix (Fin 2) (Fin 2) ℂ := -a + b - c
      have hu_star : star u = -u := by
        simp only [u, star_sub, star_add, star_neg, ha_star, hb_star, hc_star]; abel
      have hu_sq : star u * u = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [hu_star, neg_mul]
        simp only [u, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, neg_neg,
          ha2, hb2, hc2, hab, hba, hbc, hcb, hca, hac]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      have hsq : ‖u‖ * ‖u‖ = 3 := by
        rw [← CStarRing.norm_star_mul_self, hu_sq, norm_smul, Real.norm_of_nonneg (by norm_num),
          CStarRing.norm_one, mul_one]
      nlinarith [norm_nonneg u]
    have hpoly : (∑ k ∈ Finset.range 3, h ^ k • expCoeff D k) -
        (∑ k ∈ Finset.range 3, h ^ k • trotterSeq a b c k) =
        h ^ 2 • (expCoeff D 2 - trotterSeq a b c 2) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        expCoeff_zero, expCoeff_one, trotterSeq_zero, trotterSeq_one, smul_sub, D]
      abel
    have he := (isExpBounded_expCoeff (norm_add_three_le hna hnb hnc)).norm_tsum_sub_sum_le_exp_pow
      (by norm_num) zero_le_one (by decide : 0 < 3) hh
    have ht := (isExpBounded_trotterSeq zero_le_one hna hnb hnc).norm_tsum_sub_sum_le_exp_pow
      (by norm_num) zero_le_one (by decide : 0 < 3) hh
    intro heq
    have htsum : (∑' n : ℕ, h ^ n • expCoeff D n) = ∑' n : ℕ, h ^ n • trotterSeq a b c n := by
      simpa only [exp_smul_eq_tsum, trotterThreeStep_eq_tsum] using heq
    have hdecomp : h ^ 2 • (expCoeff D 2 - trotterSeq a b c 2) =
        ((∑' n : ℕ, h ^ n • trotterSeq a b c n) -
          ∑ k ∈ Finset.range 3, h ^ k • trotterSeq a b c k) -
        ((∑' n : ℕ, h ^ n • expCoeff D n) - ∑ k ∈ Finset.range 3, h ^ k • expCoeff D k) := by
      rw [← hpoly, htsum]; abel
    have hle : ‖h ^ 2 • (expCoeff D 2 - trotterSeq a b c 2)‖ ≤ 50 * (1 * |h|) ^ 3 := by
      rw [hdecomp]
      calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ Real.exp 3 * (1 * |h|) ^ 3 + Real.exp 3 * (1 * |h|) ^ 3 := add_le_add ht he
        _ = (2 * Real.exp 3) * (1 * |h|) ^ 3 := by ring
        _ ≤ 50 * (1 * |h|) ^ 3 := by gcongr; linarith [exp_three_lt_25]
    rw [hlead, norm_smul, Real.norm_of_nonneg (by positivity)] at hle
    have hnum : (50 : ℝ) * (1 * |h|) ^ 3 < h ^ 2 * 1 := by norm_num [h]
    nlinarith [sq_nonneg h]

end ConcreteWitness

end NumericalAnalysis
