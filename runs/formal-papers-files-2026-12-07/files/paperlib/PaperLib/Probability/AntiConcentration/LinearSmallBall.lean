module

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Berry–Esseen Small-Ball Bounds for Linear Combinations of Independent Random Variables

This module derives quantitative one-dimensional small-ball (anti-concentration) inequalities for
weighted linear combinations $\sum_{k \in \iota} a_k \xi_k$ of mutually independent centered real
random variables with unit variance lower bound and uniform third absolute moment bound, following
the classical Berry–Esseen argument (Rudelson–Vershynin, Corollary 2.9).

## Main declarations

- `ProbabilityTheory.measureReal_abs_sum_mul_sub_le_of_berryEsseen`: pointwise small-ball bound
  with the sharp cubic Lyapunov ratio $\sum_k |a_k|^3 / \|a\|_2^3$.
- `ProbabilityTheory.measureReal_abs_sum_mul_sub_le_l3_div_l2`: corollary with the linear
  $\ell^3 / \ell^2$ norm ratio $\|a\|_3 / \|a\|_2$.
- `ProbabilityTheory.iSup_measureReal_abs_sum_mul_sub_le_of_berryEsseen`: uniform Lévy
  concentration bound over all centers $v \in \mathbb{R}$ with the cubic Lyapunov ratio.
- `ProbabilityTheory.iSup_measureReal_abs_sum_mul_sub_le_l3_div_l2`: uniform Lévy concentration
  bound over all centers $v \in \mathbb{R}$ with the linear ratio $\|a\|_3 / \|a\|_2$.
- `ProbabilityTheory.exists_berryEsseen_smallBall_witness`: nontrivial intended-domain witness
  using independent Rademacher random variables.
- `ProbabilityTheory.exists_berryEsseen_smallBall_sharpness_counterexample`: sharpness check
  showing that dropping the unit lower bound on the variances invalidates both small-ball bounds.
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

section SmallBall

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

private lemma rpow_neg_three_halves_eq_inv_sqrt_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(3 / 2 : ℝ)) = ((√x) ^ 3)⁻¹ := by
  rw [Real.rpow_neg hx, inv_inj, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma two_div_sqrt_two_pi_eq_sqrt_two_div_pi :
    2 / √(2 * π) = √(2 / π) := by
  have hpi : 0 < π := Real.pi_pos
  have hsq : (2 / √(2 * π)) ^ 2 = 2 / π := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hpi.ne']
  rw [← hsq, Real.sqrt_sq (by positivity)]

private lemma sum_abs_cube_div_sqrt_sum_sq_cube_le_rpow {a : ι → ℝ}
    (ha : 0 < √(∑ k : ι, a k ^ 2)) :
    (∑ k : ι, |a k| ^ 3) / (√(∑ k : ι, a k ^ 2)) ^ 3 ≤
      (∑ k : ι, |a k| ^ 3) ^ (1 / 3 : ℝ) / √(∑ k : ι, a k ^ 2) := by
  set s₂ : ℝ := √(∑ k : ι, a k ^ 2)
  set t₃ : ℝ := ∑ k : ι, |a k| ^ 3
  have hs₂_pos : 0 < s₂ := ha
  have hsum_sq_nonneg : 0 ≤ ∑ k : ι, a k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (a k)
  have hs₂_sq : s₂ ^ 2 = ∑ k : ι, a k ^ 2 := Real.sq_sqrt hsum_sq_nonneg
  have ht₃_nonneg : 0 ≤ t₃ := Finset.sum_nonneg fun k _ ↦ pow_nonneg (abs_nonneg (a k)) 3
  have ht₃_le : t₃ ≤ s₂ ^ 3 := by
    calc
      t₃ = ∑ k : ι, |a k| * a k ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ', sq_abs]
      _ ≤ ∑ k : ι, s₂ * a k ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hle_sq : |a k| ^ 2 ≤ s₂ ^ 2 := by
          rw [sq_abs, hs₂_sq]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ k)
        have hle_abs : |a k| ≤ s₂ := by
          nlinarith [abs_nonneg (a k), hs₂_pos.le]
        exact mul_le_mul_of_nonneg_right hle_abs (sq_nonneg (a k))
      _ = s₂ * ∑ k : ι, a k ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = s₂ ^ 3 := by rw [← hs₂_sq]; ring
  set r : ℝ := t₃ ^ (1 / 3 : ℝ) / s₂
  have hr_nonneg : 0 ≤ r := div_nonneg (Real.rpow_nonneg ht₃_nonneg _) hs₂_pos.le
  have hr_cube : r ^ 3 = t₃ / s₂ ^ 3 := by
    dsimp only [r]
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht₃_nonneg]
    norm_num
  have hr_cube_le_one : r ^ 3 ≤ 1 := by
    rw [hr_cube]
    exact (div_le_one (pow_pos hs₂_pos 3)).mpr ht₃_le
  have hr_le_one : r ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h1 : 1 < r ^ 3 := one_lt_pow₀ hgt (by norm_num : 3 ≠ 0)
    linarith
  have hr_cube_le_r : r ^ 3 ≤ r := by
    calc
      r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hr_nonneg
      _ = r := mul_one r
  rw [← hr_cube]
  exact hr_cube_le_r

private lemma berryEsseen_smallBall_aux {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} (hξ : ∀ k, AEMeasurable (ξ k) P) (hind : iIndepFun ξ P)
    (hint3 : ∀ k, Integrable (fun ω ↦ |ξ k ω| ^ 3) P)
    (hmean : ∀ k, ∫ ω, ξ k ω ∂P = 0) (hvar : ∀ k, 1 ≤ ∫ ω, ξ k ω ^ 2 ∂P)
    {B : ℝ} (hmom3 : ∀ k, ∫ ω, |ξ k ω| ^ 3 ∂P ≤ B)
    {a : ι → ℝ} (ha : 0 < √(∑ k : ι, a k ^ 2)) {ε : ℝ} (hε : 0 ≤ ε) (v : ℝ)
    {η : ℝ} (hη : 0 < η) :
    P.real {ω | |∑ k : ι, a k * ξ k ω - v| ≤ ε} ≤
      √(2 / π) * (ε / √(∑ k : ι, a k ^ 2)) +
        54 * B * (∑ k : ι, |a k| ^ 3) / (√(∑ k : ι, a k ^ 2)) ^ 3 +
        (√(2 * π))⁻¹ * (η / √(∑ k : ι, a k ^ 2)) := by
  classical
  let n : ℕ := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let X : ℕ → Ω → ℝ := fun j ω ↦
    if hj : j < n then a (e.symm ⟨j, hj⟩) * ξ (e.symm ⟨j, hj⟩) ω else 0
  let S : Ω → ℝ := fun ω ↦ ∑ k : ι, a k * ξ k ω
  let V : ℝ := ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P
  have hsum_X (ω : Ω) : ∑ j ∈ Finset.range n, X j ω = S ω := by
    rw [Finset.sum_range]
    dsimp only [X, S]
    have hfin : ∑ j : Fin n, (if hj : (j : ℕ) < n then
        a (e.symm ⟨j, hj⟩) * ξ (e.symm ⟨j, hj⟩) ω else 0) =
        ∑ j : Fin n, a (e.symm j) * ξ (e.symm j) ω :=
      Finset.sum_congr rfl fun j _ ↦ dite_eq_left j.isLt
    rw [hfin]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hV_eq : V = ∑ k : ι, a k ^ 2 * ∫ ω, ξ k ω ^ 2 ∂P := by
    dsimp only [V]
    rw [Finset.sum_range]
    have hfin : ∑ j : Fin n, ∫ ω, X j ω ^ 2 ∂P =
        ∑ j : Fin n, a (e.symm j) ^ 2 * ∫ ω, ξ (e.symm j) ω ^ 2 ∂P := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : (fun ω ↦ X j ω ^ 2) = fun ω ↦ a (e.symm j) ^ 2 * ξ (e.symm j) ω ^ 2 := by
        ext ω
        simp only [X, dite_eq_left j.isLt, mul_pow]
      rw [hsq, integral_const_mul]
    rw [hfin]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hsum_cube_eq :
      ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P =
        ∑ k : ι, |a k| ^ 3 * ∫ ω, |ξ k ω| ^ 3 ∂P := by
    rw [Finset.sum_range]
    have hfin : ∑ j : Fin n, ∫ ω, |X j ω| ^ 3 ∂P =
        ∑ j : Fin n, |a (e.symm j)| ^ 3 * ∫ ω, |ξ (e.symm j) ω| ^ 3 ∂P := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcb : (fun ω ↦ |X j ω| ^ 3) =
          fun ω ↦ |a (e.symm j)| ^ 3 * |ξ (e.symm j) ω| ^ 3 := by
        ext ω
        simp only [X, dite_eq_left j.isLt, abs_mul, mul_pow]
      rw [hcb, integral_const_mul]
    rw [hfin]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hsum_a_sq_pos : 0 < ∑ k : ι, a k ^ 2 := Real.sqrt_pos.mp ha
  have hsum_a_sq_le_V : ∑ k : ι, a k ^ 2 ≤ V := by
    rw [hV_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hvar k) (sq_nonneg (a k))
  have hV_pos : 0 < V := hsum_a_sq_pos.trans_le hsum_a_sq_le_V
  have hsqrtV_pos : 0 < √V := Real.sqrt_pos.mpr hV_pos
  have hsqrt_le_sqrtV : √(∑ k : ι, a k ^ 2) ≤ √V := Real.sqrt_le_sqrt hsum_a_sq_le_V
  have hX_aem : ∀ j < n, AEMeasurable (X j) P := fun j hj ↦ by
    have hEq : X j = fun ω ↦ a (e.symm ⟨j, hj⟩) * ξ (e.symm ⟨j, hj⟩) ω := by
      ext ω; exact dite_eq_left hj
    rw [hEq]
    exact (hξ _).const_mul _
  have hX_ind : iIndepFun ((Finset.range n).restrict X) P := by
    let g : Finset.range n → ι := fun j ↦ e.symm ⟨j.1, Finset.mem_range.mp j.2⟩
    have hg_inj : Function.Injective g := by
      intro j₁ j₂ h
      have hfin : (⟨j₁.1, Finset.mem_range.mp j₁.2⟩ : Fin n) =
          ⟨j₂.1, Finset.mem_range.mp j₂.2⟩ := e.symm.injective h
      exact Subtype.ext (congrArg Fin.val hfin)
    have hcomp := (hind.precomp hg_inj).comp
      (fun j (u : ℝ) ↦ a (g j) * u) (fun j ↦ measurable_const_mul _)
    have hEq : ((Finset.range n).restrict X) =
        fun j ↦ (fun u : ℝ ↦ a (g j) * u) ∘ (ξ ∘ g) j := by
      funext j ω
      simp only [Finset.restrict, Function.comp_apply, X, g,
        dite_eq_left (Finset.mem_range.mp j.2)]
    rw [hEq]
    exact hcomp
  have hX_int3 : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ 3) P := fun j hj ↦ by
    have hEq : (fun ω ↦ |X j ω| ^ 3) =
        fun ω ↦ |a (e.symm ⟨j, hj⟩)| ^ 3 * |ξ (e.symm ⟨j, hj⟩) ω| ^ 3 := by
      ext ω
      simp only [X, dite_eq_left hj, abs_mul, mul_pow]
    rw [hEq]
    exact (hint3 _).const_mul _
  have hX_mean : ∀ j < n, ∫ ω, X j ω ∂P = 0 := fun j hj ↦ by
    have hEq : X j = fun ω ↦ a (e.symm ⟨j, hj⟩) * ξ (e.symm ⟨j, hj⟩) ω := by
      ext ω; exact dite_eq_left hj
    rw [hEq, integral_const_mul, hmean, mul_zero]
  have hS_aem : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ (hξ k).const_mul (a k)
  let Aset : Set Ω := {ω | S ω ≤ v + ε}
  let Bset : Set Ω := {ω | S ω ≤ v - ε - η}
  have hB_sub_A : Bset ⊆ Aset := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Aset, Bset] at hω ⊢
    linarith
  have hball_sub : {ω | |S ω - v| ≤ ε} ⊆ Aset \ Bset := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Aset, Bset, abs_le] at hω ⊢
    constructor <;> linarith
  have hB_null : NullMeasurableSet Bset P := hS_aem.nullMeasurable measurableSet_Iic
  have hmeas_le : P.real {ω | |S ω - v| ≤ ε} ≤ P.real Aset - P.real Bset := by
    calc
      P.real {ω | |S ω - v| ≤ ε} ≤ P.real (Aset \ Bset) := measureReal_mono hball_sub
      _ = P.real Aset - P.real Bset := by
        rw [measureReal_def, measureReal_def, measureReal_def,
          measure_sdiff hB_sub_A hB_null (measure_ne_top P Bset),
          ENNReal.toReal_sub_of_le (measure_mono hB_sub_A) (measure_ne_top P Aset)]
  let x₁ : ℝ := (√V)⁻¹ * (v + ε)
  let x₂ : ℝ := (√V)⁻¹ * (v - ε - η)
  have hA_eq : Aset = {ω | (√V)⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ x₁} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Aset, hsum_X ω, x₁]
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hsqrtV_pos)).symm
  have hB_eq : Bset = {ω | (√V)⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ x₂} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Bset, hsum_X ω, x₂]
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hsqrtV_pos)).symm
  have hbe₁ := abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    hX_aem hX_ind hX_int3 hX_mean hV_pos x₁
  have hbe₂ := abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    hX_aem hX_ind hX_int3 hX_mean hV_pos x₂
  rw [← hA_eq] at hbe₁
  rw [← hB_eq] at hbe₂
  set Δ : ℝ := 27 * V ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P
  have hA_upper : P.real Aset ≤ cdf (gaussianReal 0 1) x₁ + Δ := by
    linarith [(abs_le.mp hbe₁).2]
  have hB_lower : cdf (gaussianReal 0 1) x₂ - Δ ≤ P.real Bset := by
    linarith [(abs_le.mp hbe₂).1]
  have hcdf_diff :
      cdf (gaussianReal 0 1) x₁ - cdf (gaussianReal 0 1) x₂ ≤
        (√(2 * π))⁻¹ * ((2 * ε + η) / √V) := by
    have hlip := abs_cdf_gaussianReal_sub_le 0 one_ne_zero x₁ x₂
    have hdiff_eq : x₁ - x₂ = (2 * ε + η) / √V := by
      dsimp only [x₁, x₂]
      field_simp [hsqrtV_pos.ne']
      ring
    have hdiff_nonneg : 0 ≤ x₁ - x₂ := by
      rw [hdiff_eq]
      exact div_nonneg (by linarith) hsqrtV_pos.le
    calc
      cdf (gaussianReal 0 1) x₁ - cdf (gaussianReal 0 1) x₂
          ≤ |cdf (gaussianReal 0 1) x₁ - cdf (gaussianReal 0 1) x₂| := le_abs_self _
      _ ≤ (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * |x₁ - x₂| := hlip
      _ = (√(2 * π))⁻¹ * ((2 * ε + η) / √V) := by
        rw [NNReal.coe_one, mul_one, abs_of_nonneg hdiff_nonneg, hdiff_eq]
  have hB_nonneg : 0 ≤ B := by
    have hne : Nonempty ι := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      simp [Finset.univ_eq_empty] at hsum_a_sq_pos
    obtain ⟨k₀⟩ := hne
    exact (integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg (ξ k₀ ω)) 3).trans (hmom3 k₀)
  have hΔ_le : 2 * Δ ≤ 54 * B * (∑ k : ι, |a k| ^ 3) / (√(∑ k : ι, a k ^ 2)) ^ 3 := by
    have hsum_le : ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P ≤ B * ∑ k : ι, |a k| ^ 3 := by
      rw [hsum_cube_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hmom3 k) (pow_nonneg (abs_nonneg (a k)) 3)
    have hinv_le : V ^ (-(3 / 2 : ℝ)) ≤ ((√(∑ k : ι, a k ^ 2)) ^ 3)⁻¹ := by
      rw [rpow_neg_three_halves_eq_inv_sqrt_cube hV_pos.le]
      exact inv_anti₀ (pow_pos ha 3) (pow_le_pow_left₀ ha.le hsqrt_le_sqrtV 3)
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P :=
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg (X j ω)) 3
    have hmul1 : 27 * V ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P ≤
        27 * ((√(∑ k : ι, a k ^ 2)) ^ 3)⁻¹ * (B * ∑ k : ι, |a k| ^ 3) := by
      calc
        27 * V ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P
            ≤ 27 * ((√(∑ k : ι, a k ^ 2)) ^ 3)⁻¹ *
                ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) hsum_nonneg
        _ ≤ 27 * ((√(∑ k : ι, a k ^ 2)) ^ 3)⁻¹ * (B * ∑ k : ι, |a k| ^ 3) := by
              exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    dsimp only [Δ]
    calc
      2 * (27 * V ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P)
          ≤ 2 * (27 * ((√(∑ k : ι, a k ^ 2)) ^ 3)⁻¹ * (B * ∑ k : ι, |a k| ^ 3)) := by
            linarith
      _ = 54 * B * (∑ k : ι, |a k| ^ 3) / (√(∑ k : ι, a k ^ 2)) ^ 3 := by ring
  have hmain_term :
      (√(2 * π))⁻¹ * ((2 * ε + η) / √V) ≤
        √(2 / π) * (ε / √(∑ k : ι, a k ^ 2)) +
          (√(2 * π))⁻¹ * (η / √(∑ k : ι, a k ^ 2)) := by
    have hε_le : ε / √V ≤ ε / √(∑ k : ι, a k ^ 2) :=
      div_le_div_of_nonneg_left hε ha hsqrt_le_sqrtV
    have hη_le : η / √V ≤ η / √(∑ k : ι, a k ^ 2) :=
      div_le_div_of_nonneg_left hη.le ha hsqrt_le_sqrtV
    have hsplit : (√(2 * π))⁻¹ * ((2 * ε + η) / √V) =
        √(2 / π) * (ε / √V) + (√(2 * π))⁻¹ * (η / √V) := by
      rw [← two_div_sqrt_two_pi_eq_sqrt_two_div_pi]
      ring
    rw [hsplit]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hε_le (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hη_le (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  linarith

/-- **Berry–Esseen small-ball bound (cubic Lyapunov ratio)**: let `ξ : ι → Ω → ℝ` be mutually
independent `P`-a.e. measurable centered random variables on a probability space `(Ω, P)` with
integrable third absolute moments, variances at least `1`, and third absolute moments bounded by
`B`. For any nonzero weight vector `a : ι → ℝ` (witnessed by `0 < √(∑ k, a k ^ 2)`), radius
`0 ≤ ε`, and center `v : ℝ`,
`P.real {ω | |∑ k, a k * ξ k ω - v| ≤ ε}` is bounded above by
`√(2 / π) * (ε / √(∑ k, a k ^ 2)) + 54 * B * (∑ k, |a k| ^ 3) / (√(∑ k, a k ^ 2)) ^ 3`. -/
theorem measureReal_abs_sum_mul_sub_le_of_berryEsseen
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} (hξ : ∀ k, AEMeasurable (ξ k) P) (hind : iIndepFun ξ P)
    (hint3 : ∀ k, Integrable (fun ω ↦ |ξ k ω| ^ 3) P)
    (hmean : ∀ k, ∫ ω, ξ k ω ∂P = 0) (hvar : ∀ k, 1 ≤ ∫ ω, ξ k ω ^ 2 ∂P)
    {B : ℝ} (hmom3 : ∀ k, ∫ ω, |ξ k ω| ^ 3 ∂P ≤ B)
    {a : ι → ℝ} (ha : 0 < √(∑ k : ι, a k ^ 2)) {ε : ℝ} (hε : 0 ≤ ε) (v : ℝ) :
    P.real {ω | |∑ k : ι, a k * ξ k ω - v| ≤ ε} ≤
      √(2 / π) * (ε / √(∑ k : ι, a k ^ 2)) +
        54 * B * (∑ k : ι, |a k| ^ 3) / (√(∑ k : ι, a k ^ 2)) ^ 3 := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hpi : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  let η : ℝ := δ * √(2 * π) * √(∑ k : ι, a k ^ 2)
  have hη : 0 < η := mul_pos (mul_pos hδ hpi) ha
  have haux := berryEsseen_smallBall_aux hξ hind hint3 hmean hvar hmom3 ha hε v hη
  have htail : (√(2 * π))⁻¹ * (η / √(∑ k : ι, a k ^ 2)) = δ := by
    dsimp only [η]
    field_simp [hpi.ne', ha.ne']
  linarith

/-- **Berry–Esseen small-ball bound (`ℓ³ / ℓ²` ratio)**: under the hypotheses of
`ProbabilityTheory.measureReal_abs_sum_mul_sub_le_of_berryEsseen`, the cubic ratio
`(∑ k, |a k| ^ 3) / (√(∑ k, a k ^ 2)) ^ 3` is bounded above by
`(∑ k, |a k| ^ 3) ^ (1 / 3) / √(∑ k, a k ^ 2)`, giving the linear-ratio small-ball inequality
bounding `P.real {ω | |∑ k, a k * ξ k ω - v| ≤ ε}` by
`√(2 / π) * (ε / √(∑ k, a k ^ 2)) + 54 * B * ((∑ k, |a k| ^ 3) ^ (1 / 3) / √(∑ k, a k ^ 2))`. -/
theorem measureReal_abs_sum_mul_sub_le_l3_div_l2
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} (hξ : ∀ k, AEMeasurable (ξ k) P) (hind : iIndepFun ξ P)
    (hint3 : ∀ k, Integrable (fun ω ↦ |ξ k ω| ^ 3) P)
    (hmean : ∀ k, ∫ ω, ξ k ω ∂P = 0) (hvar : ∀ k, 1 ≤ ∫ ω, ξ k ω ^ 2 ∂P)
    {B : ℝ} (hmom3 : ∀ k, ∫ ω, |ξ k ω| ^ 3 ∂P ≤ B)
    {a : ι → ℝ} (ha : 0 < √(∑ k : ι, a k ^ 2)) {ε : ℝ} (hε : 0 ≤ ε) (v : ℝ) :
    P.real {ω | |∑ k : ι, a k * ξ k ω - v| ≤ ε} ≤
      √(2 / π) * (ε / √(∑ k : ι, a k ^ 2)) +
        54 * B * ((∑ k : ι, |a k| ^ 3) ^ (1 / 3 : ℝ) / √(∑ k : ι, a k ^ 2)) := by
  have hB_nonneg : 0 ≤ B := by
    have hsum_pos : 0 < ∑ k : ι, a k ^ 2 := Real.sqrt_pos.mp ha
    have hne : Nonempty ι := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      simp [Finset.univ_eq_empty] at hsum_pos
    obtain ⟨k₀⟩ := hne
    exact (integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg (ξ k₀ ω)) 3).trans (hmom3 k₀)
  have hmain := measureReal_abs_sum_mul_sub_le_of_berryEsseen
    hξ hind hint3 hmean hvar hmom3 ha hε v
  have hratio := sum_abs_cube_div_sqrt_sum_sq_cube_le_rpow ha
  have hmul : 54 * B * (∑ k : ι, |a k| ^ 3) / (√(∑ k : ι, a k ^ 2)) ^ 3 ≤
      54 * B * ((∑ k : ι, |a k| ^ 3) ^ (1 / 3 : ℝ) / √(∑ k : ι, a k ^ 2)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hratio (by positivity)
  linarith

/-- **Uniform Berry–Esseen small-ball bound (cubic Lyapunov ratio)**: supremum over all centers
`v : ℝ` of `ProbabilityTheory.measureReal_abs_sum_mul_sub_le_of_berryEsseen`. -/
theorem iSup_measureReal_abs_sum_mul_sub_le_of_berryEsseen
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} (hξ : ∀ k, AEMeasurable (ξ k) P) (hind : iIndepFun ξ P)
    (hint3 : ∀ k, Integrable (fun ω ↦ |ξ k ω| ^ 3) P)
    (hmean : ∀ k, ∫ ω, ξ k ω ∂P = 0) (hvar : ∀ k, 1 ≤ ∫ ω, ξ k ω ^ 2 ∂P)
    {B : ℝ} (hmom3 : ∀ k, ∫ ω, |ξ k ω| ^ 3 ∂P ≤ B)
    {a : ι → ℝ} (ha : 0 < √(∑ k : ι, a k ^ 2)) {ε : ℝ} (hε : 0 ≤ ε) :
    ⨆ v : ℝ, P.real {ω | |∑ k : ι, a k * ξ k ω - v| ≤ ε} ≤
      √(2 / π) * (ε / √(∑ k : ι, a k ^ 2)) +
        54 * B * (∑ k : ι, |a k| ^ 3) / (√(∑ k : ι, a k ^ 2)) ^ 3 :=
  ciSup_le fun v ↦ measureReal_abs_sum_mul_sub_le_of_berryEsseen
    hξ hind hint3 hmean hvar hmom3 ha hε v

/-- **Uniform Berry–Esseen small-ball bound (`ℓ³ / ℓ²` ratio)**: supremum over all centers
`v : ℝ` of `ProbabilityTheory.measureReal_abs_sum_mul_sub_le_l3_div_l2`. -/
theorem iSup_measureReal_abs_sum_mul_sub_le_l3_div_l2
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} (hξ : ∀ k, AEMeasurable (ξ k) P) (hind : iIndepFun ξ P)
    (hint3 : ∀ k, Integrable (fun ω ↦ |ξ k ω| ^ 3) P)
    (hmean : ∀ k, ∫ ω, ξ k ω ∂P = 0) (hvar : ∀ k, 1 ≤ ∫ ω, ξ k ω ^ 2 ∂P)
    {B : ℝ} (hmom3 : ∀ k, ∫ ω, |ξ k ω| ^ 3 ∂P ≤ B)
    {a : ι → ℝ} (ha : 0 < √(∑ k : ι, a k ^ 2)) {ε : ℝ} (hε : 0 ≤ ε) :
    ⨆ v : ℝ, P.real {ω | |∑ k : ι, a k * ξ k ω - v| ≤ ε} ≤
      √(2 / π) * (ε / √(∑ k : ι, a k ^ 2)) +
        54 * B * ((∑ k : ι, |a k| ^ 3) ^ (1 / 3 : ℝ) / √(∑ k : ι, a k ^ 2)) :=
  ciSup_le fun v ↦ measureReal_abs_sum_mul_sub_le_l3_div_l2
    hξ hind hint3 hmean hvar hmom3 ha hε v

end SmallBall

section Witnesses

/-- Active nontrivial intended-domain witness for the Berry–Esseen small-ball inequalities: two
independent Rademacher random variables on `Fin 2 → ℝ` with unit weights `a = ![1, 1]` and
`B = 1` jointly satisfy every hypothesis and exhibit a positive small-ball mass at `v = 0`. -/
theorem exists_berryEsseen_smallBall_witness :
    Nontrivial (Fin 2 → ℝ) ∧
      ∃ (P : Measure (Fin 2 → ℝ)) (ξ : Fin 2 → (Fin 2 → ℝ) → ℝ) (a : Fin 2 → ℝ) (B : ℝ),
        IsProbabilityMeasure P ∧
        (∀ k, AEMeasurable (ξ k) P) ∧
        iIndepFun ξ P ∧
        (∀ k, Integrable (fun ω ↦ |ξ k ω| ^ 3) P) ∧
        (∀ k, ∫ ω, ξ k ω ∂P = 0) ∧
        (∀ k, 1 ≤ ∫ ω, ξ k ω ^ 2 ∂P) ∧
        (∀ k, ∫ ω, |ξ k ω| ^ 3 ∂P ≤ B) ∧
        0 < √(∑ k : Fin 2, a k ^ 2) ∧
        0 < P.real {ω | |∑ k : Fin 2, a k * ξ k ω - 0| ≤ 0} ∧
        ∀ {ε : ℝ}, 0 ≤ ε → ∀ v : ℝ,
          P.real {ω | |∑ k : Fin 2, a k * ξ k ω - v| ≤ ε} ≤
            √(2 / π) * (ε / √(∑ k : Fin 2, a k ^ 2)) +
              54 * B * (∑ k : Fin 2, |a k| ^ 3) / (√(∑ k : Fin 2, a k ^ 2)) ^ 3 := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ ρ
  let ξ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun k ω ↦ ω k
  let a : Fin 2 → ℝ := fun _ ↦ 1
  have hmp (k : Fin 2) : MeasurePreserving (ξ k) P ρ :=
    measurePreserving_eval (fun _ : Fin 2 ↦ ρ) k
  have hξ : ∀ k, AEMeasurable (ξ k) P := fun k ↦ (measurable_pi_apply k).aemeasurable
  have hind : iIndepFun ξ P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ ρ) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ measurable_id.aemeasurable
  have hint3 (k : Fin 2) : Integrable (fun ω ↦ |ξ k ω| ^ 3) P :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (hξ k)).mp ((hmp k).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hmean (k : Fin 2) : ∫ ω, ξ k ω ∂P = 0 := by
    have hm := integral_map (μ := P) (φ := ξ k) (hξ k)
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp k).map_eq] at hm
    exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hvar (k : Fin 2) : 1 ≤ ∫ ω, ξ k ω ^ 2 ∂P := by
    have hv := integral_map (μ := P) (φ := ξ k) (hξ k)
      (f := fun u : ℝ ↦ u ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable
    rw [(hmp k).map_eq, TauCeti.Probability.integral_pow_rademacherMeasure 2] at hv
    simp only [even_two, ↓reduceIte] at hv
    linarith
  have hmom3 (k : Fin 2) : ∫ ω, |ξ k ω| ^ 3 ∂P ≤ 1 := by
    have hc := integral_map (μ := P) (φ := ξ k) (hξ k)
      (f := fun u : ℝ ↦ |u| ^ 3) (continuous_abs.pow 3).measurable.aestronglyMeasurable
    rw [(hmp k).map_eq, TauCeti.Probability.integral_rademacherMeasure] at hc
    have hval : ∫ ω, |ξ k ω| ^ 3 ∂P = 1 := hc.symm.trans (by norm_num)
    linarith
  have ha : 0 < √(∑ k : Fin 2, a k ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    simp [a]
  have hpos_mass : 0 < P.real {ω | |∑ k : Fin 2, a k * ξ k ω - 0| ≤ 0} := by
    let p : Fin 2 → ℝ := ![1, -1]
    have hsub : Set.pi Set.univ (fun k : Fin 2 ↦ ({p k} : Set ℝ)) ⊆
        {ω | |∑ k : Fin 2, a k * ξ k ω - 0| ≤ 0} := by
      intro ω hω
      have h0 : ω 0 = 1 := by simpa [p] using hω 0 (Set.mem_univ 0)
      have h1 : ω 1 = -1 := by simpa [p] using hω 1 (Set.mem_univ 1)
      simp [a, ξ, Fin.sum_univ_two, h0, h1]
    have hrect : P (Set.pi Set.univ (fun k : Fin 2 ↦ ({p k} : Set ℝ))) = (1 / 4 : ℝ≥0∞) := by
      rw [Measure.pi_pi]
      simp only [Fin.prod_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ρ, TauCeti.Probability.rademacherMeasure_singleton]
      norm_num
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have hrect_real :
        P.real (Set.pi Set.univ (fun k : Fin 2 ↦ ({p k} : Set ℝ))) = 1 / 4 := by
      rw [measureReal_def, hrect]
      norm_num
    have hle := measureReal_mono (μ := P) hsub
    linarith
  exact ⟨inferInstance, P, ξ, a, 1, inferInstance, hξ, hind, hint3, hmean, hvar, hmom3,
    ha, hpos_mass, fun hε v ↦ measureReal_abs_sum_mul_sub_le_of_berryEsseen
      hξ hind hint3 hmean hvar hmom3 ha hε v⟩

/-- Sharpness check for the unit variance lower bound: on `Fin (10 ^ 12)` with `ξ ≡ 0`, unit
weights `a ≡ 1`, `B = 1`, `ε = 1`, and `v = 0`, every hypothesis of
`ProbabilityTheory.measureReal_abs_sum_mul_sub_le_of_berryEsseen` and
`ProbabilityTheory.measureReal_abs_sum_mul_sub_le_l3_div_l2` holds except `1 ≤ ∫ (ξ k) ^ 2`, yet
the small-ball probability equals `1` and strictly exceeds both right-hand sides. -/
theorem exists_berryEsseen_smallBall_sharpness_counterexample :
    ∃ (n : ℕ) (P : Measure (Fin n → ℝ)) (ξ : Fin n → (Fin n → ℝ) → ℝ) (a : Fin n → ℝ)
        (B ε v : ℝ),
      IsProbabilityMeasure P ∧
      (∀ k, AEMeasurable (ξ k) P) ∧
      iIndepFun ξ P ∧
      (∀ k, Integrable (fun ω ↦ |ξ k ω| ^ 3) P) ∧
      (∀ k, ∫ ω, ξ k ω ∂P = 0) ∧
      (∀ k, ∫ ω, |ξ k ω| ^ 3 ∂P ≤ B) ∧
      0 < √(∑ k : Fin n, a k ^ 2) ∧
      0 < ε ∧
      √(2 / π) * (ε / √(∑ k : Fin n, a k ^ 2)) +
          54 * B * (∑ k : Fin n, |a k| ^ 3) / (√(∑ k : Fin n, a k ^ 2)) ^ 3 <
        P.real {ω | |∑ k : Fin n, a k * ξ k ω - v| ≤ ε} ∧
      √(2 / π) * (ε / √(∑ k : Fin n, a k ^ 2)) +
          54 * B * ((∑ k : Fin n, |a k| ^ 3) ^ (1 / 3 : ℝ) / √(∑ k : Fin n, a k ^ 2)) <
        P.real {ω | |∑ k : Fin n, a k * ξ k ω - v| ≤ ε} := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 10 ^ 12 := ⟨10 ^ 12, rfl⟩
  let P : Measure (Fin n → ℝ) := Measure.dirac 0
  let ξ : Fin n → (Fin n → ℝ) → ℝ := fun _ _ ↦ 0
  let a : Fin n → ℝ := fun _ ↦ 1
  have hsum_sq : ∑ k : Fin n, a k ^ 2 = (10 ^ 12 : ℝ) := by
    simp only [a, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, hn, Nat.cast_pow, Nat.cast_ofNat]
  have hsum_cube : ∑ k : Fin n, |a k| ^ 3 = (10 ^ 12 : ℝ) := by
    simp only [a, abs_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hn, Nat.cast_pow, Nat.cast_ofNat]
  have hsqrt : √(∑ k : Fin n, a k ^ 2) = (10 ^ 6 : ℝ) := by
    rw [hsum_sq, show (10 ^ 12 : ℝ) = (10 ^ 6) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hcbrt : (∑ k : Fin n, |a k| ^ 3) ^ (1 / 3 : ℝ) = (10 ^ 4 : ℝ) := by
    rw [hsum_cube, show (10 ^ 12 : ℝ) = (10 ^ 4 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsqrt_two_div_pi_lt_one : √(2 / π) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hprob : P.real {ω | |∑ k : Fin n, a k * ξ k ω - 0| ≤ 1} = 1 := by
    have hset : {ω : Fin n → ℝ | |∑ k : Fin n, a k * ξ k ω - 0| ≤ 1} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ξ, mul_zero, Finset.sum_const_zero,
        sub_zero, abs_zero]
      norm_num
    rw [hset, probReal_univ]
  have hind : iIndepFun ξ P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h0 : ∀ i ∈ S, (0 : ℝ) ∈ sets i
    · have hL : (⋂ i ∈ S, ξ i ⁻¹' sets i) = Set.univ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true, ξ]
        exact h0
      have hR : ∀ i ∈ S, P (ξ i ⁻¹' sets i) = 1 := fun i hi ↦ by
        have hpre : ξ i ⁻¹' sets i = Set.univ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_univ, iff_true, ξ]
          exact h0 i hi
        rw [hpre, measure_univ]
      rw [hL, measure_univ, Finset.prod_eq_one hR]
    · push Not at h0
      obtain ⟨i₀, hi₀, hnot⟩ := h0
      have hL : (⋂ i ∈ S, ξ i ⁻¹' sets i) = ∅ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_forall, ξ]
        exact ⟨i₀, hi₀, hnot⟩
      have hR0 : P (ξ i₀ ⁻¹' sets i₀) = 0 := by
        have hpre : ξ i₀ ⁻¹' sets i₀ = ∅ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, ξ]
          exact hnot
        rw [hpre, measure_empty]
      rw [hL, measure_empty, (Finset.prod_eq_zero (f := fun i ↦ P (ξ i ⁻¹' sets i)) hi₀ hR0).symm]
  have hint3 : ∀ k : Fin n, Integrable (fun ω ↦ |ξ k ω| ^ 3) P := fun _ ↦ by
    simp only [ξ, abs_zero, zero_pow (by norm_num : 3 ≠ 0)]
    exact integrable_zero _ _ _
  have hmean : ∀ k : Fin n, ∫ ω, ξ k ω ∂P = 0 := fun _ ↦ by
    simp only [ξ, integral_zero]
  have hmom3 : ∀ k : Fin n, ∫ ω, |ξ k ω| ^ 3 ∂P ≤ 1 := fun _ ↦ by
    simp only [ξ, abs_zero, zero_pow (by norm_num : 3 ≠ 0), integral_zero]
    norm_num
  refine ⟨n, P, ξ, a, 1, 1, 0, inferInstance, fun _ ↦ aemeasurable_const, hind,
    hint3, hmean, hmom3, by rw [hsqrt]; positivity, zero_lt_one, ?_, ?_⟩
  · rw [hprob, hsqrt, hsum_cube]
    have h1 : √(2 / π) * (1 / (10 ^ 6 : ℝ)) < 1 * (1 / (10 ^ 6 : ℝ)) :=
      mul_lt_mul_of_pos_right hsqrt_two_div_pi_lt_one (by positivity)
    linarith
  · rw [hprob, hsqrt, hcbrt]
    have h1 : √(2 / π) * (1 / (10 ^ 6 : ℝ)) < 1 * (1 / (10 ^ 6 : ℝ)) :=
      mul_lt_mul_of_pos_right hsqrt_two_div_pi_lt_one (by positivity)
    linarith

end Witnesses

end ProbabilityTheory
