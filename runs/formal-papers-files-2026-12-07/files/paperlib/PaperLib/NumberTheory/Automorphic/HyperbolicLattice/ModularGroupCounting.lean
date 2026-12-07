module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Modular

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hyperbolic Point-Pair Invariant, Lattice Counting, and Orbit Summability on `SL(2, ℤ)`

This module develops the hyperbolic point-pair invariant on `UpperHalfPlane` (`ℍ`), height
conjugation to `UpperHalfPlane.I`, and quantitative counting and Poincaré-series bounds for
`SL(2, ℤ)`:

1. **Hyperbolic point-pair invariant (`PaperLib.UpperHalfPlane.hypInvariant`)**: the
   `SL(2, ℝ)`-invariant coordinate `u(z, w) = ‖(z : ℂ) - w‖ ^ 2 / (4 * z.im * w.im)` satisfying
   `2 * hypInvariant z w + 1 = Real.cosh (dist z w)`, conjugate-difference identity, multiplicative
   triangle inequality `PaperLib.UpperHalfPlane.one_add_hypInvariant_le_mul`, and basepoint norm
   identity `4 * hypInvariant I (g • I) + 2 = g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2`.
2. **Height conjugation via `UpperHalfPlane.toSL2R`**: explicit entries of
   `z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R` and the sum-of-squares formula for
   `4 * hypInvariant z (γ • z) + 2`.
3. **Modular lattice counting and Poincaré series (`PaperLib.ModularGroup`)**: finiteness of
   `{γ : SL(2, ℤ) | hypInvariant w (γ • z) ≤ X}`, linear bound `ncard ≤ 256 * z.im * X` for
   `√3 / 2 ≤ z.im` and `1 ≤ X` (and `z ∈ fd`), summability of `(1 + hypInvariant w (γ • z)) ^ (-s)`
   for `s > 1`, `O(z.im)` dyadic bounds at `s = 2`, and non-parabolic lower bounds when
   `γ 1 0 ≠ 0` and `2 ≤ z.im`.

## Main definitions

* `PaperLib.UpperHalfPlane.hypInvariant`: the hyperbolic point-pair invariant
  `‖(z : ℂ) - w‖ ^ 2 / (4 * z.im * w.im)` on `ℍ`.

## Main results

* `PaperLib.UpperHalfPlane.two_mul_hypInvariant_add_one_eq_cosh_dist`,
  `PaperLib.UpperHalfPlane.hypInvariant_le_iff_dist_le`,
  `PaperLib.UpperHalfPlane.hypInvariant_sl_smul`,
  `PaperLib.UpperHalfPlane.hypInvariant_smul_sl2z`,
  `PaperLib.UpperHalfPlane.four_mul_im_mul_one_add_hypInvariant`,
  `PaperLib.UpperHalfPlane.one_add_hypInvariant_le_mul`,
  `PaperLib.UpperHalfPlane.hypInvariant_I_sl_smul`: fundamental metric, conjugation,
  `SL(2, ℝ)`/`SL(2, ℤ)` invariance, multiplicative triangle, and Frobenius-norm identities.
* `PaperLib.UpperHalfPlane.toSL2R_inv_mul_sl2z_mul_00`,
  `PaperLib.UpperHalfPlane.toSL2R_inv_mul_sl2z_mul_01`,
  `PaperLib.UpperHalfPlane.toSL2R_inv_mul_sl2z_mul_10`,
  `PaperLib.UpperHalfPlane.toSL2R_inv_mul_sl2z_mul_11`,
  `PaperLib.UpperHalfPlane.toSL2R_inv_mul_sl2z_mul_01_eq_div`,
  `PaperLib.UpperHalfPlane.four_mul_hypInvariant_smul_add_two`,
  `PaperLib.UpperHalfPlane.four_mul_hypInvariant_sl2z_smul_add_two`: height conjugation formulas
  and sum-of-squares identities.
* `PaperLib.ModularGroup.finite_sl2z_hypInvariant_le`,
  `PaperLib.ModularGroup.ncard_sl2z_hypInvariant_le`,
  `PaperLib.ModularGroup.ncard_sl2z_hypInvariant_le_of_mem_fd`: finiteness and linear lattice
  counting bounds on `SL(2, ℤ)`.
* `PaperLib.ModularGroup.summable_one_add_hypInvariant_rpow`,
  `PaperLib.ModularGroup.tsum_one_add_hypInvariant_sq_inv_le`,
  `PaperLib.ModularGroup.tsum_one_add_hypInvariant_sq_inv_le_of_dist`: Poincaré-series
  summability for `s > 1` and `O(z.im)` dyadic bounds at `s = 2`.
* `PaperLib.ModularGroup.im_smul_le_inv_im_of_c_ne_zero`,
  `PaperLib.ModularGroup.hypInvariant_non_parabolic_lower`: non-parabolic height and invariant
  lower bounds when `γ 1 0 ≠ 0`.

## References

* A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. (N.S.) **20** (1956), 47--87.
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Grad. Stud. Math. **53**,
  Amer. Math. Soc. (2002).
-/

public section

open scoped MatrixGroups UpperHalfPlane ComplexConjugate Modular

namespace PaperLib.UpperHalfPlane

open _root_.UpperHalfPlane

/-! ### 1. Hyperbolic Point-Pair Invariant -/

/-- The hyperbolic point-pair invariant `‖(z : ℂ) - w‖ ^ 2 / (4 * z.im * w.im)` on `ℍ`. -/
@[expose] noncomputable def hypInvariant (z w : ℍ) : ℝ :=
  ‖(z : ℂ) - w‖ ^ 2 / (4 * z.im * w.im)

/-- Unfolding lemma for `PaperLib.UpperHalfPlane.hypInvariant`. -/
theorem hypInvariant_def (z w : ℍ) :
    hypInvariant z w = ‖(z : ℂ) - w‖ ^ 2 / (4 * z.im * w.im) := rfl

/-- The hyperbolic point-pair invariant is nonnegative. -/
theorem hypInvariant_nonneg (z w : ℍ) : 0 ≤ hypInvariant z w :=
  div_nonneg (sq_nonneg _) (by positivity [z.im_pos, w.im_pos])

/-- The hyperbolic point-pair invariant vanishes on the diagonal. -/
@[simp, grind =]
theorem hypInvariant_self (z : ℍ) : hypInvariant z z = 0 := by simp [hypInvariant_def]

/-- Symmetry of the hyperbolic point-pair invariant. -/
theorem hypInvariant_comm (z w : ℍ) : hypInvariant z w = hypInvariant w z := by
  rw [hypInvariant_def, hypInvariant_def, norm_sub_rev]; ring

/-- The hyperbolic point-pair invariant vanishes if and only if the two points coincide. -/
@[simp, grind =]
theorem hypInvariant_eq_zero_iff {z w : ℍ} : hypInvariant z w = 0 ↔ z = w := by
  rw [hypInvariant_def, div_eq_zero_iff]
  have hden : 4 * z.im * w.im ≠ 0 := by positivity [z.im_pos, w.im_pos]
  simp [hden, sub_eq_zero, _root_.UpperHalfPlane.coe_inj]

/-- Fundamental identity `2 * hypInvariant z w + 1 = Real.cosh (dist z w)`. -/
theorem two_mul_hypInvariant_add_one_eq_cosh_dist (z w : ℍ) :
    2 * hypInvariant z w + 1 = Real.cosh (dist z w) := by
  rw [hypInvariant_def, _root_.UpperHalfPlane.cosh_dist, Complex.dist_eq]
  have hz : z.im ≠ 0 := z.im_ne_zero; have hw : w.im ≠ 0 := w.im_ne_zero
  field_simp; ring

/-- Hyperbolic distance threshold in terms of `hypInvariant`. -/
theorem hypInvariant_le_iff_dist_le {r : ℝ} (hr : 0 ≤ r) (z w : ℍ) :
    hypInvariant z w ≤ (Real.cosh r - 1) / 2 ↔ dist z w ≤ r := by
  have h1 : hypInvariant z w ≤ (Real.cosh r - 1) / 2 ↔
      2 * hypInvariant z w + 1 ≤ Real.cosh r := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, two_mul_hypInvariant_add_one_eq_cosh_dist, Real.cosh_le_cosh,
    abs_of_nonneg dist_nonneg, abs_of_nonneg hr]

/-- Invariance of `hypInvariant` under the action of `SL(2, ℝ)`. -/
@[simp, grind =]
theorem hypInvariant_sl_smul (g : SL(2, ℝ)) (z w : ℍ) :
    hypInvariant (g • z) (g • w) = hypInvariant z w := by
  have h := two_mul_hypInvariant_add_one_eq_cosh_dist (g • z) (g • w)
  rw [dist_smul, ← two_mul_hypInvariant_add_one_eq_cosh_dist z w] at h; linarith

private lemma coe_sl2z_apply (γ : SL(2, ℤ)) (i j : Fin 2) : (γ : SL(2, ℝ)) i j = (γ i j : ℝ) := by
  rw [show (γ : SL(2, ℝ)) i j = ((γ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j from rfl,
    Matrix.SpecialLinearGroup.coe_matrix_coe, Matrix.map_apply, Int.coe_castRingHom]

private lemma sl2z_smul_eq_coe (γ : SL(2, ℤ)) (z : ℍ) : γ • z = (γ : SL(2, ℝ)) • z := by
  rw [_root_.UpperHalfPlane.ext_iff, _root_.UpperHalfPlane.coe_specialLinearGroup_apply,
    _root_.UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [coe_sl2z_apply]

/-- Invariance of `hypInvariant` under the action of `SL(2, ℤ)`. -/
theorem hypInvariant_smul_sl2z (γ : SL(2, ℤ)) (z w : ℍ) :
    hypInvariant (γ • z) (γ • w) = hypInvariant z w := by
  rw [sl2z_smul_eq_coe γ z, sl2z_smul_eq_coe γ w, hypInvariant_sl_smul]

/-- Conjugate-difference identity `4 * z.im * w.im * (1 + hypInvariant w z) = ‖z - conj w‖ ^ 2`.
-/
theorem four_mul_im_mul_one_add_hypInvariant (z w : ℍ) :
    4 * z.im * w.im * (1 + hypInvariant w z) = ‖(z : ℂ) - starRingEnd ℂ (w : ℂ)‖ ^ 2 := by
  rw [hypInvariant_comm, hypInvariant_def]
  have hz : z.im ≠ 0 := z.im_ne_zero; have hw : w.im ≠ 0 := w.im_ne_zero
  have hnorm : ‖(z : ℂ) - starRingEnd ℂ (w : ℂ)‖ ^ 2 =
      ‖(z : ℂ) - w‖ ^ 2 + 4 * z.im * w.im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, _root_.UpperHalfPlane.coe_re,
      _root_.UpperHalfPlane.coe_im]
    ring
  rw [hnorm]; field_simp; ring

/-- Multiplicative triangle inequality for `1 + hypInvariant`. -/
theorem one_add_hypInvariant_le_mul (w z τ : ℍ) :
    1 + hypInvariant w τ ≤ 4 * (2 * hypInvariant w z + 1) * (1 + hypInvariant z τ) := by
  have htri : dist w τ ≤ dist w z + dist z τ := dist_triangle w z τ
  have hcosh_le : Real.cosh (dist w τ) ≤ Real.cosh (dist w z + dist z τ) :=
    Real.cosh_le_cosh.mpr
      (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]; exact htri)
  have hadd : Real.cosh (dist w z + dist z τ) ≤
      2 * Real.cosh (dist w z) * Real.cosh (dist z τ) := by
    rw [Real.cosh_add]
    have hs1 := (Real.sinh_lt_cosh (dist w z)).le
    have hs2 := (Real.sinh_lt_cosh (dist z τ)).le
    nlinarith [mul_le_mul hs1 hs2 (Real.sinh_nonneg_iff.mpr dist_nonneg) (Real.cosh_pos _).le]
  have hwz := two_mul_hypInvariant_add_one_eq_cosh_dist w z
  have hzτ := two_mul_hypInvariant_add_one_eq_cosh_dist z τ
  have hwτ := two_mul_hypInvariant_add_one_eq_cosh_dist w τ
  nlinarith [Real.one_le_cosh (dist w z), Real.one_le_cosh (dist z τ)]

/-- Basepoint formula `4 * hypInvariant I (g • I) + 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2` for
`g ∈ SL(2, ℝ)`. -/
theorem hypInvariant_I_sl_smul (g : SL(2, ℝ)) :
    4 * hypInvariant _root_.UpperHalfPlane.I (g • _root_.UpperHalfPlane.I) + 2 =
      g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2 := by
  have hdet := g.det_coe; rw [Matrix.det_fin_two] at hdet
  have hden_ne : (g 1 0 : ℂ) * Complex.I + g 1 1 ≠ 0 := by
    simpa [_root_.UpperHalfPlane.denom] using
      _root_.UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) I
  have hden_sq : g 1 0 ^ 2 + g 1 1 ^ 2 ≠ 0 := fun h0 ↦ by
    have hc0 : g 1 0 = 0 := by nlinarith
    have hd0 : g 1 1 = 0 := by nlinarith
    rw [hc0, hd0] at hdet; norm_num at hdet
  have hden_sq' : g 1 1 ^ 2 + g 1 0 ^ 2 ≠ 0 := by rw [add_comm]; exact hden_sq
  have hcoe : ((g • _root_.UpperHalfPlane.I : ℍ) : ℂ) =
      ((g 0 0 : ℂ) * Complex.I + g 0 1) / ((g 1 0 : ℂ) * Complex.I + g 1 1) := by
    simpa [_root_.UpperHalfPlane.coe_I] using
      _root_.UpperHalfPlane.coe_specialLinearGroup_apply g I
  have him : (g • _root_.UpperHalfPlane.I).im = 1 / (g 1 0 ^ 2 + g 1 1 ^ 2) := by
    rw [← _root_.UpperHalfPlane.coe_im, hcoe, Complex.div_im]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.add_im,
      Complex.mul_im, add_zero, Complex.normSq_apply, ← sq]
    field_simp [hden_sq', hden_sq]; linear_combination (g 1 0 ^ 2 + g 1 1 ^ 2) * hdet
  have hdiff : ((_root_.UpperHalfPlane.I : ℍ) : ℂ) - ((g • _root_.UpperHalfPlane.I : ℍ) : ℂ) =
      (((g 1 1 - g 0 0 : ℂ) * Complex.I - (g 0 1 + g 1 0 : ℂ))) /
        ((g 1 0 : ℂ) * Complex.I + g 1 1) := by
    rw [hcoe, _root_.UpperHalfPlane.coe_I, sub_div' hden_ne]; congr 1; ring_nf; rw [Complex.I_sq]
    ring
  have hnorm_num : ‖((g 1 1 - g 0 0 : ℂ) * Complex.I - (g 0 1 + g 1 0 : ℂ))‖ ^ 2 =
      (g 1 1 - g 0 0) ^ 2 + (g 0 1 + g 1 0) ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.mul_re,
      Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hnorm_den : ‖(g 1 0 : ℂ) * Complex.I + g 1 1‖ ^ 2 = g 1 0 ^ 2 + g 1 1 ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  rw [hypInvariant_def, _root_.UpperHalfPlane.I_im, him, hdiff, norm_div, div_pow, hnorm_num,
    hnorm_den]
  field_simp [hden_sq]; linear_combination -2 * hdet

/-! ### 2. Height Conjugation via `UpperHalfPlane.toSL2R` -/

private lemma toSL2R_entry (z : ℍ) (i j : Fin 2) :
    z.toSL2R i j = match i, j with
      | 0, 0 => Real.sqrt z.im
      | 0, 1 => z.re / Real.sqrt z.im
      | 1, 0 => 0
      | 1, 1 => (Real.sqrt z.im)⁻¹ := by
  fin_cases i <;> fin_cases j <;> simp [_root_.UpperHalfPlane.toSL2R_apply, one_div]

private lemma toSL2R_inv_entry (z : ℍ) (i j : Fin 2) :
    z.toSL2R⁻¹ i j = match i, j with
      | 0, 0 => (Real.sqrt z.im)⁻¹
      | 0, 1 => -(z.re / Real.sqrt z.im)
      | 1, 0 => 0
      | 1, 1 => Real.sqrt z.im := by
  rw [show z.toSL2R⁻¹ i j =
      ((z.toSL2R⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j from rfl,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [_root_.UpperHalfPlane.toSL2R_apply, one_div]

private lemma toSL2R_inv_mul_sl_mul_entries (z : ℍ) (g : SL(2, ℝ)) :
    (z.toSL2R⁻¹ * g * z.toSL2R) 0 0 = g 0 0 - g 1 0 * z.re ∧
    (z.toSL2R⁻¹ * g * z.toSL2R) 0 1 =
      (-g 1 0 * z.re ^ 2 + (g 0 0 - g 1 1) * z.re + g 0 1) / z.im ∧
    (z.toSL2R⁻¹ * g * z.toSL2R) 1 0 = g 1 0 * z.im ∧
    (z.toSL2R⁻¹ * g * z.toSL2R) 1 1 = g 1 0 * z.re + g 1 1 := by
  have hs : Real.sqrt z.im ≠ 0 := Real.sqrt_ne_zero'.mpr z.im_pos
  have hmul : ∀ i j : Fin 2, (z.toSL2R⁻¹ * g * z.toSL2R) i j =
      ((z.toSL2R⁻¹ i 0 * g 0 0 + z.toSL2R⁻¹ i 1 * g 1 0) * z.toSL2R 0 j +
      (z.toSL2R⁻¹ i 0 * g 0 1 + z.toSL2R⁻¹ i 1 * g 1 1) * z.toSL2R 1 j) := fun i j ↦ by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hmul] <;> simp only [toSL2R_inv_entry, toSL2R_entry]
  · field_simp [hs]; ring
  · field_simp [hs, z.im_ne_zero]; ring_nf; simp [Real.sq_sqrt z.im_pos.le]
  · ring_nf; rw [Real.sq_sqrt z.im_pos.le]; ring
  · field_simp [hs]; ring

/-- Top-left entry `(0, 0)` of `z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R`. -/
theorem toSL2R_inv_mul_sl2z_mul_00 (z : ℍ) (γ : SL(2, ℤ)) :
    (z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R) 0 0 =
      (γ 0 0 : ℝ) - (γ 1 0 : ℝ) * z.re := by
  rw [(toSL2R_inv_mul_sl_mul_entries z (γ : SL(2, ℝ))).1, coe_sl2z_apply, coe_sl2z_apply]

/-- Top-right entry `(0, 1)` of `z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R`. -/
theorem toSL2R_inv_mul_sl2z_mul_01 (z : ℍ) (γ : SL(2, ℤ)) :
    (z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R) 0 1 =
      (-(γ 1 0 : ℝ) * z.re ^ 2 + ((γ 0 0 : ℝ) - γ 1 1) * z.re + γ 0 1) / z.im := by
  rw [(toSL2R_inv_mul_sl_mul_entries z (γ : SL(2, ℝ))).2.1, coe_sl2z_apply,
    coe_sl2z_apply, coe_sl2z_apply, coe_sl2z_apply]

/-- Bottom-left entry `(1, 0)` of `z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R`. -/
theorem toSL2R_inv_mul_sl2z_mul_10 (z : ℍ) (γ : SL(2, ℤ)) :
    (z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R) 1 0 = (γ 1 0 : ℝ) * z.im := by
  rw [(toSL2R_inv_mul_sl_mul_entries z (γ : SL(2, ℝ))).2.2.1, coe_sl2z_apply]

/-- Bottom-right entry `(1, 1)` of `z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R`. -/
theorem toSL2R_inv_mul_sl2z_mul_11 (z : ℍ) (γ : SL(2, ℤ)) :
    (z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R) 1 1 = (γ 1 0 : ℝ) * z.re + γ 1 1 := by
  rw [(toSL2R_inv_mul_sl_mul_entries z (γ : SL(2, ℝ))).2.2.2, coe_sl2z_apply, coe_sl2z_apply]

/-- Determinant relation `B = (A * D - 1) / C` for the conjugated matrix when `γ 1 0 ≠ 0`. -/
theorem toSL2R_inv_mul_sl2z_mul_01_eq_div (z : ℍ) {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) :
    (z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R) 0 1 =
      ((z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R) 0 0 *
        (z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R) 1 1 - 1) /
        (z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R) 1 0 := by
  set M := z.toSL2R⁻¹ * (γ : SL(2, ℝ)) * z.toSL2R
  have hdet := M.det_coe; rw [Matrix.det_fin_two] at hdet
  have hM10 : M 1 0 ≠ 0 := by
    rw [show M 1 0 = (γ 1 0 : ℝ) * z.im from toSL2R_inv_mul_sl2z_mul_10 z γ]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hc) z.im_ne_zero
  rw [eq_div_iff hM10]; linarith

/-- Sum-of-squares formula `4 * hypInvariant z (g • z) + 2 = A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2` for
`g ∈ SL(2, ℝ)`. -/
theorem four_mul_hypInvariant_smul_add_two (z : ℍ) (g : SL(2, ℝ)) :
    4 * hypInvariant z (g • z) + 2 =
      (z.toSL2R⁻¹ * g * z.toSL2R) 0 0 ^ 2 + (z.toSL2R⁻¹ * g * z.toSL2R) 0 1 ^ 2 +
        (z.toSL2R⁻¹ * g * z.toSL2R) 1 0 ^ 2 + (z.toSL2R⁻¹ * g * z.toSL2R) 1 1 ^ 2 := by
  have h1 : hypInvariant z (g • z) =
      hypInvariant (z.toSL2R • _root_.UpperHalfPlane.I)
        ((g * z.toSL2R) • _root_.UpperHalfPlane.I) := by
    nth_rw 1 [← _root_.UpperHalfPlane.toSL2R_smul_I z]
    nth_rw 2 [← _root_.UpperHalfPlane.toSL2R_smul_I z]
    rw [mul_smul]
  have h2 : hypInvariant (z.toSL2R • _root_.UpperHalfPlane.I)
        ((g * z.toSL2R) • _root_.UpperHalfPlane.I) =
      hypInvariant _root_.UpperHalfPlane.I
        ((z.toSL2R⁻¹ * g * z.toSL2R) • _root_.UpperHalfPlane.I) := by
    conv_lhs => rw [← hypInvariant_sl_smul z.toSL2R⁻¹]
    rw [inv_smul_smul, mul_assoc, ← mul_smul]
  rw [h1, h2, hypInvariant_I_sl_smul]

/-- Explicit sum-of-squares formula for `4 * hypInvariant z (γ • z) + 2` when `γ ∈ SL(2, ℤ)`. -/
theorem four_mul_hypInvariant_sl2z_smul_add_two (z : ℍ) (γ : SL(2, ℤ)) :
    4 * hypInvariant z (γ • z) + 2 =
      ((γ 0 0 : ℝ) - (γ 1 0 : ℝ) * z.re) ^ 2 +
        ((-(γ 1 0 : ℝ) * z.re ^ 2 + ((γ 0 0 : ℝ) - γ 1 1) * z.re + γ 0 1) / z.im) ^ 2 +
        ((γ 1 0 : ℝ) * z.im) ^ 2 + ((γ 1 0 : ℝ) * z.re + γ 1 1) ^ 2 := by
  rw [sl2z_smul_eq_coe, four_mul_hypInvariant_smul_add_two, toSL2R_inv_mul_sl2z_mul_00,
    toSL2R_inv_mul_sl2z_mul_01, toSL2R_inv_mul_sl2z_mul_10, toSL2R_inv_mul_sl2z_mul_11]

end PaperLib.UpperHalfPlane

namespace PaperLib.ModularGroup

open _root_.ModularGroup

/-! ### 3. Finiteness and Counting in `SL(2, ℤ)` -/

private lemma entries_bound_of_hypInvariant_le {z : ℍ} {X : ℝ} {γ : SL(2, ℤ)}
    (hγ : UpperHalfPlane.hypInvariant z (γ • z) ≤ X) :
    let R : ℝ := Real.sqrt (4 * X + 2)
    |(γ 1 0 : ℝ)| * z.im ≤ R ∧ |(γ 1 0 : ℝ) * z.re + γ 1 1| ≤ R ∧
      |(γ 0 0 : ℝ) - (γ 1 0 : ℝ) * z.re| ≤ R ∧
      |-(γ 1 0 : ℝ) * z.re ^ 2 + ((γ 0 0 : ℝ) - γ 1 1) * z.re + γ 0 1| / z.im ≤ R := by
  have hle : 4 * UpperHalfPlane.hypInvariant z (γ • z) + 2 ≤ 4 * X + 2 := by linarith
  rw [UpperHalfPlane.four_mul_hypInvariant_sl2z_smul_add_two] at hle
  set A := (γ 0 0 : ℝ) - (γ 1 0 : ℝ) * z.re
  set B := (-(γ 1 0 : ℝ) * z.re ^ 2 + ((γ 0 0 : ℝ) - γ 1 1) * z.re + γ 0 1) / z.im
  set C := (γ 1 0 : ℝ) * z.im
  set D := (γ 1 0 : ℝ) * z.re + γ 1 1
  have hsq : ∀ t : ℝ, t ^ 2 ≤ 4 * X + 2 → |t| ≤ Real.sqrt (4 * X + 2) := fun t ht ↦
    Real.le_sqrt_of_sq_le (by rwa [sq_abs])
  refine ⟨?_, hsq D (by nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg C]),
      hsq A (by nlinarith [sq_nonneg B, sq_nonneg C, sq_nonneg D]), ?_⟩
  · simpa [C, abs_mul, abs_of_pos z.im_pos] using
      hsq C (by nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg D])
  · simpa [B, abs_div, abs_of_pos z.im_pos] using
      hsq B (by nlinarith [sq_nonneg A, sq_nonneg C, sq_nonneg D])

private lemma finite_sl2z_hypInvariant_self_le (z : ℍ) (X : ℝ) :
    {γ : SL(2, ℤ) | UpperHalfPlane.hypInvariant z (γ • z) ≤ X}.Finite := by
  by_cases hX : X < 0
  · have hemp : {γ : SL(2, ℤ) | UpperHalfPlane.hypInvariant z (γ • z) ≤ X} = ∅ := by
      ext γ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hX.trans_le (UpperHalfPlane.hypInvariant_nonneg _ _)
    exact hemp ▸ Set.finite_empty
  set R : ℝ := Real.sqrt (4 * X + 2)
  set Rc : ℝ := R / z.im; set Rd : ℝ := R + Rc * |z.re|
  set Rb : ℝ := z.im * R + Rc * z.re ^ 2 + 2 * Rd * |z.re|
  set K : ℤ := ⌈max (max Rc Rd) Rb⌉
  have hbox : (((Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K) ×ˢ
      (Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K) :
      Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Set ((ℤ × ℤ) × (ℤ × ℤ))).Finite := Finset.finite_toSet _
  refine Set.Finite.of_finite_image (f := fun γ : SL(2, ℤ) ↦ ((γ 0 0, γ 0 1), (γ 1 0, γ 1 1)))
    (hbox.subset ?_) (fun γ₁ _ γ₂ _ h ↦ ?_)
  · rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨hC, hD, hA, hB⟩ := entries_bound_of_hypInvariant_le hγ
    have hc : |(γ 1 0 : ℝ)| ≤ Rc := (le_div_iff₀ z.im_pos).mpr hC
    have hcr : |(γ 1 0 : ℝ)| * |z.re| ≤ Rc * |z.re| :=
      mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    have hd : |(γ 1 1 : ℝ)| ≤ Rd := by
      have h1 := abs_sub_le ((γ 1 0 : ℝ) * z.re + γ 1 1) 0 ((γ 1 0 : ℝ) * z.re)
      simp only [sub_zero, zero_sub, abs_neg, add_sub_cancel_left, abs_mul] at h1; linarith
    have ha : |(γ 0 0 : ℝ)| ≤ Rd := by
      have h1 := abs_sub_le ((γ 0 0 : ℝ) - (γ 1 0 : ℝ) * z.re) 0 (-((γ 1 0 : ℝ) * z.re))
      simp only [sub_neg_eq_add, sub_zero] at h1
      have h2 : |((γ 0 0 : ℝ) - (γ 1 0 : ℝ) * z.re) + (γ 1 0 : ℝ) * z.re| = |(γ 0 0 : ℝ)| := by
        ring_nf
      rw [h2, zero_add, abs_mul] at h1; linarith
    have hb : |(γ 0 1 : ℝ)| ≤ Rb := by
      have hB' : |-(γ 1 0 : ℝ) * z.re ^ 2 + ((γ 0 0 : ℝ) - γ 1 1) * z.re + γ 0 1| ≤
          z.im * R :=
        ((div_le_iff₀ z.im_pos).mp hB).trans_eq (mul_comm _ _)
      have ht1 := abs_sub_le (-(γ 1 0 : ℝ) * z.re ^ 2 + ((γ 0 0 : ℝ) - γ 1 1) * z.re + γ 0 1)
        0 (-(γ 1 0 : ℝ) * z.re ^ 2 + ((γ 0 0 : ℝ) - γ 1 1) * z.re)
      simp only [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] at ht1
      have ht2 : |-(γ 1 0 : ℝ) * z.re ^ 2 + ((γ 0 0 : ℝ) - γ 1 1) * z.re| ≤
          |(γ 1 0 : ℝ)| * z.re ^ 2 + (|(γ 0 0 : ℝ)| + |(γ 1 1 : ℝ)|) * |z.re| := by
        calc _ ≤ |-(γ 1 0 : ℝ) * z.re ^ 2| + |((γ 0 0 : ℝ) - γ 1 1) * z.re| := abs_add_le _ _
          _ = |(γ 1 0 : ℝ)| * z.re ^ 2 + |(γ 0 0 : ℝ) - γ 1 1| * |z.re| := by simp [abs_mul]
          _ ≤ _ := by gcongr; exact abs_sub _ _
      have hm1 : |(γ 1 0 : ℝ)| * z.re ^ 2 ≤ Rc * z.re ^ 2 :=
        mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      have hm2 : (|(γ 0 0 : ℝ)| + |(γ 1 1 : ℝ)|) * |z.re| ≤ 2 * Rd * |z.re| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      linarith
    have hK : ∀ {t : ℤ} {B : ℝ}, |(t : ℝ)| ≤ B → B ≤ max (max Rc Rd) Rb →
        t ∈ Finset.Icc (-K) K := fun {t B} ht hBm ↦ by
      rw [Finset.mem_Icc, abs_le] at *
      have hBK : B ≤ (K : ℝ) := hBm.trans (Int.le_ceil _)
      exact ⟨by exact_mod_cast (by linarith : (-K : ℝ) ≤ t),
        by exact_mod_cast (by linarith : (t : ℝ) ≤ K)⟩
    simp only [Finset.mem_coe, Finset.mem_product]
    exact ⟨⟨hK ha (le_trans (le_max_right _ _) (le_max_left _ _)), hK hb (le_max_right _ _)⟩,
      ⟨hK hc (le_trans (le_max_left _ _) (le_max_left _ _)),
        hK hd (le_trans (le_max_right _ _) (le_max_left _ _))⟩⟩
  · rcases Prod.mk.inj h with ⟨h1, h2⟩; rcases Prod.mk.inj h1 with ⟨h00, h01⟩
    rcases Prod.mk.inj h2 with ⟨h10, h11⟩; ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- For any points `z, w ∈ ℍ` and `X ∈ ℝ`, only finitely many elements `γ ∈ SL(2, ℤ)` satisfy
`hypInvariant w (γ • z) ≤ X`. -/
theorem finite_sl2z_hypInvariant_le (z w : ℍ) (X : ℝ) :
    {γ : SL(2, ℤ) | UpperHalfPlane.hypInvariant w (γ • z) ≤ X}.Finite := by
  let X' : ℝ := 4 * (2 * UpperHalfPlane.hypInvariant z w + 1) * (1 + max X 0)
  refine (finite_sl2z_hypInvariant_self_le z X').subset fun γ hγ ↦ ?_
  dsimp only [Set.mem_ofPred_eq] at hγ ⊢
  have htri := UpperHalfPlane.one_add_hypInvariant_le_mul z w (γ • z)
  have hXle : 1 + UpperHalfPlane.hypInvariant w (γ • z) ≤ 1 + max X 0 :=
    add_le_add_right (hγ.trans (le_max_left _ _)) 1
  have hcoef : 0 ≤ 4 * (2 * UpperHalfPlane.hypInvariant z w + 1) := by
    linarith [UpperHalfPlane.hypInvariant_nonneg z w]
  linarith [htri.trans (mul_le_mul_of_nonneg_left hXle hcoef)]

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  linarith [Finset.sum_nonneg (s := s ∩ t) fun x _ ↦ hf x]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg (t a) (s.biUnion t) hf).trans (add_le_add_right ih _)

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β)
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ y ∈ s.image g, f y ≤ ∑ x ∈ s, f (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]; linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]; linarith

private lemma finset_Icc_int_card_le (u w : ℝ) (hw : 0 ≤ w) :
    ((Finset.Icc ⌈u - w⌉ ⌊u + w⌋).card : ℝ) ≤ 2 * w + 1 := by
  rw [Int.card_Icc]
  by_cases h : 0 ≤ ⌊u + w⌋ + 1 - ⌈u - w⌉
  · have hcast : ((⌊u + w⌋ + 1 - ⌈u - w⌉).toNat : ℝ) = ((⌊u + w⌋ + 1 - ⌈u - w⌉ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h
    rw [hcast]; push_cast; linarith [Int.floor_le (u + w), Int.le_ceil (u - w)]
  · push Not at h; rw [Int.toNat_of_nonpos h.le, Nat.cast_zero]; linarith

private lemma mem_Icc_of_abs_sub_le {k : ℤ} {u w : ℝ} (h : |(k : ℝ) - u| ≤ w) :
    k ∈ Finset.Icc ⌈u - w⌉ ⌊u + w⌋ := by
  rw [abs_le] at h; rw [Finset.mem_Icc]
  exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

private lemma sum_Icc_one_div_le_two_mul_sqrt (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k ≤ 2 * Real.sqrt N := by
  have hsqrt : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / Real.sqrt k ≤ 2 * Real.sqrt n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hpos : 0 < Real.sqrt (n + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      have hamgm : 2 * Real.sqrt n * Real.sqrt (n + 1 : ℕ) ≤ (n : ℝ) + (n + 1 : ℕ) := by
        have hsq := sq_nonneg (Real.sqrt (n + 1 : ℕ) - Real.sqrt n)
        rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
        linarith
      have hstep : 2 * Real.sqrt n + 1 / Real.sqrt (n + 1 : ℕ) ≤ 2 * Real.sqrt (n + 1 : ℕ) := by
        rw [← mul_le_mul_iff_left₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
        have h2 : Real.sqrt (n + 1 : ℕ) * Real.sqrt (n + 1 : ℕ) = (n + 1 : ℕ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        push_cast at hamgm h2 ⊢; nlinarith
      push_cast at hstep ⊢; linarith
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (hsqrt N)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
    ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith)))

private lemma double_sum_inv_sqrt_le {y R : ℝ} (hy : 0 < y) (N_c N_m : ℕ)
    (hNc : (N_c : ℝ) ≤ R / y) (hNm : (N_m : ℝ) ≤ R) :
    ∑ k ∈ Finset.Icc 1 N_c, ∑ m ∈ Finset.Icc 1 N_m,
        (1 : ℝ) / Real.sqrt (((k : ℝ) * y) ^ 2 + (m : ℝ) ^ 2) ≤ 2 * R / y := by
  have hterm : ∀ k ∈ Finset.Icc 1 N_c, ∀ m ∈ Finset.Icc 1 N_m,
      (1 : ℝ) / Real.sqrt (((k : ℝ) * y) ^ 2 + (m : ℝ) ^ 2) ≤
        (if (k : ℝ) * y ≤ m then (1 : ℝ) / m else 0) +
          (if (m : ℝ) < k * y then (1 : ℝ) / (k * y) else 0) := fun k hk m hm ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    by_cases hkm : (k : ℝ) * y ≤ m
    · simp only [hkm, not_lt.mpr hkm, ↓reduceIte, add_zero]
      exact one_div_le_one_div_of_le hm_pos
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
    · have hmk : (m : ℝ) < k * y := lt_of_not_ge hkm
      simp only [hkm, hmk, ↓reduceIte, zero_add]
      exact one_div_le_one_div_of_le (mul_pos hk_pos hy)
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
  have hsplit : ∑ k ∈ Finset.Icc 1 N_c, ∑ m ∈ Finset.Icc 1 N_m,
      (1 : ℝ) / Real.sqrt (((k : ℝ) * y) ^ 2 + (m : ℝ) ^ 2) ≤
      (∑ k ∈ Finset.Icc 1 N_c, ∑ m ∈ Finset.Icc 1 N_m,
        if (k : ℝ) * y ≤ m then (1 : ℝ) / m else 0) +
      (∑ k ∈ Finset.Icc 1 N_c, ∑ m ∈ Finset.Icc 1 N_m,
        if (m : ℝ) < k * y then (1 : ℝ) / (k * y) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun m hm ↦ hterm k hk m hm
  have h1 : ∑ k ∈ Finset.Icc 1 N_c, ∑ m ∈ Finset.Icc 1 N_m,
      (if (k : ℝ) * y ≤ m then (1 : ℝ) / m else 0) ≤ R / y := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ) / y) fun m hm ↦ ?_).trans ?_
    · have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : ((Finset.Icc 1 N_c).filter fun k : ℕ ↦ (k : ℝ) * y ≤ m) ⊆
          Finset.Icc 1 ⌊(m : ℝ) / y⌋₊ := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨hk.1.1, Nat.le_floor ((le_div_iff₀ hy).mpr hk.2)⟩
      have hc := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)
      rw [Nat.card_Icc, show ⌊(m : ℝ) / y⌋₊ + 1 - 1 = ⌊(m : ℝ) / y⌋₊ by omega] at hc
      calc _ ≤ ((m : ℝ) / y) * (1 / m) :=
            mul_le_mul_of_nonneg_right (hc.trans (Nat.floor_le (div_nonneg hm_pos.le hy.le)))
              (by positivity)
        _ = 1 / y := by field_simp
    · rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show N_m + 1 - 1 = N_m by omega]
      calc (N_m : ℝ) * (1 / y) ≤ R * (1 / y) := mul_le_mul_of_nonneg_right hNm (by positivity)
        _ = R / y := by ring
  have h2 : ∑ k ∈ Finset.Icc 1 N_c, ∑ m ∈ Finset.Icc 1 N_m,
      (if (m : ℝ) < k * y then (1 : ℝ) / (k * y) else 0) ≤ R / y := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k hk ↦ ?_).trans ?_
    · have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : ((Finset.Icc 1 N_m).filter fun m : ℕ ↦ (m : ℝ) < k * y) ⊆
          Finset.Icc 1 ⌊(k : ℝ) * y⌋₊ := fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        exact ⟨hm.1.1, Nat.le_floor hm.2.le⟩
      have hc := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)
      rw [Nat.card_Icc, show ⌊(k : ℝ) * y⌋₊ + 1 - 1 = ⌊(k : ℝ) * y⌋₊ by omega] at hc
      calc _ ≤ ((k : ℝ) * y) * (1 / (k * y)) :=
            mul_le_mul_of_nonneg_right (hc.trans (Nat.floor_le (mul_nonneg hk_pos.le hy.le)))
              (by positivity)
        _ = 1 := by field_simp
    · rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show N_c + 1 - 1 = N_c by omega, mul_one]
      exact hNc
  calc _ ≤ (∑ k ∈ Finset.Icc 1 N_c, ∑ m ∈ Finset.Icc 1 N_m, _) + _ := hsplit
    _ ≤ R / y + R / y := add_le_add h1 h2
    _ = 2 * R / y := by ring

private lemma sl2z_conj_quad_abs_le {z : ℍ} {X : ℝ} (hX : 1 ≤ X) {γ : SL(2, ℤ)}
    (hγ : UpperHalfPlane.hypInvariant z (γ • z) ≤ X) (hc : γ 1 0 ≠ 0) :
    let C : ℝ := (γ 1 0 : ℝ) * z.im
    let D : ℝ := (γ 1 0 : ℝ) * z.re + γ 1 1
    |((γ 0 0 : ℝ) - (γ 1 0 : ℝ) * z.re) - D / (C ^ 2 + D ^ 2)| ≤
      |C| * Real.sqrt (4 * X + 2) / Real.sqrt (C ^ 2 + D ^ 2) := by
  intro C D
  set R : ℝ := Real.sqrt (4 * X + 2)
  set A : ℝ := (γ 0 0 : ℝ) - (γ 1 0 : ℝ) * z.re
  set B : ℝ := (-(γ 1 0 : ℝ) * z.re ^ 2 + ((γ 0 0 : ℝ) - γ 1 1) * z.re + γ 0 1) / z.im
  have hC_ne : C ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hc) z.im_ne_zero
  have hCD_pos : 0 < C ^ 2 + D ^ 2 := by positivity
  have hB : B = (A * D - 1) / C := by
    have hdiv := UpperHalfPlane.toSL2R_inv_mul_sl2z_mul_01_eq_div z hc
    rw [UpperHalfPlane.toSL2R_inv_mul_sl2z_mul_00,
      UpperHalfPlane.toSL2R_inv_mul_sl2z_mul_01,
      UpperHalfPlane.toSL2R_inv_mul_sl2z_mul_10,
      UpperHalfPlane.toSL2R_inv_mul_sl2z_mul_11] at hdiv
    exact hdiv
  have h4 : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 ≤ R ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    linarith [UpperHalfPlane.four_mul_hypInvariant_sl2z_smul_add_two z γ]
  have hquad : A ^ 2 + B ^ 2 =
      ((C ^ 2 + D ^ 2) / C ^ 2) * (A - D / (C ^ 2 + D ^ 2)) ^ 2 + 1 / (C ^ 2 + D ^ 2) := by
    rw [hB]; field_simp [hC_ne, hCD_pos.ne']; ring
  have h1 : ((C ^ 2 + D ^ 2) / C ^ 2) * (A - D / (C ^ 2 + D ^ 2)) ^ 2 ≤ R ^ 2 := by
    have : 0 ≤ 1 / (C ^ 2 + D ^ 2) := by positivity
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C ^ 2 / (C ^ 2 + D ^ 2))
  have hlhs : (C ^ 2 / (C ^ 2 + D ^ 2)) *
      (((C ^ 2 + D ^ 2) / C ^ 2) * (A - D / (C ^ 2 + D ^ 2)) ^ 2) =
      (A - D / (C ^ 2 + D ^ 2)) ^ 2 := by field_simp [hC_ne, hCD_pos.ne']
  have hrhs : (C ^ 2 / (C ^ 2 + D ^ 2)) * R ^ 2 =
      (|C| * R / Real.sqrt (C ^ 2 + D ^ 2)) ^ 2 := by
    conv_rhs => rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt hCD_pos.le]
    ring
  rw [hlhs, hrhs] at h2
  exact (Real.le_sqrt_of_sq_le (by rwa [sq_abs])).trans_eq (Real.sqrt_sq (by positivity))

private lemma fiber_c_ne_zero_card_le (z : ℍ) {X : ℝ} (hX : 1 ≤ X) (F : Finset SL(2, ℤ))
    (hF : ∀ γ ∈ F, UpperHalfPlane.hypInvariant z (γ • z) ≤ X) {c d : ℤ} (hc : c ≠ 0) :
    ((F.filter fun γ ↦ γ 1 0 = c ∧ γ 1 1 = d).card : ℝ) ≤
      1 + 2 * z.im * Real.sqrt (4 * X + 2) /
        Real.sqrt (((c : ℝ) * z.im) ^ 2 + ((c : ℝ) * z.re + d) ^ 2) := by
  set Fcd := F.filter fun γ ↦ γ 1 0 = c ∧ γ 1 1 = d
  set R : ℝ := Real.sqrt (4 * X + 2)
  set C : ℝ := (c : ℝ) * z.im; set D : ℝ := (c : ℝ) * z.re + d
  have hCD_pos : 0 < C ^ 2 + D ^ 2 := by
    have : C ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hc) z.im_ne_zero
    positivity
  have hw_nn : 0 ≤ z.im * R / Real.sqrt (C ^ 2 + D ^ 2) := by positivity
  rcases Fcd.eq_empty_or_nonempty with h_empty | ⟨γ₀, hγ₀⟩
  · rw [h_empty, Finset.card_empty, Nat.cast_zero]; positivity
  have hc₀ : γ₀ 1 0 = c := (Finset.mem_filter.mp hγ₀).2.1
  have hd₀ : γ₀ 1 1 = d := (Finset.mem_filter.mp hγ₀).2.2
  have hdet₀ : γ₀ 0 0 * d - γ₀ 0 1 * c = 1 := by
    have := γ₀.det_coe; rw [Matrix.det_fin_two, hc₀, hd₀] at this; exact this
  have hcop : IsCoprime c d := ⟨-γ₀ 0 1, γ₀ 0 0, by linarith⟩
  have hdvd_of : ∀ γ ∈ Fcd, c ∣ (γ 0 0 - γ₀ 0 0) := fun γ hγ ↦ by
    have hm := Finset.mem_filter.mp hγ
    have hdet := γ.det_coe; rw [Matrix.det_fin_two, hm.2.1, hm.2.2] at hdet
    exact hcop.dvd_of_dvd_mul_right ⟨γ 0 1 - γ₀ 0 1, by linarith⟩
  set w : ℝ := z.im * R / Real.sqrt (C ^ 2 + D ^ 2)
  set A₀ : ℝ := D / (C ^ 2 + D ^ 2)
  set u : ℝ := -(((γ₀ 0 0 : ℝ) - (c : ℝ) * z.re) - A₀) / (c : ℝ)
  let φ : SL(2, ℤ) → ℤ := fun γ ↦ (γ 0 0 - γ₀ 0 0) / c
  have hsub : ∀ γ ∈ Fcd, φ γ ∈ Finset.Icc ⌈u - w⌉ ⌊u + w⌋ := fun γ hγ ↦ by
    have hm := Finset.mem_filter.mp hγ
    have hmul_c : ((φ γ : ℤ) : ℝ) * (c : ℝ) = (γ 0 0 : ℝ) - (γ₀ 0 0 : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel (hdvd_of γ hγ)
    have hquad := sl2z_conj_quad_abs_le hX (hF γ hm.1) (hm.2.1.symm ▸ hc)
    rw [hm.2.1, hm.2.2] at hquad
    have hc_real : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have hφ_eq : ((φ γ : ℤ) : ℝ) - u = ((γ 0 0 : ℝ) - (c : ℝ) * z.re - A₀) / (c : ℝ) := by
      dsimp [u]; field_simp [hc_real]; linarith
    have hC_abs : |C| = |(c : ℝ)| * z.im := by
      rw [show C = (c : ℝ) * z.im from rfl, abs_mul, abs_of_pos z.im_pos]
    have hc_pos : 0 < |(c : ℝ)| := abs_pos.mpr hc_real
    have habs : |((φ γ : ℤ) : ℝ) - u| ≤ w := by
      rw [hφ_eq, abs_div]
      calc _ ≤ (|C| * R / Real.sqrt (C ^ 2 + D ^ 2)) / |(c : ℝ)| :=
            div_le_div_of_nonneg_right hquad hc_pos.le
        _ = w := by rw [hC_abs]; dsimp [w]; field_simp [hc_pos.ne']
    exact mem_Icc_of_abs_sub_le habs
  have hinj : Set.InjOn φ (Fcd : Set SL(2, ℤ)) := fun γ₁ h₁ γ₂ h₂ hφ ↦ by
    have hm₁ := Finset.mem_filter.mp h₁; have hm₂ := Finset.mem_filter.mp h₂
    have hdet₁ := γ₁.det_coe; rw [Matrix.det_fin_two, hm₁.2.1, hm₁.2.2] at hdet₁
    have hdet₂ := γ₂.det_coe; rw [Matrix.det_fin_two, hm₂.2.1, hm₂.2.2] at hdet₂
    have ha₁ : γ₁ 0 0 - γ₀ 0 0 = φ γ₁ * c := (Int.ediv_mul_cancel (hdvd_of γ₁ h₁)).symm
    have ha₂ : γ₂ 0 0 - γ₀ 0 0 = φ γ₂ * c := (Int.ediv_mul_cancel (hdvd_of γ₂ h₂)).symm
    have hmul_eq : φ γ₁ * c = φ γ₂ * c := congrArg (· * c) hφ
    have h00 : γ₁ 0 0 = γ₂ 0 0 := by linarith
    have h01 : γ₁ 0 1 = γ₂ 0 1 := by
      rw [h00] at hdet₁
      rcases mul_eq_zero.mp (by linarith : (γ₁ 0 1 - γ₂ 0 1) * c = 0) with h | h
      · linarith
      · exact absurd h hc
    ext i j; fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact hm₁.2.1.trans hm₂.2.1.symm
    · exact hm₁.2.2.trans hm₂.2.2.symm
  have hcard : (Fcd.card : ℝ) ≤ ((Finset.Icc ⌈u - w⌉ ⌊u + w⌋).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn φ hsub hinj
  have hfl := finset_Icc_int_card_le u w hw_nn
  rw [show 2 * w + 1 = 1 + 2 * z.im * R / Real.sqrt (C ^ 2 + D ^ 2) by dsimp [w]; ring] at hfl
  exact hcard.trans hfl

private lemma sum_d_bound_for_c (z : ℍ) {X : ℝ} (hX : 1 ≤ X) {c : ℤ} (hc : c ≠ 0) :
    ∑ d ∈ Finset.Icc ⌈-(c : ℝ) * z.re - Real.sqrt (4 * X + 2)⌉
        ⌊-(c : ℝ) * z.re + Real.sqrt (4 * X + 2)⌋,
      (1 + 2 * z.im * Real.sqrt (4 * X + 2) /
        Real.sqrt (((c : ℝ) * z.im) ^ 2 + ((c : ℝ) * z.re + d) ^ 2)) ≤
      (2 * Real.sqrt (4 * X + 2) + 1) + 4 * Real.sqrt (4 * X + 2) / |(c : ℝ)| +
        4 * z.im * Real.sqrt (4 * X + 2) * ∑ m ∈ Finset.Icc 1 ⌊Real.sqrt (4 * X + 2)⌋₊,
          1 / Real.sqrt ((|(c : ℝ)| * z.im) ^ 2 + (m : ℝ) ^ 2) := by
  set R : ℝ := Real.sqrt (4 * X + 2)
  set N_m : ℕ := ⌊R⌋₊; set α : ℝ := -(c : ℝ) * z.re; set D_c := Finset.Icc ⌈α - R⌉ ⌊α + R⌋
  have hD_card : (D_c.card : ℝ) ≤ 2 * R + 1 := finset_Icc_int_card_le α R (Real.sqrt_nonneg _)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, add_assoc (2 * R + 1)]
  refine add_le_add hD_card ?_
  set f : ℤ → ℝ := fun d ↦
    2 * z.im * R / Real.sqrt (((c : ℝ) * z.im) ^ 2 + ((c : ℝ) * z.re + d) ^ 2)
  have hf_nn : ∀ d : ℤ, 0 ≤ f d := fun d ↦ by positivity
  let S_neg := (Finset.range (N_m + 1)).image (fun m : ℕ ↦ ⌊α⌋ - (m : ℤ))
  let S_pos := (Finset.range (N_m + 1)).image (fun m : ℕ ↦ ⌊α⌋ + 1 + (m : ℤ))
  have hsub : D_c ⊆ S_neg ∪ S_pos := fun d hd ↦ by
    rw [Finset.mem_Icc] at hd
    have hdl : α - R ≤ (d : ℝ) := (Int.le_ceil _).trans (Int.cast_le.mpr hd.1)
    have hdu : (d : ℝ) ≤ α + R := (Int.cast_le.mpr hd.2).trans (Int.floor_le _)
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases hle : d ≤ ⌊α⌋
    · left; refine ⟨(⌊α⌋ - d).toNat, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),
        by omega⟩
      have hnn : (((⌊α⌋ - d).toNat : ℕ) : ℝ) = ((⌊α⌋ - d : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hnn, Int.cast_sub]; linarith [Int.floor_le α]
    · right; refine ⟨(d - (⌊α⌋ + 1)).toNat, Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor ?_)), by omega⟩
      have hnn : (((d - (⌊α⌋ + 1)).toNat : ℕ) : ℝ) = ((d - (⌊α⌋ + 1) : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hnn, Int.cast_sub, Int.cast_add, Int.cast_one]; linarith [Int.lt_floor_add_one α]
  have hsum_cov : ∑ d ∈ D_c, f d ≤
      ∑ m ∈ Finset.range (N_m + 1), f (⌊α⌋ - (m : ℤ)) +
      ∑ m ∈ Finset.range (N_m + 1), f (⌊α⌋ + 1 + (m : ℤ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦ hf_nn d).trans
      ((sum_union_le_of_nonneg S_neg S_pos hf_nn).trans
        (add_le_add (sum_image_le_of_nonneg _ _ hf_nn) (sum_image_le_of_nonneg _ _ hf_nn)))
  have hc_pos : 0 < |(c : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hc)
  have h0_bound : ∀ d : ℤ, f d ≤ 2 * R / |(c : ℝ)| := fun d ↦ by
    have hden : |(c : ℝ)| * z.im ≤
        Real.sqrt (((c : ℝ) * z.im) ^ 2 + ((c : ℝ) * z.re + d) ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_; rw [mul_pow, sq_abs, mul_pow]
      exact le_add_of_nonneg_right (sq_nonneg ((c : ℝ) * z.re + d))
    calc f d ≤ 2 * z.im * R / (|(c : ℝ)| * z.im) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hc_pos z.im_pos) hden
      _ = 2 * R / |(c : ℝ)| := by field_simp [z.im_ne_zero, hc_pos.ne']
  have hm_bound : ∀ m ∈ Finset.Icc 1 N_m, ∀ d : ℤ, (m : ℝ) ≤ |((c : ℝ) * z.re + d)| →
      f d ≤ 2 * z.im * R / Real.sqrt ((|(c : ℝ)| * z.im) ^ 2 + (m : ℝ) ^ 2) :=
    fun m hm d hd ↦ by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt ?_)
      have hsq : (m : ℝ) ^ 2 ≤ ((c : ℝ) * z.re + d) ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg (by linarith)])
      rw [mul_pow, sq_abs, ← mul_pow]; linarith
  have hm_neg : ∀ m ∈ Finset.Icc 1 N_m,
      f (⌊α⌋ - (m : ℤ)) ≤ 2 * z.im * R / Real.sqrt ((|(c : ℝ)| * z.im) ^ 2 + (m : ℝ) ^ 2) :=
    fun m hm ↦ hm_bound m hm _ <| by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have h1 : (m : ℝ) ≤ α - ((⌊α⌋ - (m : ℤ) : ℤ) : ℝ) := by
        push_cast; linarith [Int.floor_le α]
      have h2 : |((c : ℝ) * z.re + ((⌊α⌋ - (m : ℤ) : ℤ) : ℝ))| =
          |α - ((⌊α⌋ - (m : ℤ) : ℤ) : ℝ)| := by dsimp [α]; rw [← abs_neg]; congr 1; ring
      rw [h2, abs_of_nonneg (by linarith)]; exact h1
  have hm_pos : ∀ m ∈ Finset.Icc 1 N_m,
      f (⌊α⌋ + 1 + (m : ℤ)) ≤
        2 * z.im * R / Real.sqrt ((|(c : ℝ)| * z.im) ^ 2 + (m : ℝ) ^ 2) :=
    fun m hm ↦ hm_bound m hm _ <| by
      have h1 : (m : ℝ) ≤ ((c : ℝ) * z.re + ((⌊α⌋ + 1 + (m : ℤ) : ℤ) : ℝ)) := by
        push_cast; linarith [Int.lt_floor_add_one α]
      exact h1.trans (le_abs_self _)
  have hrange_split : ∀ g : ℕ → ℝ,
      ∑ m ∈ Finset.range (N_m + 1), g m = g 0 + ∑ m ∈ Finset.Icc 1 N_m, g m := fun g ↦ by
    have hs : Finset.range (N_m + 1) = insert 0 (Finset.Icc 1 N_m) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hs, Finset.sum_insert (by simp)]
  rw [hrange_split (fun m ↦ f (⌊α⌋ - (m : ℤ))),
    hrange_split (fun m ↦ f (⌊α⌋ + 1 + (m : ℤ)))] at hsum_cov
  simp only [Nat.cast_zero, sub_zero, add_zero] at hsum_cov
  have h1 := hsum_cov.trans (add_le_add (add_le_add (h0_bound ⌊α⌋) (Finset.sum_le_sum hm_neg))
    (add_le_add (h0_bound (⌊α⌋ + 1)) (Finset.sum_le_sum hm_pos)))
  have hmul : 2 * ∑ m ∈ Finset.Icc 1 N_m,
        2 * z.im * R / Real.sqrt ((|(c : ℝ)| * z.im) ^ 2 + (m : ℝ) ^ 2) =
      4 * z.im * R * ∑ m ∈ Finset.Icc 1 N_m,
        1 / Real.sqrt ((|(c : ℝ)| * z.im) ^ 2 + (m : ℝ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  calc ∑ d ∈ D_c, f d
      ≤ 2 * R / |(c : ℝ)| + ∑ i ∈ Finset.Icc 1 N_m,
          2 * z.im * R / Real.sqrt ((|(c : ℝ)| * z.im) ^ 2 + (i : ℝ) ^ 2) +
          (2 * R / |(c : ℝ)| + ∑ i ∈ Finset.Icc 1 N_m,
            2 * z.im * R / Real.sqrt ((|(c : ℝ)| * z.im) ^ 2 + (i : ℝ) ^ 2)) := h1
    _ = 4 * R / |(c : ℝ)| + 4 * z.im * R * ∑ m ∈ Finset.Icc 1 N_m,
          1 / Real.sqrt ((|(c : ℝ)| * z.im) ^ 2 + (m : ℝ) ^ 2) := by
        rw [← hmul]; ring

private lemma card_c_eq_zero_le (z : ℍ) {X : ℝ} (hX : 1 ≤ X) (F : Finset SL(2, ℤ))
    (hF : ∀ γ ∈ F, UpperHalfPlane.hypInvariant z (γ • z) ≤ X) :
    ((F.filter fun γ ↦ γ 1 0 = 0).card : ℝ) ≤ 4 * z.im * Real.sqrt (4 * X + 2) + 2 := by
  set F₀ := F.filter fun γ ↦ γ 1 0 = 0
  set R : ℝ := Real.sqrt (4 * X + 2); set B := Finset.Icc ⌈-(z.im * R)⌉ ⌊z.im * R⌋
  have hd_eq : ∀ γ : SL(2, ℤ), γ 1 0 = 0 →
      (γ 0 0 = 1 ∧ γ 1 1 = 1) ∨ (γ 0 0 = -1 ∧ γ 1 1 = -1) := fun γ hc0 ↦ by
    have hdet := γ.det_coe; rw [Matrix.det_fin_two, hc0] at hdet
    exact Int.eq_one_or_neg_one_of_mul_eq_one' (by linarith)
  have hsub : ∀ γ ∈ F₀, (γ 0 0, γ 0 1) ∈ ({(1 : ℤ), -1} : Finset ℤ) ×ˢ B := fun γ hγ ↦ by
    have hm := Finset.mem_filter.mp hγ; have had := hd_eq γ hm.2
    have ha_mem : γ 0 0 ∈ ({(1 : ℤ), -1} : Finset ℤ) := by
      rcases had with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp [ha]
    have ha_eq_d : γ 0 0 = γ 1 1 := by rcases had with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;> linarith
    obtain ⟨_, _, _, hB⟩ := entries_bound_of_hypInvariant_le (hF γ hm.1)
    have hB' : |(γ 0 1 : ℝ)| / z.im ≤ R := by simpa [hm.2, ha_eq_d] using hB
    have hb_bound : |(γ 0 1 : ℝ)| ≤ z.im * R := by linarith [(div_le_iff₀ z.im_pos).mp hB']
    rw [abs_le] at hb_bound
    exact Finset.mem_product.mpr ⟨ha_mem, Finset.mem_Icc.mpr
      ⟨Int.ceil_le.mpr hb_bound.1, Int.le_floor.mpr hb_bound.2⟩⟩
  have hinj : Set.InjOn (fun γ : SL(2, ℤ) ↦ (γ 0 0, γ 0 1)) (F₀ : Set SL(2, ℤ)) :=
    fun γ₁ h₁ γ₂ h₂ heq ↦ by
      have hc₁ := (Finset.mem_filter.mp h₁).2; have hc₂ := (Finset.mem_filter.mp h₂).2
      have hd₁ : γ₁ 1 1 = γ₁ 0 0 := by rcases hd_eq γ₁ hc₁ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
      have hd₂ : γ₂ 1 1 = γ₂ 0 0 := by rcases hd_eq γ₂ hc₂ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
      rcases Prod.mk.inj heq with ⟨h00, h01⟩
      ext i j; fin_cases i <;> fin_cases j <;> dsimp
      · exact h00
      · exact h01
      · exact hc₁.trans hc₂.symm
      · exact hd₁.trans (h00.trans hd₂.symm)
  have hc_le : (F₀.card : ℝ) ≤ ((({(1 : ℤ), -1} : Finset ℤ) ×ˢ B).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn (fun γ : SL(2, ℤ) ↦ (γ 0 0, γ 0 1)) hsub hinj
  have h2 : (({(1 : ℤ), -1} : Finset ℤ).card : ℝ) = 2 := by simp
  have hBc := finset_Icc_int_card_le 0 (z.im * R) (by positivity)
  rw [zero_sub, zero_add] at hBc; rw [Finset.card_product, Nat.cast_mul, h2] at hc_le; linarith

/-- Quantitative counting bound for `SL(2, ℤ)` orbits of a point `z` with `√3 / 2 ≤ z.im`:
for `1 ≤ X`, `#{γ ∈ SL(2, ℤ) | hypInvariant z (γ • z) ≤ X} ≤ 256 * z.im * X`. -/
theorem ncard_sl2z_hypInvariant_le {z : ℍ} (hz : Real.sqrt 3 / 2 ≤ z.im) {X : ℝ} (hX : 1 ≤ X) :
    (({γ : SL(2, ℤ) | UpperHalfPlane.hypInvariant z (γ • z) ≤ X}).ncard : ℝ) ≤
      256 * z.im * X := by
  have hfin := finite_sl2z_hypInvariant_le z z X
  set F : Finset SL(2, ℤ) := hfin.toFinset
  have hF_mem : ∀ γ ∈ F, UpperHalfPlane.hypInvariant z (γ • z) ≤ X := fun γ hγ ↦ by
    simpa [F] using hγ
  rw [Set.ncard_eq_toFinset_card _ hfin]
  set M : ℝ := 4 * X + 2; set R : ℝ := Real.sqrt M
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR_sq : R ^ 2 = M := Real.sq_sqrt (by linarith)
  set F₀ := F.filter fun γ : SL(2, ℤ) ↦ γ 1 0 = 0
  set F₁ := F.filter fun γ : SL(2, ℤ) ↦ γ 1 0 ≠ 0
  have hsplit : (F.card : ℝ) ≤ (F₀.card : ℝ) + (F₁.card : ℝ) := by
    have hsub : F ⊆ F₀ ∪ F₁ := fun γ hγ ↦ by
      by_cases hc : γ 1 0 = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hc⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hF₀_card : (F₀.card : ℝ) ≤ 4 * z.im * R + 2 := card_c_eq_zero_le z hX F hF_mem
  set N_c : ℕ := ⌊R / z.im⌋₊; set N_m : ℕ := ⌊R⌋₊
  let C_set : Finset ℤ :=
    (Finset.Icc 1 N_c).image (fun k : ℕ ↦ (k : ℤ)) ∪
      (Finset.Icc 1 N_c).image (fun k : ℕ ↦ -(k : ℤ))
  let D_set : ℤ → Finset ℤ := fun c ↦ Finset.Icc ⌈-(c : ℝ) * z.re - R⌉ ⌊-(c : ℝ) * z.re + R⌋
  have hC_ne : ∀ c ∈ C_set, c ≠ 0 := fun c hc_mem ↦ by
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hc_mem
    rcases hc_mem with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;>
      have hk1 := (Finset.mem_Icc.mp hk).1 <;> omega
  have hF₁_cov : F₁ ⊆ C_set.biUnion fun c ↦
      (D_set c).biUnion fun d ↦ F₁.filter fun γ : SL(2, ℤ) ↦ γ 1 0 = c ∧ γ 1 1 = d :=
    fun γ hγ ↦ by
    have hm := Finset.mem_filter.mp hγ
    obtain ⟨hC, hD, _, _⟩ := entries_bound_of_hypInvariant_le (hF_mem γ hm.1)
    have hk_nat : (γ 1 0).natAbs ∈ Finset.Icc 1 N_c := by
      rw [Finset.mem_Icc]
      refine ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm.2),
        Nat.le_floor (by simpa [Nat.cast_natAbs] using (le_div_iff₀ z.im_pos).mpr hC)⟩
    have hc_mem : γ 1 0 ∈ C_set := by
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases Int.natAbs_eq (γ 1 0) with hp | hn
      · exact Or.inl ⟨_, hk_nat, hp.symm⟩
      · exact Or.inr ⟨_, hk_nat, by linarith⟩
    have hd_mem : γ 1 1 ∈ D_set (γ 1 0) := mem_Icc_of_abs_sub_le <| by
      calc |((γ 1 1 : ℤ) : ℝ) - -(γ 1 0 : ℝ) * z.re|
          = |(γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ)| := by congr 1; ring
        _ ≤ R := hD
    exact Finset.mem_biUnion.mpr ⟨_, hc_mem, Finset.mem_biUnion.mpr ⟨_, hd_mem,
      Finset.mem_filter.mpr ⟨hγ, rfl, rfl⟩⟩⟩
  have hF₁_sum : (F₁.card : ℝ) ≤ ∑ c ∈ C_set, ∑ d ∈ D_set c,
      ((F₁.filter fun γ ↦ γ 1 0 = c ∧ γ 1 1 = d).card : ℝ) := by
    have hc1 := (Finset.card_le_card hF₁_cov).trans Finset.card_biUnion_le
    have hc2 : ∀ c ∈ C_set,
        ((D_set c).biUnion fun d ↦ F₁.filter fun γ ↦ γ 1 0 = c ∧ γ 1 1 = d).card ≤
          ∑ d ∈ D_set c, (F₁.filter fun γ ↦ γ 1 0 = c ∧ γ 1 1 = d).card :=
      fun _ _ ↦ Finset.card_biUnion_le
    exact_mod_cast hc1.trans (Finset.sum_le_sum hc2)
  let g_c : ℤ → ℝ := fun c ↦
    (2 * R + 1) + 4 * R / |(c : ℝ)| +
      4 * z.im * R * ∑ m ∈ Finset.Icc 1 N_m, 1 / Real.sqrt ((|(c : ℝ)| * z.im) ^ 2 + (m : ℝ) ^ 2)
  have hg_nn : ∀ c : ℤ, 0 ≤ g_c c := fun c ↦ by positivity
  have hF₁_c_sum : (F₁.card : ℝ) ≤ ∑ c ∈ C_set, g_c c :=
    hF₁_sum.trans (Finset.sum_le_sum fun c hc_mem ↦
      (Finset.sum_le_sum fun d _ ↦ fiber_c_ne_zero_card_le z hX F₁
        (fun γ hγ ↦ hF_mem γ (Finset.mem_filter.mp hγ).1) (hC_ne c hc_mem)).trans
        (sum_d_bound_for_c z hX (hC_ne c hc_mem)))
  have hC_cov : ∑ c ∈ C_set, g_c c ≤ ∑ k ∈ Finset.Icc 1 N_c, (g_c (k : ℤ) + g_c (-(k : ℤ))) :=
    (sum_union_le_of_nonneg _ _ hg_nn).trans ((add_le_add
      (sum_image_le_of_nonneg _ _ hg_nn) (sum_image_le_of_nonneg _ _ hg_nn)).trans_eq
      (Finset.sum_add_distrib).symm)
  have hsymm : ∀ k : ℕ, g_c (k : ℤ) + g_c (-(k : ℤ)) =
      2 * (2 * R + 1) + 8 * R / (k : ℝ) +
        8 * z.im * R * ∑ m ∈ Finset.Icc 1 N_m, 1 / Real.sqrt (((k : ℝ) * z.im) ^ 2 + (m : ℝ) ^ 2) :=
    fun k ↦ by
      have ha1 : |((k : ℤ) : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
      have ha2 : |((-(k : ℤ) : ℤ) : ℝ)| = (k : ℝ) := by rw [Int.cast_neg, abs_neg]; exact ha1
      dsimp [g_c]; rw [ha1, ha2]; ring
  have hF₁_k_sum : (F₁.card : ℝ) ≤ (N_c : ℝ) * (2 * (2 * R + 1)) +
      8 * R * (∑ k ∈ Finset.Icc 1 N_c, (1 : ℝ) / k) +
      8 * z.im * R * ∑ k ∈ Finset.Icc 1 N_c, ∑ m ∈ Finset.Icc 1 N_m,
        (1 : ℝ) / Real.sqrt (((k : ℝ) * z.im) ^ 2 + (m : ℝ) ^ 2) := by
    have h1 := hF₁_c_sum.trans hC_cov
    simp_rw [hsymm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
      show N_c + 1 - 1 = N_c by omega] at h1
    rw [show ∑ k ∈ Finset.Icc 1 N_c, 8 * R / (k : ℝ) =
        8 * R * ∑ k ∈ Finset.Icc 1 N_c, (1 : ℝ) / k by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      show ∑ k ∈ Finset.Icc 1 N_c, 8 * z.im * R * ∑ m ∈ Finset.Icc 1 N_m,
          1 / Real.sqrt (((k : ℝ) * z.im) ^ 2 + (m : ℝ) ^ 2) =
        8 * z.im * R * ∑ k ∈ Finset.Icc 1 N_c, ∑ m ∈ Finset.Icc 1 N_m,
          (1 : ℝ) / Real.sqrt (((k : ℝ) * z.im) ^ 2 + (m : ℝ) ^ 2) by rw [Finset.mul_sum]] at h1
    exact h1
  have hy_sq : (3 / 4 : ℝ) ≤ z.im ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hz 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at this; linarith
  have hy_ge_56 : (5 / 6 : ℝ) ≤ z.im := le_of_sq_le_sq (by linarith) z.im_pos.le
  have hy_inv_le : 1 / z.im ≤ (4 / 3 : ℝ) * z.im := (div_le_iff₀ z.im_pos).mpr (by linarith)
  have hinv_sqrt_y : 1 / Real.sqrt z.im ≤ (5 / 4 : ℝ) * z.im := by
    have hs_pos : 0 < Real.sqrt z.im := Real.sqrt_pos.mpr z.im_pos
    rw [div_le_iff₀ hs_pos, ← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
      (show 4 ≠ 0 by norm_num)]
    have h4 : ((5 / 4 : ℝ) * z.im * Real.sqrt z.im) ^ 4 =
        (625 / 256 : ℝ) * z.im ^ 4 * (Real.sqrt z.im ^ 2) ^ 2 := by ring
    rw [h4, Real.sq_sqrt z.im_pos.le]
    have hy6 : (27 / 64 : ℝ) ≤ z.im ^ 6 := by
      have : (z.im ^ 2) ^ 3 ≥ (3 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hy_sq 3; linarith
    nlinarith [show (625 / 256 : ℝ) * z.im ^ 4 * z.im ^ 2 = (625 / 256 : ℝ) * z.im ^ 6 by ring]
  have hR_ge_125 : (12 / 5 : ℝ) ≤ R := Real.le_sqrt_of_sq_le (by linarith)
  have hR_le_3X : R ≤ 3 * X := by nlinarith [show R * 2 ≤ R * R by nlinarith]
  have hsqrtR_le : Real.sqrt R ≤ (2 / 3 : ℝ) * R :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hNc_le : (N_c : ℝ) ≤ R / z.im := Nat.floor_le (div_nonneg hR_pos.le z.im_pos.le)
  have hNm_le : (N_m : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have hterm0 : (F₀.card : ℝ) ≤ 15 * z.im * X := by nlinarith
  have hterm1 : (N_c : ℝ) * (2 * (2 * R + 1)) ≤ 40 * z.im * X := by
    have h4M : 4 * M + 2 * R ≤ 30 * X := by dsimp only [M]; linarith
    have h1 : (N_c : ℝ) * (2 * (2 * R + 1)) ≤ (4 * M + 2 * R) * (1 / z.im) := by
      calc _ ≤ (R / z.im) * (4 * R + 2) :=
            mul_le_mul hNc_le (by linarith) (by positivity) (by positivity)
        _ = (4 * M + 2 * R) * (1 / z.im) := by rw [← hR_sq]; ring
    exact h1.trans ((mul_le_mul h4M hy_inv_le (by positivity) (by positivity)).trans_eq (by ring))
  have hterm2 : 8 * R * (∑ k ∈ Finset.Icc 1 N_c, (1 : ℝ) / k) ≤ 80 * z.im * X := by
    have hs3 : Real.sqrt (R / z.im) = Real.sqrt R * (1 / Real.sqrt z.im) := by
      rw [Real.sqrt_div hR_pos.le, one_div, div_eq_mul_inv]
    have hprod : R * (Real.sqrt R * (1 / Real.sqrt z.im)) ≤
        R * ((2 / 3 : ℝ) * R * ((5 / 4 : ℝ) * z.im)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hsqrtR_le hinv_sqrt_y (by positivity) (by positivity))
        hR_pos.le
    have hstep : 16 * (R * ((2 / 3 : ℝ) * R * ((5 / 4 : ℝ) * z.im))) ≤ 80 * z.im * X := by
      have heq : 16 * (R * ((2 / 3 : ℝ) * R * ((5 / 4 : ℝ) * z.im))) = (40 / 3 : ℝ) * M * z.im := by
        rw [← hR_sq]; ring
      rw [heq]; nlinarith [show M ≤ 6 * X by linarith]
    calc _ ≤ 8 * R * (2 * Real.sqrt N_c) :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_div_le_two_mul_sqrt N_c) (by positivity)
      _ ≤ 8 * R * (2 * Real.sqrt (R / z.im)) := by gcongr
      _ = 16 * (R * (Real.sqrt R * (1 / Real.sqrt z.im))) := by rw [hs3]; ring
      _ ≤ 16 * (R * ((2 / 3 : ℝ) * R * ((5 / 4 : ℝ) * z.im))) := by linarith
      _ ≤ 80 * z.im * X := hstep
  have hterm3 : 8 * z.im * R * ∑ k ∈ Finset.Icc 1 N_c, ∑ m ∈ Finset.Icc 1 N_m,
      (1 : ℝ) / Real.sqrt (((k : ℝ) * z.im) ^ 2 + (m : ℝ) ^ 2) ≤ 116 * z.im * X := by
    have hd := double_sum_inv_sqrt_le z.im_pos N_c N_m hNc_le hNm_le
    calc _ ≤ 8 * z.im * R * (2 * R / z.im) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 16 * M := by rw [← hR_sq]; field_simp [z.im_ne_zero]; ring
      _ ≤ 96 * X := by linarith
      _ ≤ 96 * ((6 / 5 : ℝ) * z.im) * X := by nlinarith
      _ ≤ 116 * z.im * X := by nlinarith
  linarith

/-- Quantitative counting bound for `SL(2, ℤ)` orbits of a point `z` in the fundamental domain
`ModularGroup.fd`. -/
theorem ncard_sl2z_hypInvariant_le_of_mem_fd {z : ℍ} (hz : z ∈ fd) {X : ℝ} (hX : 1 ≤ X) :
    (({γ : SL(2, ℤ) | UpperHalfPlane.hypInvariant z (γ • z) ≤ X}).ncard : ℝ) ≤
      256 * z.im * X := by
  have h3 := three_le_four_mul_im_sq_of_mem_fd hz
  have him : Real.sqrt 3 / 2 ≤ z.im := le_of_sq_le_sq
    (by rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith) z.im_pos.le
  exact ncard_sl2z_hypInvariant_le him hX

/-! ### 4. Poincaré-Series Summability and `O(z.im)` Bounds -/

private lemma summable_and_tsum_one_add_hypInvariant_rpow_le {z : ℍ} (hz : Real.sqrt 3 / 2 ≤ z.im)
    {s : ℝ} (hs : 1 < s) :
    let f : SL(2, ℤ) → ℝ := fun γ ↦ (1 + UpperHalfPlane.hypInvariant z (γ • z)) ^ (-s)
    let C : ℝ := 256 * z.im + 512 * z.im * (1 - (2 : ℝ) ^ (1 - s))⁻¹
    Summable f ∧ ∑' γ : SL(2, ℤ), f γ ≤ C := by
  set f : SL(2, ℤ) → ℝ := fun γ ↦ (1 + UpperHalfPlane.hypInvariant z (γ • z)) ^ (-s)
  set C : ℝ := 256 * z.im + 512 * z.im * (1 - (2 : ℝ) ^ (1 - s))⁻¹
  have hf_nn : 0 ≤ f := fun γ ↦
    Real.rpow_nonneg (by linarith [UpperHalfPlane.hypInvariant_nonneg z (γ • z)]) _
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - s) := by positivity
  have hr_lt : (2 : ℝ) ^ (1 - s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum_le : ∀ F : Finset SL(2, ℤ), ∑ γ ∈ F, f γ ≤ C := fun F ↦ by
    classical
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ γ ∈ F, UpperHalfPlane.hypInvariant z (γ • z) ≤ (2 : ℝ) ^ N := by
      by_cases hne : F.Nonempty
      · obtain ⟨N, hMN⟩ := pow_unbounded_of_one_lt
          (F.sup' hne fun γ ↦ UpperHalfPlane.hypInvariant z (γ • z)) (by norm_num : (1 : ℝ) < 2)
        exact ⟨N, fun γ hγ ↦ (Finset.le_sup' (fun γ ↦ UpperHalfPlane.hypInvariant z (γ • z))
          hγ).trans hMN.le⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, fun γ hγ ↦ by simp [hne] at hγ⟩
    let B₀ := F.filter fun γ ↦ UpperHalfPlane.hypInvariant z (γ • z) ≤ 1
    let B : ℕ → Finset SL(2, ℤ) := fun n ↦ F.filter fun γ ↦
      (2 : ℝ) ^ n < UpperHalfPlane.hypInvariant z (γ • z) ∧
      UpperHalfPlane.hypInvariant z (γ • z) ≤ (2 : ℝ) ^ (n + 1)
    have hF_cov : F ⊆ B₀ ∪ (Finset.range N).biUnion B := fun γ hγ ↦ by
      rw [Finset.mem_union]
      by_cases h1 : UpperHalfPlane.hypInvariant z (γ • z) ≤ 1
      · exact Or.inl (Finset.mem_filter.mpr ⟨hγ, h1⟩)
      · right; push Not at h1
        have hu := hN γ hγ
        have hN_pos : 0 < N := by
          rcases Nat.eq_zero_or_pos N with rfl | hp
          · rw [pow_zero] at hu; linarith
          · exact hp
        let S := (Finset.range N).filter fun n ↦
          (2 : ℝ) ^ n < UpperHalfPlane.hypInvariant z (γ • z)
        have hS_ne : S.Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN_pos, by simpa⟩⟩
        set n := S.max' hS_ne
        have hn_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
        have hn_lt : n < N := Finset.mem_range.mp hn_mem.1
        have h_upper : UpperHalfPlane.hypInvariant z (γ • z) ≤ (2 : ℝ) ^ (n + 1) := by
          by_cases htop : n + 1 = N
          · rwa [htop]
          · by_contra hgt; push Not at hgt
            have hle := Finset.le_max' S (n + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
              (by omega), hgt⟩)
            dsimp only [n] at hle; omega
        exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Finset.mem_range.mp hn_mem.1),
          Finset.mem_filter.mpr ⟨hγ, hn_mem.2, h_upper⟩⟩
    have hsplit : ∑ γ ∈ F, f γ ≤ ∑ γ ∈ B₀, f γ + ∑ n ∈ Finset.range N, ∑ γ ∈ B n, f γ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hF_cov fun γ _ _ ↦ hf_nn γ).trans
        ((sum_union_le_of_nonneg B₀ ((Finset.range N).biUnion B) hf_nn).trans
          (add_le_add_right (sum_biUnion_le_of_nonneg (Finset.range N) B hf_nn) _))
    have hB₀_bound : ∑ γ ∈ B₀, f γ ≤ 256 * z.im := by
      have hB₀_sub : (B₀ : Set SL(2, ℤ)) ⊆
          {γ : SL(2, ℤ) | UpperHalfPlane.hypInvariant z (γ • z) ≤ 1} :=
        fun γ hγ ↦ (Finset.mem_filter.mp hγ).2
      have hc := Set.ncard_le_ncard hB₀_sub (finite_sl2z_hypInvariant_le z z 1)
      rw [Set.ncard_coe_finset] at hc
      have hcard : (B₀.card : ℝ) ≤ 256 * z.im :=
        (Nat.cast_le.mpr hc).trans (by simpa using ncard_sl2z_hypInvariant_le hz (le_refl 1))
      exact (Finset.sum_le_sum fun γ _ ↦ Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [UpperHalfPlane.hypInvariant_nonneg z (γ • z)]) (by linarith)).trans
        (by simpa using hcard)
    have hBn_bound : ∀ n ∈ Finset.range N,
        ∑ γ ∈ B n, f γ ≤ 512 * z.im * ((2 : ℝ) ^ (1 - s)) ^ n := fun n _ ↦ by
      have hterm : ∀ γ ∈ B n, f γ ≤ ((2 : ℝ) ^ (-s)) ^ n := fun γ hγ ↦ by
        have h2n : (2 : ℝ) ^ n ≤ 1 + UpperHalfPlane.hypInvariant z (γ • z) := by
          linarith [(Finset.mem_filter.mp hγ).2.1]
        have hpow_le := Real.rpow_le_rpow_of_nonpos (z := -s)
          (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) h2n (by linarith)
        have heq : ((2 : ℝ) ^ n) ^ (-s) = ((2 : ℝ) ^ (-s)) ^ n := by
          rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) n, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        exact hpow_le.trans_eq heq
      have hsub : (B n : Set SL(2, ℤ)) ⊆
          {γ : SL(2, ℤ) | UpperHalfPlane.hypInvariant z (γ • z) ≤ (2 : ℝ) ^ (n + 1)} :=
        fun γ hγ ↦ (Finset.mem_filter.mp hγ).2.2
      have hc := Set.ncard_le_ncard hsub (finite_sl2z_hypInvariant_le z z ((2 : ℝ) ^ (n + 1)))
      rw [Set.ncard_coe_finset] at hc
      have hcard : ((B n).card : ℝ) ≤ 256 * z.im * (2 : ℝ) ^ (n + 1) :=
        (Nat.cast_le.mpr hc).trans (ncard_sl2z_hypInvariant_le hz (one_le_pow₀ (by norm_num)))
      have hpow_eq : (2 : ℝ) ^ n * ((2 : ℝ) ^ (-s)) ^ n = ((2 : ℝ) ^ (1 - s)) ^ n := by
        rw [← mul_pow, show (2 : ℝ) * (2 : ℝ) ^ (-s) = (2 : ℝ) ^ (1 - s) by
          nth_rw 1 [← Real.rpow_one (2 : ℝ)]
          rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]]
      calc ∑ γ ∈ B n, f γ ≤ ((B n).card : ℝ) * ((2 : ℝ) ^ (-s)) ^ n :=
            (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (256 * z.im * (2 : ℝ) ^ (n + 1)) * ((2 : ℝ) ^ (-s)) ^ n :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 512 * z.im * ((2 : ℝ) ^ (1 - s)) ^ n := by
            rw [pow_succ]; linear_combination 512 * z.im * hpow_eq
    have htail : ∑ n ∈ Finset.range N, ∑ γ ∈ B n, f γ ≤
        512 * z.im * (1 - (2 : ℝ) ^ (1 - s))⁻¹ := by
      have hgeom : ∑ n ∈ Finset.range N, ((2 : ℝ) ^ (1 - s)) ^ n ≤ (1 - (2 : ℝ) ^ (1 - s))⁻¹ := by
        rw [Finset.range_eq_Ico]
        simpa [pow_zero, div_eq_mul_inv] using
          geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hr_pos.le hr_lt
      calc _ ≤ ∑ n ∈ Finset.range N, 512 * z.im * ((2 : ℝ) ^ (1 - s)) ^ n :=
            Finset.sum_le_sum hBn_bound
        _ = 512 * z.im * ∑ n ∈ Finset.range N, ((2 : ℝ) ^ (1 - s)) ^ n :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 512 * z.im * (1 - (2 : ℝ) ^ (1 - s))⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
    linarith
  exact ⟨summable_of_sum_le hf_nn hsum_le, Real.tsum_le_of_sum_le hf_nn hsum_le⟩

/-- Summability of the hyperbolic Poincaré series `(1 + hypInvariant w (γ • z)) ^ (-s)` over
`γ ∈ SL(2, ℤ)` for `s > 1`. -/
theorem summable_one_add_hypInvariant_rpow (z w : ℍ) {s : ℝ} (hs : 1 < s) :
    Summable fun γ : SL(2, ℤ) ↦ (1 + UpperHalfPlane.hypInvariant w (γ • z)) ^ (-s) := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd z
  set z₀ : ℍ := g • z
  have hz₀ : Real.sqrt 3 / 2 ≤ z₀.im := le_of_sq_le_sq
    (by rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith [three_le_four_mul_im_sq_of_mem_fd hg])
    z₀.im_pos.le
  let K : ℝ := 4 * (2 * UpperHalfPlane.hypInvariant z₀ w + 1)
  have hK_pos : 0 < K := by have := UpperHalfPlane.hypInvariant_nonneg z₀ w; positivity
  let heqv : SL(2, ℤ) ≃ SL(2, ℤ) := Equiv.mulRight g⁻¹
  have hshift : Summable fun γ : SL(2, ℤ) ↦
      K ^ s * (1 + UpperHalfPlane.hypInvariant z₀ (γ • z)) ^ (-s) := by
    have hcomp := (Equiv.summable_iff heqv).mpr
      ((summable_and_tsum_one_add_hypInvariant_rpow_le hz₀ hs).1.mul_left (K ^ s))
    refine hcomp.congr fun γ ↦ ?_
    dsimp only [Function.comp_def, z₀]
    rw [show heqv γ = γ * g⁻¹ from rfl, mul_smul, inv_smul_smul]
  refine Summable.of_nonneg_of_le (fun γ ↦ Real.rpow_nonneg
    (by linarith [UpperHalfPlane.hypInvariant_nonneg w (γ • z)]) _) (fun γ ↦ ?_) hshift
  have hw_pos : 0 < 1 + UpperHalfPlane.hypInvariant w (γ • z) := by
    linarith [UpperHalfPlane.hypInvariant_nonneg w (γ • z)]
  have hz_pos : 0 < 1 + UpperHalfPlane.hypInvariant z₀ (γ • z) := by
    linarith [UpperHalfPlane.hypInvariant_nonneg z₀ (γ • z)]
  have h1 := Real.rpow_le_rpow_of_nonpos (z := -s) hz_pos
    (UpperHalfPlane.one_add_hypInvariant_le_mul z₀ w (γ • z)) (by linarith)
  rw [Real.mul_rpow hK_pos.le hw_pos.le] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hK_pos.le s)
  have hK_mul : K ^ s * K ^ (-s) = 1 := by
    rw [← Real.rpow_add hK_pos, add_neg_cancel, Real.rpow_zero]
  have heq : K ^ s * (K ^ (-s) * (1 + UpperHalfPlane.hypInvariant w (γ • z)) ^ (-s)) =
      (1 + UpperHalfPlane.hypInvariant w (γ • z)) ^ (-s) := by
    rw [← mul_assoc, hK_mul, one_mul]
  exact heq.symm.trans_le hmul

/-- Uniform `O(z.im)` bound on the `s = 2` Poincaré series when `√3 / 2 ≤ z.im`. -/
theorem tsum_one_add_hypInvariant_sq_inv_le {z : ℍ} (hz : Real.sqrt 3 / 2 ≤ z.im) :
    ∑' γ : SL(2, ℤ), (1 + UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 ≤ 1600 * z.im := by
  have h := (summable_and_tsum_one_add_hypInvariant_rpow_le hz (by norm_num : (1 : ℝ) < 2)).2
  have heq : (fun γ : SL(2, ℤ) ↦ (1 + UpperHalfPlane.hypInvariant z (γ • z)) ^ (-(2 : ℝ))) =
      fun γ : SL(2, ℤ) ↦ (1 + UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 := by
    ext γ
    have hpos : 0 < 1 + UpperHalfPlane.hypInvariant z (γ • z) := by
      linarith [UpperHalfPlane.hypInvariant_nonneg z (γ • z)]
    rw [show (-(2 : ℝ)) = (-((2 : ℕ) : ℝ)) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast, inv_pow]
  rw [heq] at h
  have hC : 256 * z.im + 512 * z.im * (1 - (2 : ℝ) ^ (1 - (2 : ℝ)))⁻¹ = 1280 * z.im := by
    rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]; ring
  exact (h.trans_eq hC).trans (by linarith [z.im_pos])

/-- Shifted `O(cosh (dist w z) ^ 2 * z.im)` bound on the `s = 2` Poincaré series for
`√3 / 2 ≤ z.im`. -/
theorem tsum_one_add_hypInvariant_sq_inv_le_of_dist (w z : ℍ) (hz : Real.sqrt 3 / 2 ≤ z.im) :
    ∑' γ : SL(2, ℤ), (1 + UpperHalfPlane.hypInvariant w (γ • z))⁻¹ ^ 2 ≤
      25600 * Real.cosh (dist w z) ^ 2 * z.im := by
  have hrpow : ∀ x : ℍ,
      (fun γ : SL(2, ℤ) ↦ (1 + UpperHalfPlane.hypInvariant x (γ • z)) ^ (-(2 : ℝ))) =
      fun γ : SL(2, ℤ) ↦ (1 + UpperHalfPlane.hypInvariant x (γ • z))⁻¹ ^ 2 := fun x ↦ by
    ext γ
    have hpos : 0 < 1 + UpperHalfPlane.hypInvariant x (γ • z) := by
      linarith [UpperHalfPlane.hypInvariant_nonneg x (γ • z)]
    rw [show (-(2 : ℝ)) = (-((2 : ℕ) : ℝ)) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast, inv_pow]
  have hs_w : Summable fun γ : SL(2, ℤ) ↦ (1 + UpperHalfPlane.hypInvariant w (γ • z))⁻¹ ^ 2 :=
    (hrpow w) ▸ summable_one_add_hypInvariant_rpow z w (by norm_num : (1 : ℝ) < 2)
  have hs_z : Summable fun γ : SL(2, ℤ) ↦
      16 * Real.cosh (dist w z) ^ 2 * (1 + UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 :=
    ((hrpow z) ▸ (summable_and_tsum_one_add_hypInvariant_rpow_le hz
      (by norm_num : (1 : ℝ) < 2)).1).mul_left _
  have hpw : ∀ γ : SL(2, ℤ), (1 + UpperHalfPlane.hypInvariant w (γ • z))⁻¹ ^ 2 ≤
      16 * Real.cosh (dist w z) ^ 2 * (1 + UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 :=
    fun γ ↦ by
      have htri := UpperHalfPlane.one_add_hypInvariant_le_mul z w (γ • z)
      rw [UpperHalfPlane.hypInvariant_comm z w,
        UpperHalfPlane.two_mul_hypInvariant_add_one_eq_cosh_dist w z] at htri
      have hpos_w : 0 < 1 + UpperHalfPlane.hypInvariant w (γ • z) := by
        linarith [UpperHalfPlane.hypInvariant_nonneg w (γ • z)]
      have hpos_z : 0 < 1 + UpperHalfPlane.hypInvariant z (γ • z) := by
        linarith [UpperHalfPlane.hypInvariant_nonneg z (γ • z)]
      have hinv' : (1 + UpperHalfPlane.hypInvariant w (γ • z))⁻¹ ≤
          4 * Real.cosh (dist w z) * (1 + UpperHalfPlane.hypInvariant z (γ • z))⁻¹ := by
        rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hpos_w hpos_z]; linarith
      have hsq := pow_le_pow_left₀ (by positivity) hinv' 2
      nlinarith [sq_nonneg ((1 + UpperHalfPlane.hypInvariant z (γ • z))⁻¹)]
  have hts := hs_w.tsum_le_tsum hpw hs_z
  rw [tsum_mul_left] at hts
  calc _ ≤ 16 * Real.cosh (dist w z) ^ 2 *
          ∑' γ : SL(2, ℤ), (1 + UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 := hts
    _ ≤ 16 * Real.cosh (dist w z) ^ 2 * (1600 * z.im) :=
          mul_le_mul_of_nonneg_left (tsum_one_add_hypInvariant_sq_inv_le hz) (by positivity)
    _ = 25600 * Real.cosh (dist w z) ^ 2 * z.im := by ring

/-! ### 5. Non-Parabolic Height and Invariant Bounds -/

/-- For any `γ ∈ SL(2, ℤ)` with `γ 1 0 ≠ 0` and any `z ∈ ℍ`, `(γ • z).im ≤ 1 / z.im`. -/
theorem im_smul_le_inv_im_of_c_ne_zero {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) (z : ℍ) :
    (γ • z).im ≤ 1 / z.im := by
  rw [_root_.ModularGroup.im_smul_eq_div_normSq, _root_.ModularGroup.denom_apply]
  have hc1 : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by
    exact_mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hc)
  have hnsq : Complex.normSq ((γ 1 0 : ℂ) * z + γ 1 1) =
      ((γ 1 0 : ℝ) * z.re + γ 1 1) ^ 2 + ((γ 1 0 : ℝ) * z.im) ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero,
      _root_.UpperHalfPlane.coe_re, _root_.UpperHalfPlane.coe_im]; ring
  have hden_ge : z.im ^ 2 ≤ Complex.normSq ((γ 1 0 : ℂ) * z + γ 1 1) := by
    rw [hnsq]; nlinarith [sq_nonneg ((γ 1 0 : ℝ) * z.re + γ 1 1), sq_nonneg z.im]
  calc z.im / Complex.normSq ((γ 1 0 : ℂ) * z + γ 1 1)
      ≤ z.im / z.im ^ 2 := div_le_div_of_nonneg_left z.im_pos.le (sq_pos_of_pos z.im_pos) hden_ge
    _ = 1 / z.im := by field_simp [z.im_ne_zero]

/-- For `2 ≤ z.im` and `γ ∈ SL(2, ℤ)` with `γ 1 0 ≠ 0`, both `(γ • z).im ≤ 1 / z.im` and
`(9 / 64) * z.im ^ 2 ≤ hypInvariant z (γ • z)`. -/
theorem hypInvariant_non_parabolic_lower {z : ℍ} (hz : 2 ≤ z.im) {γ : SL(2, ℤ)}
    (hc : γ 1 0 ≠ 0) :
    (γ • z).im ≤ 1 / z.im ∧ (9 / 64 : ℝ) * z.im ^ 2 ≤ UpperHalfPlane.hypInvariant z (γ • z) := by
  have him := im_smul_le_inv_im_of_c_ne_zero hc z
  refine ⟨him, ?_⟩
  have hinv_im : 1 / z.im ≤ (1 / 4 : ℝ) * z.im := by
    have : 1 / z.im ≤ (1 / 2 : ℝ) := div_le_div_of_nonneg_left zero_le_one zero_lt_two hz
    linarith
  have hdiff_im : (3 / 4 : ℝ) * z.im ≤ z.im - (γ • z).im := by linarith
  have hnorm_ge : ((3 / 4 : ℝ) * z.im) ^ 2 ≤ ‖(z : ℂ) - (γ • z : ℍ)‖ ^ 2 := by
    have him_diff : ((z : ℂ) - (γ • z : ℍ)).im = z.im - (γ • z).im := by simp
    have habs : z.im - (γ • z).im ≤ ‖(z : ℂ) - (γ • z : ℍ)‖ :=
      (le_abs_self _).trans (him_diff ▸ Complex.abs_im_le_norm _)
    exact pow_le_pow_left₀ (by linarith) (hdiff_im.trans habs) 2
  have hden_le : 4 * z.im * (γ • z).im ≤ 4 := by
    have h1 := mul_le_mul_of_nonneg_left him (by positivity : 0 ≤ 4 * z.im)
    have h2 : 4 * z.im * (1 / z.im) = 4 := by field_simp [z.im_ne_zero]
    linarith
  rw [UpperHalfPlane.hypInvariant_def]
  calc (9 / 64 : ℝ) * z.im ^ 2
      = ((3 / 4 : ℝ) * z.im) ^ 2 / 4 := by ring
    _ ≤ ‖(z : ℂ) - (γ • z : ℍ)‖ ^ 2 / 4 := div_le_div_of_nonneg_right hnorm_ge (by norm_num)
    _ ≤ ‖(z : ℂ) - (γ • z : ℍ)‖ ^ 2 / (4 * z.im * (γ • z).im) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [z.im_pos, (γ • z).im_pos]) hden_le

end PaperLib.ModularGroup
