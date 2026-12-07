module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Horoball Entry Geometry, Boundary Derivatives, and Shadow Angle Bounds

Exact boundary derivatives of Poincaré unit-disc automorphisms, Poisson kernel derivative sector
decay, upper half-plane horoball semicircle entry, excursion, and perpendicular-projection
geometry, and hyperbolic right-triangle shadow angle bounds via concavity of $\arctan$ and
Jordan's inequality.

## Main declarations

* `TauCeti.discAutFormula`, `TauCeti.one_sub_conj_mul_ne_zero_of_norm_eq_one`,
  `TauCeti.sub_ne_zero_of_norm_eq_one`, `TauCeti.hasDerivAt_discAutFormula`,
  `TauCeti.hasDerivAt_discAutFormula_of_norm_eq_one`,
  `TauCeti.deriv_discAutFormula_of_norm_eq_one`,
  `TauCeti.norm_one_sub_conj_mul_eq_norm_sub_of_norm_eq_one`,
  `TauCeti.norm_deriv_discAutFormula_circle`,
  `TauCeti.norm_sub_sq_eq_of_norm_eq_one_horoball_derivative`,
  `TauCeti.norm_deriv_discAutFormula_circle_re`, `TauCeti.norm_deriv_discAutFormula_polar`,
  `TauCeti.norm_deriv_discAutFormula_eq_poissonKernelDeriv`,
  `TauCeti.norm_deriv_discAutFormula_pos_of_norm_eq_one`,
  `TauCeti.two_mul_dist_toPoincare_zero_eq`, `TauCeti.norm_eq_tanh_dist_toPoincare`,
  `TauCeti.norm_eq_exp_sub_one_div_exp_add_one`, `TauCeti.one_add_norm_div_one_sub_norm_eq_exp`,
  `TauCeti.norm_deriv_discAutFormula_le_exp_dist`, `TauCeti.norm_deriv_discAutFormula_attained`,
  `TauCeti.discAutFormula_half_witness`: exact boundary derivative and curvature-`-1` distance
  identities for standard Poincaré disc automorphisms (`a = f⁻¹(0)`).
* `TauCeti.poissonKernelDeriv`, `TauCeti.poissonKernelDeriv_denom_pos`,
  `TauCeti.poissonKernelDeriv_pos`, `TauCeti.antitoneOn_poissonKernelDeriv`,
  `TauCeti.poissonKernelDeriv_exp_ratio`, `TauCeti.poissonKernelDeriv_le_exp_neg_div_sin_sq`,
  `TauCeti.poissonKernelDeriv_half_witness`: Poisson kernel derivative and sector decay.
* `UpperHalfPlane.stdHoroball`, `UpperHalfPlane.semicircleGeodesic`,
  `UpperHalfPlane.horoballEntry`, `UpperHalfPlane.horoballExit`,
  `UpperHalfPlane.horoballEntryPoint`, `UpperHalfPlane.horoballExitPoint`,
  `UpperHalfPlane.mem_stdHoroball_iff_of_mem_semicircleGeodesic`,
  `UpperHalfPlane.mem_stdHoroball_iff_re_mem_Icc`,
  `UpperHalfPlane.im_le_radius_of_mem_semicircleGeodesic`,
  `UpperHalfPlane.dist_base_apex_eq_log`, `UpperHalfPlane.dyadic_shell_excursion_bounds`,
  `UpperHalfPlane.dyadic_shell_excursion_sharp_witness`: horoball semicircle entry/exit,
  excursion width `2 * √(R^2 - 1)`, max depth `log R`, and sharp dyadic shell bounds.
* `UpperHalfPlane.sameSideHoroballEntry`, `UpperHalfPlane.horoball_entry_projection_le_sqrt`,
  `UpperHalfPlane.abs_sameSideHoroballEntry_sub_le_sqrt`,
  `UpperHalfPlane.abs_sameSideHoroballEntry_sub_lt_one`,
  `UpperHalfPlane.tangent_semicircle_entry_separation`,
  `UpperHalfPlane.tangent_semicircle_separation_witness`: basic entry-projection bound `< 1` and
  opposite-side tangent-semicircle tightness.
* `UpperHalfPlane.perpSemicircleCenter`, `UpperHalfPlane.perpSemicircleRadius`,
  `UpperHalfPlane.perpSemicircle_orthogonal`, `UpperHalfPlane.perpSemicircle_dot_eq_zero`,
  `UpperHalfPlane.perpSemicircle_horoball_intersections`,
  `UpperHalfPlane.perpSemicircle_outside_width`, `UpperHalfPlane.perpSemicircle_diameter_gt_two`,
  `UpperHalfPlane.perpSemicircle_diameter_witness`: orthogonal semicircle projection formula.
* `TauCeti.concaveOn_arctan_Ici_zero`, `TauCeti.pi_div_four_mul_le_arctan`,
  `TauCeti.inv_cosh_mem_Ioc`, `TauCeti.exp_neg_le_inv_cosh`,
  `TauCeti.inv_cosh_le_tanh_div_sinh`, `TauCeti.shadow_angle_lower_bound`,
  `TauCeti.shadow_angle_ratio_of_half_lt_tanh`, `TauCeti.half_lt_tanh_of_one_le`,
  `TauCeti.exp_neg_div_sin_half_sq_le`, `TauCeti.poissonKernelDeriv_le_sixteen_exp_sub`,
  `TauCeti.poissonKernelDeriv_le_sixteen`, `TauCeti.poissonKernelDeriv_le_sixteen_exp_two_mul`,
  `TauCeti.shadow_angle_bound_witness`: hyperbolic right-triangle shadow angle lower bound and
  Jordan-inequality derivative decay.
-/

@[expose] public section

namespace TauCeti

open Complex Set
open scoped ComplexConjugate

/-! ### Exact boundary derivative of Poincaré disc automorphisms -/

/-- Scalar formula `z ↦ u * ((z - a) / (1 - conj a * z))` extending the standard automorphism of
`Complex.UnitDisc` across the closed unit disc. Note that it vanishes at `a` (`a = f⁻¹(0)`) and
maps `0` to `-u * a`. -/
noncomputable def discAutFormula (u : Circle) (a : Complex.UnitDisc) (z : ℂ) : ℂ :=
  (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))

theorem discAutFormula_def (u : Circle) (a : Complex.UnitDisc) (z : ℂ) :
    discAutFormula u a z = (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z)) := rfl

/-- Agreement of `discAutFormula` with `TauCeti.unitDiscStandardAutomorphismEquiv` on the disc. -/
@[grind =] theorem discAutFormula_coe (u : Circle) (a z : Complex.UnitDisc) :
    discAutFormula u a (z : ℂ) = (unitDiscStandardAutomorphismEquiv u a z : ℂ) := by
  rw [discAutFormula_def, coe_unitDiscStandardAutomorphismEquiv_apply]

@[simp, grind =] theorem discAutFormula_zero (u : Circle) (a : Complex.UnitDisc) :
    discAutFormula u a 0 = -((u : ℂ) * (a : ℂ)) := by rw [discAutFormula_def]; simp [mul_neg]

@[simp, grind =] theorem discAutFormula_center (u : Circle) (a : Complex.UnitDisc) :
    discAutFormula u a (a : ℂ) = 0 := by rw [discAutFormula_def]; simp

@[simp, grind =] theorem discAutFormula_zero_center (u : Circle) (z : ℂ) :
    discAutFormula u 0 z = (u : ℂ) * z := by rw [discAutFormula_def]; simp

/-- Where the denominator is nonzero, `discAutFormula u a` vanishes precisely at `a = f⁻¹(0)`. -/
theorem discAutFormula_eq_zero_iff (u : Circle) (a : Complex.UnitDisc) {z : ℂ}
    (hden : 1 - starRingEnd ℂ (a : ℂ) * z ≠ 0) :
    discAutFormula u a z = 0 ↔ z = (a : ℂ) := by
  rw [discAutFormula_def, mul_eq_zero, or_iff_right (Circle.coe_ne_zero u),
    div_eq_zero_iff, or_iff_left hden, sub_eq_zero]

/-- On the unit circle, `1 - conj a * p ≠ 0` for every `a` in the open unit disc. -/
theorem one_sub_conj_mul_ne_zero_of_norm_eq_one (a : Complex.UnitDisc) {p : ℂ} (hp : ‖p‖ = 1) :
    1 - starRingEnd ℂ (a : ℂ) * p ≠ 0 :=
  one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hp.le a.norm_lt_one

/-- On the unit circle, `p - a ≠ 0` for every `a` in the open unit disc. -/
theorem sub_ne_zero_of_norm_eq_one (a : Complex.UnitDisc) {p : ℂ} (hp : ‖p‖ = 1) :
    p - (a : ℂ) ≠ 0 :=
  (sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one a.norm_lt_one hp).1

/-- Complex derivative of `discAutFormula u a` at any point where the denominator is nonzero. -/
theorem hasDerivAt_discAutFormula (u : Circle) (a : Complex.UnitDisc) {p : ℂ}
    (hp : 1 - starRingEnd ℂ (a : ℂ) * p ≠ 0) :
    HasDerivAt (discAutFormula u a)
      ((u : ℂ) * ((1 - starRingEnd ℂ (a : ℂ) * (a : ℂ)) /
        (1 - starRingEnd ℂ (a : ℂ) * p) ^ 2)) p :=
  (hasDerivAt_unitDiscMoebiusFormula (a : ℂ) p hp).const_mul (u : ℂ)

/-- Complex derivative of `discAutFormula u a` at a point `p` on the unit circle. -/
theorem hasDerivAt_discAutFormula_of_norm_eq_one (u : Circle) (a : Complex.UnitDisc)
    {p : ℂ} (hp : ‖p‖ = 1) :
    HasDerivAt (discAutFormula u a)
      ((u : ℂ) * ((1 - starRingEnd ℂ (a : ℂ) * (a : ℂ)) /
        (1 - starRingEnd ℂ (a : ℂ) * p) ^ 2)) p :=
  hasDerivAt_discAutFormula u a (one_sub_conj_mul_ne_zero_of_norm_eq_one a hp)

/-- Closed-form `deriv` of `discAutFormula u a` on the unit circle. -/
theorem deriv_discAutFormula_of_norm_eq_one (u : Circle) (a : Complex.UnitDisc)
    {p : ℂ} (hp : ‖p‖ = 1) :
    deriv (discAutFormula u a) p =
      (u : ℂ) * ((1 - starRingEnd ℂ (a : ℂ) * (a : ℂ)) /
        (1 - starRingEnd ℂ (a : ℂ) * p) ^ 2) :=
  (hasDerivAt_discAutFormula_of_norm_eq_one u a hp).deriv

/-- On the unit circle, `‖1 - conj a * p‖ = ‖p - a‖`. -/
theorem norm_one_sub_conj_mul_eq_norm_sub_of_norm_eq_one (a : ℂ) {p : ℂ} (hp : ‖p‖ = 1) :
    ‖1 - starRingEnd ℂ a * p‖ = ‖p - a‖ := by
  have hpp : starRingEnd ℂ p * p = 1 := by rw [Complex.conj_mul', hp]; norm_num
  have hfac : starRingEnd ℂ p * (1 - starRingEnd ℂ a * p) = starRingEnd ℂ (p - a) := by
    rw [mul_sub, mul_one, map_sub]; linear_combination -starRingEnd ℂ a * hpp
  calc
    ‖1 - starRingEnd ℂ a * p‖
        = ‖starRingEnd ℂ p‖ * ‖1 - starRingEnd ℂ a * p‖ := by rw [Complex.norm_conj, hp, one_mul]
    _ = ‖starRingEnd ℂ p * (1 - starRingEnd ℂ a * p)‖ := (norm_mul _ _).symm
    _ = ‖p - a‖ := by rw [hfac, Complex.norm_conj]

/-- Exact boundary derivative modulus `‖f'(p)‖ = (1 - ‖a‖^2) / ‖p - a‖^2` on the unit circle. -/
theorem norm_deriv_discAutFormula_circle (u : Circle) (a : Complex.UnitDisc)
    {p : ℂ} (hp : ‖p‖ = 1) :
    ‖deriv (discAutFormula u a) p‖ = (1 - ‖(a : ℂ)‖ ^ 2) / ‖p - (a : ℂ)‖ ^ 2 := by
  rw [deriv_discAutFormula_of_norm_eq_one u a hp, norm_mul, Circle.norm_coe, one_mul,
    norm_div, norm_pow, norm_one_sub_conj_mul_self_of_norm_le_one a.norm_lt_one.le,
    norm_one_sub_conj_mul_eq_norm_sub_of_norm_eq_one (a : ℂ) hp]

/-- Expanding `‖p - a‖ ^ 2` on the unit circle in terms of the real part of `a * conj p`. -/
theorem norm_sub_sq_eq_of_norm_eq_one_horoball_derivative (a : ℂ) {p : ℂ} (hp : ‖p‖ = 1) :
    ‖p - a‖ ^ 2 = 1 + ‖a‖ ^ 2 - 2 * (a * starRingEnd ℂ p).re := by
  have h1 : Complex.normSq p = 1 := by rw [← Complex.sq_norm, hp]; norm_num
  have h2 : (p * starRingEnd ℂ a).re = (a * starRingEnd ℂ p).re := by
    rw [← Complex.conj_re (p * starRingEnd ℂ a)]; simp [mul_comm]
  rw [Complex.sq_norm, Complex.normSq_sub, h1, Complex.sq_norm, h2]

/-- Boundary derivative modulus in terms of `Re(a * conj p)`. -/
theorem norm_deriv_discAutFormula_circle_re (u : Circle) (a : Complex.UnitDisc)
    {p : ℂ} (hp : ‖p‖ = 1) :
    ‖deriv (discAutFormula u a) p‖ =
      (1 - ‖(a : ℂ)‖ ^ 2) / (1 + ‖(a : ℂ)‖ ^ 2 - 2 * ((a : ℂ) * starRingEnd ℂ p).re) := by
  rw [norm_deriv_discAutFormula_circle u a hp,
    norm_sub_sq_eq_of_norm_eq_one_horoball_derivative (a : ℂ) hp]

/-- Strict positivity of the boundary derivative modulus on the unit circle. -/
theorem norm_deriv_discAutFormula_pos_of_norm_eq_one (u : Circle) (a : Complex.UnitDisc)
    {p : ℂ} (hp : ‖p‖ = 1) :
    0 < ‖deriv (discAutFormula u a) p‖ := by
  rw [norm_deriv_discAutFormula_circle u a hp]
  exact div_pos (one_sub_sq_norm_pos_of_norm_lt_one a.norm_lt_one)
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero_of_norm_eq_one a hp)))

/-- Curvature-`-1` hyperbolic distance `L = 2 * dist (toPoincare 0) (toPoincare a) = 2 * artanh ‖a‖`
(accounting for `TauCeti.PoincareDisc` having curvature `-4`). -/
theorem two_mul_dist_toPoincare_zero_eq (a : Complex.UnitDisc) :
    2 * dist (Complex.UnitDisc.toPoincare 0) (Complex.UnitDisc.toPoincare a) =
      2 * Real.artanh ‖(a : ℂ)‖ := by
  rw [dist_comm, PoincareDisc.dist_toPoincare_zero_right, PoincareDisc.toUnitDisc_toPoincare]

/-- Euclidean radius `‖a‖` in terms of curvature-`-1` distance `L`: `‖a‖ = tanh (L / 2)`. -/
theorem norm_eq_tanh_dist_toPoincare (a : Complex.UnitDisc) :
    ‖(a : ℂ)‖ =
      Real.tanh
        (2 * dist (Complex.UnitDisc.toPoincare 0) (Complex.UnitDisc.toPoincare a) / 2) := by
  have hmem : ‖(a : ℂ)‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg (a : ℂ)], a.norm_lt_one⟩
  rw [two_mul_dist_toPoincare_zero_eq, mul_div_cancel_left₀ _ two_ne_zero, Real.tanh_artanh hmem]

private lemma tanh_half_eq_exp_ratio (L : ℝ) :
    Real.tanh (L / 2) = (Real.exp L - 1) / (Real.exp L + 1) := by
  have hsq : Real.exp (L / 2) * Real.exp (L / 2) = Real.exp L := by rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (L / 2) * Real.exp (-(L / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    div_div_div_cancel_right₀ two_ne_zero]
  field_simp [show Real.exp (L / 2) + Real.exp (-(L / 2)) ≠ 0 by positivity,
    show Real.exp L + 1 ≠ 0 by positivity]
  rw [← hsq]
  linear_combination -2 * Real.exp (L / 2) * hinv

private lemma tanh_mono {x y : ℝ} (hxy : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  have hx : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
    rw [show x = (2 * x) / 2 by ring, tanh_half_eq_exp_ratio]
    field_simp [show Real.exp (2 * x) + 1 ≠ 0 by positivity]; ring
  have hy : Real.tanh y = 1 - 2 / (Real.exp (2 * y) + 1) := by
    rw [show y = (2 * y) / 2 by ring, tanh_half_eq_exp_ratio]
    field_simp [show Real.exp (2 * y) + 1 ≠ 0 by positivity]; ring
  rw [hx, hy]
  have hexp : Real.exp (2 * x) ≤ Real.exp (2 * y) := Real.exp_le_exp.mpr (by linarith)
  have hle : Real.exp (2 * x) + 1 ≤ Real.exp (2 * y) + 1 := by linarith
  linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
    (show 0 < Real.exp (2 * x) + 1 by positivity) hle]

/-- Euclidean radius `‖a‖ = (exp L - 1) / (exp L + 1)` in curvature-`-1` distance `L`. -/
theorem norm_eq_exp_sub_one_div_exp_add_one (a : Complex.UnitDisc) :
    ‖(a : ℂ)‖ =
      (Real.exp (2 * dist (Complex.UnitDisc.toPoincare 0) (Complex.UnitDisc.toPoincare a)) - 1) /
        (Real.exp
          (2 * dist (Complex.UnitDisc.toPoincare 0) (Complex.UnitDisc.toPoincare a)) + 1) := by
  rw [norm_eq_tanh_dist_toPoincare, tanh_half_eq_exp_ratio]

/-- Cayley-ratio identity `(1 + ‖a‖) / (1 - ‖a‖) = exp L` for curvature-`-1` distance `L`. -/
theorem one_add_norm_div_one_sub_norm_eq_exp (a : Complex.UnitDisc) :
    (1 + ‖(a : ℂ)‖) / (1 - ‖(a : ℂ)‖) =
      Real.exp (2 * dist (Complex.UnitDisc.toPoincare 0) (Complex.UnitDisc.toPoincare a)) := by
  have hmem : ‖(a : ℂ)‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg (a : ℂ)], a.norm_lt_one⟩
  have hnonneg : 0 ≤ (1 + ‖(a : ℂ)‖) / (1 - ‖(a : ℂ)‖) :=
    div_nonneg (by linarith [norm_nonneg (a : ℂ)]) (by linarith [a.norm_lt_one])
  rw [two_mul_dist_toPoincare_zero_eq, two_mul, Real.exp_add, Real.exp_artanh hmem,
    Real.mul_self_sqrt hnonneg]

/-- Global sharp upper bound `‖f'(p)‖ ≤ exp L` on the unit circle, where
`L = 2 * dist (toPoincare 0) (toPoincare a)` is the curvature-`-1` hyperbolic distance. -/
theorem norm_deriv_discAutFormula_le_exp_dist (u : Circle) (a : Complex.UnitDisc)
    {p : ℂ} (hp : ‖p‖ = 1) :
    ‖deriv (discAutFormula u a) p‖ ≤
      Real.exp (2 * dist (Complex.UnitDisc.toPoincare 0) (Complex.UnitDisc.toPoincare a)) := by
  have h1 : 0 < 1 - ‖(a : ℂ)‖ := sub_pos.mpr a.norm_lt_one
  have h2 : 1 - ‖(a : ℂ)‖ ≤ ‖p - (a : ℂ)‖ := by
    have hrev := abs_norm_sub_norm_le p (a : ℂ); rw [hp] at hrev
    exact (le_abs_self _).trans hrev
  rw [norm_deriv_discAutFormula_circle u a hp, ← one_add_norm_div_one_sub_norm_eq_exp]
  calc
    (1 - ‖(a : ℂ)‖ ^ 2) / ‖p - (a : ℂ)‖ ^ 2
        ≤ (1 - ‖(a : ℂ)‖ ^ 2) / (1 - ‖(a : ℂ)‖) ^ 2 :=
          div_le_div_of_nonneg_left (one_sub_sq_norm_pos_of_norm_lt_one a.norm_lt_one).le
            (sq_pos_of_pos h1) (by nlinarith)
    _ = (1 + ‖(a : ℂ)‖) / (1 - ‖(a : ℂ)‖) := by field_simp [h1.ne']; ring

/-- Attainment of the exact maximum `exp L` at `p = a / ‖a‖` (in the direction of `a = f⁻¹(0)`,
not `f(0)`). -/
theorem norm_deriv_discAutFormula_attained (u : Circle) {a : Complex.UnitDisc} (ha : a ≠ 0) :
    let p : ℂ := (a : ℂ) / (‖(a : ℂ)‖ : ℂ)
    ‖p‖ = 1 ∧
      ‖deriv (discAutFormula u a) p‖ =
        Real.exp
          (2 * dist (Complex.UnitDisc.toPoincare 0) (Complex.UnitDisc.toPoincare a)) := by
  intro p
  have ha_ne : (a : ℂ) ≠ 0 := fun h ↦ ha (Complex.UnitDisc.coe_injective (by simpa using h))
  have hna : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr ha_ne
  have hp : ‖p‖ = 1 := by simp [p, hna.ne']
  have hsub : p - (a : ℂ) = (((1 - ‖(a : ℂ)‖) / ‖(a : ℂ)‖ : ℝ) : ℂ) * (a : ℂ) := by
    simp only [p, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr hna.ne']
  have hnorm_sub : ‖p - (a : ℂ)‖ = 1 - ‖(a : ℂ)‖ := by
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (sub_pos.mpr a.norm_lt_one) hna), div_mul_cancel₀ _ hna.ne']
  refine ⟨hp, ?_⟩
  rw [norm_deriv_discAutFormula_circle u a hp, hnorm_sub, ← one_add_norm_div_one_sub_norm_eq_exp]
  field_simp [(sub_pos.mpr a.norm_lt_one).ne']; ring

/-- Concrete witness (`u = 1`, `a = 1/2`): `f(1/2) = 0`, `f(0) = -1/2`, `‖f'(1)‖ = 3 = exp L`,
while at the antipodal point `p = -1` (direction of `f(0)`) we get `‖f'(-1)‖ = 1/3`. -/
theorem discAutFormula_half_witness :
    let a : Complex.UnitDisc := Complex.UnitDisc.mk (1 / 2 : ℂ) (by norm_num)
    discAutFormula 1 a (a : ℂ) = 0 ∧
      discAutFormula 1 a 0 = -(1 / 2 : ℂ) ∧
      ‖deriv (discAutFormula 1 a) 1‖ = 3 ∧
      ‖deriv (discAutFormula 1 a) (-1)‖ = 1 / 3 ∧
      Real.exp (2 * dist (Complex.UnitDisc.toPoincare 0) (Complex.UnitDisc.toPoincare a)) = 3 := by
  intro a
  have ha_coe : (a : ℂ) = (1 / 2 : ℂ) := rfl
  have hna : ‖(a : ℂ)‖ = 1 / 2 := by rw [ha_coe]; norm_num
  have hd1 : ‖(1 : ℂ) - (a : ℂ)‖ = 1 / 2 := by
    rw [ha_coe, show (1 : ℂ) - (1 / 2 : ℂ) = (1 / 2 : ℂ) by ring]; norm_num
  have hdm1 : ‖(-1 : ℂ) - (a : ℂ)‖ = 3 / 2 := by
    rw [ha_coe, show (-1 : ℂ) - (1 / 2 : ℂ) = -(3 / 2 : ℂ) by ring, norm_neg]; norm_num
  refine ⟨discAutFormula_center 1 a, ?_, ?_, ?_, ?_⟩
  · rw [discAutFormula_zero, ha_coe]; norm_num
  · rw [norm_deriv_discAutFormula_circle 1 a (by norm_num), hna, hd1]; norm_num
  · rw [norm_deriv_discAutFormula_circle 1 a (by norm_num), hna, hdm1]; norm_num
  · rw [← one_add_norm_div_one_sub_norm_eq_exp, hna]; norm_num

/-! ### Poisson kernel derivative and sector decay -/

/-- The Poisson kernel derivative `(1 - A ^ 2) / (1 + A ^ 2 - 2 * A * cos θ)` giving the boundary
derivative modulus of a disc automorphism with radial parameter `A` at angular offset `θ`. -/
noncomputable def poissonKernelDeriv (A θ : ℝ) : ℝ :=
  (1 - A ^ 2) / (1 + A ^ 2 - 2 * A * Real.cos θ)

theorem poissonKernelDeriv_def (A θ : ℝ) :
    poissonKernelDeriv A θ = (1 - A ^ 2) / (1 + A ^ 2 - 2 * A * Real.cos θ) := rfl

@[simp, grind =] theorem poissonKernelDeriv_zero_left (θ : ℝ) :
    poissonKernelDeriv 0 θ = 1 := by simp [poissonKernelDeriv_def]

@[simp, grind =] theorem poissonKernelDeriv_neg_right (A θ : ℝ) :
    poissonKernelDeriv A (-θ) = poissonKernelDeriv A θ := by
  simp [poissonKernelDeriv_def, Real.cos_neg]

theorem poissonKernelDeriv_abs (A θ : ℝ) :
    poissonKernelDeriv A |θ| = poissonKernelDeriv A θ := by
  simp [poissonKernelDeriv_def, Real.cos_abs]

@[simp, grind =] theorem poissonKernelDeriv_zero (A : ℝ) :
    poissonKernelDeriv A 0 = (1 + A) / (1 - A) := by
  rw [poissonKernelDeriv_def, Real.cos_zero, mul_one,
    show 1 + A ^ 2 - 2 * A = (1 - A) ^ 2 by ring]
  by_cases hA : 1 - A = 0
  · rw [show A = 1 by linarith]; norm_num
  · field_simp [hA]; ring

@[simp, grind =] theorem poissonKernelDeriv_pi (A : ℝ) :
    poissonKernelDeriv A Real.pi = (1 - A) / (1 + A) := by
  rw [poissonKernelDeriv_def, Real.cos_pi,
    show 1 + A ^ 2 - 2 * A * (-1) = (1 + A) ^ 2 by ring]
  by_cases hA : 1 + A = 0
  · rw [show A = -1 by linarith]; norm_num
  · field_simp [hA]; ring

/-- Positivity of the Poisson kernel denominator whenever `|A| < 1`. -/
theorem poissonKernelDeriv_denom_pos {A : ℝ} (hA : |A| < 1) (θ : ℝ) :
    0 < 1 + A ^ 2 - 2 * A * Real.cos θ := by
  have hcos : A * Real.cos θ ≤ |A| :=
    (le_abs_self _).trans <| by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg A)).trans
        (by rw [mul_one])
  nlinarith [sq_abs A, sq_pos_of_pos (sub_pos.mpr hA)]

/-- Strict positivity of `poissonKernelDeriv A θ` whenever `|A| < 1`. -/
theorem poissonKernelDeriv_pos {A : ℝ} (hA : |A| < 1) (θ : ℝ) :
    0 < poissonKernelDeriv A θ :=
  div_pos (by have := abs_lt.mp hA; nlinarith) (poissonKernelDeriv_denom_pos hA θ)

/-- Polar-coordinate formula for the boundary derivative modulus of `discAutFormula`. -/
theorem norm_deriv_discAutFormula_polar (u : Circle) (a : Complex.UnitDisc)
    {A φ t : ℝ} (hA : 0 ≤ A)
    (ha : (a : ℂ) = (A : ℂ) * Complex.exp (Complex.I * φ)) :
    ‖deriv (discAutFormula u a) (Complex.exp (Complex.I * t))‖ =
      (1 - A ^ 2) / (1 + A ^ 2 - 2 * A * Real.cos (t - φ)) := by
  have hp : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t
  have hna : ‖(a : ℂ)‖ = A := by
    rw [ha, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA,
      mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I φ, mul_one]
  have hconj_p : starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ))) =
      Complex.exp (-(Complex.I * (t : ℂ))) := by
    rw [← Complex.exp_conj]; simp
  have hre : ((a : ℂ) * starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ)))).re =
      A * Real.cos (t - φ) := by
    rw [ha, hconj_p, mul_assoc, ← Complex.exp_add,
      show Complex.I * (φ : ℂ) + -(Complex.I * (t : ℂ)) = ((φ - t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, zero_mul, add_zero]
    rw [← Real.cos_neg, neg_sub]
  rw [norm_deriv_discAutFormula_circle_re u a hp, hna, hre, mul_assoc]

/-- Identification of the polar-coordinate boundary derivative with `poissonKernelDeriv`. -/
theorem norm_deriv_discAutFormula_eq_poissonKernelDeriv (u : Circle) (a : Complex.UnitDisc)
    {A φ t : ℝ} (hA : 0 ≤ A)
    (ha : (a : ℂ) = (A : ℂ) * Complex.exp (Complex.I * φ)) :
    ‖deriv (discAutFormula u a) (Complex.exp (Complex.I * t))‖ =
      poissonKernelDeriv A (t - φ) := by
  rw [norm_deriv_discAutFormula_polar u a hA ha, poissonKernelDeriv_def]

/-- For `0 ≤ A < 1`, `θ ↦ poissonKernelDeriv A θ` is antitone on `[0, π]`. -/
theorem antitoneOn_poissonKernelDeriv {A : ℝ} (hA₀ : 0 ≤ A) (hA₁ : A < 1) :
    AntitoneOn (poissonKernelDeriv A) (Icc 0 Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  have hcos : Real.cos θ₂ ≤ Real.cos θ₁ := Real.strictAntiOn_cos.antitoneOn hθ₁ hθ₂ hle
  have hden₁ : 0 < 1 + A ^ 2 - 2 * A * Real.cos θ₁ :=
    poissonKernelDeriv_denom_pos (by rwa [abs_of_nonneg hA₀]) θ₁
  exact div_le_div_of_nonneg_left (by nlinarith) hden₁ (by nlinarith)

/-- Exact exponential rewrite of `poissonKernelDeriv` at `A = (exp L - 1) / (exp L + 1)`. -/
theorem poissonKernelDeriv_exp_ratio (L θ : ℝ) :
    poissonKernelDeriv ((Real.exp L - 1) / (Real.exp L + 1)) θ =
      4 * Real.exp L /
        (2 * Real.exp (2 * L) * (1 - Real.cos θ) + 2 * (1 + Real.cos θ)) := by
  have hadd : Real.exp L + 1 ≠ 0 := by positivity
  have hsq : Real.exp L ^ 2 = Real.exp (2 * L) := by rw [sq, ← Real.exp_add, two_mul]
  rw [poissonKernelDeriv_def]
  have hnum : 1 - ((Real.exp L - 1) / (Real.exp L + 1)) ^ 2 =
      4 * Real.exp L / (Real.exp L + 1) ^ 2 := by field_simp [hadd]; ring
  have hden : 1 + ((Real.exp L - 1) / (Real.exp L + 1)) ^ 2 -
      2 * ((Real.exp L - 1) / (Real.exp L + 1)) * Real.cos θ =
      (2 * Real.exp (2 * L) * (1 - Real.cos θ) + 2 * (1 + Real.cos θ)) /
        (Real.exp L + 1) ^ 2 := by field_simp [hadd]; rw [← hsq]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 2 hadd)]

/-- Sector decay estimate: for any `L ∈ ℝ`, `0 < ψ ≤ π`, and `ψ ≤ |θ| ≤ π`,
`poissonKernelDeriv ((exp L - 1) / (exp L + 1)) θ ≤ exp (-L) / sin (ψ / 2) ^ 2`. -/
theorem poissonKernelDeriv_le_exp_neg_div_sin_sq {L ψ θ : ℝ}
    (hψ₀ : 0 < ψ) (hψπ : ψ ≤ Real.pi) (hθ₁ : ψ ≤ |θ|) (hθ₂ : |θ| ≤ Real.pi) :
    poissonKernelDeriv ((Real.exp L - 1) / (Real.exp L + 1)) θ ≤
      Real.exp (-L) / Real.sin (ψ / 2) ^ 2 := by
  rw [poissonKernelDeriv_exp_ratio]
  have hhalf_cos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin_ψ_pos : 0 < Real.sin (ψ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_le : Real.sin (ψ / 2) ≤ Real.sin (|θ| / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hsin_abs_sq : Real.sin (|θ| / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_div, Real.sin_neg, neg_sq]
  have hsin_sq_le : Real.sin (ψ / 2) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    rw [← hsin_abs_sq]; exact sq_le_sq' (by linarith) hsin_le
  have hden_lb : 4 * Real.exp (2 * L) * Real.sin (ψ / 2) ^ 2 ≤
      2 * Real.exp (2 * L) * (1 - Real.cos θ) + 2 * (1 + Real.cos θ) := by
    rw [hhalf_cos]
    nlinarith [Real.neg_one_le_cos θ, Real.exp_pos (2 * L)]
  calc
    4 * Real.exp L / (2 * Real.exp (2 * L) * (1 - Real.cos θ) + 2 * (1 + Real.cos θ))
        ≤ 4 * Real.exp L / (4 * Real.exp (2 * L) * Real.sin (ψ / 2) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
    _ = Real.exp (-L) / Real.sin (ψ / 2) ^ 2 := by
          rw [two_mul, Real.exp_add, Real.exp_neg]
          field_simp [ne_of_gt (Real.exp_pos L), hsin_ψ_pos.ne']

/-- Concrete Poisson kernel evaluations witnessing strict antitonicity on `[0, π]`. -/
theorem poissonKernelDeriv_half_witness :
    poissonKernelDeriv (1 / 2) 0 = 3 ∧
      poissonKernelDeriv (1 / 2) (Real.pi / 2) = 3 / 5 ∧
      poissonKernelDeriv (1 / 2) Real.pi = 1 / 3 := by
  refine ⟨by rw [poissonKernelDeriv_zero]; norm_num,
    by rw [poissonKernelDeriv_def, Real.cos_pi_div_two]; norm_num,
    by rw [poissonKernelDeriv_pi]; norm_num⟩

end TauCeti

namespace UpperHalfPlane

open Set
open scoped UpperHalfPlane

/-! ### Standard horoball semicircle entry and excursion geometry -/

/-- The standard horoball `{z : ℍ | 1 ≤ z.im}` based at `∞` in the upper half-plane. -/
def stdHoroball : Set ℍ := {z | 1 ≤ z.im}

theorem stdHoroball_def : stdHoroball = {z | 1 ≤ z.im} := rfl

@[simp, grind =] theorem mem_stdHoroball_iff {z : ℍ} : z ∈ stdHoroball ↔ 1 ≤ z.im := Iff.rfl

/-- Non-vacuity witness: `i` lies in `stdHoroball`. -/
theorem I_mem_stdHoroball : UpperHalfPlane.I ∈ stdHoroball := by simp

/-- Non-tautology witness: `(1 / 2) * i` lies outside `stdHoroball`. -/
theorem half_I_not_mem_stdHoroball : (⟨⟨0, 1 / 2⟩, by norm_num⟩ : ℍ) ∉ stdHoroball := by
  rw [mem_stdHoroball_iff]; norm_num

/-- Euclidean semicircle geodesic centered at `(c, 0)` of radius `R` in `ℍ`. -/
def semicircleGeodesic (c R : ℝ) : Set ℍ := {z | (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2}

theorem semicircleGeodesic_def (c R : ℝ) :
    semicircleGeodesic c R = {z | (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2} := rfl

@[simp, grind =]
theorem mem_semicircleGeodesic_iff {c R : ℝ} {z : ℍ} :
    z ∈ semicircleGeodesic c R ↔ (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2 := Iff.rfl

/-- Non-vacuity witness: the apex `(c, R)` lies on `semicircleGeodesic c R` for `0 < R`. -/
theorem apex_mem_semicircleGeodesic (c : ℝ) {R : ℝ} (hR : 0 < R) :
    (⟨⟨c, R⟩, hR⟩ : ℍ) ∈ semicircleGeodesic c R := by
  simp [mem_semicircleGeodesic_iff]

/-- Non-tautology witness: `(c, R + 1)` lies outside `semicircleGeodesic c R` for `0 < R`. -/
theorem exists_not_mem_semicircleGeodesic (c : ℝ) {R : ℝ} (hR : 0 < R) :
    (⟨⟨c, R + 1⟩, by linarith⟩ : ℍ) ∉ semicircleGeodesic c R := by
  simp only [mem_semicircleGeodesic_iff, mk_re, mk_im, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add]
  nlinarith

/-- Left intersection coordinate `c - √(R ^ 2 - 1)` of a semicircle `(c, R)` with `y = 1`. -/
noncomputable def horoballEntry (c R : ℝ) : ℝ := c - √(R ^ 2 - 1)

theorem horoballEntry_def (c R : ℝ) : horoballEntry c R = c - √(R ^ 2 - 1) := rfl

/-- Right intersection coordinate `c + √(R ^ 2 - 1)` of a semicircle `(c, R)` with `y = 1`. -/
noncomputable def horoballExit (c R : ℝ) : ℝ := c + √(R ^ 2 - 1)

theorem horoballExit_def (c R : ℝ) : horoballExit c R = c + √(R ^ 2 - 1) := rfl

/-- The horocyclic excursion length along `y = 1` is `2 * √(R ^ 2 - 1)`. -/
@[simp, grind =]
theorem horoballExit_sub_horoballEntry (c R : ℝ) :
    horoballExit c R - horoballEntry c R = 2 * √(R ^ 2 - 1) := by
  rw [horoballExit_def, horoballEntry_def]; ring

/-- Left entry point `(c - √(R ^ 2 - 1), 1) ∈ ℍ` of a semicircle `(c, R)` into `stdHoroball`. -/
noncomputable def horoballEntryPoint (c R : ℝ) : ℍ := ⟨⟨horoballEntry c R, 1⟩, zero_lt_one⟩

theorem horoballEntryPoint_def (c R : ℝ) :
    horoballEntryPoint c R = ⟨⟨horoballEntry c R, 1⟩, zero_lt_one⟩ := rfl

@[simp, grind =] theorem horoballEntryPoint_re (c R : ℝ) :
    (horoballEntryPoint c R).re = horoballEntry c R := rfl

@[simp, grind =] theorem horoballEntryPoint_im (c R : ℝ) : (horoballEntryPoint c R).im = 1 := rfl

/-- Right exit point `(c + √(R ^ 2 - 1), 1) ∈ ℍ` of a semicircle `(c, R)` out of `stdHoroball`. -/
noncomputable def horoballExitPoint (c R : ℝ) : ℍ := ⟨⟨horoballExit c R, 1⟩, zero_lt_one⟩

theorem horoballExitPoint_def (c R : ℝ) :
    horoballExitPoint c R = ⟨⟨horoballExit c R, 1⟩, zero_lt_one⟩ := rfl

@[simp, grind =] theorem horoballExitPoint_re (c R : ℝ) :
    (horoballExitPoint c R).re = horoballExit c R := rfl

@[simp, grind =] theorem horoballExitPoint_im (c R : ℝ) : (horoballExitPoint c R).im = 1 := rfl

/-- The left entry point lies on `semicircleGeodesic c R` whenever `R ≥ 1`. -/
theorem horoballEntryPoint_mem_semicircleGeodesic (c : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    horoballEntryPoint c R ∈ semicircleGeodesic c R := by
  rw [mem_semicircleGeodesic_iff, horoballEntryPoint_re, horoballEntryPoint_im, horoballEntry_def,
    show (c - √(R ^ 2 - 1) - c) ^ 2 = √(R ^ 2 - 1) ^ 2 by ring, Real.sq_sqrt (by nlinarith)]
  ring

/-- The right exit point lies on `semicircleGeodesic c R` whenever `R ≥ 1`. -/
theorem horoballExitPoint_mem_semicircleGeodesic (c : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    horoballExitPoint c R ∈ semicircleGeodesic c R := by
  rw [mem_semicircleGeodesic_iff, horoballExitPoint_re, horoballExitPoint_im, horoballExit_def,
    show (c + √(R ^ 2 - 1) - c) ^ 2 = √(R ^ 2 - 1) ^ 2 by ring, Real.sq_sqrt (by nlinarith)]
  ring

/-- A point on the semicircle `(c, R)` (`R ≥ 1`) lies in `stdHoroball` if and only if
`|z.re - c| ≤ √(R ^ 2 - 1)`. -/
theorem mem_stdHoroball_iff_of_mem_semicircleGeodesic {c R : ℝ} (hR : 1 ≤ R) {z : ℍ}
    (hz : z ∈ semicircleGeodesic c R) :
    z ∈ stdHoroball ↔ |z.re - c| ≤ √(R ^ 2 - 1) := by
  have hsub : 0 ≤ R ^ 2 - 1 := by nlinarith
  rw [mem_semicircleGeodesic_iff] at hz
  rw [mem_stdHoroball_iff]
  constructor
  · intro him
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  · intro habs
    have hsq : (z.re - c) ^ 2 ≤ R ^ 2 - 1 := by
      simpa [sq_abs, Real.sq_sqrt hsub] using sq_le_sq' (by linarith [abs_nonneg (z.re - c)]) habs
    nlinarith [z.im_pos]

/-- Equivalent interval characterization: on `semicircleGeodesic c R` (`R ≥ 1`),
`z ∈ stdHoroball` iff `z.re ∈ [horoballEntry c R, horoballExit c R]`. -/
theorem mem_stdHoroball_iff_re_mem_Icc {c R : ℝ} (hR : 1 ≤ R) {z : ℍ}
    (hz : z ∈ semicircleGeodesic c R) :
    z ∈ stdHoroball ↔ z.re ∈ Icc (horoballEntry c R) (horoballExit c R) := by
  rw [mem_stdHoroball_iff_of_mem_semicircleGeodesic hR hz, abs_le, mem_Icc, horoballEntry_def,
    horoballExit_def]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- On `semicircleGeodesic c R` (`R ≥ 0`), every point has imaginary part at most `R`. -/
theorem im_le_radius_of_mem_semicircleGeodesic {c R : ℝ} (hR : 0 ≤ R) {z : ℍ}
    (hz : z ∈ semicircleGeodesic c R) : z.im ≤ R := by
  rw [mem_semicircleGeodesic_iff] at hz; nlinarith [sq_nonneg (z.re - c), z.im_pos]

/-- Maximum hyperbolic depth inside `stdHoroball`: the vertical distance from `(c, 1)` to the
semicircle apex `(c, R)` is `log R`. -/
theorem dist_base_apex_eq_log (c : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    dist (⟨⟨c, 1⟩, zero_lt_one⟩ : ℍ) ⟨⟨c, R⟩, by linarith⟩ = Real.log R := by
  have hre : (⟨⟨c, 1⟩, zero_lt_one⟩ : ℍ).re = (⟨⟨c, R⟩, by linarith⟩ : ℍ).re := rfl
  rw [UpperHalfPlane.dist_of_re_eq hre]
  simp only [mk_im, Real.log_one, Real.dist_eq, zero_sub, abs_neg]
  exact abs_of_nonneg (Real.log_nonneg hR)

/-- Sharp dyadic shell excursion inequalities: for `N ≥ 1` and `2 ^ N ≤ R < 2 ^ (N + 1)`,
`2 ^ N ≤ 2 * √(R ^ 2 - 1) < 2 ^ (N + 2)`. -/
theorem dyadic_shell_excursion_bounds {N : ℕ} (hN : 1 ≤ N) {R : ℝ}
    (hlo : (2 : ℝ) ^ N ≤ R) (hhi : R < (2 : ℝ) ^ (N + 1)) :
    (2 : ℝ) ^ N ≤ 2 * √(R ^ 2 - 1) ∧ 2 * √(R ^ 2 - 1) < (2 : ℝ) ^ (N + 2) := by
  have h2N : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
    have hpow : 2 ^ 1 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    exact_mod_cast hpow
  have hR_pos : 0 < R := by linarith
  constructor
  · have hsq : ((2 : ℝ) ^ N) ^ 2 ≤ (2 * √(R ^ 2 - 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith)]; nlinarith
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hle
  · have hlt : √(R ^ 2 - 1) < R := by rw [Real.sqrt_lt' hR_pos]; linarith
    calc
      2 * √(R ^ 2 - 1) < 2 * R := by linarith
      _ < 2 * (2 : ℝ) ^ (N + 1) := by linarith
      _ = (2 : ℝ) ^ (N + 2) := by rw [pow_succ']; ring

/-- Sharpness witness for the dyadic shell upper bound: at `N = 1, R = 3`,
`2 ^ 1 ≤ 3 < 2 ^ 2`, yet `2 * √(3 ^ 2 - 1) = 4 * √2 > 4 = 2 ^ (1 + 1)`. -/
theorem dyadic_shell_excursion_sharp_witness :
    (2 : ℝ) ^ 1 ≤ (3 : ℝ) ∧
      (3 : ℝ) < (2 : ℝ) ^ (1 + 1) ∧
      2 * √((3 : ℝ) ^ 2 - 1) = 4 * √2 ∧
      (2 : ℝ) ^ (1 + 1) < 2 * √((3 : ℝ) ^ 2 - 1) := by
  have hsqrt8 : √((3 : ℝ) ^ 2 - 1) = 2 * √2 := by
    rw [show (3 : ℝ) ^ 2 - 1 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, by norm_num, by rw [hsqrt8]; ring, ?_⟩
  rw [hsqrt8, show (2 : ℝ) ^ (1 + 1) = 4 by norm_num]
  have hlt : (4 : ℝ) ^ 2 < (4 * √2) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- Entry x-coordinate of the semicircle `(c, R)` into `stdHoroball` on the same side of `c` as
`x`. -/
noncomputable def sameSideHoroballEntry (c R x : ℝ) : ℝ :=
  if x ≤ c then horoballEntry c R else horoballExit c R

theorem sameSideHoroballEntry_def (c R x : ℝ) :
    sameSideHoroballEntry c R x = if x ≤ c then horoballEntry c R else horoballExit c R := rfl

theorem sameSideHoroballEntry_of_le {c R x : ℝ} (h : x ≤ c) :
    sameSideHoroballEntry c R x = horoballEntry c R := by simp [sameSideHoroballEntry_def, h]

theorem sameSideHoroballEntry_of_gt {c R x : ℝ} (h : c < x) :
    sameSideHoroballEntry c R x = horoballExit c R := by
  simp [sameSideHoroballEntry_def, not_le_of_gt h]

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a)
      (Real.sqrt_nonneg b)]⟩

/-- Core algebraic inequality for the horoball entry-projection lemma:
`|y.re - c| - √(R ^ 2 - 1) ≤ √(1 - y.im ^ 2)`. -/
theorem horoball_entry_projection_le_sqrt {y : ℍ} (hy : y.im < 1) {c R : ℝ}
    (hR : 1 ≤ R) (hmem : y ∈ semicircleGeodesic c R) :
    |y.re - c| - √(R ^ 2 - 1) ≤ √(1 - y.im ^ 2) := by
  rw [mem_semicircleGeodesic_iff] at hmem
  have h1 : 0 ≤ R ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ 1 - y.im ^ 2 := by nlinarith [y.im_pos]
  have habs : |y.re - c| = √((R ^ 2 - 1) + (1 - y.im ^ 2)) := by
    rw [← show (y.re - c) ^ 2 = (R ^ 2 - 1) + (1 - y.im ^ 2) by linarith, Real.sqrt_sq_eq_abs]
  rw [habs]
  linarith [sqrt_add_le_add_sqrt h1 h2]

/-- Identification of `|sameSideHoroballEntry c R y.re - y.re|` with `|y.re - c| - √(R ^ 2 - 1)`
whenever `y.im < 1 ≤ R` and `y ∈ semicircleGeodesic c R`. -/
theorem abs_sameSideHoroballEntry_sub_eq {y : ℍ} (hy : y.im < 1) {c R : ℝ}
    (hR : 1 ≤ R) (hmem : y ∈ semicircleGeodesic c R) :
    |sameSideHoroballEntry c R y.re - y.re| = |y.re - c| - √(R ^ 2 - 1) := by
  rw [mem_semicircleGeodesic_iff] at hmem
  have hgt : √(R ^ 2 - 1) < |y.re - c| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [y.im_pos])
  rcases le_or_gt y.re c with hle | hgt_c
  · have habs : |y.re - c| = c - y.re := by rw [abs_of_nonpos (by linarith)]; ring
    rw [sameSideHoroballEntry_of_le hle, horoballEntry_def, habs,
      abs_of_pos (by linarith [habs ▸ hgt])]
    ring
  · have habs : |y.re - c| = y.re - c := abs_of_pos (by linarith)
    rw [sameSideHoroballEntry_of_gt hgt_c, horoballExit_def, habs,
      abs_of_neg (by linarith [habs ▸ hgt])]
    ring

/-- Basic horoball entry-projection lemma: for `y ∈ ℍ` outside `stdHoroball` and any semicircle
`(c, R)` through `y` entering `stdHoroball`, the horizontal distance to the same-side entry point
is at most `√(1 - y.im ^ 2)`. -/
theorem abs_sameSideHoroballEntry_sub_le_sqrt {y : ℍ} (hy : y.im < 1) {c R : ℝ}
    (hR : 1 ≤ R) (hmem : y ∈ semicircleGeodesic c R) :
    |sameSideHoroballEntry c R y.re - y.re| ≤ √(1 - y.im ^ 2) := by
  rw [abs_sameSideHoroballEntry_sub_eq hy hR hmem]
  exact horoball_entry_projection_le_sqrt hy hR hmem

/-- Basic horoball entry-projection lemma (strict unit bound):
`|sameSideHoroballEntry c R y.re - y.re| < 1`. -/
theorem abs_sameSideHoroballEntry_sub_lt_one {y : ℍ} (hy : y.im < 1) {c R : ℝ}
    (hR : 1 ≤ R) (hmem : y ∈ semicircleGeodesic c R) :
    |sameSideHoroballEntry c R y.re - y.re| < 1 :=
  (abs_sameSideHoroballEntry_sub_le_sqrt hy hR hmem).trans_lt <| by
    rw [Real.sqrt_lt' zero_lt_one]; nlinarith [y.im_pos]

/-- Tightness for opposite-side tangent semicircles of radius `1` through `y` (`y.im < 1`):
their tangency points have separation `2 * √(1 - y.im ^ 2)`, exceeding `1` iff `y.im < √3 / 2`. -/
theorem tangent_semicircle_entry_separation {y : ℍ} (hy : y.im < 1) :
    let c₁ : ℝ := y.re - √(1 - y.im ^ 2)
    let c₂ : ℝ := y.re + √(1 - y.im ^ 2)
    y ∈ semicircleGeodesic c₁ 1 ∧ y ∈ semicircleGeodesic c₂ 1 ∧
      c₂ - c₁ = 2 * √(1 - y.im ^ 2) ∧ (1 < c₂ - c₁ ↔ y.im < √3 / 2) := by
  intro c₁ c₂
  have hnn : 0 ≤ 1 - y.im ^ 2 := by nlinarith [y.im_pos]
  have hc₁ : y ∈ semicircleGeodesic c₁ 1 := by
    rw [mem_semicircleGeodesic_iff, show y.re - c₁ = √(1 - y.im ^ 2) by simp [c₁],
      Real.sq_sqrt hnn]; ring
  have hc₂ : y ∈ semicircleGeodesic c₂ 1 := by
    rw [mem_semicircleGeodesic_iff,
      show (y.re - c₂) ^ 2 = √(1 - y.im ^ 2) ^ 2 by simp only [c₂]; ring,
      Real.sq_sqrt hnn]; ring
  have hdiff : c₂ - c₁ = 2 * √(1 - y.im ^ 2) := by simp only [c₁, c₂]; ring
  refine ⟨hc₁, hc₂, hdiff, ?_⟩
  rw [hdiff]
  constructor
  · intro h
    have hsq : (1 : ℝ) ^ 2 < (2 * √(1 - y.im ^ 2)) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt hnn] at hsq
    have : y.im ^ 2 < (√3 / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    nlinarith [y.im_pos, Real.sqrt_nonneg 3]
  · intro h
    have hsq : y.im ^ 2 < (√3 / 2) ^ 2 := by nlinarith [y.im_pos, Real.sqrt_nonneg 3]
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    have : y.im ^ 2 < 3 / 4 := by norm_num at hsq; exact hsq
    have : (1 : ℝ) ^ 2 < (2 * √(1 - y.im ^ 2)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hnn]; linarith
    nlinarith [Real.sqrt_nonneg (1 - y.im ^ 2)]

/-- Tightness witness: at `y.im = 1 / 2`, the opposite-side tangent semicircles have entry
separation `√3 > 1`. -/
theorem tangent_semicircle_separation_witness :
    let y : ℍ := ⟨⟨0, 1 / 2⟩, by norm_num⟩
    2 * √(1 - y.im ^ 2) = √3 ∧ 1 < √3 := by
  intro y
  have hsq4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · change 2 * √(1 - (1 / 2 : ℝ) ^ 2) = √3
    rw [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num), hsq4]; ring
  · have : (1 : ℝ) ^ 2 < (√3) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]

/-! ### Perpendicular geodesic projection formula -/

/-- Center `c_P = R ^ 2 / √(R ^ 2 - 1)` of the semicircle orthogonal to `x ^ 2 + y ^ 2 = R ^ 2`
passing through `(√(R ^ 2 - 1), 1)`. -/
noncomputable def perpSemicircleCenter (R : ℝ) : ℝ := R ^ 2 / √(R ^ 2 - 1)

theorem perpSemicircleCenter_def (R : ℝ) : perpSemicircleCenter R = R ^ 2 / √(R ^ 2 - 1) := rfl

/-- Radius `r_P = R / √(R ^ 2 - 1)` of the semicircle orthogonal to `x ^ 2 + y ^ 2 = R ^ 2`
passing through `(√(R ^ 2 - 1), 1)`. -/
noncomputable def perpSemicircleRadius (R : ℝ) : ℝ := R / √(R ^ 2 - 1)

theorem perpSemicircleRadius_def (R : ℝ) : perpSemicircleRadius R = R / √(R ^ 2 - 1) := rfl

/-- The orthogonal semicircle has radius strictly greater than `1` for `R > 1`. -/
theorem perpSemicircleRadius_gt_one {R : ℝ} (hR : 1 < R) : 1 < perpSemicircleRadius R := by
  have hspos : 0 < √(R ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  rw [perpSemicircleRadius_def, one_lt_div hspos, Real.sqrt_lt' (by linarith)]
  linarith

/-- Circle orthogonality identity `R ^ 2 + r_P ^ 2 = c_P ^ 2`. -/
theorem perpSemicircle_orthogonal {R : ℝ} (hR : 1 < R) :
    R ^ 2 + perpSemicircleRadius R ^ 2 = perpSemicircleCenter R ^ 2 := by
  have hsub : 0 < R ^ 2 - 1 := by nlinarith
  rw [perpSemicircleRadius_def, perpSemicircleCenter_def, div_pow, div_pow, Real.sq_sqrt hsub.le]
  field_simp [hsub.ne']; ring

/-- The two radial vectors at `(√(R ^ 2 - 1), 1)` are orthogonal (dot product zero). -/
theorem perpSemicircle_dot_eq_zero {R : ℝ} (hR : 1 < R) :
    √(R ^ 2 - 1) * (√(R ^ 2 - 1) - perpSemicircleCenter R) + 1 * 1 = 0 := by
  have hsub : 0 < R ^ 2 - 1 := by nlinarith
  rw [perpSemicircleCenter_def, mul_sub, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hsub).ne',
    Real.mul_self_sqrt hsub.le]
  ring

/-- Intersections of the orthogonal semicircle `P` with `y = 1`:
`√(R ^ 2 - 1)` and `(R ^ 2 + 1) / √(R ^ 2 - 1)`. -/
theorem perpSemicircle_horoball_intersections {R : ℝ} (hR : 1 < R) :
    horoballEntry (perpSemicircleCenter R) (perpSemicircleRadius R) = √(R ^ 2 - 1) ∧
      horoballExit (perpSemicircleCenter R) (perpSemicircleRadius R) =
        (R ^ 2 + 1) / √(R ^ 2 - 1) := by
  have hsub : 0 < R ^ 2 - 1 := by nlinarith
  have hspos : 0 < √(R ^ 2 - 1) := Real.sqrt_pos.mpr hsub
  have hrad : √(perpSemicircleRadius R ^ 2 - 1) = 1 / √(R ^ 2 - 1) := by
    rw [perpSemicircleRadius_def, div_pow, Real.sq_sqrt hsub.le,
      show R ^ 2 / (R ^ 2 - 1) - 1 = 1 / (R ^ 2 - 1) by field_simp [hsub.ne']; ring,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  exact ⟨by rw [horoballEntry_def, hrad, perpSemicircleCenter_def, ← sub_div,
      div_eq_iff hspos.ne', Real.mul_self_sqrt hsub.le],
    by rw [horoballExit_def, hrad, perpSemicircleCenter_def, ← add_div]⟩

/-- Each connected component of `P` outside `stdHoroball` projects to an interval of Euclidean
width `√((R - 1) / (R + 1)) < 1`. -/
theorem perpSemicircle_outside_width {R : ℝ} (hR : 1 < R) :
    let w := √((R - 1) / (R + 1))
    perpSemicircleRadius R - (perpSemicircleCenter R - √(R ^ 2 - 1)) = w ∧
      (perpSemicircleCenter R + perpSemicircleRadius R) -
        (R ^ 2 + 1) / √(R ^ 2 - 1) = w ∧
      w < 1 := by
  intro w
  have hsub : 0 < R ^ 2 - 1 := by nlinarith
  have hspos : 0 < √(R ^ 2 - 1) := Real.sqrt_pos.mpr hsub
  have hp : 0 < R + 1 := by linarith
  have hw_eq : (R - 1) / √(R ^ 2 - 1) = w := by
    have hsq : ((R - 1) / √(R ^ 2 - 1)) ^ 2 = (R - 1) / (R + 1) := by
      rw [div_pow, Real.sq_sqrt hsub.le]; field_simp [hsub.ne', hp.ne']; ring
    rw [← Real.sqrt_sq (div_nonneg (by linarith) hspos.le), hsq]
  have hleft : perpSemicircleRadius R - (perpSemicircleCenter R - √(R ^ 2 - 1)) =
      (R - 1) / √(R ^ 2 - 1) := by
    rw [perpSemicircleRadius_def, perpSemicircleCenter_def]
    field_simp [hspos.ne']; rw [Real.sq_sqrt hsub.le]; ring
  have hright : (perpSemicircleCenter R + perpSemicircleRadius R) -
      (R ^ 2 + 1) / √(R ^ 2 - 1) = (R - 1) / √(R ^ 2 - 1) := by
    rw [perpSemicircleCenter_def, perpSemicircleRadius_def]; field_simp [hspos.ne']; ring
  refine ⟨hleft.trans hw_eq, hright.trans hw_eq, ?_⟩
  rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hp]
  linarith

/-- Total Euclidean projection diameter `2 * r_P = 2 * R / √(R ^ 2 - 1)` strictly exceeds `2`. -/
theorem perpSemicircle_diameter_gt_two {R : ℝ} (hR : 1 < R) :
    2 < 2 * perpSemicircleRadius R := by
  linarith [perpSemicircleRadius_gt_one hR]

/-- Concrete witness at `R = √2`: `c_P = 2`, `r_P = √2`, and total projection diameter
`2 * r_P = 2 * √2 > 2 > 1`. -/
theorem perpSemicircle_diameter_witness :
    perpSemicircleCenter √2 = 2 ∧
      perpSemicircleRadius √2 = √2 ∧
      2 * perpSemicircleRadius √2 = 2 * √2 ∧
      2 < 2 * √2 := by
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : perpSemicircleCenter √2 = 2 := by rw [perpSemicircleCenter_def, hsq2]; norm_num
  have hr : perpSemicircleRadius √2 = √2 := by rw [perpSemicircleRadius_def, hsq2]; norm_num
  refine ⟨hc, hr, by rw [hr], ?_⟩
  have : (2 : ℝ) ^ 2 < (2 * √2) ^ 2 := by rw [mul_pow, hsq2]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

end UpperHalfPlane

namespace TauCeti

open Set

/-! ### Hyperbolic right-triangle shadow angle bounds -/

/-- `Real.arctan` is concave on `[0, ∞)` because its derivative `x ↦ (1 + x ^ 2)⁻¹` is antitone
on `[0, ∞)`. -/
theorem concaveOn_arctan_Ici_zero : ConcaveOn ℝ (Ici (0 : ℝ)) Real.arctan := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0) Real.continuous_arctan.continuousOn
  · exact fun x _ ↦ (Real.differentiableAt_arctan x).differentiableWithinAt
  · intro x hx y _ hxy
    have hx0 : 0 ≤ x := interior_subset hx
    simp only [Real.deriv_arctan]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)

/-- Concavity chord inequality `(π / 4) * u ≤ arctan u` for every `u ∈ [0, 1]`. -/
theorem pi_div_four_mul_le_arctan {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (Real.pi / 4) * u ≤ Real.arctan u := by
  have h := concaveOn_arctan_Ici_zero.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    (show (1 : ℝ) ∈ Ici 0 from zero_le_one) (sub_nonneg.mpr hu.2) hu.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.arctan_zero, Real.arctan_one] at h
  linarith

/-- For every `T ∈ ℝ`, `1 / cosh T ∈ (0, 1]`. -/
theorem inv_cosh_mem_Ioc (T : ℝ) : 1 / Real.cosh T ∈ Ioc (0 : ℝ) 1 :=
  ⟨div_pos zero_lt_one (Real.cosh_pos T), (div_le_one (Real.cosh_pos T)).mpr (Real.one_le_cosh T)⟩

/-- Elementary bound `exp (-T) ≤ 1 / cosh T` for all `T ≥ 0`. -/
theorem exp_neg_le_inv_cosh {T : ℝ} (hT : 0 ≤ T) : Real.exp (-T) ≤ 1 / Real.cosh T := by
  rw [le_div_iff₀ (Real.cosh_pos T), Real.cosh_eq]
  have h1 : Real.exp (-T) * Real.exp T = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [Real.exp_pos (-T)]

/-- Monotonicity comparison `1 / cosh T ≤ tanh (L - T) / sinh T` for `T > 0` and `L ≥ 2 * T`. -/
theorem inv_cosh_le_tanh_div_sinh {T L : ℝ} (hT : 0 < T) (hL : 2 * T ≤ L) :
    1 / Real.cosh T ≤ Real.tanh (L - T) / Real.sinh T := by
  rw [div_le_div_iff₀ (Real.cosh_pos T) (Real.sinh_pos_iff.mpr hT), one_mul,
    ← div_le_iff₀ (Real.cosh_pos T), ← Real.tanh_eq_sinh_div_cosh]
  exact tanh_mono (by linarith)

/-- Universal hyperbolic right-triangle shadow angle lower bound: for all `T > 0` and `L ≥ 2 * T`,
`(π / 4) * exp (-T) ≤ arctan (tanh (L - T) / sinh T)`. -/
theorem shadow_angle_lower_bound {T L : ℝ} (hT : 0 < T) (hL : 2 * T ≤ L) :
    (Real.pi / 4) * Real.exp (-T) ≤ Real.arctan (Real.tanh (L - T) / Real.sinh T) :=
  (mul_le_mul_of_nonneg_left (exp_neg_le_inv_cosh hT.le) (by positivity)).trans <|
    (pi_div_four_mul_le_arctan (Ioc_subset_Icc_self (inv_cosh_mem_Ioc T))).trans <|
      Real.arctan_mono (inv_cosh_le_tanh_div_sinh hT hL)

/-- Corollary under `1 / 2 < tanh T`: the tangent ratio dominates `1 / (2 * sinh T) > exp (-T)`. -/
theorem shadow_angle_ratio_of_half_lt_tanh {T L : ℝ} (hT : 0 < T)
    (htanh : 1 / 2 < Real.tanh T) (hL : 2 * T ≤ L) :
    1 / (2 * Real.sinh T) < Real.tanh (L - T) / Real.sinh T ∧
      Real.exp (-T) < 1 / (2 * Real.sinh T) := by
  have hsinh : 0 < Real.sinh T := Real.sinh_pos_iff.mpr hT
  refine ⟨?_, ?_⟩
  · rw [show 1 / (2 * Real.sinh T) = (1 / 2) / Real.sinh T by ring]
    exact div_lt_div_of_pos_right (htanh.trans_le (tanh_mono (by linarith))) hsinh
  · rw [lt_div_iff₀ (by positivity), Real.sinh_eq]
    have hmul : Real.exp (-T) * Real.exp T = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-T)]

/-- Threshold verification: `1 / 2 < tanh T` holds for every `T ≥ 1`. -/
theorem half_lt_tanh_of_one_le {T : ℝ} (hT : 1 ≤ T) : 1 / 2 < Real.tanh T := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h2 : (4 : ℝ) < Real.exp 2 := by
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; nlinarith
  have htan1 : 1 / 2 < Real.tanh 1 := by
    rw [show (1 : ℝ) = (2 : ℝ) / 2 by norm_num, tanh_half_eq_exp_ratio,
      div_lt_div_iff₀ two_pos (by positivity)]
    linarith
  exact htan1.trans_le (tanh_mono hT)

/-- Jordan's inequality applied to the shadow half-angle: for any `ψ` satisfying
`(π / 4) * exp (-T) ≤ ψ ≤ π`, `exp (-L) / sin (ψ / 2) ^ 2 ≤ 16 * exp (2 * T - L)`. -/
theorem exp_neg_div_sin_half_sq_le {T L ψ : ℝ}
    (hψ₁ : (Real.pi / 4) * Real.exp (-T) ≤ ψ) (hψ₂ : ψ ≤ Real.pi) :
    Real.exp (-L) / Real.sin (ψ / 2) ^ 2 ≤ 16 * Real.exp (2 * T - L) := by
  have hψ_pos : 0 < ψ := lt_of_lt_of_le (by positivity) hψ₁
  have hlb : Real.exp (-T) / 4 ≤ Real.sin (ψ / 2) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hcalc : Real.exp (-T) / 4 ≤ 2 / Real.pi * (ψ / 2) := by
      rw [show 2 / Real.pi * (ψ / 2) = ψ / Real.pi by field_simp [hpi.ne'],
        div_le_div_iff₀ (by norm_num) hpi]; linarith
    exact hcalc.trans (Real.mul_le_sin (by positivity) (by linarith))
  have hlb_pos : 0 < Real.exp (-T) / 4 := by positivity
  calc
    Real.exp (-L) / Real.sin (ψ / 2) ^ 2
        ≤ Real.exp (-L) / (Real.exp (-T) / 4) ^ 2 :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos hlb_pos) (by nlinarith)
    _ = 16 * Real.exp (2 * T - L) := by
          rw [div_pow, show Real.exp (-T) ^ 2 = Real.exp (-(2 * T)) by
              rw [sq, ← Real.exp_add]; ring_nf,
            Real.exp_sub, Real.exp_neg (2 * T), Real.exp_neg L]
          field_simp [ne_of_gt (Real.exp_pos (2 * T)), ne_of_gt (Real.exp_pos L)]; norm_num

/-- Combined Poisson-kernel decay outside the shadow sector: for `T > 0`, `L ≥ 2 * T`, and
`arctan (tanh (L - T) / sinh T) ≤ |θ| ≤ π`,
`poissonKernelDeriv ((exp L - 1) / (exp L + 1)) θ ≤ 16 * exp (2 * T - L)`. -/
theorem poissonKernelDeriv_le_sixteen_exp_sub {T L θ : ℝ} (hT : 0 < T) (hL : 2 * T ≤ L)
    (hθ₁ : Real.arctan (Real.tanh (L - T) / Real.sinh T) ≤ |θ|) (hθ₂ : |θ| ≤ Real.pi) :
    poissonKernelDeriv ((Real.exp L - 1) / (Real.exp L + 1)) θ ≤ 16 * Real.exp (2 * T - L) := by
  set ψ := Real.arctan (Real.tanh (L - T) / Real.sinh T)
  have hψ₁ : (Real.pi / 4) * Real.exp (-T) ≤ ψ := shadow_angle_lower_bound hT hL
  have hψ_le_pi : ψ ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two (Real.tanh (L - T) / Real.sinh T), Real.pi_pos]
  exact (poissonKernelDeriv_le_exp_neg_div_sin_sq (lt_of_lt_of_le (by positivity) hψ₁)
    hψ_le_pi hθ₁ hθ₂).trans (exp_neg_div_sin_half_sq_le hψ₁ hψ_le_pi)

/-- Uniform constant bound `≤ 16` outside the shadow sector when `T > 0` and `L ≥ 2 * T`. -/
theorem poissonKernelDeriv_le_sixteen {T L θ : ℝ} (hT : 0 < T) (hL : 2 * T ≤ L)
    (hθ₁ : Real.arctan (Real.tanh (L - T) / Real.sinh T) ≤ |θ|) (hθ₂ : |θ| ≤ Real.pi) :
    poissonKernelDeriv ((Real.exp L - 1) / (Real.exp L + 1)) θ ≤ 16 :=
  (poissonKernelDeriv_le_sixteen_exp_sub hT hL hθ₁ hθ₂).trans
    (by linarith [Real.exp_le_one_iff.mpr (show 2 * T - L ≤ 0 by linarith)])

/-- Corollary yielding the `16 * exp (2 * T)` upper bound matching the `L ≤ 2 * T` regime. -/
theorem poissonKernelDeriv_le_sixteen_exp_two_mul {T L θ : ℝ} (hT : 0 < T) (hL : 2 * T ≤ L)
    (hθ₁ : Real.arctan (Real.tanh (L - T) / Real.sinh T) ≤ |θ|) (hθ₂ : |θ| ≤ Real.pi) :
    poissonKernelDeriv ((Real.exp L - 1) / (Real.exp L + 1)) θ ≤ 16 * Real.exp (2 * T) :=
  (poissonKernelDeriv_le_sixteen hT hL hθ₁ hθ₂).trans
    (by linarith [Real.one_le_exp (show (0 : ℝ) ≤ 2 * T by linarith)])

/-- Active witness verifying all hypotheses of `shadow_angle_lower_bound` and
`poissonKernelDeriv_le_sixteen` at `T = 1`, `L = 2`, `θ = π / 2`. -/
theorem shadow_angle_bound_witness :
    (0 : ℝ) < 1 ∧ 2 * (1 : ℝ) ≤ 2 ∧ 1 / 2 < Real.tanh 1 ∧
      Real.arctan (Real.tanh (2 - 1) / Real.sinh 1) ≤ |Real.pi / 2| ∧ |Real.pi / 2| ≤ Real.pi ∧
      poissonKernelDeriv ((Real.exp 2 - 1) / (Real.exp 2 + 1)) (Real.pi / 2) ≤ 16 := by
  have hpi_half : |Real.pi / 2| = Real.pi / 2 := abs_of_pos (by positivity)
  have hθ₁ : Real.arctan (Real.tanh (2 - 1) / Real.sinh 1) ≤ |Real.pi / 2| := by
    rw [hpi_half]; exact (Real.arctan_lt_pi_div_two _).le
  have hθ₂ : |Real.pi / 2| ≤ Real.pi := by rw [hpi_half]; linarith [Real.pi_pos]
  have hL : 2 * (1 : ℝ) ≤ 2 := by norm_num
  exact ⟨zero_lt_one, hL, half_lt_tanh_of_one_le le_rfl, hθ₁, hθ₂,
    poissonKernelDeriv_le_sixteen zero_lt_one hL hθ₁ hθ₂⟩

end TauCeti
