module

public import PaperLib.NumberTheory.JensenPolynomial.ModularSaddle
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Universal Polar Gaussian Saddle Integral and Hankel Coefficients

This module constructs and analyzes the universal one-parameter polar Gaussian saddle integral
$$J_k(\varepsilon) = \frac{1}{\sqrt{2\pi}} \int_{-1/\varepsilon}^{1/\varepsilon}
  (1 - i \varepsilon u)^{-k} \exp\!\left(-\frac{u^2}{2(1 - i \varepsilon u)}\right) du$$
arising from the $S$-transformation major arc of weakly holomorphic modular forms of real weight $k$
on $\mathrm{SL}_2(\mathbb{Z})$, together with its universal real Hankel asymptotic coefficients
$\beta_w(k)$ (`UpperHalfPlane.modularHankelCoeff`).

## Main Definitions

* `UpperHalfPlane.modularHankelCoeff`: universal real Hankel / saddle-point coefficients
  $\beta_w(k)$.
* `UpperHalfPlane.polarGaussianIntegrand`: integrand
  $(1 - i \varepsilon u)^{-k} \exp(-u^2 / (2(1 - i \varepsilon u)))$ of $J_k(\varepsilon)$.
* `UpperHalfPlane.polarGaussianInt`: normalized integral $J_k(\varepsilon)$ on
  $[-1/\varepsilon, 1/\varepsilon]$.

## Main Results

* `UpperHalfPlane.modularHankelCoeff_zero`: $\beta_0(k) = 1$.
* `UpperHalfPlane.modularHankelCoeff_one`: $\beta_1(k) = -\frac{4(k - 1)^2 - 1}{8}$.
* `UpperHalfPlane.modularHankelCoeff_one_neg_half`: $\beta_1(-1/2) = -1$ (Lehmer's subleading
  partition coefficient).
* `UpperHalfPlane.exists_polarGaussianInt_asymp`: for every $M \in \mathbb{N}$,
  $J_k(\varepsilon) = \sum_{w=0}^M \beta_w(k) \varepsilon^{2 w} + O(\varepsilon^{2 M + 2})$ as
  $\varepsilon \to 0^+$.
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped Manifold MatrixGroups Modular ModularGroup Polynomial Real UpperHalfPlane

namespace UpperHalfPlane

/-! ### 1. Universal Bivariate Saddle Polynomials and Hankel Coefficients -/

private noncomputable def modularPhasePoly (k : ℝ) (R : ℕ) (ε : ℝ) : ℂ[X] :=
  ∑ r ∈ Finset.Icc 1 R,
    (Polynomial.C (-(1 / 2 : ℂ) * (Complex.I * (ε : ℂ)) ^ r) * Polynomial.X ^ (r + 2) +
      Polynomial.C (((k : ℂ) / (r : ℂ)) * (Complex.I * (ε : ℂ)) ^ r) * Polynomial.X ^ r)

private noncomputable def modularPhaseBivar (k : ℝ) (R : ℕ) : Polynomial (ℂ[X]) :=
  ∑ r ∈ Finset.Icc 1 R,
    (Polynomial.C (Polynomial.C (-(1 / 2 : ℂ) * Complex.I ^ r) * Polynomial.X ^ r) *
        Polynomial.X ^ (r + 2) +
      Polynomial.C (Polynomial.C (((k : ℂ) / (r : ℂ)) * Complex.I ^ r) * Polynomial.X ^ r) *
        Polynomial.X ^ r)

private noncomputable def modularTruncExpBivar (k : ℝ) (R : ℕ) : Polynomial (ℂ[X]) :=
  ∑ p ∈ Finset.range (R + 1),
    Polynomial.C (Polynomial.C ((p.factorial : ℂ)⁻¹)) * (modularPhaseBivar k R) ^ p

private noncomputable def modularGaussianPoly (k : ℝ) (R K : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (K + 1),
    Polynomial.C (Real.gaussianEvenMoment i : ℂ) * (modularTruncExpBivar k R).coeff (2 * i)

private lemma map_eval_modularPhaseBivar (k : ℝ) (R : ℕ) (ε : ℝ) :
    (modularPhaseBivar k R).map (Polynomial.evalRingHom (ε : ℂ)) = modularPhasePoly k R ε := by
  dsimp [modularPhaseBivar, modularPhasePoly]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, mul_pow]
  congr 2 <;> ring_nf

private lemma eval_coeff_modularTruncExpBivar (k : ℝ) (R j : ℕ) (ε : ℝ) :
    ((modularTruncExpBivar k R).coeff j).eval (ε : ℂ) =
      (Polynomial.truncExpPoly R (modularPhasePoly k R ε)).coeff j := by
  have hmap : (modularTruncExpBivar k R).map (Polynomial.evalRingHom (ε : ℂ)) =
      Polynomial.truncExpPoly R (modularPhasePoly k R ε) := by
    dsimp [modularTruncExpBivar]
    rw [Polynomial.truncExpPoly_def, Polynomial.map_sum, ← map_eval_modularPhaseBivar k R ε]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.coe_evalRingHom, Polynomial.eval_C]
  simpa [Polynomial.coeff_map, Polynomial.coe_evalRingHom] using
    congr_arg (fun P : ℂ[X] ↦ P.coeff j) hmap

private lemma eval_modularGaussianPoly (k : ℝ) (R K : ℕ) (ε : ℝ) :
    (modularGaussianPoly k R K).eval (ε : ℂ) =
      ∑ i ∈ Finset.range (K + 1),
        (Real.gaussianEvenMoment i : ℂ) *
          (Polynomial.truncExpPoly R (modularPhasePoly k R ε)).coeff (2 * i) := by
  dsimp [modularGaussianPoly]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_coeff_modularTruncExpBivar]

private lemma modularPhasePoly_neg (k : ℝ) (R : ℕ) (ε : ℝ) :
    modularPhasePoly k R (-ε) = (modularPhasePoly k R ε).comp (-Polynomial.X) := by
  dsimp [modularPhasePoly]
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
    Polynomial.X_comp, Complex.ofReal_neg, mul_neg]
  have hp1 : (-Polynomial.X : ℂ[X]) ^ (r + 2) =
      Polynomial.C ((-1 : ℂ) ^ r) * Polynomial.X ^ (r + 2) := by
    rw [← neg_one_mul, mul_pow, pow_add, neg_one_sq, mul_one,
      show (-1 : ℂ[X]) = Polynomial.C (-1 : ℂ) by simp, ← map_pow]
  have hp2 : (-Polynomial.X : ℂ[X]) ^ r = Polynomial.C ((-1 : ℂ) ^ r) * Polynomial.X ^ r := by
    rw [← neg_one_mul, mul_pow, show (-1 : ℂ[X]) = Polynomial.C (-1 : ℂ) by simp, ← map_pow]
  have hc : (-(Complex.I * (ε : ℂ))) ^ r = (-1 : ℂ) ^ r * (Complex.I * (ε : ℂ)) ^ r := by
    rw [← neg_one_mul, mul_pow]
  rw [hp1, hp2, hc]
  simp only [← mul_assoc, ← Polynomial.C_mul]
  congr 2 <;> congr 1 <;> ring

private lemma modularPhasePoly_conj (k : ℝ) (R : ℕ) (ε : ℝ) :
    (modularPhasePoly k R ε).map (starRingEnd ℂ) =
      (modularPhasePoly k R ε).comp (-Polynomial.X) := by
  dsimp [modularPhasePoly]
  rw [Polynomial.map_sum, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.C_comp, Polynomial.X_comp]
  have hconj : (starRingEnd ℂ) ((Complex.I * (ε : ℂ)) ^ r) =
      (-1 : ℂ) ^ r * (Complex.I * (ε : ℂ)) ^ r := by
    rw [map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, ← neg_one_mul, mul_pow]
  have hp1 : (-Polynomial.X : ℂ[X]) ^ (r + 2) =
      Polynomial.C ((-1 : ℂ) ^ r) * Polynomial.X ^ (r + 2) := by
    rw [← neg_one_mul, mul_pow, pow_add, neg_one_sq, mul_one,
      show (-1 : ℂ[X]) = Polynomial.C (-1 : ℂ) by simp, ← map_pow]
  have hp2 : (-Polynomial.X : ℂ[X]) ^ r = Polynomial.C ((-1 : ℂ) ^ r) * Polynomial.X ^ r := by
    rw [← neg_one_mul, mul_pow, show (-1 : ℂ[X]) = Polynomial.C (-1 : ℂ) by simp, ← map_pow]
  rw [hp1, hp2]
  simp only [← mul_assoc, ← Polynomial.C_mul]
  congr 2 <;> congr 1
  · rw [map_mul, hconj]; simp [map_ofNat]; ring
  · rw [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_natCast, hconj]; ring

private lemma coeff_two_mul_comp_neg_X (P : ℂ[X]) (i : ℕ) :
    (P.comp (-Polynomial.X)).coeff (2 * i) = P.coeff (2 * i) := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ P.support,
      (((Polynomial.C (P.coeff j) * Polynomial.X ^ j).comp (-Polynomial.X)).coeff (2 * i)) =
        if j = 2 * i then P.coeff j else 0 := by
    intro j _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← neg_one_mul, mul_pow, show (-1 : ℂ[X]) = Polynomial.C (-1 : ℂ) by simp, ← map_pow,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial_apply]
    by_cases hj : j = 2 * i
    · subst hj; rw [pow_mul, neg_one_sq, one_pow, mul_one]
    · simp [hj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hm : 2 * i ∈ P.support
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    exact (Polynomial.notMem_support_iff.mp hm).symm

private lemma truncExpPoly_comp_neg_X (R : ℕ) (P : ℂ[X]) :
    Polynomial.truncExpPoly R (P.comp (-Polynomial.X)) =
      (Polynomial.truncExpPoly R P).comp (-Polynomial.X) := by
  rw [Polynomial.truncExpPoly_def, Polynomial.truncExpPoly_def, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]

private lemma eq_zero_of_eval_ofReal_eq_zero {Q : ℂ[X]} (h : ∀ x : ℝ, Q.eval (x : ℂ) = 0) :
    Q = 0 := by
  by_contra hQ
  have hfin : (Q.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have hsub : Set.range (Complex.ofReal : ℝ → ℂ) ⊆ (Q.roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, rfl⟩
    simp [Polynomial.mem_roots hQ, h x]
  exact Set.infinite_range_of_injective Complex.ofReal_injective (hfin.subset hsub)

private lemma coeff_odd_modularGaussianPoly (k : ℝ) (R K w : ℕ) :
    (modularGaussianPoly k R K).coeff (2 * w + 1) = 0 := by
  let G := modularGaussianPoly k R K
  have heven : G.comp (-Polynomial.X) = G := by
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_ofReal_eq_zero fun x ↦ ?_
    rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      ← Complex.ofReal_neg, eval_modularGaussianPoly, eval_modularGaussianPoly,
      modularPhasePoly_neg, truncExpPoly_comp_neg_X]
    have hsum : ∀ i ∈ Finset.range (K + 1),
        (Real.gaussianEvenMoment i : ℂ) *
            ((Polynomial.truncExpPoly R (modularPhasePoly k R x)).comp
              (-Polynomial.X)).coeff (2 * i) =
          (Real.gaussianEvenMoment i : ℂ) *
            (Polynomial.truncExpPoly R (modularPhasePoly k R x)).coeff (2 * i) :=
      fun i _ ↦ by rw [coeff_two_mul_comp_neg_X]
    rw [Finset.sum_congr rfl hsum, sub_self]
  have h1 : (G.comp (-Polynomial.X)).coeff (2 * w + 1) = -G.coeff (2 * w + 1) := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow G]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ G.support,
        (((Polynomial.C (G.coeff j) * Polynomial.X ^ j).comp (-Polynomial.X)).coeff (2 * w + 1)) =
          if j = 2 * w + 1 then -G.coeff j else 0 := by
      intro j _
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        ← neg_one_mul, mul_pow, show (-1 : ℂ[X]) = Polynomial.C (-1 : ℂ) by simp, ← map_pow,
        ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial]
      by_cases hj : j = 2 * w + 1
      · subst hj; rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; simp
      · simp [hj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hm : 2 * w + 1 ∈ G.support
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      rw [Polynomial.notMem_support_iff.mp hm, neg_zero]
  rw [heven] at h1
  dsimp [G] at h1
  exact CharZero.eq_neg_self_iff.mp h1

private lemma im_coeff_modularGaussianPoly (k : ℝ) (R K j : ℕ) :
    ((modularGaussianPoly k R K).coeff j).im = 0 := by
  let G := modularGaussianPoly k R K
  have hreal_poly : G.map (starRingEnd ℂ) = G := by
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_ofReal_eq_zero fun x ↦ ?_
    rw [Polynomial.eval_sub, Polynomial.eval_map, ← Complex.conj_ofReal x,
      Polynomial.eval₂_at_apply, Complex.conj_ofReal]
    rw [eval_modularGaussianPoly, map_sum]
    have hterm : ∀ i ∈ Finset.range (K + 1),
        (starRingEnd ℂ) ((Real.gaussianEvenMoment i : ℂ) *
            (Polynomial.truncExpPoly R (modularPhasePoly k R x)).coeff (2 * i)) =
          (Real.gaussianEvenMoment i : ℂ) *
            (Polynomial.truncExpPoly R (modularPhasePoly k R x)).coeff (2 * i) := by
      intro i _
      rw [map_mul, Complex.conj_ofReal]
      congr 1
      have hmap_tr : (Polynomial.truncExpPoly R (modularPhasePoly k R x)).map (starRingEnd ℂ) =
          Polynomial.truncExpPoly R ((modularPhasePoly k R x).map (starRingEnd ℂ)) := by
        rw [Polynomial.truncExpPoly_def, Polynomial.truncExpPoly_def, Polynomial.map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_inv₀,
          map_natCast]
      have hc := congr_arg (fun P : ℂ[X] ↦ P.coeff (2 * i)) hmap_tr
      rw [Polynomial.coeff_map, modularPhasePoly_conj, truncExpPoly_comp_neg_X,
        coeff_two_mul_comp_neg_X] at hc
      exact hc
    rw [Finset.sum_congr rfl hterm, sub_self]
  have hj := congr_arg (fun P : ℂ[X] ↦ P.coeff j) hreal_poly
  rw [Polynomial.coeff_map] at hj
  exact Complex.conj_eq_iff_im.mp hj

private lemma coeff_zero_modularGaussianPoly (k : ℝ) (R K : ℕ) :
    (modularGaussianPoly k R K).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← Complex.ofReal_zero, eval_modularGaussianPoly]
  have hp0 : modularPhasePoly k R 0 = 0 := by
    dsimp [modularPhasePoly]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr1 := (Finset.mem_Icc.mp hr).1
    simp [zero_pow (by omega : r ≠ 0)]
  have htr0 : Polynomial.truncExpPoly R (0 : ℂ[X]) = 1 := by
    rw [Polynomial.truncExpPoly_def, Finset.sum_eq_single 0]
    · simp
    · intro p _ hp0; simp [zero_pow hp0]
    · simp
  rw [hp0, htr0, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0
    have h2i : (2 * i : ℕ) ≠ 0 := by omega
    rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h h2i, mul_zero]
  · simp

/-- Universal real Hankel / saddle-point asymptotic coefficients $\beta_w(k)$ ($w \in \mathbb{N}$)
governing the all-orders expansion of Fourier coefficients of weight-$k$ weakly holomorphic modular
forms on $\mathrm{SL}_2(\mathbb{Z})$. -/
noncomputable def modularHankelCoeff (k : ℝ) (w : ℕ) : ℝ :=
  ((modularGaussianPoly k (2 * w + 1) ((2 * w + 1) * (2 * w + 3))).coeff (2 * w)).re

/-- Self-contained bivariate polynomial Gaussian-contraction formula for the universal Hankel /
saddle-point coefficient $\beta_w(k)$ (`modularHankelCoeff k w`), extracting the real part of the
$\varepsilon^{2 w}$ coefficient of the formal Gaussian expectation of the truncated exponential of
the polar saddle phase polynomial. -/
theorem modularHankelCoeff_def (k : ℝ) (w : ℕ) :
    modularHankelCoeff k w =
      (((∑ i ∈ Finset.range ((2 * w + 1) * (2 * w + 3) + 1),
          Polynomial.C (Real.gaussianEvenMoment i : ℂ) *
            (∑ p ∈ Finset.range ((2 * w + 1) + 1),
              Polynomial.C (Polynomial.C ((p.factorial : ℂ)⁻¹)) *
                (∑ r ∈ Finset.Icc 1 (2 * w + 1),
                  (Polynomial.C (Polynomial.C (-(1 / 2 : ℂ) * Complex.I ^ r) * Polynomial.X ^ r) *
                      Polynomial.X ^ (r + 2) +
                    Polynomial.C
                      (Polynomial.C (((k : ℂ) / (r : ℂ)) * Complex.I ^ r) * Polynomial.X ^ r) *
                      Polynomial.X ^ r)) ^ p).coeff (2 * i)).coeff (2 * w)).re) := by
  rfl

private lemma modularHankelCoeff_eq (k : ℝ) (w : ℕ) :
    modularHankelCoeff k w =
      ((modularGaussianPoly k (2 * w + 1) ((2 * w + 1) * (2 * w + 3))).coeff (2 * w)).re :=
  rfl

/-- Leading Hankel saddle coefficient $\beta_0(k) = 1$. -/
@[simp]
theorem modularHankelCoeff_zero (k : ℝ) : modularHankelCoeff k 0 = 1 := by
  rw [modularHankelCoeff_eq, mul_zero, coeff_zero_modularGaussianPoly, Complex.one_re]

/-! ### 2. Explicit Evaluation of $\beta_1(k)$ -/

private noncomputable def modularPhaseA1 (k : ℝ) : ℂ[X] :=
  Polynomial.C (-(1 / 2 : ℂ) * Complex.I) * Polynomial.X ^ 3 +
    Polynomial.C ((k : ℂ) * Complex.I) * Polynomial.X

private noncomputable def modularPhaseA2 (k : ℝ) : ℂ[X] :=
  Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 4 + Polynomial.C (-(k : ℂ) / 2) * Polynomial.X ^ 2

private noncomputable def modularPhaseA3 (k : ℝ) : ℂ[X] :=
  Polynomial.C ((1 / 2 : ℂ) * Complex.I) * Polynomial.X ^ 5 +
    Polynomial.C (-((k : ℂ) / 3) * Complex.I) * Polynomial.X ^ 3

private lemma modularPhasePoly_three_eq (k ε : ℝ) :
    modularPhasePoly k 3 ε =
      Polynomial.C (ε : ℂ) * modularPhaseA1 k +
        Polynomial.C ((ε : ℂ) ^ 2) * modularPhaseA2 k +
        Polynomial.C ((ε : ℂ) ^ 3) * modularPhaseA3 k := by
  dsimp [modularPhasePoly, modularPhaseA1, modularPhaseA2, modularPhaseA3]
  rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  ext j
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_pow, pow_one,
    Complex.I_sq, pow_succ Complex.I 2, Nat.cast_one, div_one, Nat.cast_ofNat]
  ring

private lemma coeff_even_mul_odd_even {Qo Qe : ℂ[X]} (i : ℕ)
    (ho : ∀ m : ℕ, Qo.coeff (2 * m) = 0) (he : ∀ m : ℕ, Qe.coeff (2 * m + 1) = 0) :
    (Qo * Qe).coeff (2 * i) = 0 := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ Qo.coeff a * Qe.coeff b)]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have ha_le : a ≤ 2 * i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rcases Nat.even_or_odd a with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm, ← two_mul, ho m, zero_mul]
  · rw [show 2 * i - a = 2 * (i - m - 1) + 1 by omega, he _, mul_zero]

private lemma coeff_two_modularTruncExpBivar_three (k : ℝ) (i : ℕ) :
    ((modularTruncExpBivar k 3).coeff (2 * i)).coeff 2 =
      (modularPhaseA2 k).coeff (2 * i) + (2 : ℂ)⁻¹ * ((modularPhaseA1 k) ^ 2).coeff (2 * i) := by
  let A₁ := modularPhaseA1 k
  let A₂ := modularPhaseA2 k
  let A₃ := modularPhaseA3 k
  have hA1_even : ∀ m : ℕ, A₁.coeff (2 * m) = 0 := fun m ↦ by
    dsimp only [A₁, modularPhaseA1]; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X]; simp [show 2 * m ≠ 3 by omega, show 2 * m ≠ 1 by omega]
  have hA3_even : ∀ m : ℕ, A₃.coeff (2 * m) = 0 := fun m ↦ by
    dsimp only [A₃, modularPhaseA3]; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]; simp [show 2 * m ≠ 5 by omega, show 2 * m ≠ 3 by omega]
  have hA2_odd : ∀ m : ℕ, A₂.coeff (2 * m + 1) = 0 := fun m ↦ by
    dsimp only [A₂, modularPhaseA2]; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]; simp [show 2 * m + 1 ≠ 4 by omega, show 2 * m + 1 ≠ 2 by omega]
  let Q := (modularTruncExpBivar k 3).coeff (2 * i) -
    (Polynomial.C ((1 : ℂ[X]).coeff (2 * i)) +
      Polynomial.C (A₂.coeff (2 * i) + (2 : ℂ)⁻¹ * (A₁ ^ 2).coeff (2 * i)) * Polynomial.X ^ 2)
  suffices hQ2 : Q.coeff 2 = 0 by
    dsimp only [Q] at hQ2
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by omega),
      zero_add, Polynomial.coeff_C_mul_X_pow] at hQ2
    simpa only [↓reduceIte, sub_eq_zero] using hQ2
  let R_rem : ℂ[X] :=
    Polynomial.C ((A₁ * A₃).coeff (2 * i) + (2 : ℂ)⁻¹ * (A₂ ^ 2).coeff (2 * i)) * Polynomial.X +
      Polynomial.C ((2 : ℂ)⁻¹ * (A₃ ^ 2).coeff (2 * i)) * Polynomial.X ^ 3 +
      Polynomial.C ((6 : ℂ)⁻¹) *
        (∑ a ∈ Finset.range (2 * i + 1), ∑ b ∈ Finset.range (2 * i - a + 1),
          (Polynomial.C (A₁.coeff a) + Polynomial.C (A₂.coeff a) * Polynomial.X +
            Polynomial.C (A₃.coeff a) * Polynomial.X ^ 2) *
          (Polynomial.C (A₁.coeff b) + Polynomial.C (A₂.coeff b) * Polynomial.X +
            Polynomial.C (A₃.coeff b) * Polynomial.X ^ 2) *
          (Polynomial.C (A₁.coeff (2 * i - a - b)) +
            Polynomial.C (A₂.coeff (2 * i - a - b)) * Polynomial.X +
            Polynomial.C (A₃.coeff (2 * i - a - b)) * Polynomial.X ^ 2))
  have hQ_eq : Q = Polynomial.X ^ 3 * R_rem := by
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_ofReal_eq_zero fun ε ↦ ?_
    dsimp [Q, R_rem]
    rw [Polynomial.eval_sub, Polynomial.eval_sub, eval_coeff_modularTruncExpBivar,
      Polynomial.truncExpPoly_def, show Finset.range 4 = ({0, 1, 2, 3} : Finset ℕ) by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
      Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_one, inv_one,
      map_one, pow_zero, mul_one, pow_one, Nat.cast_ofNat]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, modularPhasePoly_three_eq k ε]
    let P := Polynomial.C (ε : ℂ) * A₁ + Polynomial.C ((ε : ℂ) ^ 2) * A₂ +
      Polynomial.C ((ε : ℂ) ^ 3) * A₃
    have hp1_c : P.coeff (2 * i) = (ε : ℂ) ^ 2 * A₂.coeff (2 * i) := by
      dsimp only [P]; rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hA1_even, hA3_even]; ring
    have hp2_c : (P ^ 2).coeff (2 * i) =
        (ε : ℂ) ^ 2 * (A₁ ^ 2).coeff (2 * i) +
          (ε : ℂ) ^ 4 * (2 * (A₁ * A₃).coeff (2 * i) + (A₂ ^ 2).coeff (2 * i)) +
          (ε : ℂ) ^ 6 * (A₃ ^ 2).coeff (2 * i) := by
      let Po : ℂ[X] := Polynomial.C (ε : ℂ) * A₁ + Polynomial.C ((ε : ℂ) ^ 3) * A₃
      have hPo_e : ∀ m : ℕ, Po.coeff (2 * m) = 0 := fun m ↦ by
        dsimp only [Po]; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          hA1_even, hA3_even]; ring
      have hPe_o : ∀ m : ℕ, (Polynomial.C ((ε : ℂ) ^ 2) * A₂).coeff (2 * m + 1) = 0 := fun m ↦ by
        rw [Polynomial.coeff_C_mul, hA2_odd, mul_zero]
      have hrew : P ^ 2 = Po ^ 2 + Polynomial.C 2 * (Po * (Polynomial.C ((ε : ℂ) ^ 2) * A₂)) +
          (Polynomial.C ((ε : ℂ) ^ 2) * A₂) ^ 2 := by
        dsimp [P, Po]; simp only [Polynomial.C_ofNat]; ring
      have hPo_sq : Po ^ 2 = Polynomial.C ((ε : ℂ) ^ 2) * A₁ ^ 2 +
          Polynomial.C (2 * (ε : ℂ) ^ 4) * (A₁ * A₃) +
          Polynomial.C ((ε : ℂ) ^ 6) * A₃ ^ 2 := by
        dsimp [Po]
        rw [show (2 * (ε : ℂ) ^ 4 : ℂ) = 2 * (ε : ℂ) * (ε : ℂ) ^ 3 by ring,
          show ((ε : ℂ) ^ 6 : ℂ) = (ε : ℂ) ^ 3 * (ε : ℂ) ^ 3 by ring,
          show ((ε : ℂ) ^ 2 : ℂ) = (ε : ℂ) * (ε : ℂ) by ring]
        simp only [Polynomial.C_mul, Polynomial.C_ofNat]; ring
      rw [hrew, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        coeff_even_mul_odd_even i hPo_e hPe_o, mul_zero, add_zero, hPo_sq, mul_pow,
        ← Polynomial.C_pow, ← pow_mul, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul]; ring
    have hp3_c : (P ^ 3).coeff (2 * i) =
        (ε : ℂ) ^ 3 * ∑ a ∈ Finset.range (2 * i + 1), ∑ b ∈ Finset.range (2 * i - a + 1),
          (A₁.coeff a + A₂.coeff a * (ε : ℂ) + A₃.coeff a * (ε : ℂ) ^ 2) *
          (A₁.coeff b + A₂.coeff b * (ε : ℂ) + A₃.coeff b * (ε : ℂ) ^ 2) *
          (A₁.coeff (2 * i - a - b) + A₂.coeff (2 * i - a - b) * (ε : ℂ) +
            A₃.coeff (2 * i - a - b) * (ε : ℂ) ^ 2) := by
      let P₁ : ℂ[X] := A₁ + Polynomial.C (ε : ℂ) * A₂ + Polynomial.C ((ε : ℂ) ^ 2) * A₃
      have hf : P = Polynomial.C (ε : ℂ) * P₁ := by
        dsimp [P, P₁]; simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]
        congr 2 <;> congr 2 <;> ring
      have hc1 : ∀ m : ℕ, P₁.coeff m =
          A₁.coeff m + A₂.coeff m * (ε : ℂ) + A₃.coeff m * (ε : ℂ) ^ 2 := fun m ↦ by
        dsimp only [P₁]; rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul]; ring
      rw [hf, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul]; congr 1
      rw [pow_succ' P₁ 2, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c ↦ P₁.coeff a * (P₁ ^ 2).coeff c)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sq P₁, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b c ↦ P₁.coeff b * P₁.coeff c),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hc1, hc1, hc1, mul_assoc]
    dsimp only [P, A₁, A₂, A₃] at hp1_c hp2_c hp3_c ⊢
    rw [one_mul, hp1_c, hp2_c, hp3_c]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum]
    ring
  rw [hQ_eq, mul_comm, Polynomial.coeff_mul_X_pow']
  simp

/-- Explicit evaluation of the first subleading Hankel saddle coefficient:
$$\beta_1(k) = -\frac{4(k - 1)^2 - 1}{8}.$$ -/
theorem modularHankelCoeff_one (k : ℝ) :
    modularHankelCoeff k 1 = -(4 * (k - 1) ^ 2 - 1) / 8 := by
  rw [modularHankelCoeff_eq, show 2 * 1 = 2 by rfl,
    show (2 * 1 + 1) * (2 * 1 + 3) = 15 by rfl, show 2 * 1 + 1 = 3 by rfl]
  have hG2_val : (modularGaussianPoly k 3 15).coeff 2 =
      ((-(4 * (k - 1) ^ 2 - 1) / 8 : ℝ) : ℂ) := by
    have hG2 : (modularGaussianPoly k 3 15).coeff 2 = ∑ i ∈ Finset.range 16,
        (Real.gaussianEvenMoment i : ℂ) *
          ((modularPhaseA2 k).coeff (2 * i) +
            (2 : ℂ)⁻¹ * ((modularPhaseA1 k) ^ 2).coeff (2 * i)) := by
      dsimp [modularGaussianPoly]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_C_mul, coeff_two_modularTruncExpBivar_three]
    have hA1_sq : (modularPhaseA1 k) ^ 2 =
        Polynomial.C (-(1 / 4 : ℂ)) * Polynomial.X ^ 6 +
          Polynomial.C (k : ℂ) * Polynomial.X ^ 4 +
          Polynomial.C (-((k : ℂ) ^ 2)) * Polynomial.X ^ 2 := by
      dsimp [modularPhaseA1]
      have h1 : (-(1 / 2 : ℂ) * Complex.I) ^ 2 = -(1 / 4 : ℂ) := by
        ring_nf; rw [Complex.I_sq]; norm_num
      have h2 : 2 * (-(1 / 2 : ℂ) * Complex.I) * ((k : ℂ) * Complex.I) = (k : ℂ) := by
        ring_nf; rw [Complex.I_sq]; ring
      have h3 : ((k : ℂ) * Complex.I) ^ 2 = -((k : ℂ) ^ 2) := by
        ring_nf; rw [Complex.I_sq]; ring
      calc
        (Polynomial.C (-(1 / 2 : ℂ) * Complex.I) * Polynomial.X ^ 3 +
            Polynomial.C ((k : ℂ) * Complex.I) * Polynomial.X) ^ 2
          = Polynomial.C ((-(1 / 2 : ℂ) * Complex.I) ^ 2) * Polynomial.X ^ 6 +
              Polynomial.C (2 * (-(1 / 2 : ℂ) * Complex.I) * ((k : ℂ) * Complex.I)) *
                Polynomial.X ^ 4 +
              Polynomial.C (((k : ℂ) * Complex.I) ^ 2) * Polynomial.X ^ 2 := by
            simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]; ring
        _ = _ := by rw [h1, h2, h3]
    have hvanish : ∀ i ∈ Finset.Ico 4 16,
        (Real.gaussianEvenMoment i : ℂ) *
          ((modularPhaseA2 k).coeff (2 * i) +
            (2 : ℂ)⁻¹ * ((modularPhaseA1 k) ^ 2).coeff (2 * i)) = 0 := by
      intro i hi
      have hi4 : 4 ≤ i := (Finset.mem_Ico.mp hi).1
      have hc1 : (modularPhaseA2 k).coeff (2 * i) = 0 := by
        dsimp only [modularPhaseA2]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
        simp [show 2 * i ≠ 4 by omega, show 2 * i ≠ 2 by omega]
      have hc2 : ((modularPhaseA1 k) ^ 2).coeff (2 * i) = 0 := by
        rw [hA1_sq, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_C_mul_X_pow]
        simp [show 2 * i ≠ 6 by omega, show 2 * i ≠ 4 by omega, show 2 * i ≠ 2 by omega]
      rw [hc1, hc2]; ring
    rw [hG2, ← Finset.sum_range_add_sum_Ico _ (by decide : 4 ≤ 16),
      Finset.sum_eq_zero hvanish, add_zero,
      show Finset.range 4 = ({0, 1, 2, 3} : Finset ℕ) by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    dsimp only [modularPhaseA2]
    rw [hA1_sq, Real.gaussianEvenMoment_zero, Real.gaussianEvenMoment_one,
      Real.gaussianEvenMoment_two, Real.gaussianEvenMoment_three]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
    push_cast; ring
  rw [hG2_val, Complex.ofReal_re]

/-- At weight $k = -1/2$ ($\eta(\tau)^{-1}$), $\beta_1(-1/2) = -1$, matching Lehmer's subleading
correction $1 - \frac{6}{\pi\sqrt{24n - 1}}$ for the partition function $p(n)$. -/
theorem modularHankelCoeff_one_neg_half : modularHankelCoeff (-1 / 2) 1 = -1 := by
  rw [modularHankelCoeff_one]; norm_num

/-! ### 3. Polar Gaussian Saddle Integral and All-Orders Stabilization -/

/-- Integrand $(1 - i \varepsilon u)^{-k} \exp(-u^2 / (2(1 - i \varepsilon u)))$ of the universal
one-parameter polar Gaussian saddle integral $J_k(\varepsilon)$. -/
noncomputable def polarGaussianIntegrand (k ε u : ℝ) : ℂ :=
  (1 - Complex.I * (ε : ℂ) * (u : ℂ)) ^ (-(k : ℂ)) *
    Complex.exp (-((u : ℂ) ^ 2 / (2 * (1 - Complex.I * (ε : ℂ) * (u : ℂ)))))

/-- Definitional unfolding of `UpperHalfPlane.polarGaussianIntegrand`. -/
theorem polarGaussianIntegrand_def (k ε u : ℝ) :
    polarGaussianIntegrand k ε u =
      (1 - Complex.I * (ε : ℂ) * (u : ℂ)) ^ (-(k : ℂ)) *
        Complex.exp (-((u : ℂ) ^ 2 / (2 * (1 - Complex.I * (ε : ℂ) * (u : ℂ))))) := by
  rw [polarGaussianIntegrand]

/-- Normalized one-parameter polar Gaussian saddle integral
$$J_k(\varepsilon) = \frac{1}{\sqrt{2\pi}} \int_{-1/\varepsilon}^{1/\varepsilon}
  (1 - i \varepsilon u)^{-k} \exp\!\left(-\frac{u^2}{2(1 - i \varepsilon u)}\right) du.$$ -/
noncomputable def polarGaussianInt (k : ℝ) (ε : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
    ∫ u in (-1 / ε)..(1 / ε), polarGaussianIntegrand k ε u

/-- Definitional unfolding of `UpperHalfPlane.polarGaussianInt`. -/
theorem polarGaussianInt_def (k ε : ℝ) :
    polarGaussianInt k ε =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ∫ u in (-1 / ε)..(1 / ε), polarGaussianIntegrand k ε u := by
  rw [polarGaussianInt]

/-- `polarGaussianIntegrand k ε` is continuous on $\mathbb{R}$. -/
theorem continuous_polarGaussianIntegrand (k ε : ℝ) :
    Continuous (polarGaussianIntegrand k ε) := by
  unfold polarGaussianIntegrand
  have hne : ∀ u : ℝ, 1 - Complex.I * (ε : ℂ) * (u : ℂ) ≠ 0 := fun u h0 ↦ by
    have hre := congr_arg Complex.re h0
    simp at hre
  refine Continuous.mul ?_ (Complex.continuous_exp.comp ?_)
  · exact Continuous.cpow (by fun_prop) continuous_const fun u ↦ Or.inl (by simp)
  · exact Continuous.neg (Continuous.div (by fun_prop) (by fun_prop)
      fun u ↦ mul_ne_zero two_ne_zero (hne u))

private lemma natDegree_modularPhasePoly_le (k : ℝ) (R : ℕ) (ε : ℝ) :
    (modularPhasePoly k R ε).natDegree ≤ R + 2 := by
  dsimp [modularPhasePoly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun r hr ↦ ?_⟩
  have hrR := (Finset.mem_Icc.mp hr).2
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.natDegree_X_pow]; omega)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.natDegree_X_pow]; omega)

private lemma norm_coeff_modularPhasePoly_le (k : ℝ) (R : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (j : ℕ) :
    ‖(modularPhasePoly k R ε).coeff j‖ ≤ ((R : ℝ) + 1) * (1 + |k|) := by
  dsimp [modularPhasePoly]
  rw [Polynomial.finsetSum_coeff]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r ∈ Finset.Icc 1 R,
      ‖((Polynomial.C (-(1 / 2 : ℂ) * (Complex.I * (ε : ℂ)) ^ r) * Polynomial.X ^ (r + 2) +
          Polynomial.C (((k : ℂ) / (r : ℂ)) * (Complex.I * (ε : ℂ)) ^ r) *
            Polynomial.X ^ r)).coeff j‖ ≤ 1 + |k| := by
    intro r hr
    have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    have hεr : ε ^ r ≤ 1 := pow_le_one₀ hε0 hε1
    rw [Polynomial.coeff_add, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply,
      Polynomial.coeff_monomial_apply]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖if r + 2 = j then -(1 / 2 : ℂ) * (Complex.I * (ε : ℂ)) ^ r else 0‖ ≤ 1 / 2 := by
      split_ifs
      · rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_of_nonneg hε0, show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        linarith
      · norm_num
    have h2 : ‖if r = j then (k : ℂ) / (r : ℂ) * (Complex.I * (ε : ℂ)) ^ r else 0‖ ≤ |k| := by
      split_ifs
      · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
          norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hε0]
        calc
          |k| / (r : ℝ) * ε ^ r ≤ |k| * 1 :=
            mul_le_mul (div_le_self (abs_nonneg k) hr1) hεr (pow_nonneg hε0 r) (abs_nonneg k)
          _ = |k| := mul_one _
      · simp [abs_nonneg k]
    linarith
  calc
    (∑ r ∈ Finset.Icc 1 R, _) ≤ ∑ _r ∈ Finset.Icc 1 R, (1 + |k|) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 R).card : ℝ) * (1 + |k|) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((R : ℝ) + 1) * (1 + |k|) := by
        have hc : ((Finset.Icc 1 R).card : ℝ) ≤ (R : ℝ) + 1 := by
          rw [Nat.card_Icc]; exact_mod_cast (show R + 1 - 1 ≤ R + 1 by omega)
        exact mul_le_mul_of_nonneg_right hc (by positivity)

private lemma norm_coeff_truncExp_modularPhasePoly_le (k : ℝ) (R : ℕ) :
    ∃ B_tr : ℝ, 0 ≤ B_tr ∧ ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ j : ℕ,
      ‖(Polynomial.truncExpPoly R (modularPhasePoly k R ε)).coeff j‖ ≤ B_tr := by
  have hpow_bd : ∀ p : ℕ, ∃ B_p : ℝ, 0 ≤ B_p ∧ ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ j : ℕ,
      ‖((modularPhasePoly k R ε) ^ p).coeff j‖ ≤ B_p := by
    intro p
    induction p with
    | zero =>
      refine ⟨1, zero_le_one, fun _ _ j ↦ ?_⟩
      rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> norm_num
    | succ p ih =>
      obtain ⟨B_p, hBp0, hBp⟩ := ih
      let B_1 : ℝ := ((R : ℝ) + 1) * (1 + |k|)
      refine ⟨((R : ℝ) + 3) * B_1 * B_p, by positivity, fun {ε} hε0 hε1 j ↦ ?_⟩
      rw [pow_succ', Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ (modularPhasePoly k R ε).coeff a * ((modularPhasePoly k R ε) ^ p).coeff b)]
      have hdeg := natDegree_modularPhasePoly_le k R ε
      let S := (Finset.range (j + 1)).filter fun a ↦ a ≤ R + 2
      have hsub : ∑ a ∈ Finset.range (j + 1),
          (modularPhasePoly k R ε).coeff a * ((modularPhasePoly k R ε) ^ p).coeff (j - a) =
          ∑ a ∈ S,
          (modularPhasePoly k R ε).coeff a * ((modularPhasePoly k R ε) ^ p).coeff (j - a) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna ↦ ?_).symm
        have hgt : R + 2 < a := by simp only [Finset.mem_filter, ha, true_and] at hna; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt), zero_mul]
      rw [hsub]
      have hcard : S.card ≤ R + 3 := by
        have hsub_r : S ⊆ Finset.range (R + 3) := fun a ha ↦
          Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ha).2; omega)
        exact (Finset.card_le_card hsub_r).trans (by simp)
      refine (norm_sum_le _ _).trans ?_
      calc
        (∑ a ∈ S, _) ≤ ∑ _a ∈ S, (B_1 * B_p) := Finset.sum_le_sum fun a _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (norm_coeff_modularPhasePoly_le k R hε0 hε1 a)
            (hBp hε0 hε1 (j - a)) (norm_nonneg _) (by positivity)
        _ = (S.card : ℝ) * (B_1 * B_p) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((R : ℝ) + 3) * B_1 * B_p := by
            have hc : (S.card : ℝ) ≤ (R : ℝ) + 3 := by exact_mod_cast hcard
            exact (mul_le_mul_of_nonneg_right hc
              (mul_nonneg (by dsimp [B_1]; positivity) hBp0)).trans_eq (by ring)
  choose B_p hBp0 hBp using hpow_bd
  refine ⟨∑ p ∈ Finset.range (R + 1), B_p p, Finset.sum_nonneg fun p _ ↦ hBp0 p,
    fun {ε} hε0 hε1 j ↦ ?_⟩
  rw [Polynomial.truncExpPoly_def, Polynomial.finsetSum_coeff]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [Polynomial.coeff_C_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have hfac1 : (1 : ℝ) ≤ (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  calc
    (p.factorial : ℝ)⁻¹ * ‖((modularPhasePoly k R ε) ^ p).coeff j‖
      ≤ 1 * B_p p := mul_le_mul (inv_le_one_of_one_le₀ hfac1) (hBp p hε0 hε1 j)
          (norm_nonneg _) zero_le_one
    _ = B_p p := one_mul _

private lemma polar_phase_algebraic_eq (k : ℝ) (R : ℕ) {ε u : ℝ} (hε : 0 < ε)
    (htu : ε * |u| ≤ 1 / 2) :
    let z : ℂ := -Complex.I * (ε : ℂ) * (u : ℂ)
    let r_err : ℂ := -(k : ℂ) * (Complex.log (1 + z) - Complex.logTaylor (R + 1) z) +
      (-(1 / 2 : ℂ) * (u : ℂ) ^ 2 * ((-z) ^ (R + 1) / (1 + z)))
    polarGaussianIntegrand k ε u =
      Complex.exp ((modularPhasePoly k R ε).eval (u : ℂ) + r_err) *
        ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) := by
  intro z r_err
  unfold polarGaussianIntegrand
  have hz_norm : ‖z‖ = ε * |u| := by
    dsimp [z]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_of_nonneg hε.le,
      Complex.norm_real, Real.norm_eq_abs]
  have hz_ne0 : 1 + z ≠ 0 :=
    Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (by linarith))
  have h1_sub_eq : 1 - Complex.I * (ε : ℂ) * (u : ℂ) = 1 + z := by dsimp [z]; ring
  have hcpow : (1 + z) ^ (-(k : ℂ)) = Complex.exp (-(k : ℂ) * Complex.log (1 + z)) := by
    rw [Complex.cpow_def_of_ne_zero hz_ne0]; congr 1; ring
  have halg : -((u : ℂ) ^ 2 / (2 * (1 + z))) =
      -((u : ℂ) ^ 2 / 2) + (-(1 / 2 : ℂ) * (u : ℂ) ^ 2 * (-z / (1 + z))) := by
    field_simp [hz_ne0]; ring
  have hgeom : -z / (1 + z) =
      (∑ r ∈ Finset.Icc 1 R, (-z) ^ r) + (-z) ^ (R + 1) / (1 + z) := by
    have hne1 : -z ≠ 1 := fun h ↦ hz_ne0 (by linear_combination -h)
    have hsum_Icc : ∑ r ∈ Finset.Icc 1 R, (-z) ^ r =
        (-z) * ∑ j ∈ Finset.range R, (-z) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ ↦ r - 1)
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
        (fun r₁ hr₁ r₂ hr₂ _ ↦ by
          have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun r hr ↦ by
          have hr1 := (Finset.mem_Icc.mp hr).1
          rw [← pow_succ', show r - 1 + 1 = r by omega])
    rw [hsum_Icc, geom_sum_eq hne1]
    have h1z : -z - 1 ≠ 0 := sub_ne_zero.mpr hne1
    field_simp [hz_ne0, h1z]; ring
  have hlog_id : -(k : ℂ) * Complex.logTaylor (R + 1) z =
      ∑ r ∈ Finset.Icc 1 R, ((k : ℂ) / (r : ℂ)) * (-z) ^ r := by
    simp only [Complex.logTaylor]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos R)]
    simp only [Nat.cast_zero, div_zero, zero_add]
    rw [Finset.mul_sum, show Finset.Ico 1 (R + 1) = Finset.Icc 1 R from rfl]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    generalize z = w; rw [neg_pow, pow_succ]; ring
  have hpoly_eval : (modularPhasePoly k R ε).eval (u : ℂ) =
      (-(1 / 2 : ℂ) * (u : ℂ) ^ 2 * ∑ r ∈ Finset.Icc 1 R, (-z) ^ r) +
        ∑ r ∈ Finset.Icc 1 R, ((k : ℂ) / (r : ℂ)) * (-z) ^ r := by
    dsimp [modularPhasePoly]
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_add]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_
    · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      dsimp [z]; rw [show -(-Complex.I * (ε : ℂ) * (u : ℂ)) =
        (Complex.I * (ε : ℂ)) * (u : ℂ) by ring, mul_pow, pow_add]; ring
    · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      dsimp [z]; rw [show -(-Complex.I * (ε : ℂ) * (u : ℂ)) =
        (Complex.I * (ε : ℂ)) * (u : ℂ) by ring, mul_pow]; ring
  rw [h1_sub_eq, hcpow, ← Complex.exp_add, halg, hgeom, Complex.ofReal_exp,
    show (-(u ^ 2 / 2) : ℝ) = -((u : ℝ) ^ 2 / 2) by rfl, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, ← Complex.exp_add]
  congr 1; rw [hpoly_eval, ← hlog_id]; dsimp [r_err]; ring

private lemma polar_phase_approx (k : ℝ) (R : ℕ) {ε u : ℝ} (hε : 0 < ε)
    (htu : ε * |u| ≤ 1 / 2) :
    ∃ r_err : ℂ,
      polarGaussianIntegrand k ε u =
        Complex.exp ((modularPhasePoly k R ε).eval (u : ℂ) + r_err) *
          ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) ∧
        ‖r_err‖ ≤ (1 + 2 * |k|) * ε ^ (R + 1) * (|u| ^ (R + 3) + |u| ^ (R + 1)) := by
  let z : ℂ := -Complex.I * (ε : ℂ) * (u : ℂ)
  have hz_norm : ‖z‖ = ε * |u| := by
    dsimp [z]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_of_nonneg hε.le,
      Complex.norm_real, Real.norm_eq_abs]
  have hz_lt1 : ‖z‖ < 1 := by linarith
  let r_err : ℂ := -(k : ℂ) * (Complex.log (1 + z) - Complex.logTaylor (R + 1) z) +
    (-(1 / 2 : ℂ) * (u : ℂ) ^ 2 * ((-z) ^ (R + 1) / (1 + z)))
  refine ⟨r_err, polar_phase_algebraic_eq k R hε htu, ?_⟩
  have h1_inv : (1 - ‖z‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have h1z_ge : 1 / 2 ≤ ‖1 + z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h; linarith
  have hlog_bd := Complex.norm_log_sub_logTaylor_le R hz_lt1
  have hr1 : ‖-(k : ℂ) * (Complex.log (1 + z) - Complex.logTaylor (R + 1) z)‖ ≤
      2 * |k| * (ε ^ (R + 1) * |u| ^ (R + 1)) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hdiv1 : ‖z‖ ^ (R + 1) * (1 - ‖z‖)⁻¹ / ((R : ℝ) + 1) ≤ 2 * ‖z‖ ^ (R + 1) := by
      have hR1 : (1 : ℝ) ≤ (R : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
      refine (div_le_self (by positivity) hR1).trans ?_
      nlinarith [pow_nonneg (norm_nonneg z) (R + 1)]
    have htr := hlog_bd.trans hdiv1
    rw [hz_norm, mul_pow] at htr
    nlinarith [abs_nonneg k, mul_le_mul_of_nonneg_left htr (abs_nonneg k)]
  have hr2 : ‖-(1 / 2 : ℂ) * (u : ℂ) ^ 2 * ((-z) ^ (R + 1) / (1 + z))‖ ≤
      ε ^ (R + 1) * |u| ^ (R + 3) := by
    have hnh : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hnz : ‖(-z) ^ (R + 1)‖ = ε ^ (R + 1) * |u| ^ (R + 1) := by
      rw [norm_pow, norm_neg, hz_norm, mul_pow]
    rw [norm_mul, norm_mul, norm_div, hnh, norm_pow, Complex.norm_real, Real.norm_eq_abs, hnz]
    have hdiv2 : (ε ^ (R + 1) * |u| ^ (R + 1)) / ‖1 + z‖ ≤
        2 * (ε ^ (R + 1) * |u| ^ (R + 1)) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (pow_nonneg hε.le (R + 1)) (pow_nonneg (abs_nonneg u) (R + 1))]
    calc
      1 / 2 * |u| ^ 2 * (ε ^ (R + 1) * |u| ^ (R + 1) / ‖1 + z‖)
        ≤ 1 / 2 * |u| ^ 2 * (2 * (ε ^ (R + 1) * |u| ^ (R + 1))) :=
          mul_le_mul_of_nonneg_left hdiv2 (by positivity)
      _ = ε ^ (R + 1) * |u| ^ (R + 3) := by rw [pow_add |u| (R + 1) 2]; ring
  refine (norm_add_le _ _).trans ((add_le_add hr1 hr2).trans ?_)
  nlinarith [mul_nonneg (pow_nonneg hε.le (R + 1)) (pow_nonneg (abs_nonneg u) (R + 1)),
    mul_nonneg (pow_nonneg hε.le (R + 1)) (pow_nonneg (abs_nonneg u) (R + 3)), abs_nonneg k]

private lemma exists_exp_neg_rpow_le_pow (c : ℝ) (hc : 0 < c) (δ : ℝ) (hδ : 0 < δ) (A : ℕ) :
    ∃ C_e : ℝ, 0 ≤ C_e ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      Real.exp (-(c * ε ^ (-δ))) / ε ≤ C_e * ε ^ A := by
  let p : ℝ := ((A : ℝ) + 1) / δ
  have hp : 0 ≤ p := by positivity
  have hlim : Tendsto (fun t : ℝ ↦ t ^ p * Real.exp (-(c * t))) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 1 one_pos)
  let T : ℝ := max 1 T₀
  refine ⟨1 + (T ^ p + 1), by positivity, fun {ε} hε0 _ ↦ ?_⟩
  set t : ℝ := ε ^ (-δ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hε0 _
  have hε_eq : ε ^ ((A : ℝ) + 1) = t ^ (-p) := by
    dsimp [t, p]; rw [← Real.rpow_mul hε0.le]; congr 1; field_simp [hδ.ne']
  rw [div_le_iff₀ hε0, mul_assoc, ← pow_succ, ← Real.rpow_natCast ε (A + 1),
    Nat.cast_add, Nat.cast_one, hε_eq, Real.rpow_neg ht_pos.le,
    ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht_pos p), mul_comm]
  rcases le_or_gt T t with hTt | hTt
  · have hlt := (hT₀ t (le_trans (le_max_right 1 T₀) hTt)).le
    linarith [Real.rpow_nonneg (le_trans zero_le_one (le_max_left 1 T₀)) p]
  · have hexp_le1 : Real.exp (-(c * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have htp : t ^ p ≤ T ^ p := Real.rpow_le_rpow ht_pos.le hTt.le hp
    calc
      t ^ p * Real.exp (-(c * t)) ≤ T ^ p * 1 :=
        mul_le_mul htp hexp_le1 (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) p)
      _ ≤ 1 + (T ^ p + 1) := by linarith

private lemma norm_polarGaussianIntegrand_outer_pt (k : ℝ) {ε u : ℝ} (hε : 0 < ε)
    (hu_lo : ε ^ (-(1 / 5 : ℝ)) ≤ |u|) (hu_hi : |u| ≤ 1 / ε) :
    ‖polarGaussianIntegrand k ε u‖ ≤
      (2 : ℝ) ^ |k| * Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ)))) := by
  set η : ℝ := ε ^ (-(1 / 5 : ℝ))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hε _
  unfold polarGaussianIntegrand
  rw [norm_mul, Complex.norm_exp]
  set t : ℝ := ε * u
  have ht_abs : |t| ≤ 1 := by
    dsimp [t]; rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left hu_hi hε.le).trans_eq (mul_one_div_cancel hε.ne')
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht_abs]
  have h1t_norm : ‖1 - Complex.I * (ε : ℂ) * (u : ℂ)‖ = Real.sqrt (1 + t ^ 2) := by
    have hc : (1 : ℂ) - Complex.I * (ε : ℂ) * (u : ℂ) =
        (1 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by dsimp [t]; push_cast; ring
    rw [hc, Complex.norm_eq_sqrt_sq_add_sq]; simp
  have hcpow_bd : ‖(1 - Complex.I * (ε : ℂ) * (u : ℂ)) ^ (-(k : ℂ))‖ ≤ (2 : ℝ) ^ |k| := by
    rw [show -(k : ℂ) = ((-k : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real, h1t_norm]
    have hs1 : 1 ≤ Real.sqrt (1 + t ^ 2) := Real.one_le_sqrt.mpr (by nlinarith)
    have hs2 : Real.sqrt (1 + t ^ 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    rcases le_or_gt 0 (-k) with hnk | hnk
    · rw [show -k = |k| by rw [abs_of_nonpos (by linarith)]]
      exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hs2 (abs_nonneg k)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hs1 hnk.le).trans
        (Real.one_le_rpow (by norm_num) (abs_nonneg k))
  have hre_eq : (-((u : ℂ) ^ 2 / (2 * (1 - Complex.I * (ε : ℂ) * (u : ℂ))))).re =
      -(u ^ 2 / (2 * (1 + t ^ 2))) := by
    have hc : (1 : ℂ) - Complex.I * (ε : ℂ) * (u : ℂ) = (1 : ℂ) - (t : ℂ) * Complex.I := by
      dsimp [t]; push_cast; ring
    have hdiv : (u : ℂ) ^ 2 / (2 * ((1 : ℂ) - (t : ℂ) * Complex.I)) =
        (((u ^ 2 / (2 * (1 + t ^ 2)) : ℝ) : ℂ) +
          (((u ^ 2 * t / (2 * (1 + t ^ 2)) : ℝ) : ℂ) * Complex.I)) := by
      have hne_c : ((1 : ℂ) - (t : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
        have := congr_arg Complex.re h0; simp at this
      have hne_r : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)
      push_cast; field_simp [hne_c, hne_r]; ring_nf; rw [Complex.I_sq]; ring
    rw [hc, hdiv, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_zero, add_zero]
  have hexp_bd : Real.exp ((-((u : ℂ) ^ 2 / (2 * (1 - Complex.I * (ε : ℂ) * (u : ℂ))))).re) ≤
      Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ)))) := by
    rw [hre_eq]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hu2 : ε ^ (-(2 / 5 : ℝ)) ≤ u ^ 2 := by
      have h1 : η ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ hη_pos.le hu_lo 2
      rw [sq_abs] at h1
      refine (le_of_eq ?_).trans h1
      dsimp [η]; rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hε.le]; congr 1; norm_num
    calc
      1 / 4 * ε ^ (-(2 / 5 : ℝ)) ≤ u ^ 2 / 4 := by linarith
      _ ≤ u ^ 2 / (2 * (1 + t ^ 2)) :=
          div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
  exact mul_le_mul hcpow_bd hexp_bd (Real.exp_pos _).le (by positivity)

private lemma norm_polarGaussianInt_outer_le (k : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let η : ℝ := ε ^ (-(1 / 5 : ℝ))
    ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ((∫ u in (-1 / ε)..(-η), polarGaussianIntegrand k ε u) +
          (∫ u in η..(1 / ε), polarGaussianIntegrand k ε u))‖ ≤
      2 * (2 : ℝ) ^ |k| * (Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ)))) / ε) := by
  intro η
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hε _
  have hη_le_inv : η ≤ 1 / ε := by
    rw [one_div, ← Real.rpow_neg_one ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)
  have hb_r : ‖∫ u in η..(1 / ε), polarGaussianIntegrand k ε u‖ ≤
      (2 : ℝ) ^ |k| * Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ)))) / ε := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (2 : ℝ) ^ |k| * Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ))))) fun u hu ↦ ?_).trans ?_
    · rw [uIoc_of_le hη_le_inv] at hu
      exact norm_polarGaussianIntegrand_outer_pt k hε (hu.1.le.trans (le_abs_self u))
        ((abs_of_pos (hη_pos.trans hu.1)).le.trans hu.2)
    · rw [abs_of_nonneg (sub_nonneg.mpr hη_le_inv)]
      exact (mul_le_mul_of_nonneg_left (by linarith : 1 / ε - η ≤ 1 / ε)
        (by positivity)).trans_eq (mul_one_div _ _)
  have hb_l : ‖∫ u in (-1 / ε)..(-η), polarGaussianIntegrand k ε u‖ ≤
      (2 : ℝ) ^ |k| * Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ)))) / ε := by
    have hneg_le : -1 / ε ≤ -η := by rw [neg_div]; linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (2 : ℝ) ^ |k| * Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ))))) fun u hu ↦ ?_).trans ?_
    · rw [uIoc_of_le hneg_le] at hu
      have hu_neg : u < 0 := lt_of_le_of_lt hu.2 (neg_lt_zero.mpr hη_pos)
      exact norm_polarGaussianIntegrand_outer_pt k hε
        (by rw [abs_of_neg hu_neg]; linarith [hu.2])
        (by rw [abs_of_neg hu_neg]; rw [neg_div] at hu; linarith [hu.1])
    · rw [abs_of_nonneg (sub_nonneg.mpr hneg_le)]
      exact (mul_le_mul_of_nonneg_left (by rw [neg_div]; linarith : -η - -1 / ε ≤ 1 / ε)
        (by positivity)).trans_eq (mul_one_div _ _)
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hinv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ *
        ‖(∫ u in (-1 / ε)..(-η), polarGaussianIntegrand k ε u) +
          (∫ u in η..(1 / ε), polarGaussianIntegrand k ε u)‖
      ≤ 1 * (2 * ((2 : ℝ) ^ |k| * Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ)))) / ε)) :=
        mul_le_mul hinv_le1 ((norm_add_le _ _).trans ((add_le_add hb_l hb_r).trans_eq (by ring)))
          (norm_nonneg _) zero_le_one
    _ = 2 * (2 : ℝ) ^ |k| * (Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ)))) / ε) := by ring

private lemma norm_modularPhasePoly_eval_le (k : ℝ) (R : ℕ) {ε u : ℝ} (hε : 0 < ε)
    (htu : ε * |u| ≤ 1 / 2) :
    ‖(modularPhasePoly k R ε).eval (u : ℂ)‖ ≤
      (((R : ℝ) + 1) * (1 + |k|) * 2) * ε * max 1 (|u| ^ 3) := by
  dsimp [modularPhasePoly]
  rw [Polynomial.eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  have hterm_u : ∀ r ∈ Finset.Icc 1 R,
      ‖(Polynomial.C (-(1 / 2 : ℂ) * (Complex.I * (ε : ℂ)) ^ r) * Polynomial.X ^ (r + 2) +
        Polynomial.C (((k : ℂ) / (r : ℂ)) * (Complex.I * (ε : ℂ)) ^ r) *
          Polynomial.X ^ r).eval (u : ℂ)‖ ≤
        (1 + |k|) * 2 * ε * max 1 (|u| ^ 3) := by
    intro r hr
    have hr1 := (Finset.mem_Icc.mp hr).1
    have hr1_r : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    refine (norm_add_le _ _).trans ?_
    have hnh : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_mul, norm_mul, hnh, norm_pow, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_of_nonneg hε.le, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
      norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hε.le,
      norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have htu_r : (ε * |u|) ^ (r - 1) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h1 : ε ^ r * |u| ^ (r + 2) ≤ ε * max 1 (|u| ^ 3) := by
      have heq : ε ^ r * |u| ^ (r + 2) = (ε * |u|) ^ (r - 1) * (ε * |u| ^ 3) := by
        have hr_eq : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr_eq, pow_add, pow_one, show r - 1 + 1 + 2 = (r - 1) + 3 by omega, pow_add]
        ring
      rw [heq]
      exact (mul_le_mul htu_r (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le)
        (by positivity) zero_le_one).trans_eq (one_mul _)
    have h2 : ε ^ r * |u| ^ r ≤ ε * max 1 (|u| ^ 3) := by
      have heq : ε ^ r * |u| ^ r = (ε * |u|) ^ (r - 1) * (ε * |u|) := by
        have hr_eq : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr_eq, pow_add, pow_one, pow_add, pow_one]
        ring
      have hu_m : |u| ≤ max 1 (|u| ^ 3) := by
        rcases le_or_gt |u| 1 with hu1 | hu1
        · exact hu1.trans (le_max_left _ _)
        · exact (le_self_pow₀ hu1.le (by omega : 3 ≠ 0)).trans (le_max_right _ _)
      rw [heq]
      exact (mul_le_mul htu_r (mul_le_mul_of_nonneg_left hu_m hε.le)
        (by positivity) zero_le_one).trans_eq (one_mul _)
    have hk_div : |k| / (r : ℝ) ≤ |k| := div_le_self (abs_nonneg k) hr1_r
    nlinarith [mul_le_mul hk_div h2 (by positivity) (abs_nonneg k),
      show 0 ≤ ε * max 1 (|u| ^ 3) by positivity, abs_nonneg k]
  calc
    (∑ r ∈ Finset.Icc 1 R, _) ≤
        ∑ _r ∈ Finset.Icc 1 R, ((1 + |k|) * 2 * ε * max 1 (|u| ^ 3)) :=
      Finset.sum_le_sum hterm_u
    _ = ((Finset.Icc 1 R).card : ℝ) * ((1 + |k|) * 2 * ε * max 1 (|u| ^ 3)) := by simp
    _ ≤ (((R : ℝ) + 1) * (1 + |k|) * 2) * ε * max 1 (|u| ^ 3) := by
        have hc : ((Finset.Icc 1 R).card : ℝ) ≤ (R : ℝ) + 1 := by
          rw [Nat.card_Icc]; exact_mod_cast (show R + 1 - 1 ≤ R + 1 by omega)
        exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

private lemma norm_polarGaussianIntegrand_sub_truncExp_le (k : ℝ) (R : ℕ) {ε u : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hε_25 : ε ^ (2 / 5 : ℝ) * (((R : ℝ) + 1) * (1 + |k|) * 2 + (1 + 2 * |k|) * 2 + 4) ≤ 1)
    (hu_abs : |u| ≤ ε ^ (-(1 / 5 : ℝ))) :
    ‖polarGaussianIntegrand k ε u -
        (Polynomial.truncExpPoly R (modularPhasePoly k R ε)).eval (u : ℂ) *
          ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
      (2 * Real.exp 1 * (1 + 2 * |k|) * (|u| ^ (R + 3) + |u| ^ (R + 1)) +
        2 * (((R : ℝ) + 1) * (1 + |k|) * 2) ^ (R + 1) * (1 + |u| ^ (3 * (R + 1)))) *
        ε ^ (R + 1) * Real.exp (-(u ^ 2 / 2)) := by
  set η : ℝ := ε ^ (-(1 / 5 : ℝ))
  have hη_ge1 : 1 ≤ η := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by norm_num)
  have hε_η3 : ε * η ^ 3 = ε ^ (2 / 5 : ℝ) := by
    dsimp [η]
    rw [← Real.rpow_natCast (_ ^ _) 3, ← Real.rpow_mul hε.le,
      ← Real.rpow_one_add' hε.le (by norm_num)]
    congr 1; norm_num
  have hε_η : ε * η ≤ 1 / 2 := by
    have h1 : ε * η ≤ ε * η ^ 3 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hη_ge1 (by omega)) hε.le
    rw [hε_η3] at h1
    have h4 : ε ^ (2 / 5 : ℝ) * 4 ≤ 1 := by
      have hge4 : (4 : ℝ) ≤ ((R : ℝ) + 1) * (1 + |k|) * 2 + (1 + 2 * |k|) * 2 + 4 := by
        have := abs_nonneg k
        have := Nat.cast_nonneg (α := ℝ) R
        nlinarith
      exact (mul_le_mul_of_nonneg_left hge4 (Real.rpow_pos_of_pos hε _).le).trans hε_25
    linarith
  have htu : ε * |u| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hu_abs hε.le).trans hε_η
  obtain ⟨r_err, higd_eq, hr_bd⟩ := polar_phase_approx k R hε htu
  rw [higd_eq, ← sub_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hP_bd := norm_modularPhasePoly_eval_le k R hε htu
  have hP_le1 : ‖(modularPhasePoly k R ε).eval (u : ℂ)‖ ≤ 1 := by
    have hmax_le : ε * max 1 (|u| ^ 3) ≤ ε ^ (2 / 5 : ℝ) := by
      rw [← hε_η3]
      exact mul_le_mul_of_nonneg_left
        (max_le (one_le_pow₀ hη_ge1) (pow_le_pow_left₀ (abs_nonneg u) hu_abs 3)) hε.le
    have h1 := (mul_assoc _ ε _ ▸ hP_bd).trans
      (mul_le_mul_of_nonneg_left hmax_le (by positivity))
    nlinarith [Real.rpow_pos_of_pos hε (2 / 5 : ℝ), abs_nonneg k]
  have hr_le1 : ‖r_err‖ ≤ 1 := by
    have hu_r3 : ε ^ (R + 1) * (|u| ^ (R + 3) + |u| ^ (R + 1)) ≤ 2 * ε ^ (2 / 5 : ℝ) := by
      have h1 : ε ^ (R + 1) * |u| ^ (R + 3) ≤ ε * η ^ 3 := by
        calc
          ε ^ (R + 1) * |u| ^ (R + 3) ≤ ε ^ (R + 1) * η ^ (R + 3) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu_abs _) (by positivity)
          _ = (ε * η) ^ R * (ε * η ^ 3) := by rw [mul_pow, pow_succ ε R, pow_add η R 3]; ring
          _ ≤ 1 * (ε * η ^ 3) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by linarith)) (by positivity)
          _ = ε * η ^ 3 := one_mul _
      have h2 : ε ^ (R + 1) * |u| ^ (R + 1) ≤ ε * η ^ 3 := by
        calc
          ε ^ (R + 1) * |u| ^ (R + 1) ≤ ε ^ (R + 1) * η ^ (R + 3) :=
            mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (abs_nonneg u) hu_abs _).trans
                (pow_le_pow_right₀ hη_ge1 (by omega))) (by positivity)
          _ = (ε * η) ^ R * (ε * η ^ 3) := by rw [mul_pow, pow_succ ε R, pow_add η R 3]; ring
          _ ≤ 1 * (ε * η ^ 3) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by linarith)) (by positivity)
          _ = ε * η ^ 3 := one_mul _
      rw [hε_η3] at h1 h2; linarith
    have hm := (mul_assoc (1 + 2 * |k|) _ _ ▸ hr_bd).trans
      (mul_le_mul_of_nonneg_left hu_r3 (by positivity))
    nlinarith [Real.rpow_pos_of_pos hε (2 / 5 : ℝ), abs_nonneg k]
  have hexp_tr := Complex.norm_exp_add_sub_eval_truncExpPoly_le R
    (modularPhasePoly k R ε) (u : ℂ) r_err hP_le1 hr_le1
  refine mul_le_mul_of_nonneg_right (hexp_tr.trans ?_) (Real.exp_pos _).le
  have hfac1 : (1 : ℝ) ≤ ((R + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (R + 1)
  have hmax_pow : (max (1 : ℝ) (|u| ^ 3)) ^ (R + 1) ≤ 1 + |u| ^ (3 * (R + 1)) := by
    rcases le_total (1 : ℝ) (|u| ^ 3) with hle | hle
    · rw [max_eq_right hle, ← pow_mul]; linarith
    · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (abs_nonneg u) (3 * (R + 1))]
  have hP_pow : 2 * ‖(modularPhasePoly k R ε).eval (u : ℂ)‖ ^ (R + 1) / ((R + 1).factorial : ℝ) ≤
      2 * (((R : ℝ) + 1) * (1 + |k|) * 2) ^ (R + 1) * (1 + |u| ^ (3 * (R + 1))) * ε ^ (R + 1) := by
    refine (div_le_self (by positivity) hfac1).trans ?_
    have hp := pow_le_pow_left₀ (norm_nonneg _) hP_bd (R + 1)
    rw [mul_pow, mul_pow] at hp
    have hm := mul_le_mul_of_nonneg_left hmax_pow
      (mul_nonneg (pow_nonneg (by positivity : 0 ≤ (((R : ℝ) + 1) * (1 + |k|) * 2)) (R + 1))
        (pow_nonneg hε.le (R + 1)))
    nlinarith [hp, hm]
  have hr_mul : 2 * Real.exp 1 * ‖r_err‖ ≤
      2 * Real.exp 1 * (1 + 2 * |k|) * (|u| ^ (R + 3) + |u| ^ (R + 1)) * ε ^ (R + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hr_bd (by positivity : 0 ≤ 2 * Real.exp 1)
    linarith [show 2 * Real.exp 1 * ((1 + 2 * |k|) * ε ^ (R + 1) *
        (|u| ^ (R + 3) + |u| ^ (R + 1))) =
      2 * Real.exp 1 * (1 + 2 * |k|) * (|u| ^ (R + 3) + |u| ^ (R + 1)) * ε ^ (R + 1) by ring]
  linarith

private lemma intervalIntegral_abs_pow_exp_le (m : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (∫ u in (-η)..η, |u| ^ m * Real.exp (-(u ^ 2 / 2))) ≤ Real.gaussianAbsMoment m := by
  have hb := Real.intervalIntegral_abs_pow_mul_exp_neg_half_sq_le (C := 1) one_pos hη m
  simpa [one_mul] using hb

private lemma norm_polarGaussianInt_window_sub_le (k : ℝ) (R : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hε_25 : ε ^ (2 / 5 : ℝ) * (((R : ℝ) + 1) * (1 + |k|) * 2 + (1 + 2 * |k|) * 2 + 4) ≤ 1) :
    let η : ℝ := ε ^ (-(1 / 5 : ℝ))
    ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ((∫ u in (-η)..η, polarGaussianIntegrand k ε u) -
          (∫ u in (-η)..η,
            (Polynomial.truncExpPoly R (modularPhasePoly k R ε)).eval (u : ℂ) *
              ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)))‖ ≤
      (2 * Real.exp 1 * (1 + 2 * |k|) *
          (Real.gaussianAbsMoment (R + 3) + Real.gaussianAbsMoment (R + 1)) +
        2 * (((R : ℝ) + 1) * (1 + |k|) * 2) ^ (R + 1) *
          (Real.gaussianAbsMoment 0 + Real.gaussianAbsMoment (3 * (R + 1)))) *
        ε ^ (R + 1) := by
  intro η
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hε _
  rw [← intervalIntegral.integral_sub
    ((continuous_polarGaussianIntegrand k ε).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    norm_mul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  let c₁ : ℝ := 2 * Real.exp 1 * (1 + 2 * |k|) * ε ^ (R + 1)
  let c₂ : ℝ := 2 * (((R : ℝ) + 1) * (1 + |k|) * 2) ^ (R + 1) * ε ^ (R + 1)
  let g (u : ℝ) : ℝ :=
    c₁ * (|u| ^ (R + 3) * Real.exp (-(u ^ 2 / 2))) +
      c₁ * (|u| ^ (R + 1) * Real.exp (-(u ^ 2 / 2))) +
      c₂ * (|u| ^ 0 * Real.exp (-(u ^ 2 / 2))) +
      c₂ * (|u| ^ (3 * (R + 1)) * Real.exp (-(u ^ 2 / 2)))
  have hpt : ∀ᵐ u ∂volume, u ∈ Ioc (-η) η →
      ‖polarGaussianIntegrand k ε u -
          (Polynomial.truncExpPoly R (modularPhasePoly k R ε)).eval (u : ℂ) *
            ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ g u := by
    refine Eventually.of_forall fun u hu ↦ ?_
    have hu_abs : |u| ≤ η := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    refine (norm_polarGaussianIntegrand_sub_truncExp_le k R hε hε1 hε_25 hu_abs).trans_eq ?_
    dsimp [g, c₁, c₂]; rw [pow_zero]; ring
  have hint_m : ∀ m : ℕ,
      IntervalIntegrable (fun u : ℝ ↦ |u| ^ m * Real.exp (-(u ^ 2 / 2))) volume (-η) η :=
    fun m ↦ Continuous.intervalIntegrable (by fun_prop) (-η) η
  have hint_g : IntervalIntegrable g volume (-η) η := by
    dsimp [g]
    exact (((hint_m (R + 3)).const_mul c₁).add ((hint_m (R + 1)).const_mul c₁)).add
      ((hint_m 0).const_mul c₂) |>.add ((hint_m (3 * (R + 1))).const_mul c₂)
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -η ≤ η) hpt hint_g
  have hg_int : ∫ u in (-η)..η, g u ≤
      c₁ * (Real.gaussianAbsMoment (R + 3) + Real.gaussianAbsMoment (R + 1)) +
        c₂ * (Real.gaussianAbsMoment 0 + Real.gaussianAbsMoment (3 * (R + 1))) := by
    dsimp [g]
    rw [intervalIntegral.integral_add
        ((((hint_m (R + 3)).const_mul c₁).add ((hint_m (R + 1)).const_mul c₁)).add
          ((hint_m 0).const_mul c₂))
        ((hint_m (3 * (R + 1))).const_mul c₂),
      intervalIntegral.integral_add
        (((hint_m (R + 3)).const_mul c₁).add ((hint_m (R + 1)).const_mul c₁))
        ((hint_m 0).const_mul c₂),
      intervalIntegral.integral_add
        ((hint_m (R + 3)).const_mul c₁) ((hint_m (R + 1)).const_mul c₁),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
    have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
    nlinarith [intervalIntegral_abs_pow_exp_le (R + 3) hη_pos.le,
      intervalIntegral_abs_pow_exp_le (R + 1) hη_pos.le,
      intervalIntegral_abs_pow_exp_le 0 hη_pos.le,
      intervalIntegral_abs_pow_exp_le (3 * (R + 1)) hη_pos.le]
  have hinv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * ‖∫ u in (-η)..η, _‖
      ≤ 1 * (c₁ * (Real.gaussianAbsMoment (R + 3) + Real.gaussianAbsMoment (R + 1)) +
          c₂ * (Real.gaussianAbsMoment 0 + Real.gaussianAbsMoment (3 * (R + 1)))) :=
        mul_le_mul hinv_le1 (hint_bd.trans hg_int) (norm_nonneg _) zero_le_one
    _ = _ := by dsimp [c₁, c₂]; ring

private lemma norm_eval_modularGaussianPoly_sub_even_sum_le (k : ℝ) (R K M : ℕ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let G := modularGaussianPoly k R K
    ‖G.eval (ε : ℂ) -
        ∑ w ∈ Finset.range (M + 1), (((G.coeff (2 * w)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * w)‖ ≤
      (∑ j ∈ Finset.Ico (2 * M + 2) (max (2 * M + 2) (G.natDegree + 1)), ‖G.coeff j‖) *
        ε ^ (2 * M + 2) := by
  intro G
  let N_deg : ℕ := max (2 * M + 2) (G.natDegree + 1)
  have hlt : G.natDegree < N_deg := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hle_N : 2 * M + 2 ≤ N_deg := le_max_left _ _
  rw [Polynomial.eval_eq_sum_range' hlt, ← Finset.sum_range_add_sum_Ico _ hle_N]
  have hhead : ∑ j ∈ Finset.range (2 * M + 2), G.coeff j * (ε : ℂ) ^ j =
      ∑ w ∈ Finset.range (M + 1), (((G.coeff (2 * w)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * w) := by
    have hpair : ∀ m : ℕ, ∑ j ∈ Finset.range (2 * m), G.coeff j * (ε : ℂ) ^ j =
        ∑ w ∈ Finset.range m, (((G.coeff (2 * w)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * w) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ihm, coeff_odd_modularGaussianPoly, zero_mul, add_zero,
          Finset.sum_range_succ]
        congr 2
        exact Complex.ext rfl (im_coeff_modularGaussianPoly k R K (2 * m))
    exact hpair (M + 1)
  rw [hhead, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_ge : 2 * M + 2 ≤ j := (Finset.mem_Ico.mp hj).1
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hε0]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 hε1 hj_ge) (norm_nonneg _)

private lemma norm_truncExp_window_sub_eval_modularGaussianPoly_le (k : ℝ) (R : ℕ)
    {B_tr : ℝ} (hB_tr0 : 0 ≤ B_tr)
    (hB_tr : ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ j : ℕ,
      ‖(Polynomial.truncExpPoly R (modularPhasePoly k R ε)).coeff j‖ ≤ B_tr)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let K : ℕ := R * (R + 2)
    let η : ℝ := ε ^ (-(1 / 5 : ℝ))
    ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        (∫ u in (-η)..η,
          (Polynomial.truncExpPoly R (modularPhasePoly k R ε)).eval (u : ℂ) *
            ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)) -
        (modularGaussianPoly k R K).eval (ε : ℂ)‖ ≤
      (Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ)))) / ε) *
        ∑ i ∈ Finset.range (K + 1), B_tr * Real.gaussianTailConst (2 * i) := by
  intro K η
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hε _
  let T_poly : ℂ[X] := Polynomial.truncExpPoly R (modularPhasePoly k R ε)
  have hT_deg : T_poly.natDegree ≤ 2 * K + 1 := by
    have h1 := Polynomial.natDegree_truncExpPoly_le R (modularPhasePoly k R ε)
    have h2 := natDegree_modularPhasePoly_le k R ε
    dsimp [K]
    exact (h1.trans (Nat.mul_le_mul_left R h2)).trans (by omega)
  have hsq_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hG_eq : (modularGaussianPoly k R K).eval (ε : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        (((Real.sqrt (2 * Real.pi / 1) : ℝ) : ℂ) * ∑ i ∈ Finset.range (K + 1),
          ((Real.gaussianEvenMoment i : ℝ) : ℂ) * (T_poly.coeff (2 * i) / (1 : ℂ) ^ i)) := by
    rw [div_one, ← mul_assoc, inv_mul_cancel₀ hsq_ne, one_mul, eval_modularGaussianPoly]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [T_poly]
  rw [hG_eq, ← mul_sub, norm_mul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp only [one_pow, div_one]
  have hlap := Complex.norm_intervalIntegral_poly_eval_mul_exp_neg_half_sq_sub_le
    (C := 1) one_pos hη_pos.le K T_poly hT_deg
  simp only [one_mul, Complex.ofReal_one, one_pow, div_one, Real.sqrt_one] at hlap
  have hinv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
  have hη2 : η ^ 2 / 4 = 1 / 4 * ε ^ (-(2 / 5 : ℝ)) := by
    dsimp [η]; rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hε.le]; ring_nf
  have hsum_le : ∑ i ∈ Finset.range (K + 1),
      ‖T_poly.coeff (2 * i)‖ * Real.gaussianTailConst (2 * i) ≤
      ∑ i ∈ Finset.range (K + 1), B_tr * Real.gaussianTailConst (2 * i) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hB_tr hε.le hε1 (2 * i))
      (Real.gaussianTailConst_nonneg _)
  have hexp_le : Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ)))) ≤
      Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ)))) / ε := by
    rw [le_div_iff₀ hε]; exact mul_le_of_le_one_right (Real.exp_pos _).le hε1
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * ‖_‖
      ≤ 1 * (Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ)))) *
          ∑ i ∈ Finset.range (K + 1), B_tr * Real.gaussianTailConst (2 * i)) := by
        refine mul_le_mul hinv_le1 (hlap.trans ?_) (norm_nonneg _) zero_le_one
        rw [hη2]; exact mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    _ ≤ (Real.exp (-(1 / 4 * ε ^ (-(2 / 5 : ℝ)))) / ε) *
          ∑ i ∈ Finset.range (K + 1), B_tr * Real.gaussianTailConst (2 * i) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hexp_le
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg hB_tr0 (Real.gaussianTailConst_nonneg _))

private lemma polarGaussianInt_asymp_raw (k : ℝ) (M : ℕ) :
    let R : ℕ := 2 * M + 1
    let K : ℕ := R * (R + 2)
    ∃ (ε₀ C₀ : ℝ), 0 < ε₀ ∧ 0 ≤ C₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ‖polarGaussianInt k ε -
          ∑ w ∈ Finset.range (M + 1),
            ((((modularGaussianPoly k R K).coeff (2 * w)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * w)‖ ≤
        C₀ * ε ^ (2 * M + 2) := by
  intro R K
  obtain ⟨B_tr, hB_tr0, hB_tr⟩ := norm_coeff_truncExp_modularPhasePoly_le k R
  obtain ⟨C_tail, hC_tail0, hC_tail⟩ := exists_exp_neg_rpow_le_pow (1 / 4) (by norm_num)
    (2 / 5) (by norm_num) (2 * M + 2)
  let S_p : ℝ := ((R : ℝ) + 1) * (1 + |k|) * 2 + (1 + 2 * |k|) * 2 + 4
  have hSp_pos : 0 < S_p := by positivity
  let ε₀ : ℝ := min (1 / 4) ((1 / S_p) ^ ((5 / 2 : ℝ)))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  let G := modularGaussianPoly k R K
  let C_poly : ℝ := ∑ j ∈ Finset.Ico (2 * M + 2) (max (2 * M + 2) (G.natDegree + 1)), ‖G.coeff j‖
  let C_g_tail : ℝ := ∑ i ∈ Finset.range (K + 1), B_tr * Real.gaussianTailConst (2 * i)
  let C_int_err : ℝ := 2 * Real.exp 1 * (1 + 2 * |k|) *
      (Real.gaussianAbsMoment (R + 3) + Real.gaussianAbsMoment (R + 1)) +
    2 * (((R : ℝ) + 1) * (1 + |k|) * 2) ^ (R + 1) *
      (Real.gaussianAbsMoment 0 + Real.gaussianAbsMoment (3 * (R + 1)))
  have hCp_nn : 0 ≤ C_poly := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hCg_nn : 0 ≤ C_g_tail :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg hB_tr0 (Real.gaussianTailConst_nonneg _)
  have hCi_nn : 0 ≤ C_int_err := by
    dsimp [C_int_err]
    have hm1 := Real.gaussianAbsMoment_nonneg (R + 3)
    have hm2 := Real.gaussianAbsMoment_nonneg (R + 1)
    have hm3 := Real.gaussianAbsMoment_nonneg 0
    have hm4 := Real.gaussianAbsMoment_nonneg (3 * (R + 1))
    positivity
  let C₀ : ℝ := 2 * (2 : ℝ) ^ |k| * C_tail + C_int_err + C_tail * C_g_tail + C_poly
  refine ⟨ε₀, C₀, hε₀_pos, by dsimp [C₀]; positivity, fun {ε} hε hε_le ↦ ?_⟩
  have hε1 : ε ≤ 1 := (hε_le.trans (min_le_left _ _)).trans (by norm_num)
  have hε_25 : ε ^ (2 / 5 : ℝ) * S_p ≤ 1 := by
    have hp := Real.rpow_le_rpow hε.le (hε_le.trans (min_le_right _ _))
      (by norm_num : (0 : ℝ) ≤ 2 / 5)
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / S_p),
      show (5 / 2 : ℝ) * (2 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    have := mul_le_mul_of_nonneg_right hp hSp_pos.le
    rwa [one_div_mul_cancel hSp_pos.ne'] at this
  set η : ℝ := ε ^ (-(1 / 5 : ℝ))
  have hcont := continuous_polarGaussianIntegrand k ε
  have hsplit : polarGaussianInt k ε =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ((∫ u in (-1 / ε)..(-η), polarGaussianIntegrand k ε u) +
          (∫ u in η..(1 / ε), polarGaussianIntegrand k ε u)) +
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        (∫ u in (-η)..η, polarGaussianIntegrand k ε u) := by
    unfold polarGaussianInt
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1 / ε) (-η))
      (hcont.intervalIntegrable (μ := volume) (-η) η)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1 / ε) η)
      (hcont.intervalIntegrable (μ := volume) η (1 / ε))
    rw [← hs2, ← hs1]; ring
  let T_poly : ℂ[X] := Polynomial.truncExpPoly R (modularPhasePoly k R ε)
  have hgauss_win : ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        (∫ u in (-η)..η, T_poly.eval (u : ℂ) * ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)) -
        G.eval (ε : ℂ)‖ ≤ C_tail * C_g_tail * ε ^ (2 * M + 2) :=
    (norm_truncExp_window_sub_eval_modularGaussianPoly_le k R hB_tr0 hB_tr hε hε1).trans
      ((mul_le_mul_of_nonneg_right (hC_tail hε hε1) hCg_nn).trans_eq (by dsimp [C_g_tail]; ring))
  have hb_out : ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ((∫ u in (-1 / ε)..(-η), polarGaussianIntegrand k ε u) +
          (∫ u in η..(1 / ε), polarGaussianIntegrand k ε u))‖ ≤
      2 * (2 : ℝ) ^ |k| * C_tail * ε ^ (2 * M + 2) :=
    ((norm_polarGaussianInt_outer_le k hε hε1).trans
      (mul_le_mul_of_nonneg_left (hC_tail hε hε1) (by positivity))).trans_eq (by ring)
  have hb_win : ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ((∫ u in (-η)..η, polarGaussianIntegrand k ε u) -
          (∫ u in (-η)..η, T_poly.eval (u : ℂ) * ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)))‖ ≤
      C_int_err * ε ^ (2 * M + 2) := by
    have hbw := norm_polarGaussianInt_window_sub_le k R hε hε1 hε_25
    dsimp only at hbw
    exact hbw.trans_eq (by dsimp [C_int_err, R])
  have hb_poly := norm_eval_modularGaussianPoly_sub_even_sum_le k R K M hε.le hε1
  have hdecomp : polarGaussianInt k ε -
        ∑ w ∈ Finset.range (M + 1), (((G.coeff (2 * w)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * w) =
      (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ((∫ u in (-1 / ε)..(-η), polarGaussianIntegrand k ε u) +
          (∫ u in η..(1 / ε), polarGaussianIntegrand k ε u))) +
      (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ((∫ u in (-η)..η, polarGaussianIntegrand k ε u) -
          (∫ u in (-η)..η, T_poly.eval (u : ℂ) * ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)))) +
      (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        (∫ u in (-η)..η, T_poly.eval (u : ℂ) * ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)) -
        G.eval (ε : ℂ)) +
      (G.eval (ε : ℂ) -
        ∑ w ∈ Finset.range (M + 1), (((G.coeff (2 * w)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * w)) := by
    rw [hsplit]; ring
  rw [hdecomp]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
  dsimp [C₀]
  linarith [hb_out, hb_win, hgauss_win, hb_poly]

private lemma eq_of_sum_even_pow_sub_le {N : ℕ} {a b : ℕ → ℝ} {ε₀ C : ℝ}
    (hε₀ : 0 < ε₀) (hC : 0 ≤ C)
    (hbd : ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      |∑ j ∈ Finset.range (N + 1), (a j - b j) * ε ^ (2 * j)| ≤ C * ε ^ (2 * N + 2)) :
    ∀ j ≤ N, a j = b j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjN
    by_contra hne
    have hd_pos : 0 < |a j - b j| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let C_tail : ℝ := C + ∑ i ∈ Finset.Ico (j + 1) (N + 1), |a i - b i|
    have hCt_nn : 0 ≤ C_tail :=
      add_nonneg hC (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    let ε : ℝ := min (min ε₀ 1) (|a j - b j| / (2 * (C_tail + 1)))
    have hε_pos : 0 < ε := lt_min (lt_min hε₀ one_pos) (by positivity)
    have hε_le0 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hε_small : ε * (C_tail + 1) ≤ |a j - b j| / 2 := by
      have hle : ε ≤ |a j - b j| / (2 * (C_tail + 1)) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ C_tail + 1)
      calc
        ε * (C_tail + 1) ≤ |a j - b j| / (2 * (C_tail + 1)) * (C_tail + 1) := this
        _ = |a j - b j| / 2 := by field_simp [show C_tail + 1 ≠ 0 by positivity]
    have hsplit : ∑ i ∈ Finset.range (N + 1), (a i - b i) * ε ^ (2 * i) =
        (a j - b j) * ε ^ (2 * j) +
          ∑ i ∈ Finset.Ico (j + 1) (N + 1), (a i - b i) * ε ^ (2 * i) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ N + 1), Finset.sum_range_succ]
      have hzero : ∑ i ∈ Finset.range j, (a i - b i) * ε ^ (2 * i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi' := Finset.mem_range.mp hi
          rw [ih i hi' (by omega), sub_self, zero_mul]
      rw [hzero, zero_add]
    have hfull := hbd hε_pos hε_le0
    rw [hsplit] at hfull
    have hrem : |∑ i ∈ Finset.Ico (j + 1) (N + 1), (a i - b i) * ε ^ (2 * i)| ≤
        (∑ i ∈ Finset.Ico (j + 1) (N + 1), |a i - b i|) * ε ^ (2 * j + 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_ge : 2 * j + 2 ≤ 2 * i := by have := (Finset.mem_Ico.mp hi).1; omega
      rw [abs_mul, abs_of_pos (pow_pos hε_pos _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε_pos.le hε_le1 hi_ge) (abs_nonneg _)
    have hpow_N : ε ^ (2 * N + 2) ≤ ε ^ (2 * j + 2) :=
      pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega)
    have hterm_le : |(a j - b j) * ε ^ (2 * j)| ≤ C_tail * ε ^ (2 * j + 2) := by
      have htri := abs_sub
        ((a j - b j) * ε ^ (2 * j) + ∑ i ∈ Finset.Ico (j + 1) (N + 1), (a i - b i) * ε ^ (2 * i))
        (∑ i ∈ Finset.Ico (j + 1) (N + 1), (a i - b i) * ε ^ (2 * i))
      rw [add_sub_cancel_right] at htri
      have hC_step : C * ε ^ (2 * N + 2) ≤ C * ε ^ (2 * j + 2) :=
        mul_le_mul_of_nonneg_left hpow_N hC
      have hadd_ct : C * ε ^ (2 * j + 2) +
          (∑ i ∈ Finset.Ico (j + 1) (N + 1), |a i - b i|) * ε ^ (2 * j + 2) =
          C_tail * ε ^ (2 * j + 2) := by dsimp [C_tail]; ring
      linarith
    have hrew_t : C_tail * ε ^ (2 * j + 2) = ε ^ (2 * j) * (C_tail * ε ^ 2) := by
      rw [pow_add]; ring
    rw [abs_mul, abs_of_pos (pow_pos hε_pos (2 * j)), mul_comm _ (ε ^ (2 * j)), hrew_t] at hterm_le
    have habs_le : |a j - b j| ≤ C_tail * ε ^ 2 :=
      le_of_mul_le_mul_left hterm_le (pow_pos hε_pos (2 * j))
    have hε2_le : ε ^ 2 ≤ ε := by nlinarith [hε_pos, hε_le1]
    nlinarith [mul_le_mul_of_nonneg_left hε2_le hCt_nn]

private lemma coeff_re_modularGaussianPoly_eq_modularHankelCoeff (k : ℝ) {w M : ℕ} (hw : w ≤ M) :
    ((modularGaussianPoly k (2 * M + 1) ((2 * M + 1) * (2 * M + 3))).coeff (2 * w)).re =
      modularHankelCoeff k w := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, hb₁⟩ := polarGaussianInt_asymp_raw k w
  obtain ⟨ε₂, C₂, hε₂, hC₂, hb₂⟩ := polarGaussianInt_asymp_raw k M
  let G_M := modularGaussianPoly k (2 * M + 1) ((2 * M + 1) * (2 * M + 3))
  let G_w := modularGaussianPoly k (2 * w + 1) ((2 * w + 1) * (2 * w + 3))
  let C_mid : ℝ := ∑ j ∈ Finset.Ico (w + 1) (M + 1), |(G_M.coeff (2 * j)).re|
  let ε₀ : ℝ := min 1 (min ε₁ ε₂)
  have hε₀ : 0 < ε₀ := lt_min one_pos (lt_min hε₁ hε₂)
  have hdiff : ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      |∑ j ∈ Finset.range (w + 1),
          (((G_M.coeff (2 * j)).re) - ((G_w.coeff (2 * j)).re)) * ε ^ (2 * j)| ≤
        (C₁ + C₂ + C_mid) * ε ^ (2 * w + 2) := by
    intro ε hε hle
    have hε1 : ε ≤ 1 := hle.trans (min_le_left _ _)
    have h1 := hb₁ hε (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := hb₂ hε (hle.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hsplit_M :
        ∑ j ∈ Finset.range (M + 1), (((G_M.coeff (2 * j)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * j) =
          (∑ j ∈ Finset.range (w + 1), (((G_M.coeff (2 * j)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * j)) +
            ∑ j ∈ Finset.Ico (w + 1) (M + 1),
              (((G_M.coeff (2 * j)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * j) :=
      (Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hw)).symm
    have hmid_bd : ‖∑ j ∈ Finset.Ico (w + 1) (M + 1),
        (((G_M.coeff (2 * j)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * j)‖ ≤ C_mid * ε ^ (2 * w + 2) := by
      refine (norm_sum_le _ _).trans ?_
      dsimp [C_mid]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_ge : 2 * w + 2 ≤ 2 * j := by have := (Finset.mem_Ico.mp hj).1; omega
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε1 hj_ge) (abs_nonneg _)
    have hcast : ‖∑ j ∈ Finset.range (w + 1),
          ((((G_M.coeff (2 * j)).re - (G_w.coeff (2 * j)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * j))‖ =
        |∑ j ∈ Finset.range (w + 1),
          ((G_M.coeff (2 * j)).re - (G_w.coeff (2 * j)).re) * ε ^ (2 * j)| := by
      rw [show (∑ j ∈ Finset.range (w + 1),
          ((((G_M.coeff (2 * j)).re - (G_w.coeff (2 * j)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * j))) =
        ((∑ j ∈ Finset.range (w + 1),
          ((G_M.coeff (2 * j)).re - (G_w.coeff (2 * j)).re) * ε ^ (2 * j) : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
    rw [← hcast]
    have halg : (∑ j ∈ Finset.range (w + 1),
          ((((G_M.coeff (2 * j)).re - (G_w.coeff (2 * j)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * j))) =
        (polarGaussianInt k ε -
          ∑ j ∈ Finset.range (w + 1), (((G_w.coeff (2 * j)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * j)) -
        (polarGaussianInt k ε -
          ∑ j ∈ Finset.range (M + 1), (((G_M.coeff (2 * j)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * j)) -
        ∑ j ∈ Finset.Ico (w + 1) (M + 1),
          (((G_M.coeff (2 * j)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * j) := by
      rw [Finset.sum_congr rfl (fun j _ ↦ show
          ((((G_M.coeff (2 * j)).re - (G_w.coeff (2 * j)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * j)) =
          (((G_M.coeff (2 * j)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * j) -
            (((G_w.coeff (2 * j)).re : ℝ) : ℂ) * (ε : ℂ) ^ (2 * j) by push_cast; ring),
        Finset.sum_sub_distrib, hsplit_M]; ring
    rw [halg]
    have hpM : ε ^ (2 * M + 2) ≤ ε ^ (2 * w + 2) :=
      pow_le_pow_of_le_one hε.le hε1 (by omega)
    refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
    nlinarith [h1, h2, hmid_bd, mul_le_mul_of_nonneg_left hpM hC₂]
  exact eq_of_sum_even_pow_sub_le hε₀
    (add_nonneg (add_nonneg hC₁ hC₂) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    hdiff w le_rfl

/-- **All-Orders Asymptotic Expansion of the Polar Gaussian Saddle Integral**:
for every real weight $k \in \mathbb{R}$ and truncation order $M \in \mathbb{N}$, there exist
$\varepsilon_0 > 0$ and $C_0 \ge 0$ such that for all $0 < \varepsilon \le \varepsilon_0$,
$$\left\|J_k(\varepsilon) - \sum_{w=0}^M \beta_w(k) \, \varepsilon^{2 w}\right\|
  \le C_0 \, \varepsilon^{2 M + 2}.$$ -/
theorem exists_polarGaussianInt_asymp (k : ℝ) (M : ℕ) :
    ∃ (ε₀ C₀ : ℝ), 0 < ε₀ ∧ 0 ≤ C₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ‖polarGaussianInt k ε -
          ∑ w ∈ Finset.range (M + 1), (modularHankelCoeff k w : ℂ) * (ε : ℂ) ^ (2 * w)‖ ≤
        C₀ * ε ^ (2 * M + 2) := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, hbd⟩ := polarGaussianInt_asymp_raw k M
  refine ⟨ε₀, C₀, hε₀, hC₀, fun {ε} hε hle ↦ ?_⟩
  have hsum : ∑ w ∈ Finset.range (M + 1),
      ((((modularGaussianPoly k (2 * M + 1) ((2 * M + 1) * (2 * M + 3))).coeff (2 * w)).re : ℝ) :
        ℂ) * (ε : ℂ) ^ (2 * w) =
      ∑ w ∈ Finset.range (M + 1), (modularHankelCoeff k w : ℂ) * (ε : ℂ) ^ (2 * w) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [coeff_re_modularGaussianPoly_eq_modularHankelCoeff k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hw))]
  rw [← hsum]; exact hbd hε hle

end UpperHalfPlane

end
