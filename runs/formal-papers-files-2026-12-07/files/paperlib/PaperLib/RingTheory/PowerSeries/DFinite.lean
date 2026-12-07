/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
public import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.PowerSeries.SqrtOneAddFour

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.Integral
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# D-Finite Laurent Series, Stanley's Theorem, Rescaling, and Subfield Descent

This module extends Layer 2 `TauCeti.RingTheory.PowerSeries.DFinite.Basic` with:
1. **Laurent-series D-finiteness** (`LaurentSeries.IsDFinite`): finite-dimensionality over
   `RatFunc k` of the span of iterated derivatives `(LaurentSeries.derivative K)^[n] f`, proved
   equivalent to `D`-stable finite-dimensional submodules, linear dependence over `RatFunc k`,
   polynomial-coefficient linear ODEs, and `PowerSeries.IsDFinite` on `K⟦X⟧`, together with ring,
   rational-function, monomial, derivative, tower, and positive-characteristic closure.
2. **Stanley's theorem (`Algebraic → D-finite`)**: over any field extension `k → K` (in any
   characteristic), algebraic Laurent and power series are D-finite; in characteristic zero, the
   simple extension `k(X)(f)` is closed under `D`, so `D f` is algebraic.
3. **Logarithmic derivatives of algebraic series**: in characteristic zero, `f⁻¹`, `d⁄dX f`,
   `d⁄dX f * f⁻¹`, and `X * d⁄dX f * f⁻¹` are algebraic (hence D-finite) when `constantCoeff f ≠ 0`;
   when `[Algebra ℚ K]` and `constantCoeff f = 1`, `logDeriv f` and `X * logDeriv f` are algebraic
   and D-finite.
4. **Rescaling permanence**: `d⁄dX (rescale c f) = c • rescale c (d⁄dX f)` and invariance of
   `PowerSeries.IsDFinite` under `rescale (algebraMap k K c)` (`iff` when `c ≠ 0`).
5. **Subfield descent**: using a Hamel-basis coordinate projection `ψ : K →ₗ[E] E` nonvanishing on
   the top polynomial coefficient, `PowerSeries.IsDFinite K f` descends to an `E`-linear
   P-recurrence of the same order whenever `coeff n f = ι (c n)`, yielding
   `IsDFinite K (map ι f) ↔ IsDFinite E f`.
6. **Witnesses**: `sqrtOneAddFourQ` (from `TauCeti.sqrtOneAddFour`) is algebraic of degree `2` and
   D-finite together with `logDeriv`; `superExpSeries = ∑ 2^(n²) Xⁿ` is not D-finite over `ℚ`,
   over any field receiving `ℚ`, or in `ℚ⸨X⸩`.

## Main declarations

* `LaurentSeries.instFaithfulSMulPolynomial`, `LaurentSeries.instAlgebraRatFunc`,
  `LaurentSeries.instIsScalarTowerPolynomialRatFunc`, `LaurentSeries.IsDFinite`,
  `LaurentSeries.isDFinite_def`, `LaurentSeries.isDFinite_iff_exists_finite_submodule`,
  `LaurentSeries.isDFinite_iff_not_linearIndependent`, `LaurentSeries.isDFinite_iff_exists_ode`,
  `LaurentSeries.isDFinite_coe_iff`, `LaurentSeries.isDFinite_ratFunc`,
  `LaurentSeries.isDFinite_single`, `LaurentSeries.IsDFinite.add`, `LaurentSeries.IsDFinite.mul`,
  `LaurentSeries.IsDFinite.derivative`, `LaurentSeries.IsDFinite.tower_top`,
  `LaurentSeries.isDFinite_of_charP`, `LaurentSeries.derivative_mem_adjoin_of_isAlgebraic`,
  `LaurentSeries.isAlgebraic_derivative_of_isAlgebraic`, `LaurentSeries.isDFinite_of_isAlgebraic`.
* `PowerSeries.isAlgebraic_coe_iff`, `PowerSeries.isDFinite_of_isAlgebraic`,
  `PowerSeries.isAlgebraic_derivative_of_isAlgebraic`, `PowerSeries.isAlgebraic_inv_of_isAlgebraic`,
  `PowerSeries.isAlgebraic_add_of_isAlgebraic`, `PowerSeries.isAlgebraic_mul_of_isAlgebraic`,
  `PowerSeries.isAlgebraic_derivative_mul_inv_of_isAlgebraic`,
  `PowerSeries.isDFinite_derivative_mul_inv_of_isAlgebraic`,
  `PowerSeries.isAlgebraic_X_mul_derivative_mul_inv_of_isAlgebraic`,
  `PowerSeries.isDFinite_X_mul_derivative_mul_inv_of_isAlgebraic`,
  `PowerSeries.isAlgebraic_logDeriv_of_isAlgebraic`,
  `PowerSeries.isDFinite_logDeriv_of_isAlgebraic`,
  `PowerSeries.isAlgebraic_X_mul_logDeriv_of_isAlgebraic`,
  `PowerSeries.isDFinite_X_mul_logDeriv_of_isAlgebraic`.
* `PowerSeries.derivative_rescale`, `PowerSeries.iterate_derivative_rescale`,
  `PowerSeries.isDFinite_rescale`, `PowerSeries.isDFinite_rescale_iff`,
  `PowerSeries.IsDFinite.exists_pRecursive_of_ringHom`, `PowerSeries.isDFinite_map_iff`.
* `PowerSeries.sqrtOneAddFourQ`, `PowerSeries.isAlgebraic_sqrtOneAddFourQ`,
  `PowerSeries.isDFinite_sqrtOneAddFourQ`, `PowerSeries.isDFinite_logDeriv_sqrtOneAddFourQ`,
  `PowerSeries.isDFinite_X_mul_logDeriv_sqrtOneAddFourQ`, `PowerSeries.superExpSeries`,
  `PowerSeries.not_isDFinite_superExpSeries`, `PowerSeries.not_isDFinite_map_superExpSeries`,
  `LaurentSeries.not_isDFinite_superExpSeries`.
-/

@[expose] public section

open scoped Polynomial PowerSeries LaurentSeries
open HahnSeries

/-! ### Part 1: Rational-function algebra tower and differentiation on `K⸨X⸩` -/

namespace LaurentSeries

section AlgebraTower

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The polynomial ring `k[X]` embeds faithfully into `K⸨X⸩` for any field extension `k → K`. -/
instance instFaithfulSMulPolynomial : FaithfulSMul k[X] K⸨X⸩ :=
  (faithfulSMul_iff_algebraMap_injective k[X] K⸨X⸩).mpr <|
    HahnSeries.ofPowerSeries_injective.comp fun _ _ hpq ↦ by
      simp only [PowerSeries.algebraMap_apply'] at hpq
      exact Polynomial.coe_injective k
        (PowerSeries.map_injective (algebraMap k K) (algebraMap k K).injective hpq)

/-- The rational function field `RatFunc k` acts on `K⸨X⸩` via the unique extension of the
polynomial embedding `k[X] ↪ K⸨X⸩`. -/
noncomputable instance instAlgebraRatFunc : Algebra (RatFunc k) K⸨X⸩ :=
  RatFunc.liftAlgebra k K⸨X⸩

/-- Compatibility of the scalar tower `k[X] → RatFunc k → K⸨X⸩`. -/
instance instIsScalarTowerPolynomialRatFunc : IsScalarTower k[X] (RatFunc k) K⸨X⸩ :=
  IsScalarTower.of_algebraMap_eq fun p ↦
    (IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective k[X] K⸨X⸩) p).symm

private theorem algebraMap_polynomial_eq_coe (p : k[X]) :
    algebraMap k[X] K⸨X⸩ p = ((algebraMap k[X] K⟦X⟧ p : K⟦X⟧) : K⸨X⸩) := rfl

/-- Iterated formal derivatives on `R⸨X⸩` agree with iterated derivatives on `R⟦X⟧`. -/
theorem coe_iterate_derivative {R : Type*} [CommRing R] (f : R⟦X⟧) (m : ℕ) :
    (((PowerSeries.derivative)^[m] f : R⟦X⟧) : R⸨X⸩) = (derivative R)^[m] (f : R⸨X⸩) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', PowerSeries.coe_derivative, ih]

/-- The formal derivative of the image of `p : k[X]` in `K⸨X⸩` is the image of `p.derivative`. -/
theorem derivative_algebraMap_polynomial (p : k[X]) :
    derivative K (algebraMap k[X] K⸨X⸩ p) = algebraMap k[X] K⸨X⸩ (Polynomial.derivative p) := by
  rw [algebraMap_polynomial_eq_coe, algebraMap_polynomial_eq_coe, ← PowerSeries.coe_derivative,
    PowerSeries.derivative_algebraMap_polynomial]

/-- The image of `RatFunc k` inside `K⸨X⸩` is closed under formal differentiation `derivative K`. -/
theorem exists_derivative_algebraMap_ratFunc (r : RatFunc k) :
    ∃ r' : RatFunc k,
      derivative K (algebraMap (RatFunc k) K⸨X⸩ r) = algebraMap (RatFunc k) K⸨X⸩ r' := by
  induction r using RatFunc.induction_on with
  | f p q _ =>
    refine ⟨(algebraMap k[X] (RatFunc k) (Polynomial.derivative p) *
        algebraMap k[X] (RatFunc k) q - algebraMap k[X] (RatFunc k) p *
        algebraMap k[X] (RatFunc k) (Polynomial.derivative q)) /
        (algebraMap k[X] (RatFunc k) q) ^ 2, ?_⟩
    simp only [map_div₀, map_sub, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) K⸨X⸩,
      derivative_div, derivative_algebraMap_polynomial]

/-- Leibniz rule for the scalar action of `RatFunc k` on `K⸨X⸩`. -/
theorem exists_derivative_ratFunc_smul (r : RatFunc k) (y : K⸨X⸩) :
    ∃ r' : RatFunc k, derivative K (r • y) = r' • y + r • derivative K y := by
  obtain ⟨r', hr'⟩ := exists_derivative_algebraMap_ratFunc (K := K) r
  exact ⟨r', by rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, derivative_mul, hr']⟩

private theorem derivative_one_eq_zero : derivative K (1 : K⸨X⸩) = 0 := by
  rw [← PowerSeries.coe_one, ← PowerSeries.coe_derivative, PowerSeries.derivative_one,
    PowerSeries.coe_zero]

end AlgebraTower

/-! ### Part 2: D-finite Laurent series -/

section DFinite

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k) in
/-- A formal Laurent series `f : K⸨X⸩` is *D-finite* (or *holonomic*) over the subfield `k` if its
iterated derivatives `f, f', f'', …` span a finite-dimensional vector space over the rational
function field `RatFunc k`. -/
def IsDFinite (f : K⸨X⸩) : Prop :=
  Module.Finite (RatFunc k)
    (Submodule.span (RatFunc k) (Set.range fun n : ℕ ↦ (derivative K)^[n] f))

/-- Unfolding lemma for `LaurentSeries.IsDFinite`. -/
theorem isDFinite_def {f : K⸨X⸩} :
    IsDFinite k f ↔ Module.Finite (RatFunc k)
      (Submodule.span (RatFunc k) (Set.range fun n : ℕ ↦ (derivative K)^[n] f)) := Iff.rfl

/-- Characterization via finite-dimensional `D`-stable submodules: `f : K⸨X⸩` is D-finite over `k`
if and only if it belongs to some finite-dimensional `RatFunc k`-submodule of `K⸨X⸩` closed under
`LaurentSeries.derivative K`. -/
theorem isDFinite_iff_exists_finite_submodule {f : K⸨X⸩} :
    IsDFinite k f ↔ ∃ M : Submodule (RatFunc k) K⸨X⸩,
      Module.Finite (RatFunc k) M ∧ f ∈ M ∧ ∀ y ∈ M, derivative K y ∈ M := by
  constructor
  · intro hf
    refine ⟨_, hf, Submodule.subset_span ⟨0, rfl⟩, fun y hy ↦ ?_⟩
    induction hy using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨n, rfl⟩ := hx
      exact Submodule.subset_span ⟨n + 1, Function.iterate_succ_apply' (derivative K) n f⟩
    | zero => simp
    | add _ _ _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
    | smul r x hx' hx =>
      obtain ⟨r', hr'⟩ := exists_derivative_ratFunc_smul (K := K) r x
      rw [hr']; exact Submodule.add_mem _ (Submodule.smul_mem _ r' hx') (Submodule.smul_mem _ r hx)
  · rintro ⟨M, _, hfM, hD⟩
    have hle : Submodule.span (RatFunc k) (Set.range fun n : ℕ ↦ (derivative K)^[n] f) ≤ M := by
      rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
      induction n with
      | zero => exact hfM
      | succ n ih => dsimp only; rw [Function.iterate_succ_apply']; exact hD _ ih
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private theorem exists_last_ne_zero_of_ne_zero {M : Type*} [Zero M]
    {P : ∀ N : ℕ, (Fin (N + 1) → M) → Prop}
    (hP : ∀ N c, c (Fin.last (N + 1)) = 0 → P (N + 1) c → P N fun i ↦ c i.castSucc)
    {N : ℕ} {c : Fin (N + 1) → M} (hc : c ≠ 0) (h : P N c) :
    ∃ (N : ℕ) (c : Fin (N + 1) → M), c (Fin.last N) ≠ 0 ∧ P N c := by
  induction N with
  | zero => exact ⟨0, c, fun h0 ↦ hc (funext fun i ↦ by rwa [Fin.fin_one_eq_zero i]), h⟩
  | succ N ih =>
    by_cases hlast : c (Fin.last (N + 1)) = 0
    · exact ih (c := fun i ↦ c i.castSucc)
        (fun h0 ↦ hc (funext (Fin.lastCases hlast fun j ↦ congrFun h0 j))) (hP N c hlast h)
    · exact ⟨N + 1, c, hlast, h⟩

private theorem exists_fin_relation_of_not_li {f : K⸨X⸩}
    (hli : ¬ LinearIndependent (RatFunc k) (fun n : ℕ ↦ (derivative K)^[n] f)) :
    ∃ (N : ℕ) (c : Fin (N + 1) → RatFunc k), c ≠ 0 ∧
      ∑ j, c j • (derivative K)^[j] f = 0 := by
  classical
  obtain ⟨s, g, hg, i, his, hi⟩ := not_linearIndependent_iff.mp hli
  obtain ⟨N, hN⟩ : ∃ N, ∀ j ∈ s, j < N + 1 :=
    ⟨s.sup id, fun j hj ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
  refine ⟨N, fun j ↦ if (j : ℕ) ∈ s then g j else 0,
    fun h0 ↦ hi (by simpa [his] using congrFun h0 ⟨i, hN i his⟩), ?_⟩
  rw [← hg, Fin.sum_univ_eq_sum_range (fun j ↦ (if j ∈ s then g j else 0) •
      (derivative K)^[j] f), ← Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (hN j hj))]
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  · intro j _ hj; simp [hj]

/-- A Laurent series is D-finite over `k` if and only if its iterated derivatives are linearly
dependent over `RatFunc k`. -/
theorem isDFinite_iff_not_linearIndependent {f : K⸨X⸩} :
    IsDFinite k f ↔ ¬ LinearIndependent (RatFunc k) (fun n : ℕ ↦ (derivative K)^[n] f) := by
  classical
  constructor
  · intro hf hli
    set S := Submodule.span (RatFunc k) (Set.range fun n : ℕ ↦ (derivative K)^[n] f)
    have : Module.Finite (RatFunc k) S := hf
    let d := Module.finrank (RatFunc k) S
    have hli' : LinearIndependent (RatFunc k) (fun i : Fin (d + 1) ↦
        (⟨(derivative K)^[i] f, Submodule.subset_span ⟨i, rfl⟩⟩ : S)) :=
      (hli.comp (fun i : Fin (d + 1) ↦ (i : ℕ)) Fin.val_injective).of_comp S.subtype
    have hcard := LinearIndependent.fintype_card_le_finrank hli'
    simp only [Fintype.card_fin] at hcard; omega
  · intro hli
    obtain ⟨N, c0, hc0, hsum0⟩ := exists_fin_relation_of_not_li (k := k) hli
    obtain ⟨n, c, hcn, hsum⟩ := exists_last_ne_zero_of_ne_zero
      (P := fun m (a : Fin (m + 1) → RatFunc k) ↦ ∑ j, a j • (derivative K)^[j] f = 0)
      (fun _ _ hlast h ↦ by simpa [Fin.sum_univ_castSucc, hlast] using h) hc0 hsum0
    set M := Submodule.span (RatFunc k) (Set.range fun j : Fin n ↦ (derivative K)^[j] f)
    have hmem_last : (derivative K)^[n] f ∈ M := by
      rw [Fin.sum_univ_castSucc] at hsum
      have h1 : c (Fin.last n) • (derivative K)^[n] f =
          -∑ j : Fin n, c j.castSucc • (derivative K)^[j] f :=
        eq_neg_of_add_eq_zero_right (by simpa using hsum)
      rw [← inv_smul_smul₀ hcn ((derivative K)^[n] f), h1]
      exact M.smul_mem _ (M.neg_mem (M.sum_mem fun j _ ↦
        M.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)))
    refine isDFinite_iff_exists_finite_submodule.mpr
      ⟨M, Module.Finite.span_of_finite _ (Set.finite_range _), ?_, fun y hy ↦ ?_⟩
    · by_cases hn : n = 0
      · subst hn; exact hmem_last
      · exact Submodule.subset_span ⟨⟨0, Nat.pos_of_ne_zero hn⟩, rfl⟩
    · induction hy using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨j, rfl⟩ := hx
        rw [← Function.iterate_succ_apply' (derivative K)]
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hlt | heq
        · exact Submodule.subset_span ⟨⟨(j : ℕ) + 1, hlt⟩, rfl⟩
        · rwa [heq]
      | zero => simp
      | add _ _ _ _ hx hz => rw [map_add]; exact M.add_mem hx hz
      | smul r x hx' hx =>
        obtain ⟨r', hr'⟩ := exists_derivative_ratFunc_smul (K := K) r x
        rw [hr']; exact M.add_mem (M.smul_mem r' hx') (M.smul_mem r hx)

/-- A Laurent series `f : K⸨X⸩` is D-finite over `k` if and only if it satisfies a nontrivial
linear differential equation `∑ i, (algebraMap k[X] K⸨X⸩ (a i)) * D^[i] f = 0` with polynomial
coefficients `a i ∈ k[X]` and nonzero leading coefficient `a (Fin.last n) ≠ 0`. -/
theorem isDFinite_iff_exists_ode {f : K⸨X⸩} :
    IsDFinite k f ↔ ∃ (n : ℕ) (a : Fin (n + 1) → k[X]), a (Fin.last n) ≠ 0 ∧
      ∑ i, algebraMap k[X] K⸨X⸩ (a i) * (derivative K)^[i] f = 0 := by
  classical
  constructor
  · intro hf
    obtain ⟨N, c, hc, hcsum⟩ :=
      exists_fin_relation_of_not_li (k := k) (isDFinite_iff_not_linearIndependent.mp hf)
    let D : k[X] := ∏ j : Fin (N + 1), (c j).denom
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ RatFunc.denom_ne_zero (c j)
    let a : Fin (N + 1) → k[X] := fun j ↦
      (∏ l ∈ Finset.univ.erase j, (c l).denom) * (c j).num
    have hinj := IsFractionRing.injective k[X] (RatFunc k)
    have ha_map : ∀ j : Fin (N + 1),
        algebraMap k[X] (RatFunc k) (a j) = algebraMap k[X] (RatFunc k) D * c j := fun j ↦ by
      have hDj : D = (∏ l ∈ Finset.univ.erase j, (c l).denom) * (c j).denom := by
        rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun l ↦ (c l).denom) (Finset.mem_univ j)]
      have hden_ne : algebraMap k[X] (RatFunc k) (c j).denom ≠ 0 :=
        (hinj.ne_iff' (map_zero _)).mpr (RatFunc.denom_ne_zero (c j))
      rw [hDj, map_mul, map_mul, mul_assoc]; congr 1
      calc algebraMap k[X] (RatFunc k) (c j).num
          = algebraMap k[X] (RatFunc k) (c j).denom *
              (algebraMap k[X] (RatFunc k) (c j).num /
                algebraMap k[X] (RatFunc k) (c j).denom) := (mul_div_cancel₀ _ hden_ne).symm
        _ = algebraMap k[X] (RatFunc k) (c j).denom * c j := by rw [RatFunc.num_div_denom]
    have ha_ne : a ≠ 0 := fun ha0 ↦ hc <| funext fun j ↦ by
      have h0 := congrArg (algebraMap k[X] (RatFunc k)) (congrFun ha0 j)
      rw [ha_map j, Pi.zero_apply, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left ((hinj.ne_iff' (map_zero _)).mpr hD_ne)
    have hasum : ∑ j, algebraMap k[X] K⸨X⸩ (a j) * (derivative K)^[j] f = 0 := by
      have hstep : ∀ j : Fin (N + 1), algebraMap k[X] K⸨X⸩ (a j) * (derivative K)^[j] f =
          algebraMap k[X] K⸨X⸩ D * (c j • (derivative K)^[j] f) := fun j ↦ by
        rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) K⸨X⸩ (a j), ha_map j, map_mul,
          ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) K⸨X⸩ D, Algebra.smul_def, mul_assoc]
      simp_rw [hstep, ← Finset.mul_sum, hcsum, mul_zero]
    exact exists_last_ne_zero_of_ne_zero
      (P := fun m (b : Fin (m + 1) → k[X]) ↦
        ∑ j, algebraMap k[X] K⸨X⸩ (b j) * (derivative K)^[j] f = 0)
      (fun _ _ hlast h ↦ by simpa [Fin.sum_univ_castSucc, hlast] using h) ha_ne hasum
  · rintro ⟨n, a, han, hsum⟩
    rw [isDFinite_iff_not_linearIndependent]
    intro hli
    have hsum' : ∑ i : Fin (n + 1),
        algebraMap k[X] (RatFunc k) (a i) • (derivative K)^[i] f = 0 :=
      (Finset.sum_congr rfl fun i _ ↦ by
        rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) K⸨X⸩]).trans hsum
    exact ((IsFractionRing.injective k[X] (RatFunc k)).ne_iff' (map_zero _)).mpr han
      ((Fintype.linearIndependent_iff.mp (hli.comp _ Fin.val_injective)) _ hsum' (Fin.last n))

/-- A formal power series `f : K⟦X⟧` is D-finite as a Laurent series in `K⸨X⸩` if and only if
it is D-finite as a power series (`PowerSeries.IsDFinite k f`). -/
theorem isDFinite_coe_iff {f : K⟦X⟧} :
    IsDFinite k (f : K⸨X⸩) ↔ PowerSeries.IsDFinite k f := by
  rw [isDFinite_iff_exists_ode, PowerSeries.isDFinite_def]
  refine exists_congr fun n ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  have hmap : ((∑ i : Fin (n + 1), a i • (PowerSeries.derivative)^[i] f : K⟦X⟧) : K⸨X⸩) =
      ∑ i : Fin (n + 1), algebraMap k[X] K⸨X⸩ (a i) * (derivative K)^[i] (f : K⸨X⸩) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Algebra.smul_def, map_mul, coe_iterate_derivative, algebraMap_polynomial_eq_coe]
  rw [← hmap, ← PowerSeries.coe_zero]
  exact HahnSeries.ofPowerSeries_injective.eq_iff

/-- Every rational function in `RatFunc k` embedded into `K⸨X⸩` is D-finite over `k`. -/
@[simp]
theorem isDFinite_ratFunc (r : RatFunc k) :
    IsDFinite k (algebraMap (RatFunc k) K⸨X⸩ r) := by
  refine isDFinite_iff_exists_finite_submodule.mpr
    ⟨Submodule.span (RatFunc k) ({(1 : K⸨X⸩)} : Set K⸨X⸩),
      Module.Finite.span_of_finite _ (Set.finite_singleton _), ?_, fun y hy ↦ ?_⟩
  · rw [show algebraMap (RatFunc k) K⸨X⸩ r = r • (1 : K⸨X⸩) by rw [Algebra.smul_def, mul_one]]
    exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  · obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨q', hq'⟩ := exists_derivative_ratFunc_smul (K := K) q (1 : K⸨X⸩)
    rw [hq', derivative_one_eq_zero, smul_zero, add_zero]
    exact Submodule.smul_mem _ q' (Submodule.subset_span rfl)

/-- The zero Laurent series is D-finite. -/
@[simp]
theorem isDFinite_zero : IsDFinite k (0 : K⸨X⸩) := by
  simpa using isDFinite_ratFunc (k := k) (K := K) 0

/-- The constant Laurent series `1` is D-finite. -/
@[simp]
theorem isDFinite_one : IsDFinite k (1 : K⸨X⸩) := by
  simpa using isDFinite_ratFunc (k := k) (K := K) 1

/-- Every polynomial over `K` viewed in `K⸨X⸩` is D-finite over `k`. -/
@[simp]
theorem isDFinite_polynomial (p : K[X]) : IsDFinite k ((p : K⟦X⟧) : K⸨X⸩) :=
  isDFinite_coe_iff.mpr (PowerSeries.isDFinite_polynomial k p)

/-- Every monomial `single m c = c X^m` (for `m : ℤ`, `c : K`) is D-finite over `k`. -/
@[simp]
theorem isDFinite_single (m : ℤ) (c : K) : IsDFinite k (single m c : K⸨X⸩) := by
  refine isDFinite_iff_exists_finite_submodule.mpr
    ⟨Submodule.span (RatFunc k) ({HahnSeries.C c} : Set K⸨X⸩),
      Module.Finite.span_of_finite _ (Set.finite_singleton _), ?_, fun y hy ↦ ?_⟩
  · have hX : (single (1 : ℤ) (1 : K) : K⸨X⸩) = algebraMap (RatFunc k) K⸨X⸩ RatFunc.X := by
      rw [← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) K⸨X⸩,
        algebraMap_polynomial_eq_coe, PowerSeries.algebraMap_apply', Polynomial.coe_X,
        PowerSeries.map_X, PowerSeries.coe_X]
    rw [show (single m c : K⸨X⸩) = (RatFunc.X ^ m : RatFunc k) • HahnSeries.C c by
      rw [Algebra.smul_def, map_zpow₀, ← hX, ← RatFunc.single_zpow m, C_apply, single_mul_single,
        add_zero, one_mul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨q', hq'⟩ := exists_derivative_ratFunc_smul (K := K) q (HahnSeries.C c)
    have hc0 : derivative K (HahnSeries.C c : K⸨X⸩) = 0 := by
      rw [← PowerSeries.coe_C, ← PowerSeries.coe_derivative, PowerSeries.derivative_C,
        PowerSeries.coe_zero]
    rw [hq', hc0, smul_zero, add_zero]
    exact Submodule.smul_mem _ q' (Submodule.subset_span rfl)

namespace IsDFinite

variable {f g : K⸨X⸩}

/-- The derivative of a D-finite Laurent series is D-finite. -/
protected theorem derivative (hf : IsDFinite k f) : IsDFinite k (derivative K f) := by
  obtain ⟨M, hM, hfM, hD⟩ := isDFinite_iff_exists_finite_submodule.mp hf
  exact isDFinite_iff_exists_finite_submodule.mpr ⟨M, hM, hD f hfM, hD⟩

/-- Iterated derivatives of a D-finite Laurent series are D-finite. -/
protected theorem iterate_derivative (hf : IsDFinite k f) (m : ℕ) :
    IsDFinite k ((derivative K)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.derivative

/-- The sum of two D-finite Laurent series is D-finite. -/
protected theorem add (hf : IsDFinite k f) (hg : IsDFinite k g) : IsDFinite k (f + g) := by
  obtain ⟨M, hM, hfM, hDM⟩ := isDFinite_iff_exists_finite_submodule.mp hf
  obtain ⟨N, hN, hgN, hDN⟩ := isDFinite_iff_exists_finite_submodule.mp hg
  refine isDFinite_iff_exists_finite_submodule.mpr ⟨M ⊔ N, ?_,
    Submodule.add_mem _ (Submodule.mem_sup_left hfM) (Submodule.mem_sup_right hgN),
    fun _ hz ↦ ?_⟩
  · exact Module.Finite.of_surjective
      ((LinearMap.coprod M.subtype N.subtype).codRestrict (M ⊔ N) fun ⟨x, y⟩ ↦
        Submodule.add_mem _ (Submodule.mem_sup_left x.2) (Submodule.mem_sup_right y.2))
      fun ⟨_, hz⟩ ↦ by
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz; exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hDM x hx))
      (Submodule.mem_sup_right (hDN y hy))

/-- The negation of a D-finite Laurent series is D-finite. -/
protected theorem neg (hf : IsDFinite k f) : IsDFinite k (-f) := by
  obtain ⟨M, hM, hfM, hDM⟩ := isDFinite_iff_exists_finite_submodule.mp hf
  exact isDFinite_iff_exists_finite_submodule.mpr ⟨M, hM, M.neg_mem hfM, hDM⟩

/-- The difference of two D-finite Laurent series is D-finite. -/
protected theorem sub (hf : IsDFinite k f) (hg : IsDFinite k g) : IsDFinite k (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Multiplying a D-finite Laurent series by a rational function over `k` is D-finite. -/
protected theorem smul (r : RatFunc k) (hf : IsDFinite k f) : IsDFinite k (r • f) := by
  obtain ⟨M, hM, hfM, hDM⟩ := isDFinite_iff_exists_finite_submodule.mp hf
  exact isDFinite_iff_exists_finite_submodule.mpr ⟨M, hM, M.smul_mem r hfM, hDM⟩

/-- The product of two D-finite Laurent series is D-finite. -/
protected theorem mul (hf : IsDFinite k f) (hg : IsDFinite k g) : IsDFinite k (f * g) := by
  classical
  obtain ⟨M, hM, hfM, hDM⟩ := isDFinite_iff_exists_finite_submodule.mp hf
  obtain ⟨N, hN, hgN, hDN⟩ := isDFinite_iff_exists_finite_submodule.mp hg
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hM
  obtain ⟨t, ht⟩ := Module.Finite.iff_fg.mp hN
  have hMN : (M * N : Submodule (RatFunc k) K⸨X⸩) =
      Submodule.span (RatFunc k) (Finset.image₂ (· * ·) s t : Set K⸨X⸩) := by
    rw [← hs, ← ht, Submodule.span_mul_span, Finset.coe_image₂]; rfl
  refine isDFinite_iff_exists_finite_submodule.mpr ⟨M * N, ?_, Submodule.mul_mem_mul hfM hgN,
    fun z hz ↦ Submodule.mul_induction_on hz (fun x hx y hy ↦ ?_) (fun _ _ hx hy ↦ ?_)⟩
  · rw [hMN]; exact Module.Finite.span_of_finite _ (Finset.finite_toSet _)
  · rw [derivative_mul]
    exact Submodule.add_mem _ (Submodule.mul_mem_mul (hDM x hx) hy)
      (Submodule.mul_mem_mul hx (hDN y hy))
  · rw [map_add]; exact Submodule.add_mem _ hx hy

/-- Multiplying a D-finite Laurent series by an embedded rational function over `k` is D-finite. -/
protected theorem ratFunc_mul (r : RatFunc k) (hf : IsDFinite k f) :
    IsDFinite k (algebraMap (RatFunc k) K⸨X⸩ r * f) := (isDFinite_ratFunc r).mul hf

/-- Multiplying a D-finite Laurent series by a monomial `c X^m` is D-finite. -/
protected theorem single_mul (m : ℤ) (c : K) (hf : IsDFinite k f) :
    IsDFinite k (single m c * f) := (isDFinite_single m c).mul hf

/-- D-finiteness over `k` implies D-finiteness over any intermediate field `k'` with
`k → k' → K`. -/
theorem tower_top {k' : Type*} [Field k'] [Algebra k k'] [Algebra k' K]
    [IsScalarTower k k' K] (hf : IsDFinite k f) : IsDFinite k' f := by
  obtain ⟨n, a, han, hsum⟩ := isDFinite_iff_exists_ode.mp hf
  refine isDFinite_iff_exists_ode.mpr ⟨n, fun i ↦ (a i).map (algebraMap k k'),
    (Polynomial.map_ne_zero_iff (algebraMap k k').injective).mpr han,
    (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum⟩
  congr 1
  rw [algebraMap_polynomial_eq_coe, algebraMap_polynomial_eq_coe,
    PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply',
    ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq k k' K]

end IsDFinite

/-- In characteristic `p > 0`, the `p`-th formal derivative of every Laurent series vanishes. -/
theorem iterate_derivative_eq_zero_of_charP {R : Type*} [Ring R] {p : ℕ} [CharP R p]
    (hp : p ≠ 0) (f : R⸨X⸩) : (derivative R)^[p] f = 0 := by
  rw [derivative_iterate, nsmul_eq_mul]
  have hdvd : p ∣ p.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero hp) le_rfl
  rw [show (p.factorial : R⸨X⸩) = 0 by
    rw [← map_natCast (HahnSeries.C : R →+* R⸨X⸩),
      (CharP.cast_eq_zero_iff R p p.factorial).mpr hdvd, map_zero], zero_mul]

/-- In positive characteristic `p > 0`, every Laurent series is D-finite over any subfield `k`. -/
theorem isDFinite_of_charP {p : ℕ} [CharP K p] (hp : p ≠ 0) (f : K⸨X⸩) : IsDFinite k f := by
  classical
  refine isDFinite_iff_exists_ode.mpr ⟨p, Pi.single (Fin.last p) 1, by simp, ?_⟩
  rw [Fintype.sum_eq_single (Fin.last p) fun i hi ↦ by simp [hi], Pi.single_eq_same,
    map_one, one_mul, Fin.val_last, iterate_derivative_eq_zero_of_charP hp f]

end DFinite

/-! ### Part 3: Stanley's theorem (`Algebraic → D-finite`) for Laurent series -/

section Stanley

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private theorem charZero_ratFunc_of_charZero [CharZero K] : CharZero (RatFunc k) :=
  charZero_of_inj_zero fun n hn ↦ by
    have h1 : RatFunc.C (n : k) = 0 := by simpa [RatFunc.algebraMap_eq_C] using hn
    have hk : (n : k) = 0 := RatFunc.C_injective (h1.trans (map_zero _).symm)
    exact Nat.cast_eq_zero.mp (by rw [← map_natCast (algebraMap k K), hk, map_zero] : (n : K) = 0)

private theorem exists_derivative_aeval_sub (P : (RatFunc k)[X]) (x : K⸨X⸩) :
    ∃ r ∈ Algebra.adjoin (RatFunc k) ({x} : Set K⸨X⸩),
      derivative K (Polynomial.aeval x P) =
        r + Polynomial.aeval x P.derivative * derivative K x := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    obtain ⟨rP, hrP, hP⟩ := ihP; obtain ⟨rQ, hrQ, hQ⟩ := ihQ
    exact ⟨rP + rQ, Subalgebra.add_mem _ hrP hrQ, by simp only [map_add, add_mul, hP, hQ]; ring⟩
  | monomial n c =>
    obtain ⟨c', hc'⟩ := exists_derivative_algebraMap_ratFunc (K := K) c
    have hdxpow : ∀ m : ℕ, derivative K (x ^ m) = (m : K⸨X⸩) * x ^ (m - 1) * derivative K x := by
      intro m; induction m with
      | zero => rw [pow_zero, derivative_one_eq_zero]; simp
      | succ m ih =>
        rw [pow_succ, derivative_mul, ih]
        cases m with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel, Nat.cast_succ]; rw [pow_succ]; ring
    refine ⟨algebraMap (RatFunc k) K⸨X⸩ c' * x ^ n,
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c')
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) n), ?_⟩
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, derivative_mul, hc',
      hdxpow]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel, map_mul, map_natCast]; ring

/-- In characteristic zero, if `f : K⸨X⸩` is algebraic over `RatFunc k`, then the simple field
extension `k(X)(f) ⊆ K⸨X⸩` is closed under formal differentiation `LaurentSeries.derivative K`. -/
theorem derivative_mem_adjoin_of_isAlgebraic [CharZero K] {f : K⸨X⸩}
    (hf : IsAlgebraic (RatFunc k) f) :
    ∀ y ∈ IntermediateField.adjoin (RatFunc k) ({f} : Set K⸨X⸩),
      derivative K y ∈ IntermediateField.adjoin (RatFunc k) ({f} : Set K⸨X⸩) := by
  set E := IntermediateField.adjoin (RatFunc k) ({f} : Set K⸨X⸩)
  have hint : IsIntegral (RatFunc k) f := isAlgebraic_iff_isIntegral.mp hf
  have : CharZero (RatFunc k) := charZero_ratFunc_of_charZero (K := K)
  have hp_deriv_ne : (minpoly (RatFunc k) f).derivative ≠ 0 :=
    Polynomial.derivative_ne_zero.mpr (minpoly.natDegree_pos hint).ne'
  have hderiv_val_ne : Polynomial.aeval f (minpoly (RatFunc k) f).derivative ≠ 0 := fun h0 ↦ by
    have hlt := Polynomial.natDegree_derivative_lt (minpoly.natDegree_pos hint).ne'
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd (RatFunc k) f h0) hp_deriv_ne
    omega
  have hsub_le : Algebra.adjoin (RatFunc k) ({f} : Set K⸨X⸩) ≤ E.toSubalgebra :=
    Algebra.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (RatFunc k) {f})
  have hdf_mem : derivative K f ∈ E := by
    obtain ⟨r, hr, hchain⟩ := exists_derivative_aeval_sub (minpoly (RatFunc k) f) f
    rw [minpoly.aeval, map_zero] at hchain
    have h1 : Polynomial.aeval f (minpoly (RatFunc k) f).derivative * derivative K f = -r :=
      eq_neg_of_add_eq_zero_right hchain.symm
    rw [show derivative K f = -(Polynomial.aeval f (minpoly (RatFunc k) f).derivative)⁻¹ * r by
      rw [← inv_mul_cancel_left₀ hderiv_val_ne (derivative K f), h1]; ring]
    exact E.mul_mem
      (E.neg_mem (E.inv_mem (hsub_le (Polynomial.aeval_mem_adjoin_singleton (RatFunc k) f))))
      (hsub_le hr)
  intro y hy
  have hy' : y ∈ Algebra.adjoin (RatFunc k) ({f} : Set K⸨X⸩) :=
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hf ▸ hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hdf_mem
  | algebraMap r =>
    obtain ⟨r', hr'⟩ := exists_derivative_algebraMap_ratFunc (K := K) r
    rw [hr']; exact E.algebraMap_mem r'
  | add _ _ _ _ hx hz => rw [map_add]; exact E.add_mem hx hz
  | mul _ _ hx' hz' hx hz =>
    rw [derivative_mul]
    exact E.add_mem (E.mul_mem hx (hsub_le hz')) (E.mul_mem (hsub_le hx') hz)

/-- In characteristic zero, the formal derivative of an algebraic Laurent series is algebraic
over `RatFunc k`. -/
theorem isAlgebraic_derivative_of_isAlgebraic [CharZero K] {f : K⸨X⸩}
    (hf : IsAlgebraic (RatFunc k) f) : IsAlgebraic (RatFunc k) (derivative K f) := by
  have hfin : Module.Finite (RatFunc k) (IntermediateField.adjoin (RatFunc k) ({f} : Set K⸨X⸩)) :=
    IntermediateField.finiteDimensional_adjoin fun _ hx ↦
      (Set.mem_singleton_iff.mp hx) ▸ isAlgebraic_iff_isIntegral.mp hf
  have hmem := derivative_mem_adjoin_of_isAlgebraic hf f
    (IntermediateField.mem_adjoin_simple_self _ f)
  exact (Algebra.IsAlgebraic.isAlgebraic
    (⟨derivative K f, hmem⟩ : IntermediateField.adjoin (RatFunc k) ({f} : Set K⸨X⸩))).algHom
    (IntermediateField.val _)

/-- **Stanley's theorem for Laurent series.** Over any field extension `k → K` (in any
characteristic), every Laurent series algebraic over `RatFunc k` is D-finite over `k`. -/
theorem isDFinite_of_isAlgebraic {f : K⸨X⸩} (hf : IsAlgebraic (RatFunc k) f) : IsDFinite k f := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · have : CharP K (ringChar K) := ringChar.charP K
    exact isDFinite_of_charP hp.ne_zero f
  · have : CharP K 0 := h0 ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    set E := IntermediateField.adjoin (RatFunc k) ({f} : Set K⸨X⸩)
    have hfin : Module.Finite (RatFunc k) E :=
      IntermediateField.finiteDimensional_adjoin fun _ hx ↦
        (Set.mem_singleton_iff.mp hx) ▸ isAlgebraic_iff_isIntegral.mp hf
    exact isDFinite_iff_exists_finite_submodule.mpr
      ⟨E.toSubmodule, hfin, IntermediateField.mem_adjoin_simple_self _ f,
        derivative_mem_adjoin_of_isAlgebraic hf⟩

end Stanley

end LaurentSeries

/-! ### Part 4: Stanley's theorem, algebraic closure, and logarithmic derivatives on `K⟦X⟧` -/

namespace PowerSeries

section StanleyPowerSeries

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private noncomputable def ofPowerSeriesAlgHom : K⟦X⟧ →ₐ[k[X]] K⸨X⸩ where
  toRingHom := HahnSeries.ofPowerSeries ℤ K
  commutes' _ := rfl

private theorem charZero_of_algebra_rat [Algebra ℚ K] : CharZero K :=
  charZero_of_inj_zero fun n hn ↦ by
    have hq : algebraMap ℚ K (n : ℚ) = 0 := by simpa using hn
    exact Nat.cast_eq_zero.mp ((algebraMap ℚ K).injective (hq.trans (map_zero _).symm))

/-- A power series `f : K⟦X⟧` is algebraic over `k[X]` if and only if its image in `K⸨X⸩` is
algebraic over the rational function field `RatFunc k`. -/
theorem isAlgebraic_coe_iff {f : K⟦X⟧} :
    IsAlgebraic (RatFunc k) (f : K⸨X⸩) ↔ IsAlgebraic k[X] f := by
  rw [← IsFractionRing.isAlgebraic_iff k[X] (RatFunc k) K⸨X⸩]
  exact isAlgebraic_algHom_iff (ofPowerSeriesAlgHom (k := k) (K := K))
    HahnSeries.ofPowerSeries_injective

/-- **Stanley's theorem (`Algebraic → D-finite`).** Over any field extension `k → K` (in any
characteristic), every formal power series algebraic over `k[X]` is D-finite over `k`. -/
theorem isDFinite_of_isAlgebraic {f : K⟦X⟧} (hf : IsAlgebraic k[X] f) : IsDFinite k f :=
  LaurentSeries.isDFinite_coe_iff.mp
    (LaurentSeries.isDFinite_of_isAlgebraic (isAlgebraic_coe_iff.mpr hf))

/-- The sum of two power series algebraic over `k[X]` is algebraic over `k[X]`. -/
theorem isAlgebraic_add_of_isAlgebraic {f g : K⟦X⟧}
    (hf : IsAlgebraic k[X] f) (hg : IsAlgebraic k[X] g) : IsAlgebraic k[X] (f + g) := by
  rw [← isAlgebraic_coe_iff, coe_add]
  exact (isAlgebraic_coe_iff.mpr hf).add (isAlgebraic_coe_iff.mpr hg)

/-- The product of two power series algebraic over `k[X]` is algebraic over `k[X]`. -/
theorem isAlgebraic_mul_of_isAlgebraic {f g : K⟦X⟧}
    (hf : IsAlgebraic k[X] f) (hg : IsAlgebraic k[X] g) : IsAlgebraic k[X] (f * g) := by
  rw [← isAlgebraic_coe_iff, coe_mul]
  exact (isAlgebraic_coe_iff.mpr hf).mul (isAlgebraic_coe_iff.mpr hg)

/-- The multiplicative inverse of an algebraic unit power series is algebraic over `k[X]`. -/
theorem isAlgebraic_inv_of_isAlgebraic {f : K⟦X⟧} (hf : IsAlgebraic k[X] f)
    (h0 : constantCoeff f ≠ 0) : IsAlgebraic k[X] f⁻¹ := by
  rw [← isAlgebraic_coe_iff]
  have hmul : (f : K⸨X⸩) * ((f⁻¹ : K⟦X⟧) : K⸨X⸩) = 1 := by
    rw [← coe_mul, PowerSeries.mul_inv_cancel f h0, coe_one]
  rw [eq_inv_of_mul_eq_one_right hmul]
  exact (isAlgebraic_coe_iff.mpr hf).inv

/-- In characteristic zero, the formal derivative of an algebraic power series is algebraic over
`k[X]`. -/
theorem isAlgebraic_derivative_of_isAlgebraic [CharZero K] {f : K⟦X⟧}
    (hf : IsAlgebraic k[X] f) : IsAlgebraic k[X] (d⁄dX f) := by
  rw [← isAlgebraic_coe_iff, coe_derivative]
  exact LaurentSeries.isAlgebraic_derivative_of_isAlgebraic (isAlgebraic_coe_iff.mpr hf)

/-- In characteristic zero, if `f` is algebraic over `k[X]` with nonzero constant coefficient,
then `f' * f⁻¹` is algebraic over `k[X]`. -/
theorem isAlgebraic_derivative_mul_inv_of_isAlgebraic [CharZero K] {f : K⟦X⟧}
    (hf : IsAlgebraic k[X] f) (h0 : constantCoeff f ≠ 0) :
    IsAlgebraic k[X] (d⁄dX f * f⁻¹) :=
  isAlgebraic_mul_of_isAlgebraic (isAlgebraic_derivative_of_isAlgebraic hf)
    (isAlgebraic_inv_of_isAlgebraic hf h0)

/-- In characteristic zero, if `f` is algebraic over `k[X]` with nonzero constant coefficient,
then `f' * f⁻¹` is D-finite over `k`. -/
theorem isDFinite_derivative_mul_inv_of_isAlgebraic [CharZero K] {f : K⟦X⟧}
    (hf : IsAlgebraic k[X] f) (h0 : constantCoeff f ≠ 0) :
    IsDFinite k (d⁄dX f * f⁻¹) :=
  isDFinite_of_isAlgebraic (isAlgebraic_derivative_mul_inv_of_isAlgebraic hf h0)

/-- In characteristic zero, if `f` is algebraic over `k[X]` with nonzero constant coefficient,
then `X * f' * f⁻¹` is algebraic over `k[X]`. -/
theorem isAlgebraic_X_mul_derivative_mul_inv_of_isAlgebraic [CharZero K] {f : K⟦X⟧}
    (hf : IsAlgebraic k[X] f) (h0 : constantCoeff f ≠ 0) :
    IsAlgebraic k[X] (X * d⁄dX f * f⁻¹) := by
  have hX : IsAlgebraic k[X] (X : K⟦X⟧) := by
    rw [show (X : K⟦X⟧) = algebraMap k[X] K⟦X⟧ Polynomial.X by
      rw [algebraMap_apply', Polynomial.coe_X, map_X]]
    exact isAlgebraic_algebraMap Polynomial.X
  rw [mul_assoc]
  exact isAlgebraic_mul_of_isAlgebraic hX (isAlgebraic_derivative_mul_inv_of_isAlgebraic hf h0)

/-- In characteristic zero, if `f` is algebraic over `k[X]` with nonzero constant coefficient,
then `X * f' * f⁻¹` is D-finite over `k`. -/
theorem isDFinite_X_mul_derivative_mul_inv_of_isAlgebraic [CharZero K] {f : K⟦X⟧}
    (hf : IsAlgebraic k[X] f) (h0 : constantCoeff f ≠ 0) :
    IsDFinite k (X * d⁄dX f * f⁻¹) :=
  isDFinite_of_isAlgebraic (isAlgebraic_X_mul_derivative_mul_inv_of_isAlgebraic hf h0)

/-- For an algebraic power series `f` with constant coefficient `1` over a `ℚ`-algebra field `K`,
the formal logarithmic derivative `PowerSeries.logDeriv f` is algebraic over `k[X]`. -/
theorem isAlgebraic_logDeriv_of_isAlgebraic [Algebra ℚ K] {f : K⟦X⟧}
    (hf : IsAlgebraic k[X] f) (h1 : constantCoeff f = 1) : IsAlgebraic k[X] (logDeriv f) := by
  have : CharZero K := charZero_of_algebra_rat
  rw [logDeriv_eq_derivative_mul_inv f h1]
  exact isAlgebraic_derivative_mul_inv_of_isAlgebraic hf (by simp [h1])

/-- For an algebraic power series `f` with constant coefficient `1` over a `ℚ`-algebra field `K`,
the formal logarithmic derivative `PowerSeries.logDeriv f` is D-finite over `k`. -/
theorem isDFinite_logDeriv_of_isAlgebraic [Algebra ℚ K] {f : K⟦X⟧}
    (hf : IsAlgebraic k[X] f) (h1 : constantCoeff f = 1) : IsDFinite k (logDeriv f) :=
  isDFinite_of_isAlgebraic (isAlgebraic_logDeriv_of_isAlgebraic hf h1)

/-- For an algebraic power series `f` with constant coefficient `1` over a `ℚ`-algebra field `K`,
`X * PowerSeries.logDeriv f` is algebraic over `k[X]`. -/
theorem isAlgebraic_X_mul_logDeriv_of_isAlgebraic [Algebra ℚ K] {f : K⟦X⟧}
    (hf : IsAlgebraic k[X] f) (h1 : constantCoeff f = 1) : IsAlgebraic k[X] (X * logDeriv f) := by
  have : CharZero K := charZero_of_algebra_rat
  rw [logDeriv_eq_derivative_mul_inv f h1, ← mul_assoc]
  exact isAlgebraic_X_mul_derivative_mul_inv_of_isAlgebraic hf (by simp [h1])

/-- For an algebraic power series `f` with constant coefficient `1` over a `ℚ`-algebra field `K`,
`X * PowerSeries.logDeriv f` is D-finite over `k`. -/
theorem isDFinite_X_mul_logDeriv_of_isAlgebraic [Algebra ℚ K] {f : K⟦X⟧}
    (hf : IsAlgebraic k[X] f) (h1 : constantCoeff f = 1) : IsDFinite k (X * logDeriv f) :=
  isDFinite_of_isAlgebraic (isAlgebraic_X_mul_logDeriv_of_isAlgebraic hf h1)

end StanleyPowerSeries

/-! ### Part 5: Rescaling permanence for D-finite power series -/

section Rescale

/-- Iterated formal differentiation intertwines rescaling: `(f(c X))⁽ᵐ⁾ = cᵐ • f⁽ᵐ⁾(c X)`. -/
theorem iterate_derivative_rescale {R : Type*} [CommSemiring R] (c : R) (f : R⟦X⟧) (m : ℕ) :
    (d⁄dX)^[m] (rescale c f) = c ^ m • rescale c ((d⁄dX)^[m] f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Derivation.map_smul, derivative_rescale, ← smul_eq_C_mul, smul_smul, pow_succ]

/-- Rescaling the variable by a scalar `c` from the base field `k` preserves D-finiteness
(including the degenerate case `c = 0`). -/
theorem isDFinite_rescale {k K : Type*} [Field k] [CommRing K] [Algebra k K]
    (c : k) {f : K⟦X⟧} (hf : IsDFinite k f) :
    IsDFinite k (rescale (algebraMap k K c) f) := by
  obtain ⟨r, q, hqr, hrec⟩ := isDFinite_iff_pRecursive.mp hf
  refine isDFinite_iff_pRecursive.mpr
    ⟨r, fun i ↦ Polynomial.C (c ^ (r - (i : ℕ))) * q i, by simpa [Fin.val_last] using hqr,
      fun n ↦ ?_⟩
  have h := congrArg (fun x : K ↦ algebraMap k K c ^ (n + r) * x) (hrec n)
  simp only [mul_zero, Finset.mul_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [Polynomial.eval_mul, Polynomial.eval_C, coeff_rescale, Algebra.smul_def, Algebra.smul_def,
    map_mul, map_pow]
  have hpow : algebraMap k K c ^ (r - (i : ℕ)) * algebraMap k K c ^ (n + (i : ℕ)) =
      algebraMap k K c ^ (n + r) := by
    rw [← pow_add, show r - (i : ℕ) + (n + (i : ℕ)) = n + r by omega]
  calc _ = (algebraMap k K c ^ (r - (i : ℕ)) * algebraMap k K c ^ (n + (i : ℕ))) *
            (algebraMap k K ((q i).eval (n : k)) * coeff (n + (i : ℕ)) f) := by ring
    _ = _ := by rw [hpow]

/-- For a nonzero scalar `c : k`, a power series is D-finite over `k` if and only if its
rescaling `f(c X)` is D-finite over `k`. -/
theorem isDFinite_rescale_iff {k K : Type*} [Field k] [CommRing K] [Algebra k K]
    {c : k} (hc : c ≠ 0) {f : K⟦X⟧} :
    IsDFinite k (rescale (algebraMap k K c) f) ↔ IsDFinite k f := by
  refine ⟨fun h ↦ ?_, isDFinite_rescale c⟩
  have h1 := isDFinite_rescale c⁻¹ h
  rwa [rescale_rescale, ← map_mul, mul_inv_cancel₀ hc, map_one, rescale_one] at h1

end Rescale

/-! ### Part 6: Subfield descent of P-recurrences and D-finiteness -/

section Descent

/-- **Subfield descent for P-recurrences.** Let `ι : E →+* K` be a homomorphism of fields and
suppose `f : K⟦X⟧` is D-finite over `K` with coefficients `coeff n f = ι (c n)` coming from a
sequence `c : ℕ → E`. Then `c` satisfies a nontrivial P-recurrence with polynomial coefficients
over `E` and nonzero leading polynomial `p (Fin.last r) ≠ 0`. -/
theorem IsDFinite.exists_pRecursive_of_ringHom {E K : Type*} [Field E] [Field K]
    (ι : E →+* K) {c : ℕ → E} {f : K⟦X⟧}
    (hf_coeff : ∀ n : ℕ, coeff n f = ι (c n)) (hf : IsDFinite K f) :
    ∃ (r : ℕ) (p : Fin (r + 1) → E[X]), p (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i, (p i).eval (n : E) * c (n + i) = 0 := by
  classical
  obtain ⟨r, q, hqr, hrec⟩ := isDFinite_iff_pRecursive.mp hf
  let _ : Algebra E K := ι.toAlgebra
  let d₀ := (q (Fin.last r)).natDegree
  have hv_ne : (q (Fin.last r)).coeff d₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqr
  let b := Module.Basis.ofVectorSpace E K
  obtain ⟨j, hj⟩ : ∃ j, b.repr ((q (Fin.last r)).coeff d₀) j ≠ 0 := by
    by_contra h; push Not at h
    exact hv_ne (b.repr.injective ((Finsupp.ext h).trans (map_zero _).symm))
  let ψ : K →ₗ[E] E := b.coord j
  let p : Fin (r + 1) → E[X] := fun i ↦
    ∑ d ∈ (q i).support, Polynomial.monomial d (ψ ((q i).coeff d))
  have hp_coeff : ∀ (i : Fin (r + 1)) (d : ℕ), (p i).coeff d = ψ ((q i).coeff d) := fun i d ↦ by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    by_cases hd : d ∈ (q i).support
    · rw [Finset.sum_eq_single d (fun _ _ hkd ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hkd)
        (fun h ↦ absurd hd h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hd, map_zero]
      intro k hk; split_ifs with h
      · exact absurd (h ▸ hk) hd
      · rfl
  have hp_last : p (Fin.last r) ≠ 0 := fun h0 ↦ hj <| by
    have := congrArg (fun g : E[X] ↦ g.coeff d₀) h0; rwa [hp_coeff, Polynomial.coeff_zero] at this
  refine ⟨r, p, hp_last, fun n ↦ ?_⟩
  have hψ_eval : ∀ i : Fin (r + 1), ψ ((q i).eval (n : K)) = (p i).eval (n : E) := fun i ↦ by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
    have hlhs : ∑ d ∈ (q i).support, ψ ((q i).coeff d * (n : K) ^ d) =
        ∑ d ∈ (q i).support, ψ ((q i).coeff d) * (n : E) ^ d :=
      Finset.sum_congr rfl fun d _ ↦ by
        rw [show (q i).coeff d * (n : K) ^ d = ((n : E) ^ d) • (q i).coeff d by
          rw [Algebra.smul_def, mul_comm, map_pow, map_natCast], map_smul, smul_eq_mul, mul_comm]
    rw [hlhs, Polynomial.eval_eq_sum_range' (p := p i) (n := (q i).natDegree + 1)]
    · rw [← Finset.sum_subset (fun d hd ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp d hd)))]
      · exact Finset.sum_congr rfl fun d _ ↦ by rw [hp_coeff]
      · intro d _ hd; rw [hp_coeff, Polynomial.notMem_support_iff.mp hd, map_zero, zero_mul]
    · exact Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ by
        rw [hp_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hd, map_zero])
  have h0 := congrArg ψ (hrec n); rw [map_zero, map_sum] at h0; rw [← h0]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, hf_coeff, show (q i).eval (n : K) * ι (c (n + i)) =
    c (n + i) • (q i).eval (n : K) by rw [Algebra.smul_def, mul_comm]; rfl,
    map_smul, smul_eq_mul, hψ_eval, mul_comm]

/-- **Subfield descent for D-finiteness.** Under any field homomorphism `ι : E →+* K`, a power
series `f : E⟦X⟧` is D-finite over `E` if and only if its coefficientwise image `f.map ι` is
D-finite over `K`. -/
theorem isDFinite_map_iff {E K : Type*} [Field E] [Field K] (ι : E →+* K) (f : E⟦X⟧) :
    IsDFinite K (map ι f) ↔ IsDFinite E f := by
  constructor
  · intro hf
    obtain ⟨r, p, hpr, hrec⟩ := hf.exists_pRecursive_of_ringHom ι (fun n ↦ coeff_map ι n f)
    exact isDFinite_iff_pRecursive.mpr ⟨r, p, hpr, fun n ↦ by
      simpa only [smul_eq_mul] using hrec n⟩
  · intro hf
    obtain ⟨r, p, hpr, hrec⟩ := isDFinite_iff_pRecursive.mp hf
    refine isDFinite_iff_pRecursive.mpr ⟨r, fun i ↦ (p i).map ι,
      (Polynomial.map_ne_zero_iff ι.injective).mpr hpr, fun n ↦ ?_⟩
    have h := congrArg ι (hrec n); rw [map_zero, map_sum] at h; rw [← h]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_eq_mul, smul_eq_mul, coeff_map, map_mul, ← map_natCast ι n,
        ← Polynomial.eval_map_apply]

end Descent

/-! ### Part 7: Explicit positive and negative witnesses -/

section Witnesses

/-- The rational square root power series `(1 + 4 X)^(1/2) ∈ ℚ⟦X⟧`, obtained by mapping
`TauCeti.sqrtOneAddFour : ℤ⟦X⟧` along `Int.castRingHom ℚ`. -/
noncomputable def sqrtOneAddFourQ : ℚ⟦X⟧ :=
  map (Int.castRingHom ℚ) TauCeti.sqrtOneAddFour

/-- Unfolding lemma for `PowerSeries.sqrtOneAddFourQ`. -/
theorem sqrtOneAddFourQ_def :
    sqrtOneAddFourQ = map (Int.castRingHom ℚ) TauCeti.sqrtOneAddFour := rfl

/-- Constant coefficient of `sqrtOneAddFourQ` is `1`. -/
@[simp]
theorem constantCoeff_sqrtOneAddFourQ : constantCoeff sqrtOneAddFourQ = 1 := by
  rw [sqrtOneAddFourQ_def, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, TauCeti.constantCoeff_sqrtOneAddFour, map_one]

/-- `sqrtOneAddFourQ` satisfies `f² = 1 + 4 X` over `ℚ`. -/
theorem sqrtOneAddFourQ_sq : sqrtOneAddFourQ ^ 2 = 1 + 4 * X := by
  rw [sqrtOneAddFourQ_def, ← map_pow, TauCeti.sqrtOneAddFour_sq, map_add, map_one, map_mul,
    map_ofNat, map_X]

/-- `sqrtOneAddFourQ` is algebraic over `ℚ[X]` (annihilated by `Y² - (1 + 4 X)`). -/
theorem isAlgebraic_sqrtOneAddFourQ : IsAlgebraic ℚ[X] sqrtOneAddFourQ := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (1 + 4 * Polynomial.X), fun h0 ↦ ?_, ?_⟩
  · have h2 := congrArg (fun p : (ℚ[X])[X] ↦ p.coeff 2) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_C,
      OfNat.ofNat_ne_zero, ite_false, sub_zero, Polynomial.coeff_zero] at h2
    exact one_ne_zero h2
  · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sqrtOneAddFourQ_sq,
      map_add, map_one, map_mul, map_ofNat]
    rw [show algebraMap ℚ[X] ℚ⟦X⟧ Polynomial.X = X by
      rw [algebraMap_apply', Polynomial.coe_X, map_X], sub_self]

/-- Positive witness: `sqrtOneAddFourQ` is D-finite over `ℚ` by Stanley's theorem. -/
theorem isDFinite_sqrtOneAddFourQ : IsDFinite ℚ sqrtOneAddFourQ :=
  isDFinite_of_isAlgebraic isAlgebraic_sqrtOneAddFourQ

/-- Positive witness: `logDeriv sqrtOneAddFourQ` is D-finite over `ℚ`. -/
theorem isDFinite_logDeriv_sqrtOneAddFourQ : IsDFinite ℚ (logDeriv sqrtOneAddFourQ) :=
  isDFinite_logDeriv_of_isAlgebraic isAlgebraic_sqrtOneAddFourQ constantCoeff_sqrtOneAddFourQ

/-- Positive witness: `X * logDeriv sqrtOneAddFourQ` is D-finite over `ℚ`. -/
theorem isDFinite_X_mul_logDeriv_sqrtOneAddFourQ : IsDFinite ℚ (X * logDeriv sqrtOneAddFourQ) :=
  isDFinite_X_mul_logDeriv_of_isAlgebraic isAlgebraic_sqrtOneAddFourQ constantCoeff_sqrtOneAddFourQ

/-- The super-exponential formal power series `∑_{n ≥ 0} 2^(n²) Xⁿ ∈ ℚ⟦X⟧`, which fails to be
D-finite over `ℚ` (and over every field extension of `ℚ`). -/
def superExpSeries : ℚ⟦X⟧ := mk fun n ↦ (2 : ℚ) ^ (n ^ 2)

/-- Unfolding lemma for `PowerSeries.superExpSeries`. -/
theorem superExpSeries_def : superExpSeries = mk fun n ↦ (2 : ℚ) ^ (n ^ 2) := rfl

/-- Coefficient formula for `superExpSeries`. -/
@[simp]
theorem coeff_superExpSeries (n : ℕ) : coeff n superExpSeries = (2 : ℚ) ^ (n ^ 2) :=
  coeff_mk n _

private theorem abs_sum_range_eval_le (p : ℚ[X]) {k d n : ℕ} (hkd : k ≤ d) (hn : 1 ≤ n) :
    |∑ j ∈ Finset.range (k + 1), p.coeff j * (n : ℚ) ^ j| ≤
      (∑ j ∈ Finset.range (k + 1), |p.coeff j|) * (n : ℚ) ^ d := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun j hj ↦ ?_).trans (Finset.sum_mul _ _ _).symm.le
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℚ) ≤ n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn)
    (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hkd)) (abs_nonneg _)

private theorem exists_abs_eval_nat_ge {p : ℚ[X]} (hp : p ≠ 0) :
    ∃ (c : ℚ) (N₀ : ℕ), 0 < c ∧ ∀ n : ℕ, N₀ ≤ n → c ≤ |p.eval (n : ℚ)| := by
  have ha : 0 < |p.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  cases hd : p.natDegree with
  | zero =>
    refine ⟨|p.leadingCoeff|, 0, ha, fun n _ ↦ ?_⟩
    rw [Polynomial.leadingCoeff, hd]
    conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C]
  | succ m =>
    let S : ℚ := ∑ j ∈ Finset.range (m + 1), |p.coeff j|
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * S / |p.leadingCoeff|)
    refine ⟨|p.leadingCoeff| / 2, max 1 N₀, half_pos ha, fun n hn ↦ ?_⟩
    have hn1_nat : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
    have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn1_nat
    have h2S : 2 * S ≤ |p.leadingCoeff| * (n : ℚ) := by
      have hnN : 2 * S / |p.leadingCoeff| < (n : ℚ) :=
        lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_right 1 N₀) hn)
      have := (div_lt_iff₀ ha).mp hnN
      linarith
    have heval : p.eval (n : ℚ) = p.leadingCoeff * (n : ℚ) ^ (m + 1) +
        ∑ j ∈ Finset.range (m + 1), p.coeff j * (n : ℚ) ^ j := by
      rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ, add_comm,
        Polynomial.leadingCoeff, hd]
    have hrem := abs_sum_range_eval_le p (k := m) (d := m) le_rfl hn1_nat
    have hlead : |p.leadingCoeff * (n : ℚ) ^ (m + 1)| =
        |p.leadingCoeff| * (n : ℚ) * (n : ℚ) ^ m := by
      rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℚ) ≤ n), pow_succ']; ring
    have htri : |p.leadingCoeff * (n : ℚ) ^ (m + 1)| -
        |∑ j ∈ Finset.range (m + 1), p.coeff j * (n : ℚ) ^ j| ≤ |p.eval (n : ℚ)| := by
      rw [heval]
      simpa only [sub_neg_eq_add, abs_neg] using
        abs_sub_abs_le_abs_sub (p.leadingCoeff * (n : ℚ) ^ (m + 1))
          (-(∑ j ∈ Finset.range (m + 1), p.coeff j * (n : ℚ) ^ j))
    have h1 : |p.leadingCoeff| / 2 ≤ |p.leadingCoeff| * (n : ℚ) - S := by nlinarith
    have h2 : |p.leadingCoeff| / 2 * (n : ℚ) ^ m ≤
        (|p.leadingCoeff| * (n : ℚ) - S) * (n : ℚ) ^ m :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : |p.leadingCoeff| / 2 ≤ |p.leadingCoeff| / 2 * (n : ℚ) ^ m :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn1)
    linarith

private theorem exists_pow_two_gt_linear (K : ℕ) :
    ∃ t : ℕ, K < t ∧ K * t + K < 2 ^ t := by
  refine ⟨2 * (2 * K + 3), by omega, ?_⟩
  set m : ℕ := 2 * K + 3
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  have hsq : m * m < 2 ^ (2 * m) := by rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' hm hm
  exact lt_trans (by have : m = 2 * K + 3 := rfl; nlinarith) hsq

/-- Negative witness: `superExpSeries = ∑ 2^(n²) Xⁿ` is not D-finite over `ℚ`. -/
theorem not_isDFinite_superExpSeries : ¬ IsDFinite ℚ superExpSeries := by
  intro hf
  obtain ⟨r, q, hqr, hrec⟩ := isDFinite_iff_pRecursive.mp hf
  obtain ⟨c, N₀, hc_pos, hlow⟩ := exists_abs_eval_nat_ge hqr
  let D : ℕ := Finset.univ.sup fun i : Fin r ↦ (q i.castSucc).natDegree
  let M : ℚ := ∑ i : Fin r, ∑ j ∈ Finset.range ((q i.castSucc).natDegree + 1),
    |(q i.castSucc).coeff j|
  obtain ⟨B, hB⟩ := exists_nat_ge (M / c)
  let K : ℕ := max (max D B) N₀
  obtain ⟨t, hKt, ht_lt⟩ := exists_pow_two_gt_linear K
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n = 2 ^ t := ⟨2 ^ t, rfl⟩
  have hn_pos : 1 ≤ n := hn_eq ▸ Nat.one_le_two_pow
  have hN₀_le : N₀ ≤ n :=
    le_trans (le_max_right _ _) (le_trans hKt.le (hn_eq ▸ Nat.lt_two_pow_self.le))
  have hrel := hrec n
  rw [Fin.sum_univ_castSucc] at hrel
  simp only [smul_eq_mul, coeff_superExpSeries, Fin.val_last, Fin.val_castSucc] at hrel
  have h1 : |(q (Fin.last r)).eval (n : ℚ)| * (2 : ℚ) ^ ((n + r) ^ 2) ≤
      ∑ i : Fin r, |(q i.castSucc).eval (n : ℚ)| * (2 : ℚ) ^ ((n + (i : ℕ)) ^ 2) := by
    have habs := congrArg abs (eq_neg_of_add_eq_zero_right hrel)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ ((n + r) ^ 2)), abs_neg] at habs
    rw [habs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ ((n + (i : ℕ)) ^ 2))]
  have h2 : (∑ i : Fin r, |(q i.castSucc).eval (n : ℚ)| * (2 : ℚ) ^ ((n + (i : ℕ)) ^ 2)) *
      (2 : ℚ) ^ n ≤ (∑ i : Fin r, |(q i.castSucc).eval (n : ℚ)|) * (2 : ℚ) ^ ((n + r) ^ 2) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by have := i.isLt; nlinarith)) (abs_nonneg _)
  have hcancel : |(q (Fin.last r)).eval (n : ℚ)| * (2 : ℚ) ^ n ≤
      ∑ i : Fin r, |(q i.castSucc).eval (n : ℚ)| :=
    le_of_mul_le_mul_right (calc
      _ = (|(q (Fin.last r)).eval (n : ℚ)| * (2 : ℚ) ^ ((n + r) ^ 2)) * (2 : ℚ) ^ n := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2)
      (by positivity : (0 : ℚ) < (2 : ℚ) ^ ((n + r) ^ 2))
  have hupper : ∑ i : Fin r, |(q i.castSucc).eval (n : ℚ)| ≤ M * (n : ℚ) ^ D :=
    (Finset.sum_le_sum fun i _ ↦ by
      rw [Polynomial.eval_eq_sum_range]
      exact abs_sum_range_eval_le (q i.castSucc)
        (Finset.le_sup (f := fun i : Fin r ↦ (q i.castSucc).natDegree) (Finset.mem_univ i))
        hn_pos).trans (Finset.sum_mul _ _ _).symm.le
  have hlow_n : c * (2 : ℚ) ^ n ≤ |(q (Fin.last r)).eval (n : ℚ)| * (2 : ℚ) ^ n :=
    mul_le_mul_of_nonneg_right (hlow n hN₀_le) (by positivity)
  have hM_le : M ≤ c * (2 : ℚ) ^ B := le_trans (by rwa [div_le_iff₀ hc_pos, mul_comm] at hB)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_two_pow_self.le) hc_pos.le)
  have hexp_lt : D * t + B < n :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right t (le_trans (le_max_left D B)
      (le_max_left _ _))) (le_trans (le_max_right D B) (le_max_left _ _))) (hn_eq ▸ ht_lt)
  have hpow_strict : (2 : ℚ) ^ B * (n : ℚ) ^ D < (2 : ℚ) ^ n := by
    rw [show (n : ℚ) = (2 : ℚ) ^ t by exact_mod_cast hn_eq, ← pow_mul, ← pow_add,
      add_comm B (t * D), mul_comm t D]
    exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) hexp_lt
  have hcontra : M * (n : ℚ) ^ D < c * (2 : ℚ) ^ n :=
    calc M * (n : ℚ) ^ D ≤ c * (2 : ℚ) ^ B * (n : ℚ) ^ D :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = c * ((2 : ℚ) ^ B * (n : ℚ) ^ D) := by ring
      _ < c * (2 : ℚ) ^ n := mul_lt_mul_of_pos_left hpow_strict hc_pos
  linarith

/-- Negative witness over arbitrary field extensions of `ℚ` (in particular `ℂ`): the image of
`superExpSeries` under any field homomorphism `ι : ℚ →+* K` is not D-finite over `K`. -/
theorem not_isDFinite_map_superExpSeries {K : Type*} [Field K] (ι : ℚ →+* K) :
    ¬ IsDFinite K (map ι superExpSeries) :=
  fun h ↦ not_isDFinite_superExpSeries ((isDFinite_map_iff ι superExpSeries).mp h)

end Witnesses

end PowerSeries

namespace LaurentSeries

/-- Negative witness for Laurent series: `superExpSeries` viewed in `ℚ⸨X⸩` is not D-finite over
`ℚ`. -/
theorem not_isDFinite_superExpSeries :
    ¬ IsDFinite ℚ (PowerSeries.superExpSeries : ℚ⸨X⸩) :=
  fun h ↦ PowerSeries.not_isDFinite_superExpSeries (isDFinite_coe_iff.mp h)

end LaurentSeries
