module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Gabrielov, Dm. Novikov, T. Novikov, B.
   Shapiro, "From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem",
   arXiv:2607.28785, https://arxiv.org/abs/2607.28785. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28785.GenericityPoly

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Polynomial.Subresultant.GCD

/-!
# Witness Nonvanishing, Finiteness, Smoothness, and Density of `genericParams`

This module verifies nonvanishing of `witnessPoly` at `thetaWitnessComplex` via exact polynomial
arithmetic over `ZMod 101` (`eval_thetaWitnessComplex_witnessPoly_ne_zero`) and deduces:

1. Complex finiteness (`genericity_G1`): for every `θ ∈ genericParams`, the system
   `QPoly θ = RPoly θ = 0` has finitely many solutions in `(ℂ*)²`.
2. Real smoothness (`genericity_G2`): for every admissible real `θ` with
   `θ.toComplex ∈ genericParams`, the contact curve `QEval θ z = 0` is nonsingular in `(ℝ*)²`.
3. Euclidean density (`genericity_dense`): every admissible real parameter tuple lies in the
   Euclidean closure of `{θ : ChargeParams ℝ | IsAdmissible θ ∧ θ.toComplex ∈ genericParams}`.

## Main declarations

* `eval_thetaWitnessComplex_witnessPoly_ne_zero`, `witnessPoly_ne_zero`,
  `thetaWitnessComplex_mem_genericParams`: nonvanishing of `witnessPoly` at `thetaWitnessComplex`.
* `genericity_G1`, `genericity_G1_RHat`, `isNondegComplex_of_mem_genericParams`: finiteness of
  torus solutions and complex nondegeneracy on `genericParams`.
* `genericity_G2`: nonsingularity of the real contact curve in `(ℝ*)²` for admissible generic
  parameters.
* `genericity_dense`, `dense_genericParams_subtype`: Euclidean density of generic admissible
  parameters.

## Source correspondence

* Section `\label{sec:genericity}` (`Proposition \label{prop:genericity}`,
  `\eqref{eq:witness}`--`\eqref{eq:generic-gcd}`): all declarations in this module.

## Formalization Notes

None.
-/

public section

open MvPolynomial
open scoped Polynomial

namespace Papers.arxiv_2607_28785

/-! ### 1. Nonvanishing at `thetaWitness` via reduction modulo `101` -/

section WitnessCheck

private abbrev F101 := ZMod 101

private structure PolyOps (α : Type*) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  isZero : α → Bool

private def PolyOps.sub {α : Type*} (ops : PolyOps α) (a b : α) : α :=
  ops.add a (ops.neg b)

private def PolyOps.pow {α : Type*} (ops : PolyOps α) (a : α) : ℕ → α
  | 0 => ops.one
  | n + 1 => ops.mul a (ops.pow a n)

private def listIsZero {α : Type*} (isZ : α → Bool) : List α → Bool
  | [] => true
  | a :: p => isZ a && listIsZero isZ p

private def listAdd {α : Type*} (add : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => add a b :: listAdd add p q

private def listNeg {α : Type*} (neg : α → α) : List α → List α
  | [] => []
  | a :: p => neg a :: listNeg neg p

private def listScale {α : Type*} (mul : α → α → α) (c : α) : List α → List α
  | [] => []
  | a :: p => mul c a :: listScale mul c p

private def listMul {α : Type*} (zero : α) (add : α → α → α) (mul : α → α → α) :
    List α → List α → List α
  | [], _ => []
  | a :: p, q => listAdd add (listScale mul a q) (zero :: listMul zero add mul p q)

private def listPolyOps {α : Type*} (ops : PolyOps α) : PolyOps (List α) where
  zero := []
  one := [ops.one]
  add := listAdd ops.add
  neg := listNeg ops.neg
  mul := listMul ops.zero ops.add ops.mul
  isZero := listIsZero ops.isZero

private def ops101 : PolyOps F101 where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  isZero := (· == 0)

private abbrev Poly101 := List F101
private abbrev Bivar101 := List Poly101

private def pOps : PolyOps Poly101 := listPolyOps ops101
private def bOps : PolyOps Bivar101 := listPolyOps pOps

private noncomputable def toPoly {α R : Type*} [CommRing R] (toR : α → R) :
    List α → R[X]
  | [] => 0
  | a :: p => Polynomial.C (toR a) + Polynomial.X * toPoly toR p

private theorem toPoly_eq_zero_of_listIsZero {α R : Type*} [CommRing R] (toR : α → R)
    (isZ : α → Bool) (hisZ : ∀ a, isZ a = true → toR a = 0) :
    ∀ p : List α, listIsZero isZ p = true → toPoly toR p = 0
  | [], _ => by simp [toPoly]
  | a :: p, h => by
    simp only [listIsZero, Bool.and_eq_true] at h
    rw [toPoly, hisZ a h.1, toPoly_eq_zero_of_listIsZero toR isZ hisZ p h.2]
    simp

private theorem toPoly_listAdd {α R : Type*} [CommRing R] (toR : α → R)
    (add : α → α → α) (hadd : ∀ a b, toR (add a b) = toR a + toR b) :
    ∀ p q : List α, toPoly toR (listAdd add p q) = toPoly toR p + toPoly toR q
  | [], q => by simp [listAdd, toPoly]
  | a :: p, [] => by simp [listAdd, toPoly]
  | a :: p, b :: q => by
    rw [listAdd, toPoly, toPoly, toPoly, hadd, Polynomial.C_add, toPoly_listAdd toR add hadd p q]
    ring

private theorem toPoly_listNeg {α R : Type*} [CommRing R] (toR : α → R)
    (neg : α → α) (hneg : ∀ a, toR (neg a) = -toR a) :
    ∀ p : List α, toPoly toR (listNeg neg p) = -toPoly toR p
  | [] => by simp [listNeg, toPoly]
  | a :: p => by
    rw [listNeg, toPoly, toPoly, hneg, Polynomial.C_neg, toPoly_listNeg toR neg hneg p]
    ring

private theorem toPoly_listScale {α R : Type*} [CommRing R] (toR : α → R)
    (mul : α → α → α) (hmul : ∀ a b, toR (mul a b) = toR a * toR b) (c : α) :
    ∀ p : List α, toPoly toR (listScale mul c p) = Polynomial.C (toR c) * toPoly toR p
  | [] => by simp [listScale, toPoly]
  | a :: p => by
    rw [listScale, toPoly, toPoly, hmul, toPoly_listScale toR mul hmul c p]
    simp only [Polynomial.C_mul]
    ring

private theorem toPoly_listMul {α R : Type*} [CommRing R] (toR : α → R)
    (zero : α) (hzero : toR zero = 0)
    (add : α → α → α) (hadd : ∀ a b, toR (add a b) = toR a + toR b)
    (mul : α → α → α) (hmul : ∀ a b, toR (mul a b) = toR a * toR b) :
    ∀ p q : List α, toPoly toR (listMul zero add mul p q) = toPoly toR p * toPoly toR q
  | [], q => by simp [listMul, toPoly]
  | a :: p, q => by
    rw [listMul, toPoly_listAdd toR add hadd, toPoly_listScale toR mul hmul, toPoly, hzero,
      map_zero, zero_add, toPoly, toPoly_listMul toR zero hzero add hadd mul hmul p q]
    ring

private theorem toPoly_pow {α R : Type*} [CommRing R] (ops : PolyOps α) (toR : α → R)
    (hone : toR ops.one = 1) (hmul : ∀ a b, toR (ops.mul a b) = toR a * toR b)
    (p : α) : ∀ n : ℕ, toR (ops.pow p n) = (toR p) ^ n
  | 0 => by rw [PolyOps.pow, hone, pow_zero]
  | n + 1 => by rw [PolyOps.pow, hmul, toPoly_pow ops toR hone hmul p n, pow_succ']

private noncomputable def toPoly1 : Poly101 → F101[X] :=
  toPoly (fun x : F101 ↦ x)

private noncomputable def toPoly2 : Bivar101 → F101[X][X] :=
  toPoly toPoly1

private theorem toPoly1_zero : toPoly1 pOps.zero = 0 := by
  simp [toPoly1, pOps, listPolyOps, toPoly]

private theorem toPoly1_one : toPoly1 pOps.one = 1 := by
  simp [toPoly1, pOps, listPolyOps, ops101, toPoly]

private theorem toPoly1_add (p q : Poly101) :
    toPoly1 (pOps.add p q) = toPoly1 p + toPoly1 q :=
  toPoly_listAdd (fun x : F101 ↦ x) (· + ·) (fun _ _ ↦ rfl) p q

private theorem toPoly1_neg (p : Poly101) : toPoly1 (pOps.neg p) = -toPoly1 p :=
  toPoly_listNeg (fun x : F101 ↦ x) (- ·) (fun _ ↦ rfl) p

private theorem toPoly1_sub (p q : Poly101) : toPoly1 (pOps.sub p q) = toPoly1 p - toPoly1 q := by
  rw [PolyOps.sub, toPoly1_add, toPoly1_neg, sub_eq_add_neg]

private theorem toPoly1_mul (p q : Poly101) :
    toPoly1 (pOps.mul p q) = toPoly1 p * toPoly1 q :=
  toPoly_listMul (fun x : F101 ↦ x) 0 rfl (· + ·) (fun _ _ ↦ rfl) (· * ·) (fun _ _ ↦ rfl) p q

private theorem toPoly2_zero : toPoly2 bOps.zero = 0 := by
  simp [toPoly2, bOps, listPolyOps, toPoly]

private theorem toPoly2_one : toPoly2 bOps.one = 1 := by
  simp [toPoly2, bOps, listPolyOps, toPoly, toPoly1_one]

private theorem toPoly2_add (p q : Bivar101) :
    toPoly2 (bOps.add p q) = toPoly2 p + toPoly2 q :=
  toPoly_listAdd toPoly1 pOps.add toPoly1_add p q

private theorem toPoly2_neg (p : Bivar101) : toPoly2 (bOps.neg p) = -toPoly2 p :=
  toPoly_listNeg toPoly1 pOps.neg toPoly1_neg p

private theorem toPoly2_sub (p q : Bivar101) : toPoly2 (bOps.sub p q) = toPoly2 p - toPoly2 q := by
  rw [PolyOps.sub, toPoly2_add, toPoly2_neg, sub_eq_add_neg]

private theorem toPoly2_mul (p q : Bivar101) :
    toPoly2 (bOps.mul p q) = toPoly2 p * toPoly2 q :=
  toPoly_listMul toPoly1 pOps.zero toPoly1_zero pOps.add toPoly1_add pOps.mul toPoly1_mul p q

private theorem toPoly1_eq_zero_of_isZero {p : Poly101} (h : pOps.isZero p = true) :
    toPoly1 p = 0 :=
  toPoly_eq_zero_of_listIsZero (fun x : F101 ↦ x) (· == 0) (fun _ ha ↦ by simpa using ha) p h

private theorem toPoly2_eq_zero_of_isZero :
    ∀ p : Bivar101, bOps.isZero p = true → toPoly2 p = 0
  | [], _ => by simp [toPoly2, toPoly]
  | r :: rs, ha => by
    simp only [bOps, listPolyOps, listIsZero, Bool.and_eq_true] at ha
    rw [toPoly2, toPoly, toPoly1_eq_zero_of_isZero ha.1,
      show toPoly toPoly1 rs = toPoly2 rs from rfl, toPoly2_eq_zero_of_isZero rs ha.2]
    simp

private def detList {α : Type*} (ops : PolyOps α) : (n : ℕ) → (Fin n → Fin n → α) → α
  | 0, _ => ops.one
  | n + 1, M =>
    (List.finRange (n + 1)).foldl (fun acc j ↦
      let entry := M 0 j
      if ops.isZero entry then acc
      else
        let sub := detList ops n (fun i k ↦ M i.succ (j.succAbove k))
        let term := ops.mul entry sub
        if (j : ℕ) % 2 == 0 then ops.add acc term else ops.add acc (ops.neg term)) ops.zero

private theorem detList_eq_det {α R : Type*} [CommRing R] (ops : PolyOps α) (toR : α → R)
    (hzero : toR ops.zero = 0) (hone : toR ops.one = 1)
    (hadd : ∀ a b, toR (ops.add a b) = toR a + toR b)
    (hneg : ∀ a, toR (ops.neg a) = -toR a)
    (hmul : ∀ a b, toR (ops.mul a b) = toR a * toR b)
    (hisZ : ∀ a, ops.isZero a = true → toR a = 0) :
    ∀ (n : ℕ) (M : Fin n → Fin n → α),
      toR (detList ops n M) = (Matrix.of (fun i j ↦ toR (M i j))).det
  | 0, M => by rw [detList, hone, Matrix.det_fin_zero]
  | n + 1, M => by
    rw [detList, Matrix.det_succ_row_zero]
    let termR : Fin (n + 1) → R := fun j ↦
      (-1 : R) ^ (j : ℕ) * toR (M 0 j) *
        (Matrix.of (fun i k ↦ toR (M i.succ (j.succAbove k)))).det
    have hfold : ∀ (l : List (Fin (n + 1))) (init : α),
        toR (l.foldl (fun acc j ↦
          let entry := M 0 j
          if ops.isZero entry then acc
          else
            let sub := detList ops n (fun i k ↦ M i.succ (j.succAbove k))
            let term := ops.mul entry sub
            if (j : ℕ) % 2 == 0 then ops.add acc term else ops.add acc (ops.neg term)) init) =
        toR init + (l.map termR).sum := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons j js ih =>
        intro init
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
        congr 1
        dsimp only
        split_ifs with hz hpar
        · have hj0 : toR (M 0 j) = 0 := hisZ _ hz
          simp [termR, hj0]
        · have hsub := detList_eq_det ops toR hzero hone hadd hneg hmul hisZ n
            (fun i k ↦ M i.succ (j.succAbove k))
          have hsign : (-1 : R) ^ (j : ℕ) = 1 := by
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (by simpa using hpar)
            rw [hk, pow_mul, neg_one_sq, one_pow]
          rw [hadd, hmul, hsub]
          simp [termR, hsign, mul_assoc]
        · have hsub := detList_eq_det ops toR hzero hone hadd hneg hmul hisZ n
            (fun i k ↦ M i.succ (j.succAbove k))
          have hmod1 : (j : ℕ) % 2 = 1 := by
            have hne0 : (j : ℕ) % 2 ≠ 0 := by simpa using hpar
            omega
          have hsign : (-1 : R) ^ (j : ℕ) = -1 := by
            have hk : (j : ℕ) = 2 * ((j : ℕ) / 2) + 1 := by omega
            rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
          rw [hadd, hneg, hmul, hsub]
          simp [termR, hsign, mul_assoc]
    rw [hfold, hzero, zero_add, Fin.sum_univ_def]
    rfl

private def polyCoeff {α : Type*} (zero : α) : List α → ℕ → α
  | [], _ => zero
  | a :: _, 0 => a
  | _ :: p, k + 1 => polyCoeff zero p k

private theorem coeff_toPoly {α R : Type*} [CommRing R] (toR : α → R) (zero : α)
    (hzero : toR zero = 0) :
    ∀ (p : List α) (k : ℕ), (toPoly toR p).coeff k = toR (polyCoeff zero p k)
  | [], k => by simp [toPoly, polyCoeff, hzero]
  | a :: p, 0 => by simp [toPoly, polyCoeff]
  | a :: p, k + 1 => by
    rw [toPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_mul, coeff_toPoly toR zero hzero p k, polyCoeff]

private def sylvesterList {α : Type*} (ops : PolyOps α) (p q : List α) (m n : ℕ) :
    Fin (m + n) → Fin (m + n) → α :=
  fun i j ↦ j.addCases
    (fun j₁ ↦ if (j₁ : ℕ) ≤ i ∧ (i : ℕ) ≤ j₁ + n then polyCoeff ops.zero q (i - j₁) else ops.zero)
    (fun j₁ ↦ if (j₁ : ℕ) ≤ i ∧ (i : ℕ) ≤ j₁ + m then polyCoeff ops.zero p (i - j₁) else ops.zero)

private theorem toPoly_detList_sylvesterList {α R : Type*} [CommRing R] (ops : PolyOps α)
    (toR : α → R) (hzero : toR ops.zero = 0) (hone : toR ops.one = 1)
    (hadd : ∀ a b, toR (ops.add a b) = toR a + toR b)
    (hneg : ∀ a, toR (ops.neg a) = -toR a)
    (hmul : ∀ a b, toR (ops.mul a b) = toR a * toR b)
    (hisZ : ∀ a, ops.isZero a = true → toR a = 0)
    (p q : List α) (m n : ℕ) :
    toR (detList ops (m + n) (sylvesterList ops p q m n)) =
      (toPoly toR p).resultant (toPoly toR q) m n := by
  rw [detList_eq_det ops toR hzero hone hadd hneg hmul hisZ, Polynomial.resultant]
  congr 1
  ext i j
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Matrix.of_apply, sylvesterList, Fin.addCases_left, Polynomial.sylvester,
      Set.mem_Icc]
    split_ifs <;> simp [coeff_toPoly toR ops.zero hzero, hzero]
  | right j₁ =>
    simp only [Matrix.of_apply, sylvesterList, Fin.addCases_right, Polynomial.sylvester,
      Set.mem_Icc]
    split_ifs <;> simp [coeff_toPoly toR ops.zero hzero, hzero]

private def bivarEvalX {α : Type*} (zero : α) (add : α → α → α) (mul : α → α → α)
    (x : α) : List (List α) → List α
  | [] => []
  | row :: rows =>
    (row.foldr (fun c acc ↦ add c (mul x acc)) zero) :: bivarEvalX zero add mul x rows

private theorem toPoly1_foldr_eval (x : F101) (row : Poly101) :
    (toPoly1 row).eval x = row.foldr (fun c acc ↦ c + x * acc) 0 := by
  induction row with
  | nil => simp [toPoly1, toPoly]
  | cons c cs ih =>
    simp only [toPoly1, toPoly] at ih ⊢
    simp [ih, mul_comm x]

private theorem toPoly1_bivarEvalX (x : F101) :
    ∀ P : Bivar101,
      toPoly1 (bivarEvalX 0 (· + ·) (· * ·) x P) = (toPoly2 P).map (Polynomial.evalRingHom x)
  | [] => by simp [bivarEvalX, toPoly2, toPoly1, toPoly]
  | row :: rows => by
    rw [bivarEvalX, toPoly2, toPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.coe_evalRingHom, toPoly1_foldr_eval]
    have ih := toPoly1_bivarEvalX x rows
    rw [toPoly2] at ih
    rw [← ih, toPoly1, toPoly]

private def bivarEvalY {α : Type*} (zero : α) (add : α → α → α) (mul : α → α → α)
    (y : α) : List (List α) → List α
  | [] => []
  | row :: rows => listAdd add row (listScale mul y (bivarEvalY zero add mul y rows))

private theorem toPoly1_bivarEvalY (y : F101) :
    ∀ P : Bivar101,
      toPoly1 (bivarEvalY 0 (· + ·) (· * ·) y P) =
        (toPoly2 P).eval (Polynomial.C y)
  | [] => by simp [bivarEvalY, toPoly2, toPoly1, toPoly]
  | row :: rows => by
    rw [bivarEvalY, toPoly2, toPoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, show toPoly toPoly1 rows = toPoly2 rows from rfl,
      ← toPoly1_bivarEvalY y rows]
    have hadd := toPoly_listAdd (fun x : F101 ↦ x) (· + ·) (fun _ _ ↦ rfl)
    have hscale := toPoly_listScale (fun x : F101 ↦ x) (· * ·) (fun _ _ ↦ rfl) y
    simp only [toPoly1] at hadd hscale ⊢
    rw [hadd, hscale, mul_comm (Polynomial.C y)]

private def bivarC (c : F101) : Bivar101 := [[c]]
private def bivarF : Bivar101 := [[0, 1]]
private def bivarG : Bivar101 := [[], [1]]

private theorem toPoly2_bivarC (c : F101) :
    toPoly2 (bivarC c) = Polynomial.C (Polynomial.C c) := by
  simp [bivarC, toPoly2, toPoly1, toPoly]

private theorem toPoly2_bivarF :
    toPoly2 bivarF = Polynomial.C Polynomial.X := by
  simp [bivarF, toPoly2, toPoly1, toPoly]

private theorem toPoly2_bivarG :
    toPoly2 bivarG = Polynomial.X := by
  simp [bivarG, toPoly2, toPoly1, toPoly]

private theorem toBivarG_C (c : F101) :
    toBivarG (C c) = Polynomial.C (Polynomial.C c) := by
  simp [toBivarG_def]

private theorem toBivarG_X0 :
    toBivarG (X 0 : MvPolynomial (Fin 2) F101) = Polynomial.C Polynomial.X := by
  simp [toBivarG_def]

private theorem toBivarG_X1 :
    toBivarG (X 1 : MvPolynomial (Fin 2) F101) = Polynomial.X := by
  simp [toBivarG_def]

private def theta101 : ChargeParams F101 := ⟨71, 62, 31, 23, 51⟩

private def xi1B : Bivar101 :=
  bOps.add (bOps.pow (bOps.add (bOps.mul (bivarC 71) bivarG) (bOps.mul (bivarC 23) bivarF)) 2)
    (bOps.mul (bivarC (62 ^ 2)) (bOps.pow bivarG 2))

private def xi2B : Bivar101 :=
  bOps.add (bOps.pow (bOps.sub (bOps.mul (bivarC (71 - 1)) bivarG) (bivarC 31)) 2)
    (bOps.mul (bivarC (62 ^ 2)) (bOps.pow bivarG 2))

private def xi3B : Bivar101 :=
  bOps.add
    (bOps.pow (bOps.add (bOps.mul (bivarC ((71 - 1) * 23)) bivarF) (bivarC (71 * 31))) 2)
    (bOps.mul (bivarC (62 ^ 2))
      (bOps.pow (bOps.add (bOps.mul (bivarC 23) bivarF) (bivarC 31)) 2))

private def dxi1dfB : Bivar101 :=
  bOps.mul (bivarC (2 * 23)) (bOps.add (bOps.mul (bivarC 71) bivarG) (bOps.mul (bivarC 23) bivarF))

private def dxi1dgB : Bivar101 :=
  bOps.add
    (bOps.mul (bivarC (2 * 71))
      (bOps.add (bOps.mul (bivarC 71) bivarG) (bOps.mul (bivarC 23) bivarF)))
    (bOps.mul (bivarC (2 * 62 ^ 2)) bivarG)

private def dxi2dgB : Bivar101 :=
  bOps.add
    (bOps.mul (bivarC (2 * (71 - 1))) (bOps.sub (bOps.mul (bivarC (71 - 1)) bivarG) (bivarC 31)))
    (bOps.mul (bivarC (2 * 62 ^ 2)) bivarG)

private def dxi3dfB : Bivar101 :=
  bOps.add
    (bOps.mul (bivarC (2 * (71 - 1) * 23))
      (bOps.add (bOps.mul (bivarC ((71 - 1) * 23)) bivarF) (bivarC (71 * 31))))
    (bOps.mul (bivarC (2 * 62 ^ 2 * 23))
      (bOps.add (bOps.mul (bivarC 23) bivarF) (bOps.mul (bivarC 31) (bivarC 1))))

private def piB : Bivar101 :=
  bOps.sub (bOps.mul (bOps.mul (bivarC (51 + 1)) bivarF) dxi3dfB) xi3B

private def sigmaB : Bivar101 :=
  bOps.sub (bOps.mul (bOps.mul (bivarC (51 + 1)) bivarG) dxi2dgB) xi2B

private def QB : Bivar101 :=
  bOps.sub
    (bOps.mul (bOps.mul (bOps.sub xi1B (bOps.mul (bOps.mul (bivarC (51 + 1)) bivarF) dxi1dfB))
      (bOps.neg sigmaB)) xi3B)
    (bOps.mul (bOps.mul (bOps.mul (bivarC (51 + 1))
      (bOps.sub (bOps.mul dxi2dgB xi1B) (bOps.mul xi2B dxi1dgB))) bivarG) piB)

private def Q1B : Bivar101 :=
  let r0 : F101 := 71 ^ 2 + 62 ^ 2
  let r1 : F101 := (71 - 1) ^ 2 + 62 ^ 2
  bOps.mul (bivarC (4 * 62 ^ 2 * 31 * 23))
    (bOps.add
      (bOps.add
        (bOps.add (bOps.mul (bivarC (r0 * 31 ^ 2)) bivarG)
          (bOps.mul (bivarC (r0 * 31)) (bOps.pow bivarG 2)))
        (bOps.add (bOps.mul (bivarC (31 ^ 2 * 23)) bivarF)
          (bOps.mul (bivarC ((r0 + r1 + 1) * 31 * 23)) (bOps.mul bivarF bivarG))))
      (bOps.add
        (bOps.mul (bivarC (r1 * 23)) (bOps.mul bivarF (bOps.pow bivarG 2)))
        (bOps.add (bOps.mul (bivarC (31 * 23 ^ 2)) (bOps.pow bivarF 2))
          (bOps.mul (bivarC (r1 * 23 ^ 2)) (bOps.mul (bOps.pow bivarF 2) bivarG)))))

private def dQ1dfB : Bivar101 :=
  let r0 : F101 := 71 ^ 2 + 62 ^ 2
  let r1 : F101 := (71 - 1) ^ 2 + 62 ^ 2
  bOps.mul (bivarC (4 * 62 ^ 2 * 31 * 23))
    (bOps.add
      (bOps.add
        (bOps.add (bivarC (31 ^ 2 * 23))
          (bOps.mul (bivarC ((r0 + r1 + 1) * 31 * 23)) bivarG))
        (bOps.mul (bivarC (r1 * 23)) (bOps.pow bivarG 2)))
      (bOps.add
        (bOps.mul (bivarC (2 * 31 * 23 ^ 2)) bivarF)
        (bOps.mul (bivarC (2 * r1 * 23 ^ 2)) (bOps.mul bivarF bivarG))))

private def dQ1dgB : Bivar101 :=
  let r0 : F101 := 71 ^ 2 + 62 ^ 2
  let r1 : F101 := (71 - 1) ^ 2 + 62 ^ 2
  bOps.mul (bivarC (4 * 62 ^ 2 * 31 * 23))
    (bOps.add
      (bOps.add
        (bOps.add (bivarC (r0 * 31 ^ 2))
          (bOps.mul (bivarC (2 * r0 * 31)) bivarG))
        (bOps.mul (bivarC ((r0 + r1 + 1) * 31 * 23)) bivarF))
      (bOps.add
        (bOps.mul (bivarC (2 * r1 * 23)) (bOps.mul bivarF bivarG))
        (bOps.mul (bivarC (r1 * 23 ^ 2)) (bOps.pow bivarF 2))))

private def qBoundB : Bivar101 :=
  let A : F101 := ((71 - 1) ^ 2 + 62 ^ 2) * 23 ^ 2
  let B : F101 := 2 * (71 * (71 - 1) + 62 ^ 2) * 31 * 23
  let C0 : F101 := (71 ^ 2 + 62 ^ 2) * 31 ^ 2
  let Ah : F101 := (71 - 1) ^ 2 + 62 ^ 2
  let Bh : F101 := -2 * (71 - 1) * 31
  let Ch : F101 := 31 ^ 2
  bOps.sub
    (bOps.sub
      (bOps.add
        (bOps.sub
          (bOps.add
            (bOps.add
              (bOps.add (bivarC (2 * C0 * Ch)) (bOps.mul (bivarC (3 * B * Ch)) bivarF))
              (bOps.mul (bivarC (4 * A * Ch)) (bOps.pow bivarF 2)))
            (bOps.mul (bivarC (3 * C0 * Bh)) bivarG))
          (bOps.mul (bivarC ((6 * 51 + 1) * A * Bh)) (bOps.mul (bOps.pow bivarF 2) bivarG)))
        (bOps.mul (bivarC (4 * C0 * Ah)) (bOps.pow bivarG 2)))
      (bOps.mul (bivarC ((6 * 51 + 1) * B * Ah)) (bOps.mul bivarF (bOps.pow bivarG 2))))
    (bOps.mul (bivarC ((12 * 51 + 6) * A * Ah))
      (bOps.mul (bOps.pow bivarF 2) (bOps.pow bivarG 2)))

private def BHatB : Bivar101 :=
  let r0 : F101 := 71 ^ 2 + 62 ^ 2
  let r1 : F101 := (71 - 1) ^ 2 + 62 ^ 2
  let al1 : F101 := 51 + 1
  let c01 : F101 := -4 * al1 * 62 ^ 2 * r0 * 31 ^ 3 * 23
  let c10 : F101 := -4 * al1 * 62 ^ 2 * 31 ^ 3 * 23 ^ 2
  let c12 : F101 := -4 * al1 * 62 ^ 2 * r1 * 31 * 23 ^ 2
  let c21 : F101 := -4 * al1 * 62 ^ 2 * r1 * 31 * 23 ^ 3
  let k20 : F101 := 71 * (3 * 51 - 1) * r1 - 4 * 51 * 62 ^ 2
  let c20 : F101 := 4 * 31 ^ 2 * 23 ^ 3 * k20
  let c02 : F101 := 4 * 31 ^ 2 * 23 * r0 * k20
  let c11 : F101 := -8 * 31 ^ 2 * 23 ^ 2 *
    (71 ^ 2 * (1 - 3 * 51) * r1 + 62 ^ 2 * (r1 + 51 * (71 ^ 2 + 2 * 71 + 1 + 62 ^ 2)))
  bOps.add
    (bOps.add
      (bOps.add
        (bOps.add
          (bOps.add
            (bOps.add (bOps.mul (bivarC c01) bivarG)
              (bOps.mul (bivarC c02) (bOps.pow bivarG 2)))
            (bOps.mul (bivarC c10) bivarF))
          (bOps.mul (bivarC c11) (bOps.mul bivarF bivarG)))
        (bOps.mul (bivarC c12) (bOps.mul bivarF (bOps.pow bivarG 2))))
      (bOps.mul (bivarC c20) (bOps.pow bivarF 2)))
    (bOps.mul (bivarC c21) (bOps.mul (bOps.pow bivarF 2) bivarG))

private def RHatB : Bivar101 :=
  bOps.add
    (bOps.mul (bOps.mul (bOps.mul (bOps.neg (bivarC (1 + 2 * 51))) xi2B) xi3B) BHatB)
    (bOps.mul (bivarC ((51 + 1) ^ 2))
      (bOps.sub
        (bOps.sub
          (bOps.mul (bOps.mul (bOps.add Q1B (bOps.mul bivarF dQ1dfB)) (bOps.neg sigmaB)) xi3B)
          (bOps.mul (bOps.mul (bOps.add Q1B (bOps.mul bivarG dQ1dgB)) piB) xi2B))
        (bOps.mul qBoundB Q1B)))

private def QfB : Bivar101 :=
  bOps.add
    (bOps.mul (bOps.neg (bivarC (1 + 2 * 51)))
      (bOps.add (bOps.mul (bOps.mul dxi1dfB xi2B) xi3B)
        (bOps.mul (bOps.mul xi1B xi2B) dxi3dfB)))
    (bOps.mul (bOps.mul (bivarC ((51 + 1) ^ 2)) bivarG)
      (bOps.add Q1B (bOps.mul bivarF dQ1dfB)))

private def QgB : Bivar101 :=
  bOps.add
    (bOps.mul (bOps.neg (bivarC (1 + 2 * 51)))
      (bOps.add (bOps.mul (bOps.mul dxi1dgB xi2B) xi3B)
        (bOps.mul (bOps.mul xi1B dxi2dgB) xi3B)))
    (bOps.mul (bOps.mul (bivarC ((51 + 1) ^ 2)) bivarF)
      (bOps.add Q1B (bOps.mul bivarG dQ1dgB)))

local instance instFactPrime101 : Fact (Nat.Prime 101) := ⟨by decide⟩

private theorem toPoly2_pow (p : Bivar101) (n : ℕ) :
    toPoly2 (bOps.pow p n) = (toPoly2 p) ^ n :=
  toPoly_pow bOps toPoly2 toPoly2_one toPoly2_mul p n

private theorem toPoly2_QB : toPoly2 QB = toBivarG (QPoly theta101) := by
  simp only [QB, piB, sigmaB, xi1B, xi2B, xi3B, dxi1dfB, dxi1dgB, dxi2dgB, dxi3dfB,
    toPoly2_add, toPoly2_mul, toPoly2_neg, toPoly2_sub, toPoly2_pow, toPoly2_bivarC,
    toPoly2_bivarF, toPoly2_bivarG]
  rw [QPoly_def, piPoly_def, sigmaPoly_def]
  simp only [pderiv_zero_xi1Poly, pderiv_one_xi1Poly, pderiv_one_xi2Poly, pderiv_zero_xi3Poly]
  rw [xi1Poly_def, xi2Poly_def, xi3Poly_def]
  simp only [theta101, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one,
    toBivarG_X0, toBivarG_X1]
  ring

private theorem toPoly2_RHatB : toPoly2 RHatB = toBivarG (RHatPoly theta101) := by
  simp only [RHatB, Q1B, dQ1dfB, dQ1dgB, qBoundB, BHatB, piB, sigmaB, xi2B, xi3B, dxi2dgB, dxi3dfB,
    toPoly2_add, toPoly2_mul, toPoly2_neg, toPoly2_sub, toPoly2_pow, toPoly2_bivarC,
    toPoly2_bivarF, toPoly2_bivarG]
  rw [RHatPoly_def, qBoundPoly_def, BHatPoly_def, piPoly_def, sigmaPoly_def]
  simp only [pderiv_zero_Q1Poly, pderiv_one_Q1Poly, pderiv_one_xi2Poly, pderiv_zero_xi3Poly]
  rw [Q1Poly_def, xi2Poly_def, xi3Poly_def]
  dsimp only
  simp only [theta101, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one,
    toBivarG_X0, toBivarG_X1]
  ring

private theorem toPoly2_QfB : toPoly2 QfB = toBivarG (pderiv 0 (QPoly theta101)) := by
  simp only [QfB, Q1B, dQ1dfB, xi1B, xi2B, xi3B, dxi1dfB, dxi3dfB,
    toPoly2_add, toPoly2_mul, toPoly2_neg, toPoly2_sub, toPoly2_pow, toPoly2_bivarC,
    toPoly2_bivarF, toPoly2_bivarG]
  rw [pderiv_zero_QPoly]
  simp only [pderiv_zero_Q1Poly, pderiv_zero_xi1Poly, pderiv_zero_xi3Poly]
  rw [Q1Poly_def, xi1Poly_def, xi2Poly_def, xi3Poly_def]
  dsimp only
  simp only [theta101, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one,
    toBivarG_X0, toBivarG_X1]
  ring

private theorem toPoly2_QgB : toPoly2 QgB = toBivarG (pderiv 1 (QPoly theta101)) := by
  simp only [QgB, Q1B, dQ1dgB, xi1B, xi2B, xi3B, dxi1dgB, dxi2dgB,
    toPoly2_add, toPoly2_mul, toPoly2_neg, toPoly2_sub, toPoly2_pow, toPoly2_bivarC,
    toPoly2_bivarF, toPoly2_bivarG]
  rw [pderiv_one_QPoly]
  simp only [pderiv_one_Q1Poly, pderiv_one_xi1Poly, pderiv_one_xi2Poly]
  rw [Q1Poly_def, xi1Poly_def, xi2Poly_def, xi3Poly_def]
  dsimp only
  simp only [theta101, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one,
    toBivarG_X0, toBivarG_X1]
  ring

private def u1List : Poly101 := [27, 23, 81, 33]
private def v1List : Poly101 := [16, 62, 9, 95]
private def u2List : Poly101 := [14, 55, 83, 87]
private def v2List : Poly101 := [87, 85, 61, 19]

private def wList : Poly101 := [0, 53, 22, 1]
private def q2List : Poly101 :=
  [0, 23, 80, 18, 29, 2, 81, 43, 88, 83, 45, 1, 18, 86, 63, 100, 73, 90, 17, 69, 89, 37]
private def q4List : Poly101 :=
  [74, 32, 42, 60, 40, 95, 57, 97, 46, 35, 93, 23, 15, 4, 69, 55, 60, 0, 76]
private def u3List : Poly101 :=
  [20, 97, 99, 73, 61, 70, 77, 76, 50, 20, 65, 51, 100, 97, 65, 78, 64, 56]
private def v3List : Poly101 :=
  [86, 3, 66, 83, 81, 4, 9, 26, 81, 72, 90, 89, 77, 72, 88, 24, 17, 70, 35, 84, 95]

private theorem bezout_G1_X1 :
    pOps.isZero (pOps.sub
      (pOps.add
        (pOps.mul u1List (bivarEvalX 0 (· + ·) (· * ·) 1 QB))
        (pOps.mul v1List (bivarEvalX 0 (· + ·) (· * ·) 1 RHatB)))
      [1]) = true := by
  decide

private theorem bezout_G1_Y1 :
    pOps.isZero (pOps.sub
      (pOps.add
        (pOps.mul u2List (bivarEvalY 0 (· + ·) (· * ·) 1 QB))
        (pOps.mul v2List (bivarEvalY 0 (· + ·) (· * ·) 1 RHatB)))
      [1]) = true := by
  decide

private theorem w_mod101_check :
    pOps.isZero (pOps.sub (pOps.mul [79] wList)
      [0, ((71 : F101) ^ 2 + 62 ^ 2) * 31 ^ 2,
        2 * (71 * (71 - 1) + 62 ^ 2) * 31 * 23, 79]) = true := by
  decide

private theorem r2_mod101_check :
    pOps.isZero (pOps.sub
      (detList pOps 7 (sylvesterList pOps QB QgB 4 3))
      (pOps.mul wList q2List)) = true := by
  decide

private theorem r4_mod101_check :
    pOps.isZero (pOps.sub
      (detList pOps 7 (sylvesterList pOps QfB QgB 4 3))
      (pOps.mul wList q4List)) = true := by
  decide

private theorem bezout_G2_mod101 :
    pOps.isZero (pOps.sub
      (pOps.add (pOps.mul u3List q2List) (pOps.mul v3List q4List))
      [1]) = true := by
  decide

private theorem toPoly1_natDegree_of_last_ne_zero :
    ∀ (p : Poly101) (n : ℕ) (hlen : p.length = n + 1),
      p.getLast (List.ne_nil_of_length_eq_add_one hlen) ≠ 0 →
      (toPoly1 p).natDegree = n
  | [a], 0, _, ha => by
    simp only [List.getLast_singleton] at ha
    rw [toPoly1, toPoly, toPoly, mul_zero, add_zero]
    exact Polynomial.natDegree_C a
  | a :: b :: p, n + 1, hlen, ha => by
    have hlen' : (b :: p).length = n + 1 := by simpa using hlen
    have ha' : (b :: p).getLast (List.ne_nil_of_length_eq_add_one hlen') ≠ 0 := by
      simpa using ha
    have ih := toPoly1_natDegree_of_last_ne_zero (b :: p) n hlen' ha'
    have hne : toPoly1 (b :: p) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at ih
      subst ih
      rcases p with _ | ⟨c, p⟩
      · exact absurd (by simpa [toPoly1, toPoly] using h0) ha'
      · simp at hlen
    have hmul : (Polynomial.X * toPoly1 (b :: p)).natDegree = n + 1 := by
      rw [mul_comm, Polynomial.natDegree_mul_X hne, ih]
    rw [toPoly1, toPoly]
    change (Polynomial.C a + Polynomial.X * toPoly1 (b :: p)).natDegree = n + 1
    have hC : (Polynomial.C a).natDegree < (Polynomial.X * toPoly1 (b :: p)).natDegree := by
      rw [hmul, Polynomial.natDegree_C]
      omega
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hC, hmul]

private noncomputable def eval101 : UnivRing →+* F101 :=
  MvPolynomial.eval₂Hom (Int.castRingHom F101) ![71, 62, 31, 23, 51]

private theorem thetaUniv_map_eval101 : thetaUniv.map eval101 = theta101 := by
  ext <;> simp [thetaUniv_def, theta101, eval101]

private theorem evalGPoly_eq_eval_C {K : Type*} [CommRing K] (g₀ : K)
    (P : MvPolynomial (Fin 2) K) :
    evalGPoly g₀ P = (toBivarG P).eval (Polynomial.C g₀) := by
  rw [evalGPoly_def, toBivarG_def, ← Polynomial.coe_evalRingHom, MvPolynomial.coe_eval₂Hom]
  have hcompat :
      (Polynomial.evalRingHom (Polynomial.C g₀)).comp
        (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C : K →+* K[X][X])
          ![Polynomial.C Polynomial.X, Polynomial.X]) =
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C g₀] := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp
    · fin_cases i <;> simp
  exact congr_fun (congr_arg DFunLike.coe hcompat.symm) P

private theorem resultant_ne_zero_of_bezout_and_deg {p q u v : F101[X]} {m n : ℕ}
    (hbez : u * p + v * q = 1) (hm : p.natDegree = m) (hn : q.natDegree = n) :
    p.resultant q m n ≠ 0 := by
  rw [← hm, ← hn]
  exact Polynomial.resultant_ne_zero p q ⟨u, v, hbez⟩

private theorem eval101_resG1Int_ne_zero : eval101 resG1Int ≠ 0 := by
  have hQ : (evalFPoly 1 (QPoly thetaUniv)).map eval101 =
      toPoly1 (bivarEvalX 0 (· + ·) (· * ·) 1 QB) := by
    rw [map_evalFPoly, map_QPoly, thetaUniv_map_eval101, map_one,
      ← map_evalRingHom_toBivarG, ← toPoly2_QB, ← toPoly1_bivarEvalX]
  have hR : (evalFPoly 1 (RHatPoly thetaUniv)).map eval101 =
      toPoly1 (bivarEvalX 0 (· + ·) (· * ·) 1 RHatB) := by
    rw [map_evalFPoly, map_RHatPoly, thetaUniv_map_eval101, map_one,
      ← map_evalRingHom_toBivarG, ← toPoly2_RHatB, ← toPoly1_bivarEvalX]
  have hbez : toPoly1 u1List * toPoly1 (bivarEvalX 0 (· + ·) (· * ·) 1 QB) +
      toPoly1 v1List * toPoly1 (bivarEvalX 0 (· + ·) (· * ·) 1 RHatB) = 1 := by
    have h0 := toPoly1_eq_zero_of_isZero bezout_G1_X1
    rw [toPoly1_sub, toPoly1_add, toPoly1_mul, toPoly1_mul] at h0
    have h1 : toPoly1 [1] = 1 := by simp [toPoly1, toPoly]
    rw [h1] at h0
    exact sub_eq_zero.mp h0
  have hdQ : (toPoly1 (bivarEvalX 0 (· + ·) (· * ·) 1 QB)).natDegree = 4 :=
    toPoly1_natDegree_of_last_ne_zero _ 4 (by decide) (by decide)
  have hdR : (toPoly1 (bivarEvalX 0 (· + ·) (· * ·) 1 RHatB)).natDegree = 4 :=
    toPoly1_natDegree_of_last_ne_zero _ 4 (by decide) (by decide)
  rw [resG1Int_def, ← Polynomial.resultant_map_map, hQ, hR]
  exact resultant_ne_zero_of_bezout_and_deg hbez hdQ hdR

private theorem eval101_resF1Int_ne_zero : eval101 resF1Int ≠ 0 := by
  have hQ : (evalGPoly 1 (QPoly thetaUniv)).map eval101 =
      toPoly1 (bivarEvalY 0 (· + ·) (· * ·) 1 QB) := by
    rw [map_evalGPoly, map_QPoly, thetaUniv_map_eval101, map_one,
      evalGPoly_eq_eval_C, ← toPoly2_QB, ← toPoly1_bivarEvalY]
  have hR : (evalGPoly 1 (RHatPoly thetaUniv)).map eval101 =
      toPoly1 (bivarEvalY 0 (· + ·) (· * ·) 1 RHatB) := by
    rw [map_evalGPoly, map_RHatPoly, thetaUniv_map_eval101, map_one,
      evalGPoly_eq_eval_C, ← toPoly2_RHatB, ← toPoly1_bivarEvalY]
  have hbez : toPoly1 u2List * toPoly1 (bivarEvalY 0 (· + ·) (· * ·) 1 QB) +
      toPoly1 v2List * toPoly1 (bivarEvalY 0 (· + ·) (· * ·) 1 RHatB) = 1 := by
    have h0 := toPoly1_eq_zero_of_isZero bezout_G1_Y1
    rw [toPoly1_sub, toPoly1_add, toPoly1_mul, toPoly1_mul] at h0
    have h1 : toPoly1 [1] = 1 := by simp [toPoly1, toPoly]
    rw [h1] at h0
    exact sub_eq_zero.mp h0
  have hdQ : (toPoly1 (bivarEvalY 0 (· + ·) (· * ·) 1 QB)).natDegree = 4 :=
    toPoly1_natDegree_of_last_ne_zero _ 4 (by decide) (by decide)
  have hdR : (toPoly1 (bivarEvalY 0 (· + ·) (· * ·) 1 RHatB)).natDegree = 4 :=
    toPoly1_natDegree_of_last_ne_zero _ 4 (by decide) (by decide)
  rw [resF1Int_def, ← Polynomial.resultant_map_map, hQ, hR]
  exact resultant_ne_zero_of_bezout_and_deg hbez hdQ hdR

private theorem eval101_denomPolyInt_eq : eval101 denomPolyInt = 79 := by
  rw [denomPolyInt_def]
  simp only [eval101, map_mul, map_pow, map_add, map_sub, map_one, eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three]
  have h : (((71 : F101) - 1) ^ 2 + 62 ^ 2) * 23 ^ 2 = 79 := by decide
  exact h

private theorem eval101_denomPolyInt_ne_zero : eval101 denomPolyInt ≠ 0 := by
  rw [eval101_denomPolyInt_eq]
  decide

private theorem eval101_resFPolyInt_ne_zero : eval101 resFPolyInt ≠ 0 := by
  have hunit : IsUnit (eval101 denomPolyInt) :=
    Ne.isUnit eval101_denomPolyInt_ne_zero
  let ψ101 : LocRing →+* F101 := IsLocalization.Away.lift denomPolyInt hunit
  have hψ_comp : ψ101.comp locMap = eval101 :=
    IsLocalization.Away.lift_comp denomPolyInt hunit
  have hψ_eq : ∀ x : UnivRing, ψ101 (locMap x) = eval101 x :=
    fun x ↦ IsLocalization.Away.lift_eq denomPolyInt hunit x
  have hw101 : wMonic.map ψ101 = toPoly1 wList := by
    have hmul := congr_arg (Polynomial.map ψ101) C_denom_mul_wMonic
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, hψ_eq,
      eval101_denomPolyInt_eq] at hmul
    have hxi3_101 : (xi3Univ.map locMap).map ψ101 =
        toPoly1 [((71 : F101) ^ 2 + 62 ^ 2) * 31 ^ 2,
          2 * (71 * (71 - 1) + 62 ^ 2) * 31 * 23, 79] := by
      rw [Polynomial.map_map, hψ_comp, xi3Univ_def, map_evalGPoly, map_xi3Poly,
        thetaUniv_map_eval101]
      have h79_eq : (((71 : F101) - 1) * 23) ^ 2 + 62 ^ 2 * 23 ^ 2 = 79 := by decide
      simp only [xi3Poly_def, theta101, evalGPoly_def, map_add, map_mul, map_pow, map_sub,
        map_one, eval₂Hom_C, eval₂Hom_X', Matrix.cons_val_zero]
      change (((Polynomial.C 71 - 1) * Polynomial.C 23 * Polynomial.X +
          Polynomial.C 71 * Polynomial.C 31) ^ 2 +
          Polynomial.C 62 ^ 2 * (Polynomial.C 23 * Polynomial.X + Polynomial.C 31) ^ 2) =
        toPoly1 [((71 : F101) ^ 2 + 62 ^ 2) * 31 ^ 2,
          2 * (71 * (71 - 1) + 62 ^ 2) * 31 * 23, 79]
      simp only [toPoly1, toPoly]
      simp only [← Polynomial.C_mul, ← Polynomial.C_pow]
      rw [← h79_eq]
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow,
        Polynomial.C_1, Polynomial.C_ofNat]
      ring
    rw [hxi3_101] at hmul
    have h0 := toPoly1_eq_zero_of_isZero w_mod101_check
    rw [toPoly1_sub, toPoly1_mul] at h0
    have hsub := sub_eq_zero.mp h0
    have h79 : toPoly1 [79] = Polynomial.C 79 := by simp [toPoly1, toPoly]
    have hrhs : toPoly1 [0, ((71 : F101) ^ 2 + 62 ^ 2) * 31 ^ 2,
        2 * (71 * (71 - 1) + 62 ^ 2) * 31 * 23, 79] =
        Polynomial.X * toPoly1 [((71 : F101) ^ 2 + 62 ^ 2) * 31 ^ 2,
          2 * (71 * (71 - 1) + 62 ^ 2) * 31 * 23, 79] := by
      simp [toPoly1, toPoly]
    rw [h79, hrhs] at hsub
    have hC_ne : Polynomial.C (79 : F101) ≠ 0 := by
      intro hC0
      have h79_0 : (79 : F101) = 0 := Polynomial.C_eq_zero.mp hC0
      exact absurd h79_0 (by decide)
    exact mul_left_cancel₀ hC_ne (hmul.trans hsub.symm)
  have hr2_101 : (r2Univ.map locMap).map ψ101 = toPoly1 (pOps.mul wList q2List) := by
    rw [Polynomial.map_map, hψ_comp, r2Univ_def, ← Polynomial.coe_mapRingHom,
      ← Polynomial.resultant_map_map, map_toBivarG, map_toBivarG,
      ← pderiv_map, map_QPoly, thetaUniv_map_eval101, ← toPoly2_QB, ← toPoly2_QgB]
    have hdet := toPoly_detList_sylvesterList pOps toPoly1 toPoly1_zero toPoly1_one
      toPoly1_add toPoly1_neg toPoly1_mul (fun _ ↦ toPoly1_eq_zero_of_isZero) QB QgB 4 3
    have hchk := toPoly1_eq_zero_of_isZero r2_mod101_check
    rw [toPoly1_sub] at hchk
    exact hdet.symm.trans (sub_eq_zero.mp hchk)
  have hr4_101 : (r4Univ.map locMap).map ψ101 = toPoly1 (pOps.mul wList q4List) := by
    rw [Polynomial.map_map, hψ_comp, r4Univ_def, ← Polynomial.coe_mapRingHom,
      ← Polynomial.resultant_map_map, map_toBivarG, map_toBivarG,
      ← pderiv_map, ← pderiv_map, map_QPoly, thetaUniv_map_eval101, ← toPoly2_QfB, ← toPoly2_QgB]
    have hdet := toPoly_detList_sylvesterList pOps toPoly1 toPoly1_zero toPoly1_one
      toPoly1_add toPoly1_neg toPoly1_mul (fun _ ↦ toPoly1_eq_zero_of_isZero) QfB QgB 4 3
    have hchk := toPoly1_eq_zero_of_isZero r4_mod101_check
    rw [toPoly1_sub] at hchk
    exact hdet.symm.trans (sub_eq_zero.mp hchk)
  have hw_ne : toPoly1 wList ≠ 0 := by
    intro h0
    have hdeg := toPoly1_natDegree_of_last_ne_zero wList 3 (by decide) (by decide)
    rw [h0] at hdeg
    simp at hdeg
  have hq2_101 : q2Loc.map ψ101 = toPoly1 q2List := by
    have hmul := congr_arg (Polynomial.map ψ101) wMonic_mul_q2Loc
    rw [Polynomial.map_mul, hw101, hr2_101, toPoly1_mul] at hmul
    exact mul_left_cancel₀ hw_ne hmul
  have hq4_101 : q4Loc.map ψ101 = toPoly1 q4List := by
    have hmul := congr_arg (Polynomial.map ψ101) wMonic_mul_q4Loc
    rw [Polynomial.map_mul, hw101, hr4_101, toPoly1_mul] at hmul
    exact mul_left_cancel₀ hw_ne hmul
  have hbez : toPoly1 u3List * toPoly1 q2List + toPoly1 v3List * toPoly1 q4List = 1 := by
    have h0 := toPoly1_eq_zero_of_isZero bezout_G2_mod101
    rw [toPoly1_sub, toPoly1_add, toPoly1_mul, toPoly1_mul] at h0
    have h1 : toPoly1 [1] = 1 := by simp [toPoly1, toPoly]
    rw [h1] at h0
    exact sub_eq_zero.mp h0
  have hdq2 : (toPoly1 q2List).natDegree = 21 :=
    toPoly1_natDegree_of_last_ne_zero q2List 21 (by decide) (by decide)
  have hdq4 : (toPoly1 q4List).natDegree = 18 :=
    toPoly1_natDegree_of_last_ne_zero q4List 18 (by decide) (by decide)
  have hres_loc : ψ101 resFLoc ≠ 0 := by
    rw [resFLoc_def, ← Polynomial.resultant_map_map, hq2_101, hq4_101]
    exact resultant_ne_zero_of_bezout_and_deg hbez hdq2 hdq4
  obtain ⟨k, hsec⟩ := resFLoc_mul_denom_pow
  have hsec' := congr_arg ψ101 hsec
  rw [map_mul, hψ_eq, hψ_eq, map_pow] at hsec'
  rw [← hsec']
  exact mul_ne_zero hres_loc (pow_ne_zero _ eval101_denomPolyInt_ne_zero)

private theorem eval101_witnessPolyInt_ne_zero : eval101 witnessPolyInt ≠ 0 := by
  have hnondeg : eval101 nondegPolyInt ≠ 0 := by
    have hval : eval101 nondegPolyInt = 70 := by
      rw [nondegPolyInt_def]
      simp only [eval101, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
        eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four]
      have h : (62 : F101) * 31 * 23 * 51 * (51 + 1) * (2 * 51 + 1) *
          ((71 - 1) ^ 2 + 62 ^ 2) * (71 ^ 2 + 62 ^ 2) = 70 := by decide
      exact h
    rw [hval]
    decide
  rw [witnessPolyInt_def, map_mul, map_mul, map_mul]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hnondeg eval101_resG1Int_ne_zero)
    eval101_resF1Int_ne_zero) eval101_resFPolyInt_ne_zero

/-- `witnessPoly` does not vanish at `thetaWitnessComplex`. -/
theorem eval_thetaWitnessComplex_witnessPoly_ne_zero :
    MvPolynomial.eval thetaWitnessComplex.toVec witnessPoly ≠ 0 := by
  have h3 : (3 : F101) * 91 = 71 := by decide
  have h14 : (14 : F101) * 91 = 62 := by decide
  have h7 : (7 : F101) * 91 = 31 := by decide
  have h28 : (28 : F101) * 91 = 23 := by decide
  have h5 : (5 : F101) * 91 = 51 := by decide
  have h91 : (10 : F101) * 91 = 1 := by decide
  let L10 := Localization.Away (10 : ℤ)
  have h10_101 : IsUnit (Int.castRingHom F101 10) := ⟨⟨10, 91, h91, by rw [mul_comm, h91]⟩, rfl⟩
  have h10_C : IsUnit (Int.castRingHom ℂ 10) := by norm_num
  let to101 : L10 →+* F101 := IsLocalization.Away.lift (10 : ℤ) h10_101
  let toC : L10 →+* ℂ := IsLocalization.Away.lift (10 : ℤ) h10_C
  let inv10_L : L10 := IsLocalization.Away.invSelf (10 : ℤ)
  let ev10 : UnivRing →+* L10 := MvPolynomial.eval₂Hom (Int.castRingHom L10)
    ![algebraMap ℤ L10 3 * inv10_L, algebraMap ℤ L10 14 * inv10_L,
      algebraMap ℤ L10 7 * inv10_L, algebraMap ℤ L10 28 * inv10_L,
      algebraMap ℤ L10 5 * inv10_L]
  have hcomp101 : to101.comp ev10 = eval101 := by
    refine MvPolynomial.ringHom_ext (fun n ↦ ?_) (fun i ↦ ?_)
    · simp [to101, ev10, eval101]
    · have hinv : to101 inv10_L = 91 := by
        have h1 : (10 : F101) * to101 inv10_L = 1 := by
          have h0 := congr_arg to101 (IsLocalization.Away.mul_invSelf (10 : ℤ))
          rw [map_mul, map_one, IsLocalization.Away.lift_eq] at h0
          simpa using h0
        calc to101 inv10_L = 1 * to101 inv10_L := (one_mul _).symm
          _ = (91 * 10 : F101) * to101 inv10_L := by rw [mul_comm (91 : F101) 10, h91]
          _ = 91 * (10 * to101 inv10_L) := by ring
          _ = 91 := by rw [h1, mul_one]
      have h_lift : ∀ z : ℤ, to101 (algebraMap ℤ L10 z) = (z : F101) :=
        fun z ↦ IsLocalization.Away.lift_eq (10 : ℤ) h10_101 z
      have h3' : to101 3 = (3 : F101) := by simpa using h_lift 3
      have h14' : to101 14 = (14 : F101) := by simpa using h_lift 14
      have h7' : to101 7 = (7 : F101) := by simpa using h_lift 7
      have h28' : to101 28 = (28 : F101) := by simpa using h_lift 28
      have h5' : to101 5 = (5 : F101) := by simpa using h_lift 5
      simp only [RingHom.comp_apply, ev10, eval101, eval₂Hom_X']
      fin_cases i
      · simp [hinv, h3', h3]
      · simp [hinv, h14', h14]
      · simp [hinv, h7', h7]
      · simp [hinv, h28', h28]
      · simp [hinv, h5', h5]
  have hcompC : toC.comp ev10 = MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
      thetaWitnessComplex.toVec := by
    refine MvPolynomial.ringHom_ext (fun n ↦ ?_) (fun i ↦ ?_)
    · simp [toC, ev10]
    · have hinv : toC inv10_L = (10 : ℂ)⁻¹ := by
        have h1 := congr_arg toC (IsLocalization.Away.mul_invSelf (10 : ℤ))
        rw [map_mul, map_one, IsLocalization.Away.lift_eq] at h1
        exact eq_inv_of_mul_eq_one_right (by simpa using h1)
      have h_lift : ∀ z : ℤ, toC (algebraMap ℤ L10 z) = (z : ℂ) :=
        fun z ↦ IsLocalization.Away.lift_eq (10 : ℤ) h10_C z
      have h3' : toC 3 = (3 : ℂ) := by simpa using h_lift 3
      have h14' : toC 14 = (14 : ℂ) := by simpa using h_lift 14
      have h7' : toC 7 = (7 : ℂ) := by simpa using h_lift 7
      have h28' : toC 28 = (28 : ℂ) := by simpa using h_lift 28
      have h5' : toC 5 = (5 : ℂ) := by simpa using h_lift 5
      simp only [RingHom.comp_apply, ev10, eval₂Hom_X']
      fin_cases i
      · simp [h3', hinv, thetaWitnessComplex_def, thetaWitness_def]; norm_num
      · simp [h14', hinv, thetaWitnessComplex_def, thetaWitness_def]; norm_num
      · simp [h7', hinv, thetaWitnessComplex_def, thetaWitness_def]; norm_num
      · simp [h28', hinv, thetaWitnessComplex_def, thetaWitness_def]; norm_num
      · simp [h5', hinv, thetaWitnessComplex_def, thetaWitness_def]; norm_num
  have hev10_ne : ev10 witnessPolyInt ≠ 0 := by
    intro h0
    have h1 := congr_arg to101 h0
    rw [← RingHom.comp_apply, hcomp101, map_zero] at h1
    exact eval101_witnessPolyInt_ne_zero h1
  have htoC_inj : Function.Injective toC := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, m, hm⟩ := IsLocalization.Away.surj (10 : ℤ) x
    have hmC := congr_arg toC hm
    rw [map_mul, hx, zero_mul] at hmC
    have hm0 : (m : ℂ) = 0 := by simpa [toC] using hmC.symm
    have hmZ : m = 0 := Int.cast_eq_zero.mp hm0
    rw [hmZ, map_zero] at hm
    exact (IsLocalization.Away.algebraMap_pow_isUnit (S := L10) (10 : ℤ) n).mul_left_eq_zero.mp hm
  rw [witnessPoly_def, MvPolynomial.eval_map]
  change MvPolynomial.eval₂Hom (Int.castRingHom ℂ) thetaWitnessComplex.toVec witnessPolyInt ≠ 0
  rw [← hcompC, RingHom.comp_apply]
  simpa using htoC_inj.ne hev10_ne

/-- `witnessPoly` is a nonzero polynomial in `MvPolynomial (Fin 5) ℂ`. -/
theorem witnessPoly_ne_zero : witnessPoly ≠ 0 := by
  intro h0
  apply eval_thetaWitnessComplex_witnessPoly_ne_zero
  simp [h0]

/-- The complex witness `thetaWitnessComplex` belongs to `genericParams`. -/
theorem thetaWitnessComplex_mem_genericParams : thetaWitnessComplex ∈ genericParams :=
  eval_thetaWitnessComplex_witnessPoly_ne_zero

end WitnessCheck

/-! ### 2. Verification of `(G1)`, `(G2)`, and Euclidean density -/

section GenericityProofs

/-- Every parameter tuple in `genericParams` satisfies `IsNondegComplex`. -/
theorem isNondegComplex_of_mem_genericParams {θ : ChargeParams ℂ} (hθ : θ ∈ genericParams) :
    IsNondegComplex θ := by
  rw [mem_genericParams_iff, witnessPoly_def, MvPolynomial.eval_map] at hθ
  change MvPolynomial.eval₂Hom (Int.castRingHom ℂ) θ.toVec witnessPolyInt ≠ 0 at hθ
  rw [witnessPolyInt_def, map_mul, map_mul, map_mul] at hθ
  have hnondeg : MvPolynomial.eval₂Hom (Int.castRingHom ℂ) θ.toVec nondegPolyInt ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hθ))
  rw [nondegPolyInt_def] at hnondeg
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
    eval₂Hom_X', ChargeParams.toVec_zero, ChargeParams.toVec_one, ChargeParams.toVec_two,
    ChargeParams.toVec_three, ChargeParams.toVec_four] at hnondeg
  rcases mul_ne_zero_iff.mp hnondeg with ⟨h1, hr0⟩
  rcases mul_ne_zero_iff.mp h1 with ⟨h2, hr1⟩
  rcases mul_ne_zero_iff.mp h2 with ⟨h3, ha2⟩
  rcases mul_ne_zero_iff.mp h3 with ⟨h4, ha1⟩
  rcases mul_ne_zero_iff.mp h4 with ⟨h5, ha⟩
  rcases mul_ne_zero_iff.mp h5 with ⟨h6, hz2⟩
  rcases mul_ne_zero_iff.mp h6 with ⟨hb, hz1⟩
  exact ⟨hb, hz1, hz2, ha, ha1, ha2, hr1, hr0⟩

/-- `(G1)` for `(QPoly θ, RHatPoly θ)`: for every `θ ∈ genericParams`, the system
`QPoly θ = RHatPoly θ = 0` has finitely many solutions in `(ℂ*)²`. -/
theorem genericity_G1_RHat {θ : ChargeParams ℂ} (hθ : θ ∈ genericParams) :
    {z : Fin 2 → ℂ | z 0 ≠ 0 ∧ z 1 ≠ 0 ∧
      MvPolynomial.eval z (QPoly θ) = 0 ∧ MvPolynomial.eval z (RHatPoly θ) = 0}.Finite := by
  rw [mem_genericParams_iff, witnessPoly_def, MvPolynomial.eval_map] at hθ
  let evθ : UnivRing →+* ℂ := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) θ.toVec
  have hθ_map : thetaUniv.map evθ = θ := by
    ext <;> simp [thetaUniv_def, evθ]
  have hprod : evθ witnessPolyInt ≠ 0 := hθ
  rw [witnessPolyInt_def, map_mul, map_mul, map_mul] at hprod
  have hG1 : evθ resG1Int ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hprod))
  have hF1 : evθ resF1Int ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  let Rg : ℂ[X] := Polynomial.resultant (toBivarG (QPoly θ)) (toBivarG (RHatPoly θ)) 4 4
  let Rf : ℂ[X] := Polynomial.resultant (toBivarF (QPoly θ)) (toBivarF (RHatPoly θ)) 4 4
  have hRg_ne : Rg ≠ 0 := by
    intro h0
    have hev1 : Rg.eval 1 = 0 := by simp [h0]
    have hEq : Rg.eval 1 = evθ resG1Int := by
      rw [← Polynomial.coe_evalRingHom, ← Polynomial.resultant_map_map,
        map_evalRingHom_toBivarG, map_evalRingHom_toBivarG, resG1Int_def,
        ← Polynomial.resultant_map_map, map_evalFPoly, map_evalFPoly,
        map_QPoly, map_RHatPoly, hθ_map, map_one]
    exact hG1 (hEq.symm.trans hev1)
  have hRf_ne : Rf ≠ 0 := by
    intro h0
    have hev1 : Rf.eval 1 = 0 := by simp [h0]
    have hEq : Rf.eval 1 = evθ resF1Int := by
      rw [← Polynomial.coe_evalRingHom, ← Polynomial.resultant_map_map,
        map_evalRingHom_toBivarF, map_evalRingHom_toBivarF, resF1Int_def,
        ← Polynomial.resultant_map_map, map_evalGPoly, map_evalGPoly,
        map_QPoly, map_RHatPoly, hθ_map, map_one]
    exact hF1 (hEq.symm.trans hev1)
  have hsub : {z : Fin 2 → ℂ | z 0 ≠ 0 ∧ z 1 ≠ 0 ∧
      MvPolynomial.eval z (QPoly θ) = 0 ∧ MvPolynomial.eval z (RHatPoly θ) = 0} ⊆
      {z : Fin 2 → ℂ | z 0 ∈ Rg.roots ∧ z 1 ∈ Rf.roots} := by
    rintro z ⟨_, _, hQz, hRz⟩
    have hz_eq : z = ![z 0, z 1] := by
      ext i; fin_cases i <;> rfl
    have hQfg : MvPolynomial.eval ![z 0, z 1] (QPoly θ) = 0 := hz_eq ▸ hQz
    have hRfg : MvPolynomial.eval ![z 0, z 1] (RHatPoly θ) = 0 := hz_eq ▸ hRz
    have hRg_root : Rg.eval (z 0) = 0 := by
      rw [← Polynomial.coe_evalRingHom, ← Polynomial.resultant_map_map,
        map_evalRingHom_toBivarG, map_evalRingHom_toBivarG]
      exact resultant_eq_zero_of_eval_eq_zero
        ((natDegree_evalFPoly_le (z 0) (QPoly θ)).trans (degreeOf_one_QPoly_le θ))
        ((natDegree_evalFPoly_le (z 0) (RHatPoly θ)).trans (degreeOf_one_RHatPoly_le θ))
        (by rw [eval_evalFPoly, hQfg]) (by rw [eval_evalFPoly, hRfg])
    have hRf_root : Rf.eval (z 1) = 0 := by
      rw [← Polynomial.coe_evalRingHom, ← Polynomial.resultant_map_map,
        map_evalRingHom_toBivarF, map_evalRingHom_toBivarF]
      exact resultant_eq_zero_of_eval_eq_zero
        ((natDegree_evalGPoly_le (z 1) (QPoly θ)).trans (degreeOf_zero_QPoly_le θ))
        ((natDegree_evalGPoly_le (z 1) (RHatPoly θ)).trans (degreeOf_zero_RHatPoly_le θ))
        (by rw [eval_evalGPoly, hQfg]) (by rw [eval_evalGPoly, hRfg])
    exact ⟨(Polynomial.mem_roots hRg_ne).mpr hRg_root, (Polynomial.mem_roots hRf_ne).mpr hRf_root⟩
  refine Set.Finite.subset ?_ hsub
  let prodSet : Set (ℂ × ℂ) := ↑(Rg.roots.toFinset ×ˢ Rf.roots.toFinset)
  have hprod_fin : prodSet.Finite := Finset.finite_toSet _
  refine Set.Finite.of_finite_image (f := fun z : Fin 2 → ℂ ↦ (z 0, z 1)) ?_
    (fun z₁ _ z₂ _ h ↦ by
      ext i; fin_cases i
      · exact congr_arg Prod.fst h
      · exact congr_arg Prod.snd h)
  refine hprod_fin.subset ?_
  rintro ⟨w₀, w₁⟩ ⟨z, ⟨hz0, hz1⟩, hzw⟩
  rw [← hzw]
  simp [prodSet, hz0, hz1]

/-- `(G1)`: for every `θ ∈ genericParams`, the system `QPoly θ = RPoly θ = 0` has finitely many
solutions in `(ℂ*)²`. -/
theorem genericity_G1 {θ : ChargeParams ℂ} (hθ : θ ∈ genericParams) :
    {z : Fin 2 → ℂ | z 0 ≠ 0 ∧ z 1 ≠ 0 ∧
      MvPolynomial.eval z (QPoly θ) = 0 ∧ MvPolynomial.eval z (RPoly θ) = 0}.Finite := by
  have heq : {z : Fin 2 → ℂ | z 0 ≠ 0 ∧ z 1 ≠ 0 ∧
      MvPolynomial.eval z (QPoly θ) = 0 ∧ MvPolynomial.eval z (RPoly θ) = 0} =
      {z : Fin 2 → ℂ | z 0 ≠ 0 ∧ z 1 ≠ 0 ∧
      MvPolynomial.eval z (QPoly θ) = 0 ∧ MvPolynomial.eval z (RHatPoly θ) = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hz0 ↦ and_congr_right fun hz1 ↦ and_congr_right fun hQ ↦ ?_
    have hRT1 := congr_arg (MvPolynomial.eval z) (RTildePoly_eq θ)
    have hRT2 := congr_arg (MvPolynomial.eval z) (RTildePoly_eq_mul_RHatPoly θ)
    simp only [map_sub, map_mul, MvPolynomial.eval_X] at hRT1 hRT2
    rw [hQ, mul_zero, sub_zero] at hRT1
    rw [hRT1] at hRT2
    rw [hRT2]
    simp [hz0, hz1]
  rw [heq]
  exact genericity_G1_RHat hθ

/-- `(G2)`: for every admissible real `θ` with `θ.toComplex ∈ genericParams`, the real contact
curve `QEval θ z = 0` has nonvanishing gradient at every point `z ∈ (ℝ*)²`. -/
theorem genericity_G2 {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (hgen : θ.toComplex ∈ genericParams) {z : ℝ × ℝ} (hz : z.1 ≠ 0 ∧ z.2 ≠ 0)
    (hQ : QEval θ z = 0) :
    QGrad θ z ≠ (0, 0) := by
  intro hGrad
  have hQf_R : MvPolynomial.eval ![z.1, z.2] (pderiv 0 (QPoly θ)) = 0 :=
    congr_arg Prod.fst hGrad
  have hQg_R : MvPolynomial.eval ![z.1, z.2] (pderiv 1 (QPoly θ)) = 0 :=
    congr_arg Prod.snd hGrad
  let f₀ : ℂ := (z.1 : ℂ)
  let g₀ : ℂ := (z.2 : ℂ)
  have map_eval_R_C : ∀ P : MvPolynomial (Fin 2) ℝ,
      MvPolynomial.eval ![f₀, g₀] (P.map (algebraMap ℝ ℂ)) =
        ((MvPolynomial.eval ![z.1, z.2] P : ℝ) : ℂ) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      fin_cases i
      · simp [hp, f₀]
      · simp [hp, g₀]
  have hQ_C : MvPolynomial.eval ![f₀, g₀] (QPoly θ.toComplex) = 0 := by
    rw [ChargeParams.toComplex_def, ← map_QPoly, map_eval_R_C]
    exact congr_arg Complex.ofReal hQ
  have hQf_C : MvPolynomial.eval ![f₀, g₀] (pderiv 0 (QPoly θ.toComplex)) = 0 := by
    rw [ChargeParams.toComplex_def, ← map_QPoly, pderiv_map, map_eval_R_C, hQf_R,
      Complex.ofReal_zero]
  have hQg_C : MvPolynomial.eval ![f₀, g₀] (pderiv 1 (QPoly θ.toComplex)) = 0 := by
    rw [ChargeParams.toComplex_def, ← map_QPoly, pderiv_map, map_eval_R_C, hQg_R,
      Complex.ofReal_zero]
  let evθ : UnivRing →+* ℂ := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) θ.toComplex.toVec
  have hθ_map : thetaUniv.map evθ = θ.toComplex := by
    ext <;> simp [thetaUniv_def, evθ]
  have hnd : IsNondegComplex θ.toComplex := hθ.isNondegComplex
  have hD_ne : evθ denomPolyInt ≠ 0 := by
    have ha1b : (θ.toComplex.a - 1) ^ 2 + θ.toComplex.b ^ 2 ≠ 0 := hnd.2.2.2.2.2.2.1
    have hz2C : θ.toComplex.zeta2 ≠ 0 := hnd.2.2.1
    rw [denomPolyInt_def]
    dsimp only [evθ]
    simp only [map_mul, map_pow, map_add, map_sub, map_one,
      eval₂Hom_X', ChargeParams.toVec_zero, ChargeParams.toVec_one, ChargeParams.toVec_three]
    exact mul_ne_zero ha1b (pow_ne_zero 2 hz2C)
  let φ : LocRing →+* ℂ := IsLocalization.Away.lift denomPolyInt (Ne.isUnit hD_ne)
  have hφ_comp : φ.comp locMap = evθ := IsLocalization.Away.lift_comp denomPolyInt _
  have hφ_eq : ∀ x : UnivRing, φ (locMap x) = evθ x :=
    fun x ↦ IsLocalization.Away.lift_eq denomPolyInt _ x
  have hr2_0 : (r2Univ.map (φ.comp locMap)).eval f₀ = 0 := by
    rw [hφ_comp, r2Univ_def, ← Polynomial.coe_evalRingHom, ← Polynomial.coe_mapRingHom,
      ← RingHom.comp_apply, ← Polynomial.resultant_map_map, ← Polynomial.map_map,
      ← Polynomial.map_map, ← Polynomial.coe_mapRingHom, map_toBivarG, map_toBivarG,
      ← pderiv_map, map_QPoly, hθ_map, Polynomial.coe_mapRingHom, map_evalRingHom_toBivarG,
      map_evalRingHom_toBivarG]
    have hdQ := (natDegree_evalFPoly_le f₀ (QPoly θ.toComplex)).trans
      (degreeOf_one_QPoly_le θ.toComplex)
    have hdQg : (evalFPoly f₀ (pderiv 1 (QPoly θ.toComplex))).natDegree ≤ 3 :=
      (natDegree_evalFPoly_le f₀ _).trans ((degreeOf_pderiv_le 1 1 (QPoly θ.toComplex)).trans
        (by simpa using Nat.sub_le_sub_right (degreeOf_one_QPoly_le θ.toComplex) 1))
    exact resultant_eq_zero_of_eval_eq_zero hdQ hdQg
      (by rw [eval_evalFPoly, hQ_C]) (by rw [eval_evalFPoly, hQg_C])
  have hr4_0 : (r4Univ.map (φ.comp locMap)).eval f₀ = 0 := by
    rw [hφ_comp, r4Univ_def, ← Polynomial.coe_evalRingHom, ← Polynomial.coe_mapRingHom,
      ← RingHom.comp_apply, ← Polynomial.resultant_map_map, ← Polynomial.map_map,
      ← Polynomial.map_map, ← Polynomial.coe_mapRingHom, map_toBivarG, map_toBivarG,
      ← pderiv_map, ← pderiv_map, map_QPoly, hθ_map, Polynomial.coe_mapRingHom,
      map_evalRingHom_toBivarG, map_evalRingHom_toBivarG]
    have hdQf : (evalFPoly f₀ (pderiv 0 (QPoly θ.toComplex))).natDegree ≤ 4 :=
      (natDegree_evalFPoly_le f₀ _).trans ((degreeOf_pderiv_le 0 1 (QPoly θ.toComplex)).trans
        (by simpa using degreeOf_one_QPoly_le θ.toComplex))
    have hdQg : (evalFPoly f₀ (pderiv 1 (QPoly θ.toComplex))).natDegree ≤ 3 :=
      (natDegree_evalFPoly_le f₀ _).trans ((degreeOf_pderiv_le 1 1 (QPoly θ.toComplex)).trans
        (by simpa using Nat.sub_le_sub_right (degreeOf_one_QPoly_le θ.toComplex) 1))
    exact resultant_eq_zero_of_eval_eq_zero hdQf hdQg
      (by rw [eval_evalFPoly, hQf_C]) (by rw [eval_evalFPoly, hQg_C])
  have hw_ne : (wMonic.map φ).eval f₀ ≠ 0 := by
    intro hw0
    have hmul := congr_arg (fun p : LocRing[X] ↦ (p.map φ).eval f₀) C_denom_mul_wMonic
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, hw0, mul_zero] at hmul
    have hxi3_fg : MvPolynomial.eval ![f₀, (0 : ℂ)] (xi3Poly θ.toComplex) =
        MvPolynomial.eval ![f₀, g₀] (xi3Poly θ.toComplex) := by
      simp [xi3Poly_def]
    have hxi3_val : ((xi3Univ.map locMap).map φ).eval f₀ = ((xi3Eval θ z.1 : ℝ) : ℂ) := by
      rw [Polynomial.map_map, hφ_comp, xi3Univ_def, map_evalGPoly, map_xi3Poly, hθ_map,
        eval_evalGPoly, map_zero, hxi3_fg, ChargeParams.toComplex_def, ← map_xi3Poly,
        map_eval_R_C, eval_xi3Poly]
    rw [hxi3_val] at hmul
    have hf0_ne : f₀ ≠ 0 := Complex.ofReal_ne_zero.mpr hz.1
    have hxi3_ne : ((xi3Eval θ z.1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (xi3Eval_pos hθ z.1).ne'
    exact mul_ne_zero hf0_ne hxi3_ne hmul.symm
  have hq2_0 : (q2Loc.map φ).eval f₀ = 0 := by
    have hmul := congr_arg (fun p : LocRing[X] ↦ (p.map φ).eval f₀) wMonic_mul_q2Loc
    rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_map, hr2_0] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hw_ne
  have hq4_0 : (q4Loc.map φ).eval f₀ = 0 := by
    have hmul := congr_arg (fun p : LocRing[X] ↦ (p.map φ).eval f₀) wMonic_mul_q4Loc
    rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_map, hr4_0] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hw_ne
  have hresLoc_0 : φ resFLoc = 0 := by
    rw [resFLoc_def, ← Polynomial.resultant_map_map]
    exact resultant_eq_zero_of_eval_eq_zero
      (Polynomial.natDegree_map_le.trans natDegree_q2Loc_le)
      (Polynomial.natDegree_map_le.trans natDegree_q4Loc_le)
      hq2_0 hq4_0
  have hresPoly_0 : evθ resFPolyInt = 0 := by
    obtain ⟨k, hsec⟩ := resFLoc_mul_denom_pow
    have hsec' := congr_arg φ hsec
    rw [map_mul, hφ_eq, hφ_eq, hresLoc_0, zero_mul] at hsec'
    exact hsec'.symm
  rw [mem_genericParams_iff, witnessPoly_def, MvPolynomial.eval_map] at hgen
  change evθ witnessPolyInt ≠ 0 at hgen
  rw [witnessPolyInt_def, map_mul, hresPoly_0, mul_zero] at hgen
  exact hgen rfl

/-- Euclidean density of generic admissible parameters: every admissible real parameter tuple lies
in the closure of `{θ : ChargeParams ℝ | IsAdmissible θ ∧ θ.toComplex ∈ genericParams}`. -/
theorem genericity_dense (θ₀ : ChargeParams ℝ) (hθ₀ : IsAdmissible θ₀) :
    θ₀ ∈ closure {θ : ChargeParams ℝ | IsAdmissible θ ∧ θ.toComplex ∈ genericParams} := by
  let θLine : ℝ → ChargeParams ℝ := fun t ↦
    ⟨(1 - t) * θ₀.a + t * thetaWitnessReal.a,
     (1 - t) * θ₀.b + t * thetaWitnessReal.b,
     (1 - t) * θ₀.zeta1 + t * thetaWitnessReal.zeta1,
     (1 - t) * θ₀.zeta2 + t * thetaWitnessReal.zeta2,
     (1 - t) * θ₀.alpha + t * thetaWitnessReal.alpha⟩
  have hcont : Continuous θLine :=
    continuous_induced_rng.mpr (continuous_pi fun i ↦ by
      fin_cases i <;> dsimp [θLine] <;> fun_prop)
  have h0 : θLine 0 = θ₀ := by
    ext <;> simp [θLine]
  have h1 : θLine 1 = thetaWitnessReal := by
    ext <;> simp [θLine]
  have htend : Filter.Tendsto θLine (nhdsWithin 0 (Set.Ioi 0)) (nhds θ₀) := by
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let vecLine : Fin 5 → ℂ[X] := fun i ↦
    Polynomial.C (θ₀.toComplex.toVec i) * (1 - Polynomial.X) +
      Polynomial.C (thetaWitnessComplex.toVec i) * Polynomial.X
  let PLine : ℂ[X] := MvPolynomial.eval₂ Polynomial.C vecLine witnessPoly
  have hPLine_eval : ∀ t : ℝ,
      PLine.eval (t : ℂ) = MvPolynomial.eval (θLine t).toComplex.toVec witnessPoly := by
    intro t
    dsimp [PLine]
    induction witnessPoly using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
    | mul_X p i hp =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, hp,
        MvPolynomial.eval_mul, MvPolynomial.eval_X]
      congr 1
      fin_cases i <;>
        simp [vecLine, θLine, ChargeParams.toComplex_def,
          thetaWitnessReal_def, thetaWitnessComplex_def] <;>
        ring
  have hPLine_ne : PLine ≠ 0 := by
    intro h0_poly
    have h1_eval : PLine.eval ((1 : ℝ) : ℂ) = 0 := by simp [h0_poly]
    rw [hPLine_eval 1, h1, toComplex_thetaWitnessReal] at h1_eval
    exact eval_thetaWitnessComplex_witnessPoly_ne_zero h1_eval
  have hroots_fin : {t : ℝ | PLine.eval (t : ℂ) = 0}.Finite := by
    refine Set.Finite.of_finite_image (f := Complex.ofReal) ?_
      (fun x _ y _ h ↦ Complex.ofReal_injective h)
    refine PLine.roots.toFinset.finite_toSet.subset ?_
    rintro w ⟨t, ht, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPLine_ne).mpr ht)
  have hev_gen : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (θLine t).toComplex ∈ genericParams := by
    have hne0 :
        ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∉ {t : ℝ | PLine.eval (t : ℂ) = 0} := by
      let S := {t : ℝ | PLine.eval (t : ℂ) = 0} \ {0}
      have hS_closed : IsClosed S := (hroots_fin.subset Set.sdiff_subset).isClosed
      have h0_mem : (0 : ℝ) ∈ Sᶜ := by simp [S]
      have hnhds : Sᶜ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        nhdsWithin_le_nhds (hS_closed.isOpen_compl.mem_nhds h0_mem)
      filter_upwards [hnhds, self_mem_nhdsWithin] with t htS htIoi ht_mem
      exact htS ⟨ht_mem, ne_of_gt htIoi⟩
    filter_upwards [hne0] with t ht
    rw [mem_genericParams_iff, ← hPLine_eval t]
    exact ht
  have hev_adm : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), IsAdmissible (θLine t) := by
    rcases hθ₀ with ⟨hb0, hz1_0, hz2_0, ha0⟩
    rcases isAdmissible_thetaWitnessReal with ⟨_, hz1_1, hz2_1, ha1⟩
    have hb_cont : Continuous (fun t : ℝ ↦ (θLine t).b) := by
      dsimp [θLine]; fun_prop
    have hb_nhds : {t : ℝ | (θLine t).b ≠ 0} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
      have h0b : (θLine 0).b ≠ 0 := by simpa [θLine] using hb0
      exact nhdsWithin_le_nhds (hb_cont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds h0b))
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      inter_mem_nhdsWithin (Set.Ioi 0) (isOpen_Iio.mem_nhds zero_lt_one)
    filter_upwards [hb_nhds, hIoo] with t hbt ⟨ht0, ht1⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    refine ⟨hbt, ?_, ?_, ?_⟩
    · dsimp [θLine]; positivity
    · dsimp [θLine]; positivity
    · dsimp [θLine]; positivity
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact mem_closure_of_tendsto htend (hev_adm.and hev_gen)

/-- Subtype form of Euclidean density: generic parameters are dense in the subspace of
admissible real parameters. -/
theorem dense_genericParams_subtype :
    Dense {θ : {θ : ChargeParams ℝ // IsAdmissible θ} | θ.1.toComplex ∈ genericParams} := by
  rw [dense_iff_closure_eq]
  ext ⟨θ₀, hθ₀⟩
  simp only [Set.mem_univ, iff_true]
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_induced, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨θ₁, hθ₁V, hθ₁_adm, hθ₁_gen⟩ :=
    mem_closure_iff_nhds.mp (genericity_dense θ₀ hθ₀) V hV
  exact ⟨⟨θ₁, hθ₁_adm⟩, hVU hθ₁V, hθ₁_gen⟩

end GenericityProofs

end Papers.arxiv_2607_28785

end
