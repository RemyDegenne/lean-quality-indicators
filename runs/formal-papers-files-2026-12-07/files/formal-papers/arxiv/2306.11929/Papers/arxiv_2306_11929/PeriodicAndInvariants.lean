module
/- Source paper attribution (adapted work):
George Spahn and Doron Zeilberger, "Experimenting with Discrete Dynamical Systems",
arXiv:2306.11929 (2023-06-20; manuscript dated 2023-06-21, staged without version-pinned
metadata), https://arxiv.org/abs/2306.11929.
Copyright © 2023 George Spahn and Doron Zeilberger.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2306_11929.Defs
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Periodic Difference Equations, Generalized Lyness Invariants, and Discriminant Bounds

This module formalizes the Sections *Periodic Difference Equations* and
*Automated Discovery of Invariants that Imply that Every Solution is Bounded* from
George Spahn and Doron Zeilberger, *Experimenting with Discrete Dynamical Systems*
(`arXiv:2306.11929`):

1. **Second- and third-order Lyness periodicity**: explicit rational formulas along one full
   cycle and global periodicity (`Function.Periodic` of period `5` for `lyness2Step` and period
   `8` for `lyness3Step`).
2. **Fourth-order Lyness non-unit check**: modular arithmetic certificate in `ZMod 65537`
   verifying that the orbit of `lyness4Step` from `![1, 1, 1, 1]` never takes the value `1`
   at any index `n ∈ Set.Icc 4 1004`.
3. **Generalized Lyness invariants and boundedness**: conserved rational invariants
   `genLyness2Invariant` and `genLynessInvariant` for arbitrary order `k + 1`, nonnegative
   polynomial numerators `genLyness2Poly` and `genLynessPoly` with positive constant and
   dominating monomials, and uniform orbit boundedness via
   `Dynamics.bounded_of_mvPolynomial_div_prod_invariant` (covering all orders `1 ≤ m ≤ 8`).
4. **Discriminant a priori bounds**: quadratic relation, discriminant nonnegativity,
   discriminant inequality, and explicit closed-form a priori lower and upper bounds for the
   second-order generalized Lyness equation.

## Source correspondence

Corresponds to `main.tex`, lines 563–659.
-/

public section

namespace Papers.arxiv_2306_11929

/-! ### 1. Periodic Difference Equations (orders 2, 3, and 4) -/

section PeriodicDifferenceEquations

private lemma periodic_of_delayOrbit_shift_eq {m p : ℕ} {F : (Fin m → ℝ) → ℝ}
    {init : Fin m → ℝ} (h : ∀ i : Fin m, Dynamics.delayOrbit F init (p + i.1) = init i) :
    Function.Periodic (Dynamics.delayOrbit F init) p := by
  let y := Dynamics.delayOrbit F init
  have hz : Dynamics.IsDelaySolution F (fun n ↦ y (p + n)) :=
    (Dynamics.isDelaySolution_delayOrbit F init).shift p
  have hinit_eq : (fun i : Fin m ↦ y (p + i.1)) = init := funext h
  have hseq : (fun n ↦ y (p + n)) = y := by
    rw [Dynamics.eq_delayOrbit_of_isDelaySolution hz, hinit_eq]
  intro n
  simpa only [Nat.add_comm n p] using congrFun hseq n

private lemma lyness2_step_eq (a b : ℝ) (n : ℕ) :
    Dynamics.delayOrbit lyness2Step ![a, b] (n + 2) =
      (1 + Dynamics.delayOrbit lyness2Step ![a, b] (n + 1)) /
        Dynamics.delayOrbit lyness2Step ![a, b] n := by
  simpa only [lyness2Step_apply, Fin.val_one, Fin.val_zero, Nat.add_zero] using
    Dynamics.delayOrbit_add lyness2Step ![a, b] n

/-- Exact rational orbit values of the second-order Lyness equation `lyness2Step` from generic
nondegenerate initial values `![a, b]` over indices `0..6`. -/
theorem lyness2_orbit_formula {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hb1 : 1 + b ≠ 0)
    (ha1 : 1 + a ≠ 0) (hab1 : a + 1 + b ≠ 0) :
    let y := Dynamics.delayOrbit lyness2Step ![a, b]
    y 0 = a ∧ y 1 = b ∧ y 2 = (1 + b) / a ∧ y 3 = (a + 1 + b) / (a * b) ∧
      y 4 = (a + 1) / b ∧ y 5 = a ∧ y 6 = b := by
  intro y
  have ha1' : a + 1 ≠ 0 := by rw [add_comm]; exact ha1
  have hstep : ∀ n, y (n + 2) = (1 + y (n + 1)) / y n := lyness2_step_eq a b
  have hy0 : y 0 = a := by dsimp only [y]; rw [Dynamics.delayOrbit_lt _ _ (by decide)]; rfl
  have hy1 : y 1 = b := by dsimp only [y]; rw [Dynamics.delayOrbit_lt _ _ (by decide)]; rfl
  have hy2 : y 2 = (1 + b) / a := by rw [hstep 0, hy1, hy0]
  have hy3 : y 3 = (a + 1 + b) / (a * b) := by rw [hstep 1, hy2, hy1]; field_simp [ha, hb]; ring
  have hy4 : y 4 = (a + 1) / b := by rw [hstep 2, hy3, hy2]; field_simp [ha, hb, hb1]; ring
  have hy5 : y 5 = a := by rw [hstep 3, hy4, hy3]; field_simp [ha, hb, hab1]; ring
  have hy6 : y 6 = b := by rw [hstep 4, hy5, hy4]; field_simp [hb, ha1']; ring
  exact ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩

/-- Every positive trajectory of the second-order Lyness equation `lyness2Step` is
`5`-periodic. -/
theorem lyness2_periodic (init : Fin 2 → ℝ) (hinit : ∀ i : Fin 2, 0 < init i) :
    Function.Periodic (Dynamics.delayOrbit lyness2Step init) 5 := by
  have ha := hinit 0; have hb := hinit 1
  have hvec : init = ![init 0, init 1] := by ext i; fin_cases i <;> rfl
  have hform := lyness2_orbit_formula ha.ne' hb.ne' (by positivity) (by positivity)
    (by positivity)
  rw [← hvec] at hform
  rcases hform with ⟨_, _, _, _, _, hy5, hy6⟩
  refine periodic_of_delayOrbit_shift_eq fun i ↦ ?_
  fin_cases i <;> [simpa using hy5; simpa using hy6]

private lemma lyness3_step_eq (a b c : ℝ) (n : ℕ) :
    Dynamics.delayOrbit lyness3Step ![a, b, c] (n + 3) =
      (1 + Dynamics.delayOrbit lyness3Step ![a, b, c] (n + 2) +
        Dynamics.delayOrbit lyness3Step ![a, b, c] (n + 1)) /
        Dynamics.delayOrbit lyness3Step ![a, b, c] n := by
  simpa only [lyness3Step_apply, Fin.val_two, Fin.val_one, Fin.val_zero, Nat.add_zero] using
    Dynamics.delayOrbit_add lyness3Step ![a, b, c] n

/-- Exact rational orbit values of the third-order Lyness equation `lyness3Step` from generic
nondegenerate initial values `![a, b, c]` over indices `0..10`. -/
theorem lyness3_orbit_formula {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h1cb : 1 + c + b ≠ 0) (ha1b : a + 1 + b ≠ 0) (hN4 : c * a + a + b + c + 1 ≠ 0)
    (hN5 : a * b + c * a + b ^ 2 + b * c + a + 2 * b + c + 1 ≠ 0) :
    let y := Dynamics.delayOrbit lyness3Step ![a, b, c]
    y 0 = a ∧ y 1 = b ∧ y 2 = c ∧ y 3 = (1 + c + b) / a ∧
      y 4 = (c * a + a + b + c + 1) / (a * b) ∧
      y 5 = (a * b + c * a + b ^ 2 + b * c + a + 2 * b + c + 1) / (a * b * c) ∧
      y 6 = (c * a + a + b + c + 1) / (b * c) ∧
      y 7 = (a + 1 + b) / c ∧ y 8 = a ∧ y 9 = b ∧ y 10 = c := by
  intro y
  have hstep : ∀ n, y (n + 3) = (1 + y (n + 2) + y (n + 1)) / y n := lyness3_step_eq a b c
  have hy0 : y 0 = a := by dsimp only [y]; rw [Dynamics.delayOrbit_lt _ _ (by decide)]; rfl
  have hy1 : y 1 = b := by dsimp only [y]; rw [Dynamics.delayOrbit_lt _ _ (by decide)]; rfl
  have hy2 : y 2 = c := by dsimp only [y]; rw [Dynamics.delayOrbit_lt _ _ (by decide)]; rfl
  have hy3 : y 3 = (1 + c + b) / a := by rw [hstep 0, hy2, hy1, hy0]
  have hy4 : y 4 = (c * a + a + b + c + 1) / (a * b) := by
    rw [hstep 1, hy3, hy2, hy1]; field_simp [ha, hb]; ring
  have hy5 : y 5 = (a * b + c * a + b ^ 2 + b * c + a + 2 * b + c + 1) / (a * b * c) := by
    rw [hstep 2, hy4, hy3, hy2]; field_simp [ha, hb, hc]; ring
  have hy6 : y 6 = (c * a + a + b + c + 1) / (b * c) := by
    rw [hstep 3, hy5, hy4, hy3]
    have hnum : 1 + (c * a + a + b + c + 1) / (a * b) +
        (a * b + c * a + b ^ 2 + b * c + a + 2 * b + c + 1) / (a * b * c) =
        ((c * a + a + b + c + 1) / (b * c)) * ((1 + c + b) / a) := by
      field_simp [ha, hb, hc]; ring
    rw [add_assoc (1 : ℝ), ← add_comm ((c * a + a + b + c + 1) / (a * b)), ← add_assoc, hnum,
      mul_div_cancel_right₀ _ (div_ne_zero h1cb ha)]
  have hy7 : y 7 = (a + 1 + b) / c := by
    rw [hstep 4, hy6, hy5, hy4]
    have hnum : 1 + (c * a + a + b + c + 1) / (b * c) +
        (a * b + c * a + b ^ 2 + b * c + a + 2 * b + c + 1) / (a * b * c) =
        ((a + 1 + b) / c) * ((c * a + a + b + c + 1) / (a * b)) := by
      field_simp [ha, hb, hc]; ring
    rw [hnum, mul_div_cancel_right₀ _ (div_ne_zero hN4 (mul_ne_zero ha hb))]
  have hy8 : y 8 = a := by
    rw [hstep 5, hy7, hy6, hy5]
    have hnum : 1 + (a + 1 + b) / c + (c * a + a + b + c + 1) / (b * c) =
        a * ((a * b + c * a + b ^ 2 + b * c + a + 2 * b + c + 1) / (a * b * c)) := by
      field_simp [ha, hb, hc]; ring
    rw [hnum, mul_div_cancel_right₀ _ (div_ne_zero hN5 (mul_ne_zero (mul_ne_zero ha hb) hc))]
  have hy9 : y 9 = b := by
    rw [hstep 6, hy8, hy7, hy6]
    have hnum : 1 + a + (a + 1 + b) / c = b * ((c * a + a + b + c + 1) / (b * c)) := by
      field_simp [hb, hc]; ring
    rw [hnum, mul_div_cancel_right₀ _ (div_ne_zero hN4 (mul_ne_zero hb hc))]
  have hy10 : y 10 = c := by
    rw [hstep 7, hy9, hy8, hy7]
    have hnum : 1 + b + a = c * ((a + 1 + b) / c) := by field_simp [hc]; ring
    rw [hnum, mul_div_cancel_right₀ _ (div_ne_zero ha1b hc)]
  exact ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10⟩

/-- Every positive trajectory of the third-order Lyness equation `lyness3Step` is `8`-periodic. -/
theorem lyness3_periodic (init : Fin 3 → ℝ) (hinit : ∀ i : Fin 3, 0 < init i) :
    Function.Periodic (Dynamics.delayOrbit lyness3Step init) 8 := by
  have ha := hinit 0; have hb := hinit 1; have hc := hinit 2
  have hvec : init = ![init 0, init 1, init 2] := by ext i; fin_cases i <;> rfl
  have hform := lyness3_orbit_formula ha.ne' hb.ne' hc.ne' (by positivity) (by positivity)
    (by positivity) (by positivity)
  rw [← hvec] at hform
  rcases hform with ⟨_, _, _, _, _, _, _, _, hy8, hy9, hy10⟩
  refine periodic_of_delayOrbit_shift_eq fun i ↦ ?_
  fin_cases i <;> [simpa using hy8; simpa using hy9; simpa using hy10]

private instance instFactPrime65537 : Fact (Nat.Prime 65537) := ⟨by norm_num⟩

private def GoodMod (x : ℝ) (r : ZMod 65537) : Prop :=
  ∃ a b : ℤ, x = (a : ℝ) / b ∧ (b : ZMod 65537) ≠ 0 ∧ (a : ZMod 65537) = (b : ZMod 65537) * r

private lemma goodMod_one : GoodMod 1 1 := ⟨1, 1, by norm_num, by decide, by decide⟩

private lemma goodMod_ne_one {x : ℝ} {r : ZMod 65537} (hg : GoodMod x r) (hr : r ≠ 1) :
    x ≠ 1 := by
  intro hx
  rcases hg with ⟨a, b, hab, hb0, hmod⟩
  have hb_real : (b : ℝ) ≠ 0 := fun h ↦ hb0 (by simp [Int.cast_eq_zero.mp h])
  have hab_real : (a : ℝ) = b := by rw [hx] at hab; field_simp [hb_real] at hab; exact hab.symm
  rw [Int.cast_injective hab_real] at hmod
  exact hr (mul_left_cancel₀ hb0 (by simpa only [mul_one] using hmod)).symm

private def mulSqStep65537 (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 * p.1 % 65537, p.2 * p.1 % 65537)

private def modInv65537 (a : ℕ) : ℕ :=
  (mulSqStep65537^[16] (a % 65537, 1)).2

private lemma mulSqStep65537_zmod (a n : ℕ) :
    ((mulSqStep65537^[n] (a % 65537, 1)).1 : ZMod 65537) = (a : ZMod 65537) ^ (2 ^ n) ∧
    ((mulSqStep65537^[n] (a % 65537, 1)).2 : ZMod 65537) = (a : ZMod 65537) ^ (2 ^ n - 1) := by
  induction n with
  | zero => simp [ZMod.natCast_mod]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨ih1, ih2⟩
    simp only [mulSqStep65537, ZMod.natCast_mod, Nat.cast_mul]
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    exact ⟨by rw [ih1, ← pow_add, pow_succ, Nat.mul_two],
      by rw [ih2, ih1, ← pow_add]; congr 1; omega⟩

private lemma modInv65537_zmod (a : ℕ) :
    (modInv65537 a : ZMod 65537) = (a : ZMod 65537) ^ 65535 := by
  simpa only [modInv65537, show 2 ^ 16 - 1 = 65535 by norm_num] using
    (mulSqStep65537_zmod a 16).2

private lemma goodMod_lyness4_step {x₀ x₁ x₂ x₃ : ℝ} {r₀ r₁ r₂ r₃ : ℕ}
    (h0 : GoodMod x₀ r₀) (h1 : GoodMod x₁ r₁) (h2 : GoodMod x₂ r₂) (h3 : GoodMod x₃ r₃)
    (hr0 : (r₀ : ZMod 65537) ≠ 0) :
    let rn := (1 + r₃ + r₂ + r₁) * modInv65537 r₀ % 65537
    GoodMod ((1 + x₃ + x₂ + x₁) / x₀) rn := by
  rcases h0 with ⟨a₀, b₀, hx0, hb0, hm0⟩
  rcases h1 with ⟨a₁, b₁, hx1, hb1, hm1⟩
  rcases h2 with ⟨a₂, b₂, hx2, hb2, hm2⟩
  rcases h3 with ⟨a₃, b₃, hx3, hb3, hm3⟩
  have ha0_mod : (a₀ : ZMod 65537) ≠ 0 := by rw [hm0]; exact mul_ne_zero hb0 hr0
  have hz_ne_real : ∀ z : ℤ, (z : ZMod 65537) ≠ 0 → (z : ℝ) ≠ 0 :=
    fun z hz hzr ↦ hz (by simp [Int.cast_eq_zero.mp hzr])
  let A : ℤ := (b₁ * b₂ * b₃ + a₃ * b₁ * b₂ + a₂ * b₁ * b₃ + a₁ * b₂ * b₃) * b₀
  let B : ℤ := a₀ * b₁ * b₂ * b₃
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [hx0, hx1, hx2, hx3]; push_cast [A, B]
    field_simp [hz_ne_real b₀ hb0, hz_ne_real b₁ hb1, hz_ne_real b₂ hb2, hz_ne_real b₃ hb3,
      hz_ne_real a₀ ha0_mod]
  · push_cast [B]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha0_mod hb1) hb2) hb3
  · have hflt : (r₀ : ZMod 65537) * (modInv65537 r₀ : ZMod 65537) = 1 := by
      rw [modInv65537_zmod, ← pow_succ']; exact ZMod.pow_card_sub_one_eq_one hr0
    simp only [ZMod.natCast_mod]; push_cast [A, B]; rw [hm0, hm1, hm2, hm3]
    calc (((b₁ : ZMod 65537) * b₂ * b₃ + b₃ * r₃ * b₁ * b₂ + b₂ * r₂ * b₁ * b₃ +
            b₁ * r₁ * b₂ * b₃) * b₀)
        = (b₀ : ZMod 65537) * b₁ * b₂ * b₃ * (1 + r₃ + r₂ + r₁) * 1 := by ring
      _ = (b₀ : ZMod 65537) * b₁ * b₂ * b₃ * (1 + r₃ + r₂ + r₁) *
            ((r₀ : ZMod 65537) * (modInv65537 r₀ : ZMod 65537)) := by rw [hflt]
      _ = (b₀ : ZMod 65537) * r₀ * b₁ * b₂ * b₃ *
            ((1 + r₃ + r₂ + r₁) * (modInv65537 r₀ : ZMod 65537)) := by ring

private def checkLyness4Step (s : ℕ × ℕ × ℕ × ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  let r0 := s.1 % 65537
  if r0 == 0 then none
  else
    let rn := (1 + s.2.2.2 + s.2.2.1 + s.2.1) * modInv65537 r0 % 65537
    if rn == 1 then none else some (s.2.1, s.2.2.1, s.2.2.2, rn)

private def checkLyness4Tree : ℕ → ℕ × ℕ × ℕ × ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | 0, s => checkLyness4Step s
  | d + 1, s => match checkLyness4Tree d s with | none => none | some s' => checkLyness4Tree d s'

private theorem checkLyness4Tree_10 : (checkLyness4Tree 10 (1, 1, 1, 1)).isSome = true := rfl

private lemma checkLyness4Step_sound (y : ℕ → ℝ) (hy : Dynamics.IsDelaySolution lyness4Step y)
    {k : ℕ} {s s' : ℕ × ℕ × ℕ × ℕ} (hchk : checkLyness4Step s = some s')
    (g0 : GoodMod (y k) s.1) (g1 : GoodMod (y (k + 1)) s.2.1)
    (g2 : GoodMod (y (k + 2)) s.2.2.1) (g3 : GoodMod (y (k + 3)) s.2.2.2) :
    y (k + 4) ≠ 1 ∧ GoodMod (y (k + 1)) s'.1 ∧ GoodMod (y (k + 2)) s'.2.1 ∧
      GoodMod (y (k + 3)) s'.2.2.1 ∧ GoodMod (y (k + 4)) s'.2.2.2 := by
  simp only [checkLyness4Step] at hchk
  have hr0_ne : s.1 % 65537 ≠ 0 := fun h ↦ by simp [h] at hchk
  have hr0_zmod : (s.1 : ZMod 65537) ≠ 0 :=
    fun h ↦ hr0_ne (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff s.1 65537).mp h))
  rw [beq_false_of_ne hr0_ne] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set rn := (1 + s.2.2.2 + s.2.2.1 + s.2.1) * modInv65537 (s.1 % 65537) % 65537
  have hrn_ne : rn ≠ 1 := fun h ↦ by simp [h] at hchk
  rw [beq_false_of_ne hrn_ne] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
  have hstep : y (k + 4) = (1 + y (k + 3) + y (k + 2) + y (k + 1)) / y k := by
    simpa [lyness4Step_apply] using hy k
  have hg4 : GoodMod (y (k + 4)) rn := by
    rw [hstep]
    exact goodMod_lyness4_step
      (by simpa only [ZMod.natCast_mod] using g0 : GoodMod (y k) (s.1 % 65537 : ℕ))
      g1 g2 g3 (by simpa only [ZMod.natCast_mod] using hr0_zmod)
  have hrn_zmod : (rn : ZMod 65537) ≠ 1 := fun h ↦ hrn_ne <| by
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), ZMod.val_one] at hval
  exact ⟨goodMod_ne_one hg4 hrn_zmod, g1, g2, g3, hg4⟩

private lemma checkLyness4Tree_sound (y : ℕ → ℝ) (hy : Dynamics.IsDelaySolution lyness4Step y)
    (d : ℕ) :
    ∀ (k : ℕ) (s s' : ℕ × ℕ × ℕ × ℕ), checkLyness4Tree d s = some s' →
      GoodMod (y k) s.1 → GoodMod (y (k + 1)) s.2.1 →
      GoodMod (y (k + 2)) s.2.2.1 → GoodMod (y (k + 3)) s.2.2.2 →
      (∀ m : ℕ, k + 4 ≤ m → m < k + 4 + 2 ^ d → y m ≠ 1) ∧
        GoodMod (y (k + 2 ^ d)) s'.1 ∧ GoodMod (y (k + 2 ^ d + 1)) s'.2.1 ∧
        GoodMod (y (k + 2 ^ d + 2)) s'.2.2.1 ∧ GoodMod (y (k + 2 ^ d + 3)) s'.2.2.2 := by
  induction d with
  | zero =>
    intro k s s' hchk g0 g1 g2 g3
    obtain ⟨hne, hg1, hg2, hg3, hg4⟩ := checkLyness4Step_sound y hy hchk g0 g1 g2 g3
    exact ⟨fun m hm1 hm2 ↦ by rw [show m = k + 4 by omega]; exact hne, hg1, hg2, hg3, hg4⟩
  | succ d ih =>
    intro k s s' hchk g0 g1 g2 g3
    simp only [checkLyness4Tree] at hchk
    cases hleft : checkLyness4Tree d s with
    | none => rw [hleft] at hchk; cases hchk
    | some s₁ =>
      rw [hleft] at hchk
      obtain ⟨hL, g1_0, g1_1, g1_2, g1_3⟩ := ih k s s₁ hleft g0 g1 g2 g3
      obtain ⟨hR, g2_0, g2_1, g2_2, g2_3⟩ := ih (k + 2 ^ d) s₁ s' hchk g1_0 g1_1 g1_2 g1_3
      rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ, Nat.mul_two]]
      refine ⟨fun m hm1 hm2 ↦ ?_, by simpa only [Nat.add_assoc] using g2_0,
        by simpa only [Nat.add_assoc] using g2_1, by simpa only [Nat.add_assoc] using g2_2,
        by simpa only [Nat.add_assoc] using g2_3⟩
      by_cases hlt : m < k + 4 + 2 ^ d
      · exact hL m hm1 hlt
      · exact hR m (by omega) (by omega)

/-- For the fourth-order Lyness recurrence `lyness4Step` with initial values `![1, 1, 1, 1]`,
no term `y n` with `4 ≤ n ≤ 1004` equals `1`. -/
theorem lyness4_unit_not_one :
    ∀ n ∈ Set.Icc 4 1004, Dynamics.delayOrbit lyness4Step ![1, 1, 1, 1] n ≠ 1 := by
  intro n hn
  have hinit : ∀ j : Fin 4, GoodMod (Dynamics.delayOrbit lyness4Step ![1, 1, 1, 1] j.1) 1 := by
    intro j
    have hj : Dynamics.delayOrbit lyness4Step ![1, 1, 1, 1] j.1 = 1 := by
      rw [Dynamics.delayOrbit_lt _ _ j.isLt]; fin_cases j <;> rfl
    rw [hj]
    exact goodMod_one
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp checkLyness4Tree_10
  exact (checkLyness4Tree_sound (Dynamics.delayOrbit lyness4Step ![1, 1, 1, 1])
    (Dynamics.isDelaySolution_delayOrbit lyness4Step _) 10 0 (1, 1, 1, 1) s' hs'
    (hinit 0) (hinit 1) (hinit 2) (hinit 3)).1 n hn.1 (lt_of_le_of_lt hn.2 (by norm_num))

end PeriodicDifferenceEquations

/-! ### 2. Generalized Lyness Invariant, Boundedness, and Discriminant Bounds -/

section GeneralizedLynessInvariants

/-- Conserved invariant of the second-order generalized Lyness equation
$x_{n+1} = (p + x_n) / x_{n-1}$: `I(u, v) = (p + u + v) * (1 + 1 / u) * (1 + 1 / v)`. -/
@[expose] noncomputable def genLyness2Invariant (p u v : ℝ) : ℝ :=
  (p + u + v) * (1 + 1 / u) * (1 + 1 / v)

/-- Definitional unfolding of `genLyness2Invariant`. -/
theorem genLyness2Invariant_def (p : ℝ) :
    genLyness2Invariant p = fun u v : ℝ ↦ (p + u + v) * (1 + 1 / u) * (1 + 1 / v) := rfl

/-- Pointwise evaluation formula for `genLyness2Invariant`. -/
@[simp, grind =]
theorem genLyness2Invariant_apply (p u v : ℝ) :
    genLyness2Invariant p u v = (p + u + v) * (1 + 1 / u) * (1 + 1 / v) := rfl

/-- One-step algebraic conservation identity for `genLyness2Invariant`. -/
theorem genLyness2Invariant_step {p u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hpv : p + v ≠ 0) :
    genLyness2Invariant p v ((p + v) / u) = genLyness2Invariant p u v := by
  simp only [genLyness2Invariant_apply]; field_simp [hu, hv, hpv]; ring

/-- Along every positive orbit of `genLyness2Step p` (`0 < p`), `genLyness2Invariant p` is
constant. -/
theorem genLyness2Invariant_conserved {p : ℝ} (hp : 0 < p) {init : Fin 2 → ℝ}
    (hinit : ∀ i : Fin 2, 0 < init i) (n : ℕ) :
    let y := Dynamics.delayOrbit (genLyness2Step p) init
    genLyness2Invariant p (y n) (y (n + 1)) = genLyness2Invariant p (init 0) (init 1) := by
  intro y
  induction n with
  | zero =>
    rw [show y 0 = init 0 from Dynamics.delayOrbit_lt _ _ (by decide), Nat.zero_add,
      show y 1 = init 1 from Dynamics.delayOrbit_lt _ _ (by decide)]
  | succ n ih =>
    have hyn : 0 < y n := delayOrbit_genLyness2Step_pos hp hinit n
    have hyn1 : 0 < y (n + 1) := delayOrbit_genLyness2Step_pos hp hinit (n + 1)
    have hstep : y (n + 2) = (p + y (n + 1)) / y n := by
      dsimp only [y]
      simpa only [genLyness2Step_apply, Fin.val_one, Fin.val_zero, Nat.add_zero] using
        Dynamics.delayOrbit_add (genLyness2Step p) init n
    rw [show n + 1 + 1 = n + 2 by rfl, hstep,
      genLyness2Invariant_step hyn.ne' hyn1.ne' (add_pos hp hyn1).ne', ih]

/-- Polynomial numerator of `genLyness2Invariant p`:
`P(X₀, X₁) = (p + X₀ + X₁)(X₀ + 1)(X₁ + 1)`. -/
@[expose] noncomputable def genLyness2Poly (p : ℝ) : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.C p + MvPolynomial.X 0 + MvPolynomial.X 1) *
    (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1)

/-- Definitional unfolding of `genLyness2Poly`. -/
theorem genLyness2Poly_def (p : ℝ) :
    genLyness2Poly p =
      (MvPolynomial.C p + MvPolynomial.X 0 + MvPolynomial.X 1) *
        (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) := rfl

/-- Pointwise evaluation formula for `genLyness2Poly`. -/
@[simp, grind =]
theorem genLyness2Poly_apply (p : ℝ) :
    genLyness2Poly p =
      (MvPolynomial.C p + MvPolynomial.X 0 + MvPolynomial.X 1) *
        (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) := rfl

/-- Rational representation
`genLyness2Invariant p u v = (genLyness2Poly p).eval ![u, v] / (u * v)` for `u ≠ 0` and `v ≠ 0`.
-/
theorem genLyness2Invariant_eq_eval_div (p : ℝ) {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    genLyness2Invariant p u v = (genLyness2Poly p).eval ![u, v] / (u * v) := by
  simp only [genLyness2Invariant_apply, genLyness2Poly_apply, map_mul, map_add,
    MvPolynomial.eval_C, MvPolynomial.eval_X, map_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hu, hv]

/-- Conserved invariant of the $(k+1)$-th order generalized Lyness equation `genLynessStep k p`:
`I(w) = (p + ∑ i, w i) * ∏ i, (1 + 1 / w i)`. -/
@[expose] noncomputable def genLynessInvariant (k : ℕ) (p : ℝ) (w : Fin (k + 1) → ℝ) : ℝ :=
  (p + ∑ i : Fin (k + 1), w i) * ∏ i : Fin (k + 1), (1 + 1 / w i)

/-- Definitional unfolding of `genLynessInvariant`. -/
theorem genLynessInvariant_def (k : ℕ) (p : ℝ) :
    genLynessInvariant k p = fun w : Fin (k + 1) → ℝ ↦
      (p + ∑ i : Fin (k + 1), w i) * ∏ i : Fin (k + 1), (1 + 1 / w i) := rfl

/-- Pointwise evaluation formula for `genLynessInvariant`. -/
@[simp, grind =]
theorem genLynessInvariant_apply (k : ℕ) (p : ℝ) (w : Fin (k + 1) → ℝ) :
    genLynessInvariant k p w =
      (p + ∑ i : Fin (k + 1), w i) * ∏ i : Fin (k + 1), (1 + 1 / w i) := rfl

/-- One-step conservation of `genLynessInvariant k p` along positive orbits of
`genLynessStep k p`. -/
theorem genLynessInvariant_step {k : ℕ} {p : ℝ} (hp : 0 < p) {init : Fin (k + 1) → ℝ}
    (hinit : ∀ i : Fin (k + 1), 0 < init i) (n : ℕ) :
    let y := Dynamics.delayOrbit (genLynessStep k p) init
    genLynessInvariant k p (fun i : Fin (k + 1) ↦ y (n + 1 + i.1)) =
      genLynessInvariant k p (fun i : Fin (k + 1) ↦ y (n + i.1)) := by
  dsimp only
  let y := Dynamics.delayOrbit (genLynessStep k p) init
  let u : Fin (k + 1) → ℝ := fun i ↦ y (n + i.1)
  let v : Fin (k + 1) → ℝ := fun i ↦ y (n + 1 + i.1)
  have hu_pos : ∀ i : Fin (k + 1), 0 < u i :=
    fun i ↦ delayOrbit_genLynessStep_pos hp hinit (n + i.1)
  have hv_cast : ∀ i : Fin k, v i.castSucc = u i.succ := fun i ↦ by
    simp only [v, u, Fin.val_castSucc, Fin.val_succ]; congr 1; omega
  have hv_last : v (Fin.last k) = (p + ∑ i : Fin k, u i.succ) / u 0 := by
    have hrec := Dynamics.delayOrbit_add (genLynessStep k p) init n
    simp only [genLynessStep_apply] at hrec
    simpa only [v, u, y, Fin.val_last, show n + 1 + k = n + (k + 1) by omega,
      Fin.val_zero, Nat.add_zero] using hrec
  let S : ℝ := ∑ i : Fin k, u i.succ
  let P : ℝ := ∏ i : Fin k, (1 + 1 / u i.succ)
  have hpS_ne : p + S ≠ 0 :=
    (add_pos_of_pos_of_nonneg hp (Finset.sum_nonneg fun i _ ↦ (hu_pos i.succ).le)).ne'
  have hu0_ne : u 0 ≠ 0 := (hu_pos 0).ne'
  have hsum_v : ∑ i : Fin (k + 1), v i = S + (p + S) / u 0 := by
    rw [Fin.sum_univ_castSucc]; simp only [hv_cast, hv_last, S]
  have hprod_v : ∏ i : Fin (k + 1), (1 + 1 / v i) = P * (1 + 1 / ((p + S) / u 0)) := by
    rw [Fin.prod_univ_castSucc]; simp only [hv_cast, hv_last, P, S]
  have hsum_u : ∑ i : Fin (k + 1), u i = u 0 + S := by rw [Fin.sum_univ_succ]
  have hprod_u : ∏ i : Fin (k + 1), (1 + 1 / u i) = (1 + 1 / u 0) * P := by
    rw [Fin.prod_univ_succ]
  simp only [genLynessInvariant_apply]
  change (p + ∑ i : Fin (k + 1), v i) * ∏ i : Fin (k + 1), (1 + 1 / v i) =
    (p + ∑ i : Fin (k + 1), u i) * ∏ i : Fin (k + 1), (1 + 1 / u i)
  rw [hsum_v, hprod_v, hsum_u, hprod_u]; field_simp [hu0_ne, hpS_ne]; ring

/-- Along every positive orbit of `genLynessStep k p` (`0 < p`), `genLynessInvariant k p` is
constant and equals its initial value `genLynessInvariant k p init`. -/
theorem genLynessInvariant_conserved {k : ℕ} {p : ℝ} (hp : 0 < p) {init : Fin (k + 1) → ℝ}
    (hinit : ∀ i : Fin (k + 1), 0 < init i) (n : ℕ) :
    let y := Dynamics.delayOrbit (genLynessStep k p) init
    genLynessInvariant k p (fun i : Fin (k + 1) ↦ y (n + i.1)) =
      genLynessInvariant k p init := by
  dsimp only
  induction n with
  | zero =>
    have h0 : (fun i : Fin (k + 1) ↦ Dynamics.delayOrbit (genLynessStep k p) init (0 + i.1)) =
        init := by ext i; rw [Nat.zero_add]; exact Dynamics.delayOrbit_lt _ _ i.isLt
    rw [h0]
  | succ n ih =>
    simpa only [Nat.add_assoc, Nat.add_comm 1] using
      (genLynessInvariant_step hp hinit n).trans ih

/-- Polynomial numerator of `genLynessInvariant k p`:
`P(X) = (p + ∑ i, X i) * ∏ i, (X i + 1)`. -/
@[expose] noncomputable def genLynessPoly (k : ℕ) (p : ℝ) : MvPolynomial (Fin (k + 1)) ℝ :=
  (MvPolynomial.C p + ∑ i : Fin (k + 1), MvPolynomial.X i) *
    ∏ i : Fin (k + 1), (MvPolynomial.X i + 1)

/-- Definitional unfolding of `genLynessPoly`. -/
theorem genLynessPoly_def (k : ℕ) (p : ℝ) :
    genLynessPoly k p =
      (MvPolynomial.C p + ∑ i : Fin (k + 1), MvPolynomial.X i) *
        ∏ i : Fin (k + 1), (MvPolynomial.X i + 1) := rfl

/-- Pointwise evaluation formula for `genLynessPoly`. -/
@[simp, grind =]
theorem genLynessPoly_apply (k : ℕ) (p : ℝ) :
    genLynessPoly k p =
      (MvPolynomial.C p + ∑ i : Fin (k + 1), MvPolynomial.X i) *
        ∏ i : Fin (k + 1), (MvPolynomial.X i + 1) := rfl

/-- Rational representation `genLynessInvariant k p u = (genLynessPoly k p).eval u / ∏ i, u i`
whenever every coordinate `u i` is nonzero. -/
theorem genLynessInvariant_eq_eval_div (k : ℕ) (p : ℝ) {u : Fin (k + 1) → ℝ}
    (hu : ∀ i : Fin (k + 1), u i ≠ 0) :
    genLynessInvariant k p u = (genLynessPoly k p).eval u / ∏ i : Fin (k + 1), u i := by
  simp only [genLynessInvariant_apply, genLynessPoly_apply, map_mul, map_add, map_sum,
    map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, map_one]
  rw [mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hui := hu i; field_simp [hui]

private lemma mvCoeff_add {σ : Type*} (f g : MvPolynomial σ ℝ) (d : σ →₀ ℕ) :
    (f + g).coeff d = f.coeff d + g.coeff d := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma coeff_nonneg_add {σ : Type*} {f g : MvPolynomial σ ℝ}
    (hf : ∀ d, 0 ≤ f.coeff d) (hg : ∀ d, 0 ≤ g.coeff d) (d : σ →₀ ℕ) :
    0 ≤ (f + g).coeff d := by rw [mvCoeff_add]; exact add_nonneg (hf d) (hg d)

private lemma coeff_nonneg_mul {σ : Type*} {f g : MvPolynomial σ ℝ}
    (hf : ∀ d, 0 ≤ f.coeff d) (hg : ∀ d, 0 ≤ g.coeff d) (d : σ →₀ ℕ) :
    0 ≤ (f * g).coeff d := by
  classical
  rw [MvPolynomial.coeff_mul]; exact Finset.sum_nonneg fun ab _ ↦ mul_nonneg (hf ab.1) (hg ab.2)

private lemma coeff_nonneg_C {σ : Type*} {c : ℝ} (hc : 0 ≤ c) (d : σ →₀ ℕ) :
    0 ≤ (MvPolynomial.C c : MvPolynomial σ ℝ).coeff d := by
  classical
  rw [MvPolynomial.coeff_C]; split_ifs <;> linarith

private lemma coeff_nonneg_X {σ : Type*} (i : σ) (d : σ →₀ ℕ) :
    0 ≤ (MvPolynomial.X i : MvPolynomial σ ℝ).coeff d := by
  classical
  rw [MvPolynomial.coeff_X]; split_ifs <;> norm_num

private lemma coeff_nonneg_sum {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ i ∈ s, ∀ d, 0 ≤ (f i).coeff d) (d : σ →₀ ℕ) :
    0 ≤ (∑ i ∈ s, f i).coeff d := by
  rw [MvPolynomial.coeff_sum]; exact Finset.sum_nonneg fun i hi ↦ hf i hi d

private lemma coeff_nonneg_prod {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ i ∈ s, ∀ d, 0 ≤ (f i).coeff d) : ∀ d, 0 ≤ (∏ i ∈ s, f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d
    simpa only [Finset.prod_empty, MvPolynomial.C_1] using coeff_nonneg_C zero_le_one d
  | insert a s ha ih =>
    intro d; rw [Finset.prod_insert ha]
    exact coeff_nonneg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) d

/-- Every coefficient of `genLynessPoly k p` is nonnegative when `0 ≤ p`. -/
theorem genLynessPoly_coeff_nonneg (k : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (d : Fin (k + 1) →₀ ℕ) : 0 ≤ (genLynessPoly k p).coeff d := by
  rw [genLynessPoly_apply]
  refine coeff_nonneg_mul
    (coeff_nonneg_add (coeff_nonneg_C hp)
      (coeff_nonneg_sum Finset.univ _ fun i _ ↦ coeff_nonneg_X i))
    (coeff_nonneg_prod Finset.univ _ fun i _ ↦
      coeff_nonneg_add (coeff_nonneg_X i) (coeff_nonneg_C zero_le_one)) d

/-- The constant term of `genLynessPoly k p` equals `p`. -/
theorem genLynessPoly_coeff_zero (k : ℕ) (p : ℝ) : (genLynessPoly k p).coeff 0 = p := by
  rw [← MvPolynomial.constantCoeff_eq, genLynessPoly_apply]
  simp only [map_mul, map_add, map_sum, map_prod, MvPolynomial.constantCoeff_C,
    MvPolynomial.constantCoeff_X, map_one, Finset.sum_const_zero, add_zero, zero_add,
    Finset.prod_const_one, mul_one]

private lemma finsupp_sum_apply {α β : Type*} (s : Finset α) (g : α → (β →₀ ℕ)) (b : β) :
    (∑ x ∈ s, g x) b = ∑ x ∈ s, g x b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx _ => simp [hx]

private noncomputable def finsetInd {k : ℕ} (t : Finset (Fin (k + 1))) : Fin (k + 1) →₀ ℕ :=
  ∑ i ∈ t, Finsupp.single i 1

private lemma finsetInd_apply {k : ℕ} (t : Finset (Fin (k + 1))) (j : Fin (k + 1)) :
    finsetInd t j = if j ∈ t then 1 else 0 := by
  induction t using Finset.induction_on with
  | empty => simp [finsetInd]
  | insert a s ha ih =>
    simp only [finsetInd, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert] at ih ⊢
    rw [ih]; by_cases hja : j = a
    · subst hja; simp [ha]
    · have haj : a ≠ j := fun h ↦ hja h.symm; simp [hja, haj]

private lemma prod_X_add_one_eq_sum_powerset {k : ℕ} (s : Finset (Fin (k + 1))) :
    ∏ i ∈ s, (MvPolynomial.X i + (1 : MvPolynomial (Fin (k + 1)) ℝ)) =
      ∑ t ∈ s.powerset, MvPolynomial.monomial (finsetInd t) (1 : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp [finsetInd]
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]; intro t ht him
      rcases Finset.mem_image.mp him with ⟨t', _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a t'))
    have hinj : ∀ t₁ ∈ s.powerset, ∀ t₂ ∈ s.powerset, insert a t₁ = insert a t₂ → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ hEq
      rw [← Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp ht₁ h)), hEq,
        Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp ht₂ h))]
    rw [Finset.prod_insert ha, ih, add_comm (MvPolynomial.X a) 1, add_mul, one_mul,
      Finset.mul_sum, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hat : a ∉ t := fun h ↦ ha (Finset.mem_powerset.mp ht h)
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    congr 1; simp only [finsetInd, Finset.sum_insert hat]

private lemma coeff_prod_X_add_one_of_two_le {k : ℕ} {e : Fin (k + 1) →₀ ℕ}
    {j : Fin (k + 1)} (hj : 2 ≤ e j) :
    (∏ i : Fin (k + 1), (MvPolynomial.X i + (1 : MvPolynomial (Fin (k + 1)) ℝ))).coeff e = 0 := by
  rw [prod_X_add_one_eq_sum_powerset, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [MvPolynomial.coeff_monomial]; refine ite_eq_right_iff.mpr fun hEq ↦ ?_
  have hval := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f j) hEq
  rw [finsetInd_apply] at hval; split_ifs at hval <;> omega

private lemma coeff_prod_X_add_one_univ (k : ℕ) :
    (∏ i : Fin (k + 1), (MvPolynomial.X i + (1 : MvPolynomial (Fin (k + 1)) ℝ))).coeff
        (finsetInd Finset.univ) = 1 := by
  rw [prod_X_add_one_eq_sum_powerset, MvPolynomial.coeff_sum, Finset.sum_eq_single Finset.univ]
  · simp
  · intro t _ hne; rw [MvPolynomial.coeff_monomial]
    refine ite_eq_right_iff.mpr fun hEq ↦ False.elim (hne ?_)
    ext j; have hval := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f j) hEq
    rw [finsetInd_apply, finsetInd_apply] at hval; simp only [Finset.mem_univ, ↓reduceIte] at hval
    by_cases hjt : j ∈ t <;> [simp [hjt]; simp [hjt] at hval]
  · intro hmem; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hmem

/-- For every coordinate `i : Fin (k + 1)`, the dominating monomial
$X_i^2 \prod_{j \ne i} X_j$ appears in `genLynessPoly k p` with coefficient `1`. -/
theorem genLynessPoly_coeff_dom (k : ℕ) (p : ℝ) (i : Fin (k + 1)) :
    (genLynessPoly k p).coeff
        (Finsupp.single i 2 + ∑ j ∈ Finset.univ.erase i, Finsupp.single j 1) = 1 := by
  let Q : MvPolynomial (Fin (k + 1)) ℝ := ∏ j : Fin (k + 1), (MvPolynomial.X j + 1)
  let mono : Fin (k + 1) →₀ ℕ :=
    Finsupp.single i 2 + ∑ j ∈ Finset.univ.erase i, Finsupp.single j 1
  have hmono_i : mono i = 2 := by
    simp only [mono, Finsupp.add_apply, finsupp_sum_apply, Finsupp.single_apply, ↓reduceIte]
    have hz : (∑ x ∈ Finset.univ.erase i, if x = i then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hx).1
    omega
  have hmono_sub : mono - Finsupp.single i 1 = finsetInd Finset.univ := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [Finsupp.tsub_apply, hmono_i, finsetInd_apply]
    · have hij : i ≠ j := fun h ↦ hji h.symm
      simp only [Finsupp.tsub_apply, mono, Finsupp.add_apply, finsupp_sum_apply,
        Finsupp.single_apply, finsetInd_apply, Finset.mem_univ, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_add,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij), Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; exact ite_eq_right_iff.mpr fun h ↦ absurd h hbj
      · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hm
  have hQ_mono : Q.coeff mono = 0 := coeff_prod_X_add_one_of_two_le (j := i) (by omega)
  have hXQ : ∀ r : Fin (k + 1), (MvPolynomial.X r * Q).coeff mono = if r = i then 1 else 0 := by
    intro r; rw [MvPolynomial.coeff_X_mul']
    by_cases hri : r = i
    · subst hri
      have hmem : r ∈ mono.support := Finsupp.mem_support_iff.mpr (by omega)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        hmono_sub]
      exact coeff_prod_X_add_one_univ k
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hri)]
      split_ifs with hmem
      · refine coeff_prod_X_add_one_of_two_le (j := i) ?_
        simp only [Finsupp.tsub_apply, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hri), Nat.sub_zero, hmono_i]; norm_num
      · rfl
  rw [genLynessPoly_apply]
  change ((MvPolynomial.C p + ∑ r : Fin (k + 1), MvPolynomial.X r) * Q).coeff mono = 1
  rw [add_mul, mvCoeff_add, MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul, hQ_mono,
    mul_zero, zero_add, Finset.sum_mul, MvPolynomial.coeff_sum]
  simp only [hXQ, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma genLyness2Poly_eq_genLynessPoly (p : ℝ) : genLyness2Poly p = genLynessPoly 1 p := by
  rw [genLyness2Poly_apply, genLynessPoly_apply]
  have h1 : (∑ i : Fin (1 + 1), (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ)) =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by rw [Fin.sum_univ_succ, Fin.sum_univ_one]; rfl
  have h2 : (∏ i : Fin (1 + 1), (MvPolynomial.X i + (1 : MvPolynomial (Fin 2) ℝ))) =
      (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_one]; rfl
  rw [h1, h2, add_assoc, mul_assoc]

/-- Every coefficient of `genLyness2Poly p` is nonnegative when `0 ≤ p`. -/
theorem genLyness2Poly_coeff_nonneg {p : ℝ} (hp : 0 ≤ p) (d : Fin 2 →₀ ℕ) :
    0 ≤ (genLyness2Poly p).coeff d := by
  rw [genLyness2Poly_eq_genLynessPoly]; exact genLynessPoly_coeff_nonneg 1 hp d

/-- The constant term of `genLyness2Poly p` equals `p`. -/
theorem genLyness2Poly_coeff_zero (p : ℝ) : (genLyness2Poly p).coeff 0 = p := by
  rw [genLyness2Poly_eq_genLynessPoly]; exact genLynessPoly_coeff_zero 1 p

/-- The dominating monomial $X_0^2 X_1$ appears in `genLyness2Poly p` with coefficient `1`. -/
theorem genLyness2Poly_coeff_dom_zero (p : ℝ) :
    (genLyness2Poly p).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = 1 := by
  have herase : (∑ j ∈ Finset.univ.erase (0 : Fin 2), Finsupp.single j 1) =
      Finsupp.single 1 1 := by
    ext j; simp only [finsupp_sum_apply, Finsupp.single_apply]; fin_cases j <;> simp
  rw [genLyness2Poly_eq_genLynessPoly, ← herase]
  exact genLynessPoly_coeff_dom 1 p 0

/-- The dominating monomial $X_1^2 X_0$ appears in `genLyness2Poly p` with coefficient `1`. -/
theorem genLyness2Poly_coeff_dom_one (p : ℝ) :
    (genLyness2Poly p).coeff (Finsupp.single 1 2 + Finsupp.single 0 1) = 1 := by
  have herase : (∑ j ∈ Finset.univ.erase (1 : Fin 2), Finsupp.single j 1) =
      Finsupp.single 0 1 := by
    ext j; simp only [finsupp_sum_apply, Finsupp.single_apply]; fin_cases j <;> simp
  rw [genLyness2Poly_eq_genLynessPoly, ← herase]
  exact genLynessPoly_coeff_dom 1 p 1

/-- Every positive trajectory of the second-order generalized Lyness equation `genLyness2Step p`
(`0 < p`) is uniformly bounded above and bounded away from `0`. -/
theorem genLyness2_orbit_bounded {p : ℝ} (hp : 0 < p) (init : Fin 2 → ℝ)
    (hinit : ∀ i : Fin 2, 0 < init i) :
    ∃ m M : ℝ, 0 < m ∧ ∀ n : ℕ,
      m ≤ Dynamics.delayOrbit (genLyness2Step p) init n ∧
        Dynamics.delayOrbit (genLyness2Step p) init n ≤ M := by
  let y := Dynamics.delayOrbit (genLyness2Step p) init
  refine Dynamics.bounded_of_mvPolynomial_div_prod_invariant (by decide : 0 < 2)
    (genLyness2Poly p) y (genLyness2Invariant p (init 0) (init 1))
    (fun n ↦ delayOrbit_genLyness2Step_pos hp hinit n) (fun n ↦ ?_)
    (genLyness2Poly_coeff_nonneg hp.le) (by rw [genLyness2Poly_coeff_zero]; exact hp)
    (fun _ ↦ ⟨2, le_rfl, by
      rw [genLyness2Poly_eq_genLynessPoly, genLynessPoly_coeff_dom]; exact zero_lt_one⟩)
  have hu_eq : (fun i : Fin 2 ↦ y (n + i.1)) = ![y n, y (n + 1)] := by
    ext i; fin_cases i <;> simp
  rw [hu_eq, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← genLyness2Invariant_eq_eval_div p (delayOrbit_genLyness2Step_pos hp hinit n).ne'
    (delayOrbit_genLyness2Step_pos hp hinit (n + 1)).ne']
  exact genLyness2Invariant_conserved hp hinit n

/-- Every positive trajectory of the $(k+1)$-th order generalized Lyness equation
`genLynessStep k p` (`0 < p`) is uniformly bounded above and bounded away from `0`. -/
theorem genLyness_orbit_bounded (k : ℕ) {p : ℝ} (hp : 0 < p) (init : Fin (k + 1) → ℝ)
    (hinit : ∀ i : Fin (k + 1), 0 < init i) :
    ∃ m M : ℝ, 0 < m ∧ ∀ n : ℕ,
      m ≤ Dynamics.delayOrbit (genLynessStep k p) init n ∧
        Dynamics.delayOrbit (genLynessStep k p) init n ≤ M := by
  refine Dynamics.bounded_of_mvPolynomial_div_prod_invariant (Nat.succ_pos k)
    (genLynessPoly k p) (Dynamics.delayOrbit (genLynessStep k p) init)
    (genLynessInvariant k p init) (fun n ↦ delayOrbit_genLynessStep_pos hp hinit n) (fun n ↦ ?_)
    (genLynessPoly_coeff_nonneg k hp.le) (by rw [genLynessPoly_coeff_zero]; exact hp)
    (fun _ ↦ ⟨2, le_rfl, by rw [genLynessPoly_coeff_dom]; exact zero_lt_one⟩)
  rw [← genLynessInvariant_eq_eval_div k p
    fun i ↦ (delayOrbit_genLynessStep_pos hp hinit (n + i.1)).ne']
  exact genLynessInvariant_conserved hp hinit n

/-- Order `1 ≤ m ≤ 8` specialization of `genLyness_orbit_bounded` covering the higher-order
generalized Lyness recurrences up to order `8` in `main.tex:635`. -/
theorem genLyness_order_le_eight_orbit_bounded {m : ℕ} (hm : m ∈ Set.Icc 1 8)
    {p : ℝ} (hp : 0 < p) (init : Fin m → ℝ) (hinit : ∀ i : Fin m, 0 < init i) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ n : ℕ,
      lo ≤ Dynamics.delayOrbit (genLynessStep (m - 1) p)
          (fun i : Fin ((m - 1) + 1) ↦ init (Fin.cast (Nat.sub_add_cancel hm.1) i)) n ∧
        Dynamics.delayOrbit (genLynessStep (m - 1) p)
          (fun i : Fin ((m - 1) + 1) ↦ init (Fin.cast (Nat.sub_add_cancel hm.1) i)) n ≤ hi :=
  genLyness_orbit_bounded (m - 1) hp _ fun _ ↦ hinit _

end GeneralizedLynessInvariants

/-! ### 3. Discriminant A Priori Bounds for Generalized Lyness -/

section DiscriminantBounds

/-- Quadratic relation satisfied by consecutive terms `(y n, y (n + 1))` of a positive
`genLyness2Step p` orbit (`0 < p`) with invariant
`C := genLyness2Invariant p (init 0) (init 1)`. -/
theorem genLyness2_quadratic_rel {p : ℝ} (hp : 0 < p) {init : Fin 2 → ℝ}
    (hinit : ∀ i : Fin 2, 0 < init i) (n : ℕ) :
    let y := Dynamics.delayOrbit (genLyness2Step p) init
    let C := genLyness2Invariant p (init 0) (init 1)
    y (n + 1) ^ 2 + (p + y n + 1 - C * y n / (y n + 1)) * y (n + 1) + (p + y n) = 0 := by
  dsimp only
  have hcons := genLyness2Invariant_conserved hp hinit n
  have hyn := delayOrbit_genLyness2Step_pos hp hinit n
  have hyn1 := delayOrbit_genLyness2Step_pos hp hinit (n + 1)
  simp only [genLyness2Invariant_apply] at hcons ⊢
  rw [← hcons]
  field_simp [hyn.ne', hyn1.ne', (add_pos hyn zero_lt_one).ne']; ring

/-- Nonnegativity of the quadratic discriminant along any positive `genLyness2Step p` orbit. -/
theorem genLyness2_discriminant_nonneg {p : ℝ} (hp : 0 < p) {init : Fin 2 → ℝ}
    (hinit : ∀ i : Fin 2, 0 < init i) (n : ℕ) :
    let y := Dynamics.delayOrbit (genLyness2Step p) init
    let C := genLyness2Invariant p (init 0) (init 1)
    0 ≤ (p + y n + 1 - C * y n / (y n + 1)) ^ 2 - 4 * (p + y n) := by
  dsimp only
  let y := Dynamics.delayOrbit (genLyness2Step p) init
  let C := genLyness2Invariant p (init 0) (init 1)
  have hq := genLyness2_quadratic_rel hp hinit n; dsimp only at hq
  nlinarith [sq_nonneg (2 * y (n + 1) + (p + y n + 1 - C * y n / (y n + 1)))]

/-- Discriminant inequality `(1 + 1 / y n) * (Real.sqrt (p + y n) + 1) ^ 2 ≤ C` along any
positive `genLyness2Step p` orbit. -/
theorem genLyness2_discriminant_ineq {p : ℝ} (hp : 0 < p) {init : Fin 2 → ℝ}
    (hinit : ∀ i : Fin 2, 0 < init i) (n : ℕ) :
    let y := Dynamics.delayOrbit (genLyness2Step p) init
    let C := genLyness2Invariant p (init 0) (init 1)
    (1 + 1 / y n) * (Real.sqrt (p + y n) + 1) ^ 2 ≤ C := by
  dsimp only
  let y := Dynamics.delayOrbit (genLyness2Step p) init
  let C := genLyness2Invariant p (init 0) (init 1)
  have hq := genLyness2_quadratic_rel hp hinit n
  have hdisc := genLyness2_discriminant_nonneg hp hinit n
  dsimp only at hq hdisc
  have hyn : 0 < y n := delayOrbit_genLyness2Step_pos hp hinit n
  have hyn1 : 0 < y (n + 1) := delayOrbit_genLyness2Step_pos hp hinit (n + 1)
  have hpy : 0 < p + y n := add_pos hp hyn
  let b : ℝ := p + y n + 1 - C * y n / (y n + 1)
  have hb_neg : b < 0 := by
    have hby : b * y (n + 1) = -(y (n + 1) ^ 2 + (p + y n)) := by dsimp only [b]; linarith [hq]
    have hmul_neg : b * y (n + 1) < 0 := by rw [hby]; nlinarith [sq_nonneg (y (n + 1)), hpy]
    nlinarith
  have hsq : Real.sqrt (p + y n) ^ 2 = p + y n := Real.sq_sqrt hpy.le
  have hsqrt_le : 2 * Real.sqrt (p + y n) ≤ -b := by
    have hsq_le : (2 * Real.sqrt (p + y n)) ^ 2 ≤ (-b) ^ 2 := by nlinarith [hdisc, hsq]
    nlinarith [Real.sqrt_nonneg (p + y n), hb_neg]
  have hstep1 : (Real.sqrt (p + y n) + 1) ^ 2 ≤ C * y n / (y n + 1) := by
    dsimp only [b] at hsqrt_le; nlinarith [hsq, hsqrt_le]
  have hid : (1 + 1 / y n) * (C * y n / (y n + 1)) = C := by
    field_simp [hyn.ne', (add_pos hyn zero_lt_one).ne']
  exact (mul_le_mul_of_nonneg_left hstep1 (by positivity)).trans_eq hid

/-- Explicit closed-form a priori lower and upper bounds derived from the quadratic discriminant
for any positive `genLyness2Step p` orbit (`0 < p`), with
`C := genLyness2Invariant p (init 0) (init 1)`:
`0 < C - p - 1`, `p / (C - p - 1) < y n`, `(p + 1) / (C - p - 1) < y n`,
`(Real.sqrt p + 1) ^ 2 / (C - (Real.sqrt p + 1) ^ 2) < y n`,
`y n < (Real.sqrt C - 1) ^ 2 - p`, and `y n < C - p - 1`. -/
theorem genLyness2_apriori_bounds {p : ℝ} (hp : 0 < p) {init : Fin 2 → ℝ}
    (hinit : ∀ i : Fin 2, 0 < init i) :
    let y := Dynamics.delayOrbit (genLyness2Step p) init
    let C := genLyness2Invariant p (init 0) (init 1)
    0 < C - p - 1 ∧
      ∀ n : ℕ,
        p / (C - p - 1) < y n ∧ (p + 1) / (C - p - 1) < y n ∧
          (Real.sqrt p + 1) ^ 2 / (C - (Real.sqrt p + 1) ^ 2) < y n ∧
          y n < (Real.sqrt C - 1) ^ 2 - p ∧ y n < C - p - 1 := by
  dsimp only
  let y := Dynamics.delayOrbit (genLyness2Step p) init
  let C := genLyness2Invariant p (init 0) (init 1)
  have hy0 : 0 < y 0 := delayOrbit_genLyness2Step_pos hp hinit 0
  have hC_gt_p1 : p + 1 < C := by
    have hsq0 : Real.sqrt (p + y 0) ^ 2 = p + y 0 := Real.sq_sqrt (add_pos hp hy0).le
    have hlo : p + 1 < (Real.sqrt (p + y 0) + 1) ^ 2 := by
      nlinarith [hsq0, Real.sqrt_pos.mpr (add_pos hp hy0), hy0]
    have hlt := lt_mul_of_one_lt_left (by positivity : 0 < (Real.sqrt (p + y 0) + 1) ^ 2)
      (lt_add_of_pos_right 1 (one_div_pos.mpr hy0))
    linarith [hlt, genLyness2_discriminant_ineq hp hinit 0]
  have hC_sub : 0 < C - p - 1 := by linarith
  refine ⟨hC_sub, fun n ↦ ?_⟩
  have hineq := genLyness2_discriminant_ineq hp hinit n
  dsimp only at hineq
  have hyn : 0 < y n := delayOrbit_genLyness2Step_pos hp hinit n
  have hpy : 0 < p + y n := add_pos hp hyn
  have hsq : Real.sqrt (p + y n) ^ 2 = p + y n := Real.sq_sqrt hpy.le
  have h1yn : 1 < 1 + 1 / y n := lt_add_of_pos_right 1 (one_div_pos.mpr hyn)
  have hdiv_of_lt : ∀ K : ℝ, 0 < K → K * (1 + 1 / y n) < C → 0 < C - K ∧ K / (C - K) < y n := by
    intro K hK hlt
    have hCK : 0 < C - K := by linarith [lt_mul_of_one_lt_right hK h1yn]
    refine ⟨hCK, (div_lt_iff₀ hCK).mpr ?_⟩
    have h1 : K * (1 + 1 / y n) * y n = K * y n + K := by field_simp [hyn.ne']
    linarith [mul_lt_mul_of_pos_right hlt hyn, h1]
  have hlt1 : (p + 1) * (1 + 1 / y n) < C := by
    have h1 : p + 1 < (Real.sqrt (p + y n) + 1) ^ 2 := by
      nlinarith [hsq, Real.sqrt_pos.mpr hpy, hyn]
    linarith [mul_lt_mul_of_pos_left h1 (by positivity : 0 < 1 + 1 / y n), hineq]
  have hdiv1 : (p + 1) / (C - p - 1) < y n := by
    simpa [sub_sub] using (hdiv_of_lt (p + 1) (by positivity) hlt1).2
  have hdiv0 : p / (C - p - 1) < y n :=
    lt_trans (div_lt_div_of_pos_right (lt_add_one p) hC_sub) hdiv1
  have hlt_sqrt : (Real.sqrt p + 1) ^ 2 * (1 + 1 / y n) < C := by
    have hsqrt : Real.sqrt p < Real.sqrt (p + y n) :=
      Real.sqrt_lt_sqrt hp.le (lt_add_of_pos_right p hyn)
    have h2 : (Real.sqrt p + 1) ^ 2 < (Real.sqrt (p + y n) + 1) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg p, Real.sqrt_nonneg (p + y n)])
        (by linarith [hsqrt])
    linarith [mul_lt_mul_of_pos_left h2 (by positivity : 0 < 1 + 1 / y n), hineq]
  have hdiv_sqrt := (hdiv_of_lt ((Real.sqrt p + 1) ^ 2) (by positivity) hlt_sqrt).2
  have hupper_sq : (Real.sqrt (p + y n) + 1) ^ 2 < C :=
    (lt_mul_of_one_lt_left (by positivity) h1yn).trans_le hineq
  have hsqrt_lt : Real.sqrt (p + y n) < Real.sqrt C - 1 := by
    nlinarith [hupper_sq, Real.sq_sqrt (by linarith [hC_gt_p1] : 0 ≤ C),
      Real.sqrt_nonneg (p + y n), Real.sqrt_nonneg C]
  have hpy_lt : p + y n < (Real.sqrt C - 1) ^ 2 := by
    rw [← hsq]; exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (p + y n)]) hsqrt_lt
  exact ⟨hdiv0, hdiv1, hdiv_sqrt, by linarith,
    by nlinarith [hupper_sq, hsq, Real.sqrt_pos.mpr hpy]⟩

end DiscriminantBounds

end Papers.arxiv_2306_11929
