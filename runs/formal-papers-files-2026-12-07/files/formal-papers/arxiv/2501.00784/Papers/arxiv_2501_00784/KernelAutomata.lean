module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Cloitre's Self-Generating
   Sequence", arXiv:2501.00784v1, https://arxiv.org/abs/2501.00784v1. Original paper copyright (c)
   2025 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00784.AutomataEngine

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit Minimal `2`-Kernel DFAOs for `regQ`, `dSeq`, `dPrime`, and `bSeq`

This module formalizes the four explicit least-significant-digit-first `2`-kernel deterministic
finite automata with output (DFAOs) from Section 4 of Jeffrey Shallit, *Cloitre's Self-Generating
Sequence* (`arXiv:2501.00784v1`), under standard Lean axioms:

1. **Paperfolding DFAO (`autQ`, Figure 1)**:
   the `4`-state DFAO computing `regQ`, with full digit-word specification `autQ_spec` and
   `isAutomatic_regQ : TauCeti.IsAutomatic 2 regQ`.
2. **First-difference DFAO (`autD`, Figure 2)**:
   the `12`-state DFAO computing `dSeq`, with `autD_spec` and
   `isAutomatic_dSeq : TauCeti.IsAutomatic 2 dSeq`.
3. **Absolute first-difference DFAO (`autDP`, Figure 3)**:
   the `9`-state DFAO computing `dPrime`, with `autDP_spec` and
   `isAutomatic_dPrime : TauCeti.IsAutomatic 2 dPrime`.
4. **Cloitre run-length DFAO (`autB`, Figure 5)**:
   the `22`-state DFAO computing `bSeq` (`bSeq 0 = 0`), certified via `dfaoOk` against the
   period-`12` `QLinearSeq` representation `bSeqQLinear`, yielding `autB_spec` and
   `isAutomatic_bSeq : TauCeti.IsAutomatic 2 bSeq`.

## Main declarations

- `Papers.arxiv_2501_00784.autQ`, `autQ_def`, `autQ_spec`, `isAutomatic_regQ`.
- `Papers.arxiv_2501_00784.autD`, `autD_def`, `autD_spec`, `isAutomatic_dSeq`.
- `Papers.arxiv_2501_00784.autDP`, `autDP_def`, `autDP_spec`, `isAutomatic_dPrime`.
- `Papers.arxiv_2501_00784.autB`, `autB_def`, `autB_spec`, `isAutomatic_bSeq`.

## Source correspondence

- Section 4 (`cloitre.tex`, lines 302–380, Figures 1–3): `autQ`, `autD`, `autDP`.
- Section 4 (`cloitre.tex`, lines 449–462, Figure 5): `autB`, `isAutomatic_bSeq`.
  Note that Figure 5 (`B.pdf`) outputs `1` on states `{0, 1, 3, 7, 13}` corresponding to the
  `n = 0` Walnut artifact `b(0, 1)`; `autB` matches every transition of Figure 5 identically and
  assigns output `0` on `{0, 1, 3, 7, 13}` so `autB` computes `bSeq n` for all `n : ℕ` (including
  `bSeq 0 = 0`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00784

/-! ### 1. Minimal `4`-State DFAO `autQ` for `regQ` (Figure 1) -/

/-- Minimal `4`-state least-significant-digit-first `2`-kernel DFAO computing `regQ`. -/
def autQ : TauCeti.DFAO (Fin 2) (Fin 4) ℕ where
  step s d :=
    let p := idx (0, 0) [(0, 1), (2, 3), (2, 2), (3, 3)] s.1
    if d = 0 then p.1 else p.2
  start := 0
  output s := idx 0 [0, 0, 0, 1] s.1

/-- Definitional unfolding of `autQ`. -/
theorem autQ_def :
    autQ =
      { step := fun s d ↦
          let p := [(0, 1), (2, 3), (2, 2), (3, 3)].getD s.1 (0, 0)
          if d = 0 then p.1 else p.2
        start := 0
        output := fun s ↦ [0, 0, 0, 1].getD s.1 0 } := by
  simp only [autQ, idx_eq_getD]

private def autQStateFun : Fin 4 → ℕ → ℕ
  | 0 => regQ | 1 => fun t ↦ regQ (2 * t + 1) | 2 => fun _ ↦ 0 | 3 => fun _ ↦ 1

/-- Full word evaluation specification for `autQ`. -/
theorem autQ_spec (n : ℕ) :
    autQ.output (autQ.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) = regQ n := by
  refine (dfao_output_eval_eq autQ autQStateFun (fun s ↦ ?_) (fun s d t ↦ ?_) n).trans (rfl)
  · fin_cases s <;> dsimp [autQ, autQStateFun]
    · exact regQ_zero.symm
    · simpa using (regQ_four_mul_add_one 0).symm
    · rfl
    · rfl
  · fin_cases s <;> fin_cases d <;> simp [autQ, autQStateFun]

/-- The `{0, 1}`-valued regular paperfolding sequence `regQ` is `2`-automatic. -/
theorem isAutomatic_regQ : TauCeti.IsAutomatic 2 regQ := by
  simpa only [autQ_spec] using autQ.isAutomatic

/-! ### 2. Minimal `12`-State DFAO `autD` for `dSeq` (Figure 2) -/

/-- Minimal `12`-state least-significant-digit-first `2`-kernel DFAO computing `dSeq`. -/
def autD : TauCeti.DFAO (Fin 2) (Fin 12) ℤ where
  step s d :=
    let p := idx (0, 0) [(1, 2), (3, 4), (5, 6), (3, 7), (8, 9), (5, 10),
      (9, 8), (11, 8), (8, 8), (9, 9), (8, 11), (11, 11)] s.1
    if d = 0 then p.1 else p.2
  start := 0
  output s := idx 0 [0, 0, 1, 0, 0, 1, 1, -1, 0, 1, 0, -1] s.1

/-- Definitional unfolding of `autD`. -/
theorem autD_def :
    autD =
      { step := fun s d ↦
          let p := [(1, 2), (3, 4), (5, 6), (3, 7), (8, 9), (5, 10),
            (9, 8), (11, 8), (8, 8), (9, 9), (8, 11), (11, 11)].getD s.1 (0, 0)
          if d = 0 then p.1 else p.2
        start := 0
        output := fun s ↦ [0, 0, 1, 0, 0, 1, 1, -1, 0, 1, 0, -1].getD s.1 0 } := by
  simp only [autD, idx_eq_getD]

private lemma dSeq_four_mul_add_two (t : ℕ) : dSeq (4 * t + 2) = ((t % 2 : ℕ) : ℤ) := by
  rw [dSeq_eq_sub (by omega), show 4 * t + 2 - 1 = 4 * t + 1 by omega,
    show 4 * t + 2 = 2 * (2 * t + 1) by ring, regQ_two_mul, regQ_two_mul_add_one,
    regQ_four_mul_add_one]
  simp

private lemma dSeq_four_mul_add_three (t : ℕ) : dSeq (4 * t + 3) = 1 - ((t % 2 : ℕ) : ℤ) := by
  rw [dSeq_eq_sub (by omega), show 4 * t + 3 - 1 = 2 * (2 * t + 1) by omega,
    regQ_four_mul_add_three, regQ_two_mul, regQ_two_mul_add_one]
  simp

private lemma dSeq_eight_mul (t : ℕ) : dSeq (8 * t) = dSeq (4 * t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rfl
  · rw [dSeq_eq_sub (by omega), dSeq_eq_sub (by omega),
      show 8 * t - 1 = 4 * (2 * t - 1) + 3 by omega,
      show 4 * t - 1 = 4 * (t - 1) + 3 by omega,
      regQ_four_mul_add_three, regQ_four_mul_add_three, show 8 * t = 2 * (4 * t) by ring,
      regQ_two_mul]

private lemma dSeq_eight_mul_add_four (t : ℕ) : dSeq (8 * t + 4) = ((t % 2 : ℕ) : ℤ) - 1 := by
  rw [dSeq_eq_sub (by omega), show 8 * t + 4 - 1 = 4 * (2 * t) + 3 by omega,
    show 8 * t + 4 = 2 * (2 * (2 * t + 1)) by ring, regQ_two_mul, regQ_two_mul,
    regQ_two_mul_add_one, regQ_four_mul_add_three]
  simp

private lemma dSeq_eight_mul_add_one (t : ℕ) : dSeq (8 * t + 1) = dSeq (4 * t + 1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rfl
  · rw [dSeq_eq_sub (by omega), dSeq_eq_sub (by omega),
      show 8 * t + 1 - 1 = 2 * (4 * t) by omega, show 4 * t + 1 - 1 = 4 * t by omega,
      show 8 * t + 1 = 4 * (2 * t) + 1 by ring, regQ_two_mul, regQ_four_mul_add_one,
      regQ_four_mul_add_one]

private lemma dSeq_eight_mul_add_five (t : ℕ) : dSeq (8 * t + 5) = -((t % 2 : ℕ) : ℤ) := by
  rw [dSeq_eq_sub (by omega), show 8 * t + 5 = 4 * (2 * t + 1) + 1 by ring,
    show 4 * (2 * t + 1) + 1 - 1 = 2 * (2 * (2 * t + 1)) by omega,
    regQ_four_mul_add_one, regQ_two_mul, regQ_two_mul, regQ_two_mul_add_one]
  simp

private def autDStateFun : Fin 12 → ℕ → ℤ
  | 0 => dSeq | 1 => fun t ↦ dSeq (2 * t) | 2 => fun t ↦ dSeq (2 * t + 1)
  | 3 => fun t ↦ dSeq (4 * t) | 4 => fun t ↦ ((t % 2 : ℕ) : ℤ) | 5 => fun t ↦ dSeq (4 * t + 1)
  | 6 => fun t ↦ 1 - ((t % 2 : ℕ) : ℤ) | 7 => fun t ↦ ((t % 2 : ℕ) : ℤ) - 1 | 8 => fun _ ↦ 0
  | 9 => fun _ ↦ 1 | 10 => fun t ↦ -((t % 2 : ℕ) : ℤ) | 11 => fun _ ↦ -1

/-- Full word evaluation specification for `autD`. -/
theorem autD_spec (n : ℕ) :
    autD.output (autD.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) = dSeq n := by
  refine (dfao_output_eval_eq autD autDStateFun (fun s ↦ ?_) (fun s d t ↦ ?_) n).trans (rfl)
  · fin_cases s <;> dsimp [autD, autDStateFun]
    · exact dSeq_zero.symm
    · exact dSeq_zero.symm
    · exact dSeq_one.symm
    · exact dSeq_zero.symm
    · rfl
    · exact dSeq_one.symm
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · fin_cases s <;> fin_cases d
    · rfl
    · rfl
    · change dSeq (4 * t) = dSeq (2 * (2 * t)); rw [show 2 * (2 * t) = 4 * t by ring]
    · change ((t % 2 : ℕ) : ℤ) = dSeq (2 * (2 * t + 1))
      rw [show 2 * (2 * t + 1) = 4 * t + 2 by ring, dSeq_four_mul_add_two, Int.natCast_emod]
    · change dSeq (4 * t + 1) = dSeq (2 * (2 * t) + 1)
      rw [show 2 * (2 * t) + 1 = 4 * t + 1 by ring]
    · change 1 - ((t % 2 : ℕ) : ℤ) = dSeq (2 * (2 * t + 1) + 1)
      rw [show 2 * (2 * t + 1) + 1 = 4 * t + 3 by ring, dSeq_four_mul_add_three, Int.natCast_emod]
    · change dSeq (4 * t) = dSeq (4 * (2 * t))
      rw [show 4 * (2 * t) = 8 * t by ring, dSeq_eight_mul]
    · change ((t % 2 : ℕ) : ℤ) - 1 = dSeq (4 * (2 * t + 1))
      rw [show 4 * (2 * t + 1) = 8 * t + 4 by ring, dSeq_eight_mul_add_four, Int.natCast_emod]
    · simp [autD, autDStateFun]
    · simp [autD, autDStateFun]
    · change dSeq (4 * t + 1) = dSeq (4 * (2 * t) + 1)
      rw [show 4 * (2 * t) + 1 = 8 * t + 1 by ring, dSeq_eight_mul_add_one]
    · change -((t % 2 : ℕ) : ℤ) = dSeq (4 * (2 * t + 1) + 1)
      rw [show 4 * (2 * t + 1) + 1 = 8 * t + 5 by ring, dSeq_eight_mul_add_five, Int.natCast_emod]
    · simp [autD, autDStateFun]
    · simp [autD, autDStateFun]
    · simp [autD, autDStateFun]
    · simp [autD, autDStateFun]
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [autD, autDStateFun]
    · simp [autD, autDStateFun]
    · rfl
    · rfl

/-- The first-difference sequence `dSeq` of `regQ` is `2`-automatic. -/
theorem isAutomatic_dSeq : TauCeti.IsAutomatic 2 dSeq := by
  simpa only [autD_spec] using autD.isAutomatic

/-! ### 3. Minimal `9`-State DFAO `autDP` for `dPrime` (Figure 3) -/

/-- Minimal `9`-state least-significant-digit-first `2`-kernel DFAO computing `dPrime`. -/
def autDP : TauCeti.DFAO (Fin 2) (Fin 9) ℕ where
  step s d :=
    let p := idx (0, 0) [(1, 2), (3, 4), (5, 6), (3, 6), (7, 8),
      (5, 4), (8, 7), (7, 7), (8, 8)] s.1
    if d = 0 then p.1 else p.2
  start := 0
  output s := idx 0 [0, 0, 1, 0, 0, 1, 1, 0, 1] s.1

/-- Definitional unfolding of `autDP`. -/
theorem autDP_def :
    autDP =
      { step := fun s d ↦
          let p := [(1, 2), (3, 4), (5, 6), (3, 6), (7, 8),
            (5, 4), (8, 7), (7, 7), (8, 8)].getD s.1 (0, 0)
          if d = 0 then p.1 else p.2
        start := 0
        output := fun s ↦ [0, 0, 1, 0, 0, 1, 1, 0, 1].getD s.1 0 } := by
  simp only [autDP, idx_eq_getD]

private def autDPStateFun : Fin 9 → ℕ → ℕ
  | 0 => dPrime | 1 => fun t ↦ dPrime (2 * t) | 2 => fun t ↦ dPrime (2 * t + 1)
  | 3 => fun t ↦ dPrime (4 * t) | 4 => fun t ↦ t % 2 | 5 => fun t ↦ dPrime (4 * t + 1)
  | 6 => fun t ↦ 1 - t % 2 | 7 => fun _ ↦ 0 | 8 => fun _ ↦ 1

/-- Full word evaluation specification for `autDP`. -/
theorem autDP_spec (n : ℕ) :
    autDP.output (autDP.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) = dPrime n := by
  refine (dfao_output_eval_eq autDP autDPStateFun (fun s ↦ ?_) (fun s d t ↦ ?_) n).trans (rfl)
  · fin_cases s <;> dsimp [autDP, autDPStateFun]
    · exact dPrime_zero.symm
    · exact dPrime_zero.symm
    · exact dPrime_one.symm
    · exact dPrime_zero.symm
    · rfl
    · exact dPrime_one.symm
    · rfl
    · rfl
    · rfl
  · fin_cases s <;> fin_cases d
    · rfl
    · rfl
    · change dPrime (4 * t) = dPrime (2 * (2 * t)); rw [show 2 * (2 * t) = 4 * t by ring]
    · change t % 2 = dPrime (2 * (2 * t + 1))
      rw [dPrime_def, show 2 * (2 * t + 1) = 4 * t + 2 by ring, dSeq_four_mul_add_two]; omega
    · change dPrime (4 * t + 1) = dPrime (2 * (2 * t) + 1)
      rw [show 2 * (2 * t) + 1 = 4 * t + 1 by ring]
    · change 1 - t % 2 = dPrime (2 * (2 * t + 1) + 1)
      rw [dPrime_def, show 2 * (2 * t + 1) + 1 = 4 * t + 3 by ring, dSeq_four_mul_add_three]
      omega
    · change dPrime (4 * t) = dPrime (4 * (2 * t))
      rw [dPrime_def, dPrime_def, show 4 * (2 * t) = 8 * t by ring, dSeq_eight_mul]
    · change 1 - t % 2 = dPrime (4 * (2 * t + 1))
      rw [dPrime_def, show 4 * (2 * t + 1) = 8 * t + 4 by ring, dSeq_eight_mul_add_four]; omega
    · simp [autDP, autDPStateFun]
    · simp [autDP, autDPStateFun]
    · change dPrime (4 * t + 1) = dPrime (4 * (2 * t) + 1)
      rw [dPrime_def, dPrime_def, show 4 * (2 * t) + 1 = 8 * t + 1 by ring, dSeq_eight_mul_add_one]
    · change t % 2 = dPrime (4 * (2 * t + 1) + 1)
      rw [dPrime_def, show 4 * (2 * t + 1) + 1 = 8 * t + 5 by ring, dSeq_eight_mul_add_five]; omega
    · simp [autDP, autDPStateFun]
    · simp [autDP, autDPStateFun]
    · rfl
    · rfl
    · rfl
    · rfl

/-- The `{0, 1}`-valued sequence `dPrime` is `2`-automatic. -/
theorem isAutomatic_dPrime : TauCeti.IsAutomatic 2 dPrime := by
  simpa only [autDP_spec] using autDP.isAutomatic

/-! ### 4. Minimal `22`-State DFAO `autB` for `bSeq` (Figure 5) -/

private def bSeqQLinear : QLinearSeq 12 where
  baseVals s := idx 0 [0, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 2] s.1
  rules s := idx { A := 0, B := 0, C := 0, D := 0 } [
    { A := 0, B := 1, C := 0, D := 1 }, { A := 0, B := 1, C := 0, D := 0 },
    { A := 0, B := 2, C := 0, D := -1 }, { A := 0, B := 2, C := 0, D := 0 },
    { A := 0, B := 1, C := 0, D := 0 }, { A := 0, B := 1, C := 0, D := 0 },
    { A := 0, B := 1, C := 1, D := 0 }, { A := 0, B := 1, C := 0, D := 0 },
    { A := 0, B := 2, C := -1, D := 0 }, { A := 0, B := 1, C := 0, D := 0 },
    { A := 0, B := 1, C := 0, D := 0 }, { A := 0, B := 2, C := 0, D := 0 }] s.1

private lemma bSeq_eq_qlinear (n : ℕ) : (bSeq n : ℤ) = bSeqQLinear.eval n := by
  refine qlinear12_of_mod3 bSeq bSeqQLinear _ bSeq_zero table1_values.2.2.2.2.2.2.1 rfl
    0 2 (-1) 0 1 0 0 1 1 le_rfl le_rfl le_rfl
    (fun k ↦ by have := epsSeq_le_one k; rw [bSeq_three_mul_add_three]; omega)
    (fun k ↦ by simp [bSeq_three_mul_add_four])
    (fun k ↦ by rw [bSeq_three_mul_add_five]; push_cast; ring)
    (by decide) (by decide) n

/-- Minimal `22`-state least-significant-digit-first `2`-kernel DFAO computing `bSeq`. -/
def autB : TauCeti.DFAO (Fin 2) (Fin 22) ℕ where
  step s d :=
    let p := idx (0, 0) [(1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (5, 5), (11, 12), (13, 14),
      (15, 5), (16, 17), (5, 18), (6, 11), (12, 6), (7, 19), (6, 20), (20, 15),
      (9, 21), (20, 6), (18, 20), (12, 15), (15, 18), (18, 11)] s.1
    if d = 0 then p.1 else p.2
  start := 0
  output s := idx 0 [0, 0, 1, 0, 1, 1, 2, 0, 1, 1, 1, 2, 1, 0, 2, 1, 1, 1, 2, 1, 1, 2] s.1

/-- Definitional unfolding of `autB`. -/
theorem autB_def :
    autB =
      { step := fun s d ↦
          let p := [(1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (5, 5), (11, 12), (13, 14),
            (15, 5), (16, 17), (5, 18), (6, 11), (12, 6), (7, 19), (6, 20), (20, 15),
            (9, 21), (20, 6), (18, 20), (12, 15), (15, 18), (18, 11)].getD s.1 (0, 0)
          if d = 0 then p.1 else p.2
        start := 0
        output := fun s ↦
          [0, 0, 1, 0, 1, 1, 2, 0, 1, 1, 1, 2, 1, 0, 2, 1, 1, 1, 2, 1, 1, 2].getD s.1 0 } := by
  simp only [autB, idx_eq_getD]

private def autBL : List ℕ := [0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5]
private def autBV : List ℕ :=
  [0, 0, 1, 0, 2, 1, 3, 0, 4, 2, 6, 3, 7, 0, 8, 4, 2, 10, 14, 16, 24, 18]

private theorem autB_dfaoOk :
    dfaoOk (K := 3) autB (fun s ↦ idx 0 autBL s.1)
      (fun s ↦ idx 0 autBV s.1) bSeqQLinear = true := by
  dsimp only [bSeqQLinear, autB, autBL, autBV]
  decide

/-- Full word evaluation specification for `autB`. -/
theorem autB_spec (n : ℕ) :
    autB.output (autB.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) = bSeq n :=
  dfao_spec_of_ok (K := 3) autB (fun s ↦ idx 0 autBL s.1) (fun s ↦ idx 0 autBV s.1)
    bSeqQLinear bSeq bSeq_eq_qlinear rfl rfl rfl autB_dfaoOk n

/-- Cloitre's run-length sequence `bSeq` of `dPrime` is `2`-automatic. -/
theorem isAutomatic_bSeq : TauCeti.IsAutomatic 2 bSeq := by
  simpa only [autB_spec] using autB.isAutomatic

end Papers.arxiv_2501_00784
