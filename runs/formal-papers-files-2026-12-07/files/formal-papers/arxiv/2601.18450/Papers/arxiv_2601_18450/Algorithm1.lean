module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamolidin K. Abdurakhmanov, "On the
   existence of heavy columns in binary matrices with distinct rows", arXiv:2601.18450v1,
   https://arxiv.org/abs/2601.18450v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18450.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Algorithm $A_1$, Conjugate Rows Lemma, and Theorem 1

This module formalizes Section 5 (`main.tex:188-278`) of Jamolidin K. Abdurakhmanov,
*On the Existence of Heavy Columns in Binary Matrices with Distinct Rows* (`arXiv:2601.18450v1`),
including Algorithm $A_1$ (`main.tex:193-220`), Lemma 1 (Section 5,
`main.tex:244-259`), and Theorem 1 (Section 5, `main.tex:225-278`), together with
its explicit base cases (`n = 1` and `m = 1`), the distinct-rows cardinality bound `m ≤ 2^n`
(`main.tex:240`), and an unconditional non-degenerate non-vacuity witness.

## Main definitions

* `Papers.arxiv_2601_18450.algA1`: faithful computable formalization of Algorithm 1
  (`A_1(M, m, n)`, `main.tex:193-220`).

## Main results

* `conjugate_rows_lemma`: Lemma 1 (Section 5, `main.tex:244-259`).
* `exists_unpaired_row_of_not_isHeavyCol`, `exists_unpaired_row_of_not_hasHeavyCol`:
  contrapositive of Lemma 1 (`main.tex:261-263`).
* `theorem_1`: Theorem 1 (Section 5, `main.tex:225-278`).
* `theorem_1_nonvacuity`: unconditional non-degenerate joint-hypothesis witness for Theorem 1.
-/

public section

namespace Papers.arxiv_2601_18450

/-- Algorithm 1 (`A_1(M, m, n)`, `main.tex:193-220`):
- For `n = 1` (lines 1--7): returns `true` iff the single column has at least as many ones as
  zeros (`IsHeavyCol M 0`).
- For `n ≥ 2` (lines 8--18): iterates over each column `k`, forms `S_k`, returns `false` if
  some `K ∈ S_k` has no heavy column (lines 10--12), and then recursively checks `algA1 K = true`
  for every `K ∈ S_k` (lines 13--16), returning `true` iff all checks succeed. -/
@[expose] def algA1 : ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) (Fin 2) → Bool
  | _, 0, _ => false
  | _, 1, M => decide (IsHeavyCol M 0)
  | _, n + 2, M =>
    (List.finRange (n + 2)).all fun k ↦
      (if colCount M k 0 = 0 then true else decide (HasHeavyCol (reduce M k 0))) &&
      (if colCount M k 1 = 0 then true else decide (HasHeavyCol (reduce M k 1))) &&
      (if colCount M k 0 = 0 then true else algA1 (reduce M k 0)) &&
      (if colCount M k 1 = 0 then true else algA1 (reduce M k 1))

theorem algA1_one_col_eq_true_iff {m : ℕ} (M : Matrix (Fin m) (Fin 1) (Fin 2)) :
    algA1 M = true ↔ IsHeavyCol M 0 := by
  simp [algA1]

/-- Exact characterization of `algA1 M = true` for `n ≥ 2` in terms of `submatrixSet M k`
(lines 8--18 of Algorithm 1). -/
theorem algA1_succ_succ_eq_true_iff {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 2)) (Fin 2)) :
    algA1 M = true ↔
      ∀ (k : Fin (n + 2)) (K : Σ d : ℕ, Matrix (Fin d) (Fin (n + 1)) (Fin 2)),
        K ∈ submatrixSet M k → HasHeavyCol K.2 ∧ algA1 K.2 = true := by
  conv_lhs => unfold algA1
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true]
  constructor
  · intro hall k K hK
    rcases (mem_submatrixSet_iff M k K).mp hK with ⟨hpos, rfl⟩ | ⟨hpos, rfl⟩
    · have hne : colCount M k 0 ≠ 0 := Nat.ne_of_gt hpos
      have hk := hall k
      simp only [hne, ↓reduceIte, decide_eq_true_eq] at hk
      exact ⟨hk.1.1.1, hk.1.2⟩
    · have hne : colCount M k 1 ≠ 0 := Nat.ne_of_gt hpos
      have hk := hall k
      simp only [hne, ↓reduceIte, decide_eq_true_eq] at hk
      exact ⟨hk.1.1.2, hk.2⟩
  · intro hall k
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · split_ifs with h0
      · rfl
      · exact decide_eq_true
          (hall k _ (reduce_mem_submatrixSet_of_pos M k 0 (Nat.pos_of_ne_zero h0))).1
    · split_ifs with h1
      · rfl
      · exact decide_eq_true
          (hall k _ (reduce_mem_submatrixSet_of_pos M k 1 (Nat.pos_of_ne_zero h1))).1
    · split_ifs with h0
      · rfl
      · exact (hall k _ (reduce_mem_submatrixSet_of_pos M k 0 (Nat.pos_of_ne_zero h0))).2
    · split_ifs with h1
      · rfl
      · exact (hall k _ (reduce_mem_submatrixSet_of_pos M k 1 (Nat.pos_of_ne_zero h1))).2

theorem algA1_submatrix_cast {m n₁ n₂ : ℕ} (M : Matrix (Fin m) (Fin n₁) (Fin 2))
    (hc : n₂ = n₁) (h : algA1 M = true) :
    algA1 (M.submatrix id (Fin.cast hc)) = true := by
  subst hc
  exact h

/-- If `algA1 M = true`, then `algA1` returns `true` on the `m' × 1` result of sequential
reduction of `M` with respect to any row `r`, preserving any column `l`, along any column
ordering `ord` (`main.tex:275`). -/
theorem algA1_seqReductionResult_eq_true {m n : ℕ}
    {M : Matrix (Fin m) (Fin (n + 1)) (Fin 2)} (hA1 : algA1 M = true)
    (r : Fin m) (l : Fin (n + 1)) (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l}) :
    algA1 (seqReductionResult M r l ord).mat = true := by
  refine seqReductionResult_preserves M r l ord (fun N ↦ algA1 N = true) ?_ ?_ hA1
  · intro r' c' hc' N k K hK hN
    cases c' with
    | zero => omega
    | succ c'' => exact ((algA1_succ_succ_eq_true_iff N).mp hN k K hK).2
  · intro r' c₁ c₂ N hc hN
    exact algA1_submatrix_cast N hc hN

/-- Distinctness of rows implies `m ≤ 2^n` (`main.tex:240`). -/
theorem card_rows_le_two_pow {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (hrows : Function.Injective M) :
    m ≤ 2 ^ n := by
  have h := Fintype.card_le_of_injective M hrows
  simpa [Fintype.card_fin, Fintype.card_pi] using h

/-- Per-column form of Lemma 1 (`lem:conjugate`, `main.tex:244-259`): if `M` has distinct rows
and every row `t` with `M t k = 0` has a conjugate row `s` with respect to column `k`, then
column `k` is heavy (`colCount M k 0 ≤ colCount M k 1`). -/
theorem isHeavyCol_of_forall_conjugate {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (hrows : Function.Injective M) (k : Fin n)
    (hconj : ∀ t : Fin m, M t k = 0 → ∃ s : Fin m, IsConjugateRow M k t s) :
    IsHeavyCol M k := by
  classical
  have hmem0 : ∀ t : rowIndicesWith M k 0, ∃ s : Fin m, IsConjugateRow M k t.1 s :=
    fun t ↦ hconj t.1 ((mem_rowIndicesWith_iff M k 0 t.1).mp t.2)
  let φ : rowIndicesWith M k 0 → rowIndicesWith M k 1 := fun t ↦
    let s := Classical.choose (hmem0 t)
    have hs := (isConjugateRow_iff M k t.1 s).mp (Classical.choose_spec (hmem0 t))
    have hs1 : M s k = 1 := by
      rcases fin2_eq_zero_or_one (M s k) with h0 | h1
      · exfalso
        have ht0 : M t.1 k = 0 := (mem_rowIndicesWith_iff M k 0 t.1).mp t.2
        exact hs.2.1 (ht0.trans h0.symm)
      · exact h1
    ⟨s, (mem_rowIndicesWith_iff M k 1 s).mpr hs1⟩
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ heq
    have hs_eq : Classical.choose (hmem0 t₁) = Classical.choose (hmem0 t₂) :=
      congrArg Subtype.val heq
    have hs₁ := (isConjugateRow_iff M k t₁.1 (Classical.choose (hmem0 t₁))).mp
      (Classical.choose_spec (hmem0 t₁))
    have hs₂ := (isConjugateRow_iff M k t₂.1 (Classical.choose (hmem0 t₂))).mp
      (Classical.choose_spec (hmem0 t₂))
    rw [← hs_eq] at hs₂
    have hrow_eq : M t₁.1 = M t₂.1 := by
      funext j
      by_cases hjk : j = k
      · subst hjk
        rw [(mem_rowIndicesWith_iff M j 0 t₁.1).mp t₁.2,
          (mem_rowIndicesWith_iff M j 0 t₂.1).mp t₂.2]
      · exact (hs₁.2.2 j hjk).trans (hs₂.2.2 j hjk).symm
    exact Subtype.ext (hrows hrow_eq)
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  rw [isHeavyCol_iff, colCount_eq_card_rowIndicesWith, colCount_eq_card_rowIndicesWith]
  simpa [Fintype.card_coe] using hcard

/-- Lemma 1 (Conjugate rows lemma, `lem:conjugate`, `main.tex:244-259`): let `M` be a binary
matrix with distinct rows. If for every column `k` and every row `t` with `M t k = 0` there
exists a row `s` conjugate to `t` with respect to `k`, then in every column the number of
zeros does not exceed the number of ones (`∀ k, IsHeavyCol M k`). -/
theorem conjugate_rows_lemma {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (hrows : Function.Injective M)
    (hconj : ∀ (k : Fin n) (t : Fin m), M t k = 0 → ∃ s : Fin m, IsConjugateRow M k t s) :
    ∀ k : Fin n, IsHeavyCol M k :=
  fun k ↦ isHeavyCol_of_forall_conjugate M hrows k (hconj k)

/-- Contrapositive of Lemma 1 for a single non-heavy column: if `M` has distinct rows and
column `l` is not heavy, then there exists a row `r` unpaired with respect to column `l`. -/
theorem exists_unpaired_row_of_not_isHeavyCol {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (Fin 2)) (hrows : Function.Injective M)
    {l : Fin n} (hnot : ¬ IsHeavyCol M l) :
    ∃ r : Fin m, IsUnpairedRow M l r := by
  by_contra hno
  push Not at hno
  apply hnot
  apply isHeavyCol_of_forall_conjugate M hrows l
  intro t ht0
  by_contra hnc
  exact hno t ((isUnpairedRow_iff M l t).mpr ⟨ht0, hnc⟩)

/-- Contrapositive of Lemma 1 (`main.tex:261-263`): if `M` has `n ≥ 1` columns, distinct rows,
and no heavy column, then there exist a column `l` and a row `r` unpaired with respect to
column `l`. -/
theorem exists_unpaired_row_of_not_hasHeavyCol {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (Fin 2)) (hn : 1 ≤ n)
    (hrows : Function.Injective M) (hno : ¬ HasHeavyCol M) :
    ∃ (l : Fin n) (r : Fin m), IsUnpairedRow M l r := by
  let l : Fin n := ⟨0, hn⟩
  have hnot : ¬ IsHeavyCol M l := fun h ↦ hno ⟨l, h⟩
  rcases exists_unpaired_row_of_not_isHeavyCol M hrows hnot with ⟨r, hr⟩
  exact ⟨l, r, hr⟩

/-- Base Case 1 of Theorem 1 (`n = 1`, `main.tex:232`): when `n = 1`, `algA1 M = true`
immediately yields that the unique column is heavy. -/
theorem theorem_1_base_one_col {m : ℕ} (M : Matrix (Fin m) (Fin 1) (Fin 2))
    (hA1 : algA1 M = true) :
    HasHeavyCol M :=
  ⟨0, (algA1_one_col_eq_true_iff M).mp hA1⟩

/-- Base Case 2 of Theorem 1 (`m = 1`, `main.tex:234`): when `m = 1` and `n ≥ 1`,
`algA1 M = true` implies `M` has a heavy column. -/
theorem theorem_1_base_one_row {n : ℕ} (M : Matrix (Fin 1) (Fin n) (Fin 2))
    (hn : 1 ≤ n) (hA1 : algA1 M = true) :
    HasHeavyCol M := by
  cases n with
  | zero => omega
  | succ n' =>
    cases n' with
    | zero => exact theorem_1_base_one_col M hA1
    | succ n'' =>
      have hpos : 0 < colCount M 0 (M 0 0) := (colCount_pos_iff M 0 (M 0 0)).mpr ⟨0, rfl⟩
      have hK_mem := reduce_mem_submatrixSet_of_pos M 0 (M 0 0) hpos
      have hheavy : HasHeavyCol (reduce M 0 (M 0 0)) :=
        ((algA1_succ_succ_eq_true_iff M).mp hA1 0 _ hK_mem).1
      rcases hheavy with ⟨j, hj⟩
      have hcount : colCount M 0 (M 0 0) = 1 := by
        have hle := colCount_le_rows M 0 (M 0 0)
        omega
      have h1 : ∃ i : Fin (colCount M 0 (M 0 0)), reduce M 0 (M 0 0) i j = 1 := by
        rw [← colCount_pos_iff]
        have hsum := colCount_zero_add_one (reduce M 0 (M 0 0)) j
        rw [isHeavyCol_iff] at hj
        omega
      rcases h1 with ⟨i, hi⟩
      refine ⟨(0 : Fin (n'' + 2)).succAbove j, ?_⟩
      have hM1 : M 0 ((0 : Fin (n'' + 2)).succAbove j) = 1 := by
        rw [reduce_apply] at hi
        rwa [Fin.eq_zero ((rowListWith M 0 (M 0 0)).get i)] at hi
      have h1pos : 0 < colCount M ((0 : Fin (n'' + 2)).succAbove j) 1 :=
        (colCount_pos_iff M _ 1).mpr ⟨0, hM1⟩
      have hsum := colCount_zero_add_one M ((0 : Fin (n'' + 2)).succAbove j)
      rw [isHeavyCol_iff]
      omega

/-- Theorem 1 (`thm:main1`, `main.tex:225-278`): let `M` be a binary matrix of size `m × n`
(`n ≥ 1`, generalizing `m ≥ 1` since `m = 0` holds vacuously) with distinct rows. If
`algA1 M = true`, then `M` contains at least one heavy column. -/
theorem theorem_1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (hn : 1 ≤ n)
    (hrows : Function.Injective M)
    (hA1 : algA1 M = true) :
    HasHeavyCol M := by
  cases n with
  | zero => omega
  | succ n' =>
    by_contra hno
    rcases exists_unpaired_row_of_not_hasHeavyCol M hn hrows hno with ⟨l, r, hunp⟩
    let ord := canonicalColOrder l
    have hA1_res : algA1 (seqReductionResult M r l ord).mat = true :=
      algA1_seqReductionResult_eq_true hA1 r l ord
    have hheavy_res : IsHeavyCol (seqReductionResult M r l ord).mat 0 :=
      (algA1_one_col_eq_true_iff _).mp hA1_res
    exact seqReductionResult_not_heavy_of_unpaired hunp ord hheavy_res

/-- Concrete non-degenerate `4 × 3` binary matrix (all rows distinct, all columns distinct,
every column containing both `0` and `1`) witnessing joint satisfiability of the hypotheses of
Theorem 1 and Theorem 2. -/
@[expose] def positiveWitnessMatrix : Matrix (Fin 4) (Fin 3) (Fin 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, _ => 1
    | 1, 0 => 1
    | 1, 1 => 1
    | 1, 2 => 0
    | 2, 0 => 1
    | 2, 1 => 0
    | 2, 2 => 1
    | 3, 0 => 0
    | 3, 1 => 1
    | 3, 2 => 1
    | _, _ => 0

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for Theorem 1:
`positiveWitnessMatrix` (`4 × 3`) has `m ≥ 2`, `n ≥ 2`, distinct rows, `algA1 = true`, and
contains a heavy column (indeed every column has three `1`s and one `0`). -/
theorem theorem_1_nonvacuity :
    ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) (Fin 2)),
      2 ≤ m ∧ 2 ≤ n ∧
      Function.Injective M ∧
      algA1 M = true ∧
      HasHeavyCol M :=
  ⟨4, 3, positiveWitnessMatrix, by omega, by omega,
    matrix_injective_of_all positiveWitnessMatrix (by decide),
    by decide,
    ⟨0, by decide⟩⟩

end Papers.arxiv_2601_18450

end
