module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmytro Karvatskyi, "Topological, metric and fractal properties of one family of self-similar sets",
arXiv:2603.07575 (v1), https://arxiv.org/abs/2603.07575. Original paper copyright (c) 2026
Dmytro Karvatskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_07575.BasicProperties

/-!
# Carry-Redistribution Algorithm, Core Interval Containment, and Non-Kakeya Tail Relations

This module formalizes the $(2l + 2)$-adic carry-redistribution algorithm, density of $K_l$ in
$[(2l + 1) / (2l + 2), 1]$, containment of the central interval $I_l = [2l / (2l + 1), 1] \subseteq
K_l$, and the exact block-tail inequalities showing that the multigeometric series
$\sum_{n = 0}^{\infty} z_n$ fails Kakeya's condition for every $l \ge 1$, from Section 3 of
Dmytro Karvatskyi, *Topological, metric and fractal properties of one family of self-similar sets*
(`arXiv:2603.07575v1`).

## Main declarations

- `Papers.arxiv_2603_07575.cantorvalCarryStep`,
  `Papers.arxiv_2603_07575.cantorvalBorrow`,
  `Papers.arxiv_2603_07575.cantorvalRedistribute`:
  backward $(2l + 2)$-adic carry-redistribution algorithm transforming any finite sequence
  $(a_0, \dots, a_{k - 1}) \in \{0, \dots, 2l + 1\}^k$ with $a_0 = 2l + 1$ into a sequence in
  $T_l^k$ with identical $(2l + 2)$-adic sum.
- `Papers.arxiv_2603_07575.sum_cantorvalRedistribute_eq`,
  `Papers.arxiv_2603_07575.exists_fin_mem_cantorvalDigitFinset_sum_eq`,
  `Papers.arxiv_2603_07575.sum_div_pow_mem_cantorvalSet`: value preservation and membership of
  finite $(2l + 2)$-adic sums with leading digit $2l + 1$ in
  `Papers.arxiv_2603_07575.cantorvalSet l`.
- `Papers.arxiv_2603_07575.exists_mem_cantorvalSet_abs_sub_lt`,
  `Papers.arxiv_2603_07575.Icc_two_mul_add_one_div_subset`,
  `Papers.arxiv_2603_07575.cantorvalCoreInterval_subset_cantorvalSet`: density of $K_l$ in
  $[(2l + 1) / (2l + 2), 1]$, inclusion $[(2l + 1) / (2l + 2), 1] \subseteq K_l$, and full central
  interval containment $I_l = [2l / (2l + 1), 1] \subseteq K_l$.
- `Papers.arxiv_2603_07575.cantorvalSeriesTail`,
  `Papers.arxiv_2603_07575.cantorvalSeriesTail_block_end`,
  `Papers.arxiv_2603_07575.cantorvalSeriesTail_lt_iff`,
  `Papers.arxiv_2603_07575.cantorvalSeries_lt_tail_iff`,
  `Papers.arxiv_2603_07575.frequently_cantorvalSeriesTail_lt`,
  `Papers.arxiv_2603_07575.frequently_cantorvalSeries_lt_tail`:
  closed-form tail sums and exact block-end characterization of $Z_n < z_n$ versus $z_n < Z_n$ for
  $l \ge 1$.

## Source correspondence

- `arXiv:2603.07575v1`, Section 3, `\label{Identity}`:
  `Papers.arxiv_2603_07575.cantorvalCarryStep`,
  `Papers.arxiv_2603_07575.cantorvalBorrow`,
  `Papers.arxiv_2603_07575.cantorvalRedistribute`,
  `Papers.arxiv_2603_07575.sum_cantorvalRedistribute_eq`,
  `Papers.arxiv_2603_07575.exists_fin_mem_cantorvalDigitFinset_sum_eq`,
  `Papers.arxiv_2603_07575.sum_div_pow_mem_cantorvalSet`.
- `arXiv:2603.07575v1`, Section 3, `\label{LM1}`:
  `Papers.arxiv_2603_07575.exists_mem_cantorvalSet_abs_sub_lt`,
  `Papers.arxiv_2603_07575.Icc_two_mul_add_one_div_subset`,
  `Papers.arxiv_2603_07575.cantorvalCoreInterval_subset_cantorvalSet`.
- `arXiv:2603.07575v1`, Section 3, proof of the Cantorval corollary (term-versus-tail relations):
  `Papers.arxiv_2603_07575.cantorvalSeriesTail`,
  `Papers.arxiv_2603_07575.cantorvalSeriesTail_block_end`,
  `Papers.arxiv_2603_07575.cantorvalSeriesTail_lt_iff`,
  `Papers.arxiv_2603_07575.cantorvalSeries_lt_tail_iff`,
  `Papers.arxiv_2603_07575.frequently_cantorvalSeriesTail_lt`,
  `Papers.arxiv_2603_07575.frequently_cantorvalSeries_lt_tail`.

## Formalization Notes

In the proof of the Cantorval corollary in `arXiv:2603.07575v1` (lines 281--282), the block-end
indices ($1$-based) are written $il$ instead of $i(l + 1)$: each block of the multigeometric series
has $1 + l = l + 1$ terms, so the strict inequality $z_N > Z_N$ holds at $1$-based indices
$N = i(l + 1)$ ($0$-based `n % (l + 1) = l`, proved in
`Papers.arxiv_2603_07575.cantorvalSeriesTail_lt_iff`), whereas for $l \ge 1$ at $1$-based index
$N = l$ ($0$-based `n = l - 1`) one has $z_l < Z_l$
(`Papers.arxiv_2603_07575.cantorvalSeries_lt_tail_pred`). The conclusion that the series fails
Kakeya's condition is unaffected.
-/

public section

namespace Papers.arxiv_2603_07575

open Dynamics Filter Metric Set
open scoped Topology

/-! ### Section 1: Backward $(2l + 2)$-Adic Carry-Redistribution Algorithm -/

section CarryAlgorithm

/-- Single-digit backward carry-redistribution step mapping an input digit
$d \in \{0, \dots, 2l + 1\}$ and incoming borrow flag `borrow` from the next position to a pair
`(b, borrowOut)` with $b \in T_l$ and $b + \mathrm{borrow} = d + (2l + 2)\,\mathrm{borrowOut}$. -/
def cantorvalCarryStep (l d : ℕ) (borrow : Bool) : ℕ × Bool :=
  if borrow then
    if d = 0 then (2 * l + 1, true)
    else if d = 2 * l + 1 then (2 * l, false)
    else if d ∈ cantorvalDigitFinset l then (d + 2 * l + 1, true)
    else (d - 1, false)
  else
    if d ∈ cantorvalDigitFinset l then (d, false)
    else (d + 2 * l + 2, true)

lemma cantorvalCarryStep_def (l d : ℕ) (borrow : Bool) :
    cantorvalCarryStep l d borrow =
      if borrow then
        if d = 0 then (2 * l + 1, true)
        else if d = 2 * l + 1 then (2 * l, false)
        else if d ∈ cantorvalDigitFinset l then (d + 2 * l + 1, true)
        else (d - 1, false)
      else
        if d ∈ cantorvalDigitFinset l then (d, false)
        else (d + 2 * l + 2, true) := by
  rfl

lemma cantorvalCarryStep_fst_mem_of_false {l d : ℕ} (hd : d ≤ 2 * l + 1) :
    (cantorvalCarryStep l d false).1 ∈ cantorvalDigitFinset l := by
  rw [cantorvalCarryStep_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hmem
  · exact hmem
  · have hne : d ≠ 2 * l + 1 := fun h ↦ hmem (h ▸ two_mul_add_one_mem_cantorvalDigitFinset l)
    have hd_le : d ≤ 2 * l := by omega
    have hnot_even : ¬ Even d := fun hev ↦
      hmem (mem_cantorvalDigitFinset_iff.mpr (Or.inl ⟨hd_le, hev⟩))
    rcases Nat.not_even_iff_odd.mp hnot_even with ⟨m, rfl⟩
    rw [mem_cantorvalDigitFinset_iff]
    exact Or.inr ⟨by omega, by omega, ⟨m + l + 1, by omega⟩⟩

lemma cantorvalCarryStep_fst_mem {l d : ℕ} (hd : d ≤ 2 * l + 1) (borrow : Bool) :
    (cantorvalCarryStep l d borrow).1 ∈ cantorvalDigitFinset l := by
  cases borrow
  · exact cantorvalCarryStep_fst_mem_of_false hd
  · rw [cantorvalCarryStep_def]
    simp only [↓reduceIte]
    split_ifs with h0 htop hmem
    · exact two_mul_add_one_mem_cantorvalDigitFinset l
    · exact two_mul_mem_cantorvalDigitFinset l
    · have hd_le : d ≤ 2 * l := by omega
      have hev : Even d := by
        rcases mem_cantorvalDigitFinset_iff.mp hmem with ⟨-, he⟩ | ⟨hge, -, -⟩
        · exact he
        · omega
      rcases hev with ⟨m, rfl⟩
      rw [mem_cantorvalDigitFinset_iff]
      exact Or.inr ⟨by omega, by omega, ⟨m + l, by omega⟩⟩
    · have hd_le : d ≤ 2 * l := by omega
      have hnot_even : ¬ Even d := fun hev ↦
        hmem (mem_cantorvalDigitFinset_iff.mpr (Or.inl ⟨hd_le, hev⟩))
      rcases Nat.not_even_iff_odd.mp hnot_even with ⟨m, rfl⟩
      rw [mem_cantorvalDigitFinset_iff]
      exact Or.inl ⟨by omega, ⟨m, by omega⟩⟩

/-- Exact natural-number digit-borrow conservation identity for
`Papers.arxiv_2603_07575.cantorvalCarryStep`. -/
theorem cantorvalCarryStep_balance (l d : ℕ) (borrow : Bool) :
    (cantorvalCarryStep l d borrow).1 + borrow.toNat =
      d + (2 * l + 2) * (cantorvalCarryStep l d borrow).2.toNat := by
  rw [cantorvalCarryStep_def]
  cases borrow
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false]
    split_ifs <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega)
  · simp only [↓reduceIte, Bool.toNat_true]
    split_ifs <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega)

/-- At the maximal standard digit $d = 2l + 1$, `Papers.arxiv_2603_07575.cantorvalCarryStep`
never emits an outgoing borrow. -/
@[simp]
lemma cantorvalCarryStep_snd_top (l : ℕ) (borrow : Bool) :
    (cantorvalCarryStep l (2 * l + 1) borrow).2 = false := by
  rw [cantorvalCarryStep_def]
  cases borrow
  · simp [two_mul_add_one_mem_cantorvalDigitFinset l]
  · simp

/-- Auxiliary backward borrow recursion counting $m$ steps leftward from horizon $k$. -/
private def cantorvalBorrowAux (l k : ℕ) (a : ℕ → ℕ) : ℕ → Bool
  | 0 => false
  | m + 1 => (cantorvalCarryStep l (a (k - (m + 1))) (cantorvalBorrowAux l k a m)).2

/-- Backward borrow sequence at index $j$ for horizon $k$ and input sequence $a : \mathbb{N} \to
\mathbb{N}$, equal to `false` for $j \ge k$. -/
def cantorvalBorrow (l k : ℕ) (a : ℕ → ℕ) (j : ℕ) : Bool :=
  cantorvalBorrowAux l k a (k - j)

private lemma cantorvalBorrow_def (l k : ℕ) (a : ℕ → ℕ) (j : ℕ) :
    cantorvalBorrow l k a j = cantorvalBorrowAux l k a (k - j) := by
  rfl

@[simp]
lemma cantorvalBorrow_of_le (l k : ℕ) (a : ℕ → ℕ) {j : ℕ} (hj : k ≤ j) :
    cantorvalBorrow l k a j = false := by
  rw [cantorvalBorrow_def, Nat.sub_eq_zero_of_le hj, cantorvalBorrowAux]

lemma cantorvalBorrow_of_lt (l k : ℕ) (a : ℕ → ℕ) {j : ℕ} (hj : j < k) :
    cantorvalBorrow l k a j =
      (cantorvalCarryStep l (a j) (cantorvalBorrow l k a (j + 1))).2 := by
  have hsub : k - j = (k - (j + 1)) + 1 := by omega
  have hidx : k - ((k - (j + 1)) + 1) = j := by omega
  rw [cantorvalBorrow_def, cantorvalBorrow_def, hsub, cantorvalBorrowAux, hidx]

/-- Redistributed $(2l + 2)$-adic digit sequence padded with $0$ beyond horizon $k$. -/
def cantorvalRedistribute (l k : ℕ) (a : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < k then (cantorvalCarryStep l (a j) (cantorvalBorrow l k a (j + 1))).1 else 0

lemma cantorvalRedistribute_def (l k : ℕ) (a : ℕ → ℕ) (j : ℕ) :
    cantorvalRedistribute l k a j =
      if j < k then (cantorvalCarryStep l (a j) (cantorvalBorrow l k a (j + 1))).1 else 0 := by
  rfl

lemma cantorvalRedistribute_of_lt (l k : ℕ) (a : ℕ → ℕ) {j : ℕ} (hj : j < k) :
    cantorvalRedistribute l k a j =
      (cantorvalCarryStep l (a j) (cantorvalBorrow l k a (j + 1))).1 := by
  simp [cantorvalRedistribute, hj]

@[simp]
lemma cantorvalRedistribute_of_le (l k : ℕ) (a : ℕ → ℕ) {j : ℕ} (hj : k ≤ j) :
    cantorvalRedistribute l k a j = 0 := by
  simp [cantorvalRedistribute, Nat.not_lt.mpr hj]

/-- Every redistributed digit belongs to `Papers.arxiv_2603_07575.cantorvalDigitFinset l`. -/
theorem cantorvalRedistribute_mem (l k : ℕ) {a : ℕ → ℕ}
    (ha : ∀ j < k, a j ≤ 2 * l + 1) (n : ℕ) :
    cantorvalRedistribute l k a n ∈ cantorvalDigitFinset l := by
  by_cases hn : n < k
  · rw [cantorvalRedistribute_of_lt l k a hn]
    exact cantorvalCarryStep_fst_mem (ha n hn) _
  · rw [cantorvalRedistribute_of_le l k a (Nat.not_lt.mp hn)]
    exact zero_mem_cantorvalDigitFinset l

/-- If $a_0 = 2l + 1$, the carry-redistribution algorithm preserves the finite $(2l + 2)$-adic sum
$\sum_{j = 0}^{k - 1} a_j / (2l + 2)^{j + 1}$. -/
theorem sum_cantorvalRedistribute_eq (l k : ℕ) {a : ℕ → ℕ} (ha0 : a 0 = 2 * l + 1) :
    (∑ j ∈ Finset.range k,
      (cantorvalRedistribute l k a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1))) =
      ∑ j ∈ Finset.range k, (a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hb0 : cantorvalBorrow l k a 0 = false := by
      rw [cantorvalBorrow_of_lt l k a hk, ha0, cantorvalCarryStep_snd_top]
    have hbk : cantorvalBorrow l k a k = false := cantorvalBorrow_of_le l k a le_rfl
    have hstep : ∀ j ∈ Finset.range k,
        (cantorvalRedistribute l k a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1)) -
          (a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1)) =
        ((cantorvalBorrow l k a j).toNat : ℝ) / ((2 * l + 2 : ℝ) ^ j) -
          ((cantorvalBorrow l k a (j + 1)).toNat : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1)) := by
      intro j hj
      have hjlt : j < k := Finset.mem_range.mp hj
      have hbal : ((cantorvalRedistribute l k a j : ℝ) +
          ((cantorvalBorrow l k a (j + 1)).toNat : ℝ)) =
          (a j : ℝ) + (2 * l + 2 : ℝ) * ((cantorvalBorrow l k a j).toNat : ℝ) := by
        rw [cantorvalRedistribute_of_lt l k a hjlt, cantorvalBorrow_of_lt l k a hjlt]
        exact_mod_cast cantorvalCarryStep_balance l (a j) (cantorvalBorrow l k a (j + 1))
      have hB : (2 * l + 2 : ℝ) ≠ 0 := by positivity
      have hBj : ((2 * l + 2 : ℝ) ^ j) ≠ 0 := pow_ne_zero j hB
      rw [pow_succ]
      field_simp
      linarith
    have hdiff : (∑ j ∈ Finset.range k,
        ((cantorvalRedistribute l k a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1)) -
          (a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1)))) = 0 := by
      rw [Finset.sum_congr rfl hstep,
        Finset.sum_range_sub' fun j ↦ ((cantorvalBorrow l k a j).toNat : ℝ) / ((2 * l + 2 : ℝ) ^ j)]
      simp [hb0]
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
    exact hdiff

/-- Finite-tuple formulation of the $(2l + 2)$-adic carry identity: for every $k \ge 1$ and
$a : \mathrm{Fin}\,k \to \mathbb{N}$ with $a_j \le 2l + 1$ and $a_0 = 2l + 1$, there exists
$b : \mathrm{Fin}\,k \to \mathbb{N}$ with $b_j \in T_l$ and equal $(2l + 2)$-adic sum. -/
theorem exists_fin_mem_cantorvalDigitFinset_sum_eq (l : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (a : Fin k → ℕ) (ha : ∀ j : Fin k, a j ≤ 2 * l + 1) (ha0 : a ⟨0, hk⟩ = 2 * l + 1) :
    ∃ b : Fin k → ℕ, (∀ j : Fin k, b j ∈ cantorvalDigitFinset l) ∧
      (∑ j : Fin k, (a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j.1 + 1))) =
        ∑ j : Fin k, (b j : ℝ) / ((2 * l + 2 : ℝ) ^ (j.1 + 1)) := by
  let aExt : ℕ → ℕ := fun n ↦ if h : n < k then a ⟨n, h⟩ else 0
  have haExt : ∀ j < k, aExt j ≤ 2 * l + 1 := fun j hj ↦ by simp [aExt, hj, ha ⟨j, hj⟩]
  have haExt0 : aExt 0 = 2 * l + 1 := by
    have hk0 : 0 < k := hk
    simp [aExt, hk0, ha0]
  refine ⟨fun j ↦ cantorvalRedistribute l k aExt j.1,
    fun j ↦ cantorvalRedistribute_mem l k haExt j.1, ?_⟩
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun n ↦
    (cantorvalRedistribute l k aExt n : ℝ) / ((2 * l + 2 : ℝ) ^ (n + 1))) k]
  symm
  calc (∑ j ∈ Finset.range k,
        (cantorvalRedistribute l k aExt j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1)))
      = ∑ j ∈ Finset.range k, (aExt j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1)) :=
        sum_cantorvalRedistribute_eq l k haExt0
    _ = ∑ j : Fin k, (a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j.1 + 1)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun n ↦ (aExt n : ℝ) / ((2 * l + 2 : ℝ) ^ (n + 1))) k]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [aExt, j.2]

/-- Every finite $(2l + 2)$-adic sum $\sum_{j = 0}^{k - 1} a_j / (2l + 2)^{j + 1}$ with
$a_j \le 2l + 1$ for $j < k$ and $a_0 = 2l + 1$ belongs to
`Papers.arxiv_2603_07575.cantorvalSet l`. -/
theorem sum_div_pow_mem_cantorvalSet (l k : ℕ) {a : ℕ → ℕ}
    (ha : ∀ j < k, a j ≤ 2 * l + 1) (ha0 : a 0 = 2 * l + 1) :
    (∑ j ∈ Finset.range k, (a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1))) ∈ cantorvalSet l := by
  let b := cantorvalRedistribute l k a
  have hb_mem : ∀ n, b n ∈ cantorvalDigitFinset l := cantorvalRedistribute_mem l k ha
  rw [← sum_cantorvalRedistribute_eq l k ha0, mem_cantorvalSet_iff]
  refine ⟨b, hb_mem, ?_⟩
  rw [← (summable_of_mem_cantorvalDigitFinset hb_mem).sum_add_tsum_nat_add k]
  have htail : (∑' n : ℕ, (b (n + k) : ℝ) / ((2 * l + 2 : ℝ) ^ (n + k + 1))) = 0 := by
    have hzero : ∀ n : ℕ, b (n + k) = 0 := fun n ↦
      cantorvalRedistribute_of_le l k a (by omega)
    simp [hzero]
  change _ = (∑ j ∈ Finset.range k, (b j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1))) + _
  rw [htail, add_zero]

end CarryAlgorithm

/-! ### Section 2: Density in $[(2l + 1)/(2l + 2), 1]$ and Containment of $I_l$ -/

section CoreIntervalContainment

private lemma exists_base_digits_sum_eq {B : ℕ} (hB : 0 < B) :
    ∀ (m N : ℕ), N < B ^ m → ∃ d : ℕ → ℕ, (∀ t < m, d t < B) ∧
      (N : ℝ) / ((B : ℝ) ^ m) = ∑ t ∈ Finset.range m, (d t : ℝ) / ((B : ℝ) ^ (t + 1))
  | 0, N, hN => by
    have hN0 : N = 0 := by simpa using hN
    exact ⟨fun _ ↦ 0, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim, by simp [hN0]⟩
  | m + 1, N, hN => by
    have hBm : 0 < B ^ m := Nat.pow_pos hB
    let q := N / B ^ m
    let r := N % B ^ m
    have hq : q < B := Nat.div_lt_of_lt_mul (by simpa [pow_succ', mul_comm] using hN)
    have hr : r < B ^ m := Nat.mod_lt N hBm
    obtain ⟨d', hd'_lt, hd'_eq⟩ := exists_base_digits_sum_eq hB m r hr
    refine ⟨fun t ↦ match t with | 0 => q | s + 1 => d' s, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero => exact hq
      | succ t => exact hd'_lt t (Nat.succ_lt_succ_iff.mp ht)
    · have hdecomp : (N : ℝ) = (B : ℝ) ^ m * (q : ℝ) + (r : ℝ) := by
        exact_mod_cast (Nat.div_add_mod N (B ^ m)).symm
      have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
      have hBm_ne : ((B : ℝ) ^ m) ≠ 0 := pow_ne_zero m hB_ne
      rw [Finset.sum_range_succ']
      change (N : ℝ) / ((B : ℝ) ^ (m + 1)) =
        (∑ k ∈ Finset.range m, (d' k : ℝ) / ((B : ℝ) ^ (k + 1 + 1))) + (q : ℝ) / ((B : ℝ) ^ 1)
      have hshift : (∑ k ∈ Finset.range m, (d' k : ℝ) / ((B : ℝ) ^ (k + 1 + 1))) =
          ((r : ℝ) / ((B : ℝ) ^ m)) / (B : ℝ) := by
        rw [hd'_eq, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [div_div, pow_succ]
      rw [hshift, pow_one, hdecomp, pow_succ]
      field_simp
      ring

/-- Density of `Papers.arxiv_2603_07575.cantorvalSet l` in $[(2l + 1) / (2l + 2), 1]$: for
every $\varepsilon > 0$ and $x \in [(2l + 1) / (2l + 2), 1]$, there exists $y \in K_l$ with
$|x - y| < \varepsilon$. -/
theorem exists_mem_cantorvalSet_abs_sub_lt (l : ℕ) {ε : ℝ} (hε : 0 < ε)
    {x : ℝ} (hx : x ∈ Set.Icc ((2 * l + 1 : ℝ) / (2 * l + 2 : ℝ)) 1) :
    ∃ y ∈ cantorvalSet l, |x - y| < ε := by
  let B : ℕ := 2 * l + 2
  have hB_pos : 0 < B := by omega
  have hB_cast : (B : ℝ) = (2 * l + 2 : ℝ) := by dsimp [B]; push_cast; rfl
  have hB_real : (2 : ℝ) ≤ (2 * l + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ B)
  have hr_lt : 1 / (2 * l + 2 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hr_lt
  have hm' : 1 / ((2 * l + 2 : ℝ) ^ (m + 1)) < ε := by
    have hle : 1 / ((2 * l + 2 : ℝ) ^ (m + 1)) ≤ (1 / (2 * l + 2 : ℝ)) ^ m := by
      rw [one_div_pow, pow_succ]
      exact div_le_div_of_nonneg_left (zero_le_one' ℝ) (by positivity)
        (by nlinarith [pow_pos (show (0 : ℝ) < 2 * l + 2 by positivity) m])
    exact hle.trans_lt hm
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · let a : ℕ → ℕ := fun _ ↦ 2 * l + 1
    have hy_mem : (∑ j ∈ Finset.range (m + 1), (a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1))) ∈
        cantorvalSet l :=
      sum_div_pow_mem_cantorvalSet l (m + 1) (fun _ _ ↦ le_rfl) rfl
    have hy_eq : (∑ j ∈ Finset.range (m + 1), (a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1))) =
        1 - 1 / ((2 * l + 2 : ℝ) ^ (m + 1)) := by
      have htel : ∀ j : ℕ, (a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1)) =
          1 / ((2 * l + 2 : ℝ) ^ j) - 1 / ((2 * l + 2 : ℝ) ^ (j + 1)) := fun j ↦ by
        have hBne : (2 * l + 2 : ℝ) ≠ 0 := by positivity
        dsimp [a]
        push_cast
        rw [pow_succ]
        field_simp
        ring
      simp_rw [htel]
      rw [Finset.sum_range_sub' fun j ↦ 1 / ((2 * l + 2 : ℝ) ^ j), pow_zero, div_one]
    refine ⟨_, hy_mem, ?_⟩
    rw [hy_eq, show (1 : ℝ) - (1 - 1 / ((2 * l + 2 : ℝ) ^ (m + 1))) =
        1 / ((2 * l + 2 : ℝ) ^ (m + 1)) by ring,
      abs_of_pos (by positivity)]
    exact hm'
  · let x' : ℝ := (2 * l + 2 : ℝ) * x - (2 * l + 1 : ℝ)
    have hx'0 : 0 ≤ x' := by
      have := (div_le_iff₀ (show (0 : ℝ) < 2 * l + 2 by positivity)).mp hx.1
      dsimp [x']
      linarith
    have hx'1 : x' < 1 := by
      dsimp [x']
      nlinarith
    have hscaled_nn : 0 ≤ ((2 * l + 2 : ℝ) ^ m) * x' := mul_nonneg (by positivity) hx'0
    have hscaled_lt : ((2 * l + 2 : ℝ) ^ m) * x' < ((B ^ m : ℕ) : ℝ) := by
      rw [Nat.cast_pow, hB_cast]
      exact mul_lt_of_lt_one_right (by positivity) hx'1
    let N : ℕ := ⌊((2 * l + 2 : ℝ) ^ m) * x'⌋₊
    have hN_lt : N < B ^ m := (Nat.floor_lt hscaled_nn).mpr hscaled_lt
    have hN_le : (N : ℝ) ≤ ((2 * l + 2 : ℝ) ^ m) * x' := Nat.floor_le hscaled_nn
    have hlt_N1 : ((2 * l + 2 : ℝ) ^ m) * x' < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    obtain ⟨d, hd_lt, hd_eq⟩ := exists_base_digits_sum_eq hB_pos m N hN_lt
    rw [hB_cast] at hd_eq
    let a : ℕ → ℕ := fun j ↦ match j with | 0 => 2 * l + 1 | t + 1 => d t
    have ha_le : ∀ j < m + 1, a j ≤ 2 * l + 1 := by
      intro j hj
      cases j with
      | zero => exact le_rfl
      | succ t =>
        have := hd_lt t (Nat.succ_lt_succ_iff.mp hj)
        dsimp [a, B] at *
        omega
    have hy_mem : (∑ j ∈ Finset.range (m + 1), (a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1))) ∈
        cantorvalSet l :=
      sum_div_pow_mem_cantorvalSet l (m + 1) ha_le rfl
    have hy_val : (∑ j ∈ Finset.range (m + 1), (a j : ℝ) / ((2 * l + 2 : ℝ) ^ (j + 1))) =
        ((2 * l + 1 : ℝ) + (N : ℝ) / ((2 * l + 2 : ℝ) ^ m)) / (2 * l + 2 : ℝ) := by
      rw [Finset.sum_range_succ']
      have ha0_cast : (a 0 : ℝ) = (2 * l + 1 : ℝ) := by dsimp [a]; push_cast; rfl
      have hasucc : ∀ k : ℕ, a (k + 1) = d k := fun _ ↦ rfl
      simp_rw [hasucc, ha0_cast]
      have hsh : (∑ t ∈ Finset.range m, (d t : ℝ) / ((2 * l + 2 : ℝ) ^ (t + 1 + 1))) =
          ((N : ℝ) / ((2 * l + 2 : ℝ) ^ m)) / (2 * l + 2 : ℝ) := by
        rw [hd_eq, Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [div_div, pow_succ]
      rw [hsh, zero_add, pow_one, add_comm, ← add_div]
    refine ⟨_, hy_mem, ?_⟩
    rw [hy_val]
    have hdiff_eq : x - ((2 * l + 1 : ℝ) + (N : ℝ) / ((2 * l + 2 : ℝ) ^ m)) / (2 * l + 2 : ℝ) =
        (((2 * l + 2 : ℝ) ^ m) * x' - (N : ℝ)) / ((2 * l + 2 : ℝ) ^ (m + 1)) := by
      have hBne : (2 * l + 2 : ℝ) ≠ 0 := by positivity
      have hBmne : ((2 * l + 2 : ℝ) ^ m) ≠ 0 := pow_ne_zero m hBne
      dsimp [x']
      rw [pow_succ]
      field_simp
      ring
    rw [hdiff_eq, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    exact (div_lt_div_of_pos_right (by linarith) (by positivity)).trans hm'

/-- The interval $[(2l + 1) / (2l + 2), 1]$ is contained in
`Papers.arxiv_2603_07575.cantorvalSet l`. -/
theorem Icc_two_mul_add_one_div_subset (l : ℕ) :
    Set.Icc ((2 * l + 1 : ℝ) / (2 * l + 2 : ℝ)) 1 ⊆ cantorvalSet l := by
  intro x hx
  rw [← (isClosed_cantorvalSet l).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hy, hdist⟩ := exists_mem_cantorvalSet_abs_sub_lt l hε hx
  exact ⟨y, hy, by simpa [Real.dist_eq] using hdist⟩

/-- The central interval $I_l = [2l / (2l + 1), 1]$ is entirely contained in
`Papers.arxiv_2603_07575.cantorvalSet l`. -/
theorem cantorvalCoreInterval_subset_cantorvalSet (l : ℕ) :
    cantorvalCoreInterval l ⊆ cantorvalSet l := by
  intro x hx
  rw [mem_cantorvalCoreInterval_iff] at hx
  by_cases hmid : (2 * l + 1 : ℝ) / (2 * l + 2 : ℝ) ≤ x
  · exact Icc_two_mul_add_one_div_subset l ⟨hmid, hx.2⟩
  · push Not at hmid
    rw [← sub_mem_cantorvalSet_iff l x]
    refine Icc_two_mul_add_one_div_subset l ⟨?_, ?_⟩
    · have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
      have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
      have hle : (2 * l + 1 : ℝ) / (2 * l + 2 : ℝ) ≤
          (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) - (2 * l + 1 : ℝ) / (2 * l + 2 : ℝ) := by
        rw [le_sub_iff_add_le, ← two_mul, mul_div_assoc', div_le_div_iff₀ h2l2 h2l1]
        nlinarith
      linarith
    · have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
      have heq : (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) - (2 * l : ℝ) / (2 * l + 1 : ℝ) = 1 := by
        rw [← sub_div, show (4 * l + 1 : ℝ) - 2 * l = 2 * l + 1 by ring, div_self h2l1.ne']
      linarith [hx.1]

end CoreIntervalContainment

/-! ### Section 3: Tail Sums of `cantorvalSeries` and Failure of Kakeya's Condition -/

section TailInequalities

/-- The $n$-th tail $Z_n = \sum_{k = 0}^{\infty} z_{n + 1 + k}$ of
`Papers.arxiv_2603_07575.cantorvalSeries l`. -/
noncomputable def cantorvalSeriesTail (l : ℕ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, cantorvalSeries l (n + 1 + k)

lemma cantorvalSeriesTail_def (l : ℕ) (n : ℕ) :
    cantorvalSeriesTail l n = ∑' k : ℕ, cantorvalSeries l (n + 1 + k) := by
  rfl

/-- Decomposition of the total sum into the prefix sum through $n$ and the $n$-th tail. -/
theorem sum_range_add_cantorvalSeriesTail (l n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), cantorvalSeries l k) + cantorvalSeriesTail l n =
      (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) := by
  have h := (summable_cantorvalSeries l).sum_add_tsum_nat_add (n + 1)
  rw [tsum_cantorvalSeries l] at h
  simpa [cantorvalSeriesTail_def, Nat.add_comm] using h

/-- Closed-form tail sum at the end of block $q$ ($n = q(l + 1) + l$):
$Z_{q(l + 1) + l} = (4l + 1) / ((2l + 1)(2l + 2)^{q + 1})$. -/
theorem cantorvalSeriesTail_block_end (l q : ℕ) :
    cantorvalSeriesTail l (q * (l + 1) + l) =
      (4 * l + 1 : ℝ) / ((2 * l + 1 : ℝ) * ((2 * l + 2 : ℝ) ^ (q + 1))) := by
  rw [cantorvalSeriesTail_def]
  have hidx : ∀ k : ℕ, q * (l + 1) + l + 1 + k = (q + 1) * (l + 1) + k := fun k ↦ by ring
  simp_rw [hidx, cantorvalSeries_block_shift l q, tsum_div_const, tsum_cantorvalSeries l, div_div]

/-- Closed-form tail sum at an arbitrary position $n = q(l + 1) + r$ ($r < l + 1$) within block
$q$. -/
theorem cantorvalSeriesTail_mul_add (l q : ℕ) {r : ℕ} (hr : r < l + 1) :
    cantorvalSeriesTail l (q * (l + 1) + r) =
      (2 * ((l - r : ℕ) : ℝ)) / ((2 * l + 2 : ℝ) ^ (q + 1)) +
        (4 * l + 1 : ℝ) / ((2 * l + 1 : ℝ) * ((2 * l + 2 : ℝ) ^ (q + 1))) := by
  let m := l - r
  have hm : (q * (l + 1) + r) + 1 + m = (q * (l + 1) + l) + 1 := by omega
  have hsplit :=
    ((summable_cantorvalSeries l).comp_injective fun _ _ h ↦ by omega :
      Summable fun k : ℕ ↦ cantorvalSeries l (q * (l + 1) + r + 1 + k)).sum_add_tsum_nat_add m
  dsimp only [Function.comp_def] at hsplit
  rw [cantorvalSeriesTail_def, ← hsplit]
  have hfin : (∑ k ∈ Finset.range m, cantorvalSeries l (q * (l + 1) + r + 1 + k)) =
      (2 * (m : ℝ)) / ((2 * l + 2 : ℝ) ^ (q + 1)) := by
    have hterm : ∀ k ∈ Finset.range m,
        cantorvalSeries l (q * (l + 1) + r + 1 + k) =
          2 / ((2 * l + 2 : ℝ) ^ (q + 1)) := by
      intro k hk
      have hk_lt : k < l - r := Finset.mem_range.mp hk
      rw [show q * (l + 1) + r + 1 + k = q * (l + 1) + (r + 1 + k) by omega,
        cantorvalSeries_mul_add_of_lt l q (by omega)]
      simp [Nat.succ_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_assoc', mul_comm]
  have htail : (∑' k : ℕ, cantorvalSeries l (q * (l + 1) + r + 1 + (k + m))) =
      cantorvalSeriesTail l (q * (l + 1) + l) := by
    rw [cantorvalSeriesTail_def]
    congr 1
    ext k
    congr 1
    omega
  rw [hfin, htail, cantorvalSeriesTail_block_end]

/-- Exact characterization of strict tail-below-term gaps for $l \ge 1$:
$Z_n < z_n$ holds if and only if $n \equiv l \pmod{l + 1}$ (the final position of a block). -/
theorem cantorvalSeriesTail_lt_iff {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    cantorvalSeriesTail l n < cantorvalSeries l n ↔ n % (l + 1) = l := by
  let q := n / (l + 1)
  let r := n % (l + 1)
  have hr : r < l + 1 := Nat.mod_lt n (Nat.succ_pos l)
  have hn : n = q * (l + 1) + r := by
    have := Nat.div_add_mod n (l + 1)
    dsimp [q, r]
    linarith
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have hpow : (0 : ℝ) < (2 * l + 2 : ℝ) ^ (q + 1) := by positivity
  conv_lhs =>
    rw [hn, cantorvalSeriesTail_mul_add l q hr, cantorvalSeries_mul_add_of_lt l q hr]
  change _ ↔ r = l
  by_cases hrl : r = l
  · simp only [hrl, iff_true, Nat.sub_self, Nat.cast_zero, mul_zero, zero_div, zero_add,
      show l ≠ 0 by omega, ↓reduceIte]
    rw [div_lt_div_iff₀ (mul_pos h2l1 hpow) hpow]
    nlinarith
  · simp only [hrl, iff_false, not_lt]
    have hlr : 1 ≤ l - r := by omega
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, Nat.sub_zero]
      have h1 : (2 * l + 1 : ℝ) / ((2 * l + 2 : ℝ) ^ (q + 1)) =
          ((2 * l + 1 : ℝ) * (2 * l + 1 : ℝ)) /
            ((2 * l + 1 : ℝ) * ((2 * l + 2 : ℝ) ^ (q + 1))) := by
        rw [mul_div_mul_left _ _ h2l1.ne']
      have h2 : (2 * (l : ℝ)) / ((2 * l + 2 : ℝ) ^ (q + 1)) +
          (4 * l + 1 : ℝ) / ((2 * l + 1 : ℝ) * ((2 * l + 2 : ℝ) ^ (q + 1))) =
          ((2 * (l : ℝ)) * (2 * l + 1 : ℝ) + (4 * l + 1 : ℝ)) /
            ((2 * l + 1 : ℝ) * ((2 * l + 2 : ℝ) ^ (q + 1))) := by
        have h1ne := h2l1.ne'
        have hpne := hpow.ne'
        field_simp
      rw [h1, h2]
      refine div_le_div_of_nonneg_right ?_ (mul_pos h2l1 hpow).le
      have hl_real : (1 : ℝ) ≤ l := by exact_mod_cast hl
      nlinarith
    · simp only [hr0, ↓reduceIte]
      have hge1 : (1 : ℝ) ≤ ((l - r : ℕ) : ℝ) := by exact_mod_cast hlr
      have hle_first : 2 / ((2 * l + 2 : ℝ) ^ (q + 1)) ≤
          (2 * ((l - r : ℕ) : ℝ)) / ((2 * l + 2 : ℝ) ^ (q + 1)) :=
        div_le_div_of_nonneg_right (by linarith) hpow.le
      linarith [div_pos (show (0 : ℝ) < 4 * l + 1 by positivity) (mul_pos h2l1 hpow)]

/-- Exact characterization of strict term-below-tail overlap for $l \ge 1$:
$z_n < Z_n$ holds if and only if $n \not\equiv l \pmod{l + 1}$ (in particular $z_n \ne Z_n$ for
every $n \in \mathbb{N}$ when $l \ge 1$). -/
theorem cantorvalSeries_lt_tail_iff {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    cantorvalSeries l n < cantorvalSeriesTail l n ↔ n % (l + 1) ≠ l := by
  let q := n / (l + 1)
  let r := n % (l + 1)
  have hr : r < l + 1 := Nat.mod_lt n (Nat.succ_pos l)
  have hn : n = q * (l + 1) + r := by
    have := Nat.div_add_mod n (l + 1)
    dsimp [q, r]
    linarith
  constructor
  · intro hlt hreq
    exact not_lt_of_gt hlt ((cantorvalSeriesTail_lt_iff hl n).mpr hreq)
  · intro hne
    have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
    have hpow : (0 : ℝ) < (2 * l + 2 : ℝ) ^ (q + 1) := by positivity
    have hlr : 1 ≤ l - r := by omega
    rw [hn, cantorvalSeriesTail_mul_add l q hr, cantorvalSeries_mul_add_of_lt l q hr]
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, Nat.sub_zero]
      have h1 : (2 * l + 1 : ℝ) / ((2 * l + 2 : ℝ) ^ (q + 1)) =
          ((2 * l + 1 : ℝ) * (2 * l + 1 : ℝ)) /
            ((2 * l + 1 : ℝ) * ((2 * l + 2 : ℝ) ^ (q + 1))) := by
        rw [mul_div_mul_left _ _ h2l1.ne']
      have h2 : (2 * (l : ℝ)) / ((2 * l + 2 : ℝ) ^ (q + 1)) +
          (4 * l + 1 : ℝ) / ((2 * l + 1 : ℝ) * ((2 * l + 2 : ℝ) ^ (q + 1))) =
          ((2 * (l : ℝ)) * (2 * l + 1 : ℝ) + (4 * l + 1 : ℝ)) /
            ((2 * l + 1 : ℝ) * ((2 * l + 2 : ℝ) ^ (q + 1))) := by
        have h1ne := h2l1.ne'
        have hpne := hpow.ne'
        field_simp
      rw [h1, h2]
      refine div_lt_div_of_pos_right ?_ (mul_pos h2l1 hpow)
      have hl_real : (1 : ℝ) ≤ l := by exact_mod_cast hl
      nlinarith
    · simp only [hr0, ↓reduceIte]
      have hge1 : (1 : ℝ) ≤ ((l - r : ℕ) : ℝ) := by exact_mod_cast hlr
      have hle_first : 2 / ((2 * l + 2 : ℝ) ^ (q + 1)) ≤
          (2 * ((l - r : ℕ) : ℝ)) / ((2 * l + 2 : ℝ) ^ (q + 1)) :=
        div_le_div_of_nonneg_right (by linarith) hpow.le
      linarith [div_pos (show (0 : ℝ) < 4 * l + 1 by positivity) (mul_pos h2l1 hpow)]

/-- At the $l$-th term ($0$-based index $l - 1$, corresponding to $1$-based index $l$), $z_{l - 1} <
Z_{l - 1}$ for every $l \ge 1$. -/
theorem cantorvalSeries_lt_tail_pred {l : ℕ} (hl : 1 ≤ l) :
    cantorvalSeries l (l - 1) < cantorvalSeriesTail l (l - 1) := by
  rw [cantorvalSeries_lt_tail_iff hl]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- For $l \ge 1$, the strict inequality $Z_n < z_n$ holds infinitely often. -/
theorem frequently_cantorvalSeriesTail_lt {l : ℕ} (hl : 1 ≤ l) :
    ∃ᶠ n in atTop, cantorvalSeriesTail l n < cantorvalSeries l n := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨N * (l + 1) + l, by nlinarith, (cantorvalSeriesTail_lt_iff hl _).mpr ?_⟩
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_self l)]

/-- For $l \ge 1$, the strict inequality $z_n < Z_n$ holds infinitely often. -/
theorem frequently_cantorvalSeries_lt_tail {l : ℕ} (hl : 1 ≤ l) :
    ∃ᶠ n in atTop, cantorvalSeries l n < cantorvalSeriesTail l n := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨N * (l + 1), by nlinarith, (cantorvalSeries_lt_tail_iff hl _).mpr ?_⟩
  rw [Nat.mul_mod_left]
  omega

end TailInequalities

end Papers.arxiv_2603_07575
