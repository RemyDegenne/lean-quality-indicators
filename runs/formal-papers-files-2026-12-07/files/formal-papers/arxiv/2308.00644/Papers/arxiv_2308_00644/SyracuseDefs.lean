module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Permutation Patterns
   of the Iterated Syracuse Function", arXiv:2308.00644, https://arxiv.org/abs/2308.00644v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Collatz.Accelerated
public import Mathlib.Data.ENat.Lattice

/-!
# Syracuse Function, Cycle Bounds, Collatz Equivalences, and Dropping Time

First foundational module for Melvyn B. Nathanson, *Permutation Patterns of the Iterated
Syracuse Function* (`arXiv:2308.00644`, Integers 24A (2024), #A14, pp. 1–24).

Formalizes:
- Odd positive integers `omegaSet`, the sequence $r_k = \sum_{i=0}^k 4^i$ (`rSeq`) and the
  exceptional preimage set `r0Set` of $S(m) = 1$ ($m > 1$).
- Modular evaluation and upper bound lemmas for `Nat.collatzSyracuseStep`, characterization of
  $S(m) = 1$, $S(m) = m$, and nonexistence of nontrivial 2-cycles and 3-cycles on odd integers.
- Equivalences between `Nat.CollatzConjecture` and the odd-integer formulations of $C$
  (`Nat.collatzClassicStep`), $C_1$ (`Nat.collatzStep`), and the Syracuse dropping time
  `droppingTime`.
- Increasing-decreasing patterns `HasIncDecPattern` and `IsWildlyIncDec`.

Every declaration lives inside `namespace Papers.arxiv_2308_00644` and is proved under standard
Lean axioms.

## Main declarations

- `omegaSet`, `rSeq`, `r0Set`, `collatzSyracuseStep_eq_of_eq_two_pow_mul`,
  `collatzSyracuseStep_le_of_eq_two_pow_mul`, `collatzSyracuseStep_eq_one_iff`,
  `collatzSyracuseStep_eq_self_iff`, `iterate_two_collatzSyracuseStep_eq_self_iff`,
  `iterate_three_collatzSyracuseStep_eq_self_iff`.
- `collatzClassicStep_eq_cases`, `collatzStep_eq_cases`,
  `collatzConjecture_iff_classic_odd`, `collatzConjecture_iff_step_odd`,
  `collatzConjecture_iff_syracuse_odd`.
- `HasIncDecPattern`, `IsWildlyIncDec`, `hasIncDecPattern_collatzSyracuseStep_seven`,
  `droppingTime`, `droppingTime_le_coe_iff`, `coe_lt_droppingTime_iff`,
  `droppingTime_lt_top_iff`, `droppingTime_eq_coe_iff`, `droppingTime_eq_top_iff`,
  `collatzConjecture_iff_droppingTime_lt_top`.

## Source correspondence

- `main.tex` Section 1 (lines 230–276, 370–390) and Section 6
  (lines 1427–1432).

## Formalization notes

None in this module (see `README.md` for Section 2 and Section 6 notes).
-/

public section

namespace Papers.arxiv_2308_00644

open PaperLib.Nat

/-! ### 1. Odd Positive Integers and Geometric Sequence $r_k$ -/

/-- The set $\Omega$ of odd positive natural numbers (`Odd m` automatically implies `0 < m`). -/
def omegaSet : Set ℕ :=
  {m : ℕ | Odd m}

/-- Definitional unfolding of `omegaSet`. -/
lemma omegaSet_def : omegaSet = {m : ℕ | Odd m} := by rfl

/-- Membership characterization for `omegaSet`. -/
@[simp]
theorem mem_omegaSet {m : ℕ} : m ∈ omegaSet ↔ Odd m := by rfl

/-- Every element of `omegaSet` is positive. -/
theorem pos_of_mem_omegaSet {m : ℕ} (hm : m ∈ omegaSet) : 0 < m :=
  Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm

/-- `omegaSet` equals `{m : ℕ | 0 < m ∧ Odd m}`. -/
theorem omegaSet_eq_pos_and_odd : omegaSet = {m : ℕ | 0 < m ∧ Odd m} := by
  ext m
  exact ⟨fun hm ↦ ⟨pos_of_mem_omegaSet hm, hm⟩, fun ⟨_, hm⟩ ↦ hm⟩

/-- The geometric sequence $r_k = \sum_{i=0}^k 4^i = (4^{k+1} - 1)/3$. -/
def rSeq (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), 4 ^ i

/-- Definitional unfolding of `rSeq`. -/
lemma rSeq_def (k : ℕ) : rSeq k = ∑ i ∈ Finset.range (k + 1), 4 ^ i := by rfl

/-- Base value $r_0 = 1$. -/
@[simp]
theorem rSeq_zero : rSeq 0 = 1 := by
  simp [rSeq_def]

/-- Base value $r_1 = 5$. -/
@[simp]
theorem rSeq_one : rSeq 1 = 5 := by
  simp [rSeq_def, Finset.sum_range_succ]

/-- One-step recurrence $r_{k+1} = r_k + 4^{k+1}$. -/
theorem rSeq_succ (k : ℕ) : rSeq (k + 1) = rSeq k + 4 ^ (k + 1) := by
  rw [rSeq_def, rSeq_def, Finset.sum_range_succ]

/-- Exact closed-form numerator identity $3 r_k + 1 = 4^{k+1}$. -/
theorem three_mul_rSeq_add_one (k : ℕ) : 3 * rSeq k + 1 = 4 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rSeq_succ]
    have h4 : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
    omega

/-- `rSeq` is strictly increasing. -/
theorem rSeq_strictMono : StrictMono rSeq :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [rSeq_succ]
    have h4 : 0 < 4 ^ (k + 1) := by positivity
    omega

/-- Lower bound $4^k \le r_k$. -/
theorem pow_four_le_rSeq (k : ℕ) : 4 ^ k ≤ rSeq k := by
  rw [rSeq_def, Finset.sum_range_succ]
  omega

/-- Upper bound $r_k < 4^{k+1}$. -/
theorem rSeq_lt_pow_four_succ (k : ℕ) : rSeq k < 4 ^ (k + 1) := by
  have h := three_mul_rSeq_add_one k
  omega

/-- Every $r_k$ is odd. -/
theorem odd_rSeq (k : ℕ) : Odd (rSeq k) := by
  have h := three_mul_rSeq_add_one k
  have hev : Even (4 ^ (k + 1)) := by
    rw [show 4 ^ (k + 1) = 4 * 4 ^ k by ring]
    exact ⟨2 * 4 ^ k, by ring⟩
  rcases hev with ⟨t, ht⟩
  rcases Nat.even_or_odd (rSeq k) with ⟨a, ha⟩ | hodd
  · omega
  · exact hodd

/-- For $k \ge 1$, $r_k \equiv 5 \pmod 8$. -/
theorem rSeq_mod_eight {k : ℕ} (hk : 1 ≤ k) : rSeq k % 8 = 5 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, rSeq_succ]
    have hdiv : 8 ∣ 4 ^ (m + 2) := by
      have h1 : 4 ^ (m + 2) = 16 * 4 ^ m := by ring
      rw [h1]
      exact ⟨2 * 4 ^ m, by ring⟩
    omega

/-- The exceptional set $\mathcal{R}_0 = \{r_k : k \ge 1\} = \{5, 21, 85, \dots\}$ where
$S(m) = 1$ with $m > 1$. -/
def r0Set : Set ℕ :=
  {m : ℕ | ∃ k : ℕ, 1 ≤ k ∧ m = rSeq k}

/-- Definitional unfolding of `r0Set`. -/
lemma r0Set_def : r0Set = {m : ℕ | ∃ k : ℕ, 1 ≤ k ∧ m = rSeq k} := by rfl

/-- Membership characterization for `r0Set`. -/
@[simp]
theorem mem_r0Set {m : ℕ} : m ∈ r0Set ↔ ∃ k : ℕ, 1 ≤ k ∧ m = rSeq k := by rfl

/-- Every element of `r0Set` is odd. -/
theorem r0Set_subset_omegaSet : r0Set ⊆ omegaSet := by
  rintro m ⟨k, _, rfl⟩
  exact odd_rSeq k

/-- Every element of `r0Set` is congruent to `5` modulo `8`. -/
theorem mod_eight_of_mem_r0Set {m : ℕ} (hm : m ∈ r0Set) : m % 8 = 5 := by
  rcases hm with ⟨k, hk, rfl⟩
  exact rSeq_mod_eight hk

/-! ### 2. Syracuse Map Evaluation, Preimages of $1$, and Short-Cycle Nonexistence -/

/-- Exact evaluation of `Nat.collatzSyracuseStep m` from $3m + 1 = 2^e k$ with $k$ odd. -/
theorem collatzSyracuseStep_eq_of_eq_two_pow_mul {m e k : ℕ} (hk : Odd k)
    (h : 3 * m + 1 = 2 ^ e * k) : Nat.collatzSyracuseStep m = k := by
  have hmul : 2 ^ multiplicity 2 (3 * m + 1) * Nat.collatzSyracuseStep m = 2 ^ e * k :=
    (Nat.two_pow_mul_collatzSyracuseStep m).trans h
  have hs : Odd (Nat.collatzSyracuseStep m) := Nat.odd_collatzSyracuseStep m
  set v := multiplicity 2 (3 * m + 1)
  have hve : v = e := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨t, ht⟩ : ∃ t, e = v + (t + 1) := ⟨e - v - 1, by omega⟩
      rw [ht, pow_add, mul_assoc] at hmul
      have h2 := Nat.mul_left_cancel (pow_pos (by omega : 0 < 2) v) hmul
      have hev : Even (Nat.collatzSyracuseStep m) := by
        rw [h2, pow_succ']
        exact ⟨2 ^ t * k, by ring⟩
      exact (Nat.not_even_iff_odd.mpr hs) hev
    · obtain ⟨t, ht⟩ : ∃ t, v = e + (t + 1) := ⟨v - e - 1, by omega⟩
      rw [ht, pow_add, mul_assoc] at hmul
      have h2 := Nat.mul_left_cancel (pow_pos (by omega : 0 < 2) e) hmul
      have hev : Even k := by
        rw [← h2, pow_succ']
        exact ⟨2 ^ t * Nat.collatzSyracuseStep m, by ring⟩
      exact (Nat.not_even_iff_odd.mpr hk) hev
  subst hve
  exact Nat.mul_left_cancel (pow_pos (by omega : 0 < 2) v) hmul

/-- Upper bound `Nat.collatzSyracuseStep m ≤ k` from any factorization $3m + 1 = 2^e k$. -/
theorem collatzSyracuseStep_le_of_eq_two_pow_mul {m e k : ℕ}
    (h : 3 * m + 1 = 2 ^ e * k) : Nat.collatzSyracuseStep m ≤ k := by
  have hmul : 2 ^ multiplicity 2 (3 * m + 1) * Nat.collatzSyracuseStep m = 2 ^ e * k :=
    (Nat.two_pow_mul_collatzSyracuseStep m).trans h
  have hs : Odd (Nat.collatzSyracuseStep m) := Nat.odd_collatzSyracuseStep m
  set v := multiplicity 2 (3 * m + 1)
  have hev : e ≤ v := by
    by_contra hlt
    have hve : v < e := Nat.lt_of_not_ge hlt
    obtain ⟨t, ht⟩ : ∃ t, e = v + (t + 1) := ⟨e - v - 1, by omega⟩
    rw [ht, pow_add, mul_assoc] at hmul
    have h2 := Nat.mul_left_cancel (pow_pos (by omega : 0 < 2) v) hmul
    have heven : Even (Nat.collatzSyracuseStep m) := by
      rw [h2, pow_succ']
      exact ⟨2 ^ t * k, by ring⟩
    exact (Nat.not_even_iff_odd.mpr hs) heven
  obtain ⟨t, ht⟩ : ∃ t, v = e + t := ⟨v - e, by omega⟩
  rw [ht, pow_add, mul_assoc] at hmul
  have h2 := Nat.mul_left_cancel (pow_pos (by omega : 0 < 2) e) hmul
  have htpos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
  nlinarith

private lemma pow_four_mod_three (k : ℕ) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]

private lemma two_pow_eq_odd_mul_one_even_exp {n : ℕ} (hn : 1 ≤ n) (hmod : 2 ^ n % 3 = 1) :
    Even n := by
  by_contra hodd
  have ho : Odd n := Nat.not_even_iff_odd.mp hodd
  rcases ho with ⟨k, rfl⟩
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ', pow_mul]
    norm_num
  have h4 : 4 ^ k % 3 = 1 := pow_four_mod_three k
  have hmod2 : (2 * 4 ^ k) % 3 = 2 := by
    rw [Nat.mul_mod, h4]
  rw [hpow] at hmod
  omega

/-- Preimage characterization of $1$ under the Syracuse function on odd integers:
$S(m) = 1 \iff m = \sum_{i=0}^k 4^i$ for some $k \ge 0$. -/
theorem collatzSyracuseStep_eq_one_iff_exists {m : ℕ} (hm : Odd m) :
    Nat.collatzSyracuseStep m = 1 ↔ ∃ k : ℕ, m = rSeq k := by
  constructor
  · intro h1
    have hmul := Nat.two_pow_mul_collatzSyracuseStep m
    rw [h1, mul_one] at hmul
    set e := multiplicity 2 (3 * m + 1)
    have he1 : 1 ≤ e := Nat.one_le_multiplicity_two_three_mul_add_one hm
    have hmod : 2 ^ e % 3 = 1 := by omega
    rcases two_pow_eq_odd_mul_one_even_exp he1 hmod with ⟨t, ht⟩
    have ht1 : 1 ≤ t := by omega
    obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    refine ⟨k, ?_⟩
    have h4 : 2 ^ e = 4 ^ (k + 1) := by
      rw [ht, hk, ← two_mul, pow_mul]
      norm_num
    have hr := three_mul_rSeq_add_one k
    omega
  · rintro ⟨k, rfl⟩
    have hr := three_mul_rSeq_add_one k
    have hpow : 4 ^ (k + 1) = 2 ^ (2 * (k + 1)) := by
      rw [pow_mul]
      norm_num
    have h2 : 3 * rSeq k + 1 = 2 ^ (2 * (k + 1)) * 1 := by
      rw [hr, hpow, mul_one]
    exact collatzSyracuseStep_eq_of_eq_two_pow_mul (by decide : Odd 1) h2

/-- Preimage characterization split into `{1}` and `r0Set`. -/
theorem collatzSyracuseStep_eq_one_iff {m : ℕ} (hm : Odd m) :
    Nat.collatzSyracuseStep m = 1 ↔ m = 1 ∨ m ∈ r0Set := by
  rw [collatzSyracuseStep_eq_one_iff_exists hm]
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inl rSeq_zero
    | succ k => exact Or.inr ⟨k + 1, by omega, rfl⟩
  · rintro (rfl | ⟨k, _, rfl⟩)
    · exact ⟨0, rSeq_zero.symm⟩
    · exact ⟨k, rfl⟩

/-- The only fixed point of `Nat.collatzSyracuseStep` among odd integers is `1`. -/
theorem collatzSyracuseStep_eq_self_iff {m : ℕ} (hm : Odd m) :
    Nat.collatzSyracuseStep m = m ↔ m = 1 := by
  constructor
  · intro h
    have hmul := Nat.two_pow_mul_collatzSyracuseStep m
    rw [h] at hmul
    set e := multiplicity 2 (3 * m + 1)
    have he1 : 1 ≤ e := Nat.one_le_multiplicity_two_three_mul_add_one hm
    have hm_pos : 1 ≤ m := pos_of_mem_omegaSet hm
    have he_le : e ≤ 2 := by
      by_contra hgt
      have hge : 3 ≤ e := by omega
      have h8 : 8 ≤ 2 ^ e := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
      nlinarith
    rcases (by omega : e = 1 ∨ e = 2) with h1 | h2
    · rw [h1] at hmul; omega
    · rw [h2] at hmul; omega
  · rintro rfl
    exact Nat.collatzSyracuseStep_one

/-- There are no nontrivial 2-cycles of `Nat.collatzSyracuseStep` on odd integers. -/
theorem iterate_two_collatzSyracuseStep_eq_self_iff {m : ℕ} (hm : Odd m) :
    Nat.collatzSyracuseStep^[2] m = m ↔ m = 1 := by
  constructor
  · intro h
    rw [Function.iterate_succ_apply', Function.iterate_one] at h
    set m₁ := Nat.collatzSyracuseStep m
    have hm1_odd : Odd m₁ := Nat.odd_collatzSyracuseStep m
    have hm_pos : 1 ≤ m := pos_of_mem_omegaSet hm
    set e₁ := multiplicity 2 (3 * m + 1)
    set e₂ := multiplicity 2 (3 * m₁ + 1)
    have he₁ : 1 ≤ e₁ := Nat.one_le_multiplicity_two_three_mul_add_one hm
    have he₂ : 1 ≤ e₂ := Nat.one_le_multiplicity_two_three_mul_add_one hm1_odd
    have h1 : 2 ^ e₁ * m₁ = 3 * m + 1 := Nat.two_pow_mul_collatzSyracuseStep m
    have h2 : 2 ^ e₂ * m = 3 * m₁ + 1 := by
      have ht := Nat.two_pow_mul_collatzSyracuseStep m₁
      rwa [h] at ht
    have hcomb : 2 ^ (e₁ + e₂) * m = 9 * m + 3 + 2 ^ e₁ := by
      calc
        2 ^ (e₁ + e₂) * m = 2 ^ e₁ * (2 ^ e₂ * m) := by rw [pow_add, mul_assoc]
        _ = 2 ^ e₁ * (3 * m₁ + 1) := by rw [h2]
        _ = 3 * (2 ^ e₁ * m₁) + 2 ^ e₁ := by ring
        _ = 3 * (3 * m + 1) + 2 ^ e₁ := by rw [h1]
        _ = 9 * m + 3 + 2 ^ e₁ := by ring
    by_cases hgt1 : m = 1
    · exact hgt1
    · exfalso
      have hm3 : 3 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
      have he1_le : e₁ ≤ 2 := by
        by_contra hgt
        have h8 : 8 ≤ 2 ^ e₁ := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 3 ≤ e₁)
        have hlt_m1 : m₁ < m := by nlinarith
        have he2_eq : e₂ = 1 := by
          by_contra hne2
          have h4 : 4 ≤ 2 ^ e₂ := by
            simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ e₂)
          nlinarith
        have h2' : 2 * m = 3 * m₁ + 1 := by
          simpa [he2_eq] using h2
        have hcomb' : 2 * 2 ^ e₁ * m = 9 * m + 3 + 2 ^ e₁ := by
          rw [he2_eq, pow_succ] at hcomb
          linarith
        nlinarith
      rcases (by omega : e₁ = 1 ∨ e₁ = 2) with he₁1 | he₁2
      · rw [he₁1] at hcomb
        have hbound : 2 ^ (1 + e₂) * m < 16 * m := by
          have : 9 * m + 3 + 2 ^ 1 ≤ 9 * m + 5 := by omega
          nlinarith
        have he2_le : e₂ ≤ 2 := by
          by_contra hge
          have h16 : 16 ≤ 2 ^ (1 + e₂) := by
            simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 4 ≤ 1 + e₂)
          nlinarith
        rcases (by omega : e₂ = 1 ∨ e₂ = 2) with he₂1 | he₂2
        · rw [he₂1] at hcomb; omega
        · rw [he₂2] at hcomb; omega
      · rw [he₁2] at hcomb
        have hbound : 2 ^ (2 + e₂) * m < 16 * m := by
          have : 9 * m + 3 + 2 ^ 2 ≤ 9 * m + 7 := by omega
          nlinarith
        have he₂1 : e₂ = 1 := by
          by_contra hne
          have h16 : 16 ≤ 2 ^ (2 + e₂) := by
            simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 4 ≤ 2 + e₂)
          nlinarith
        rw [he₂1] at hcomb
        omega
  · rintro rfl
    exact Nat.collatzSyracuseStep_iterate_one 2

private lemma no_three_cycle_min (a b c : ℕ) (ha3 : 3 ≤ a) (hb3 : 3 ≤ b) (hc3 : 3 ≤ c)
    (hab : a ≤ b) (hac : a ≤ c)
    (hab_step : Nat.collatzSyracuseStep a = b) (hbc_step : Nat.collatzSyracuseStep b = c)
    (hca_step : Nat.collatzSyracuseStep c = a) : False := by
  have ha_odd : Odd a := by
    rw [← hca_step]
    exact Nat.odd_collatzSyracuseStep c
  have hb_odd : Odd b := hab_step ▸ Nat.odd_collatzSyracuseStep a
  have hc_odd : Odd c := hbc_step ▸ Nat.odd_collatzSyracuseStep b
  set ea := multiplicity 2 (3 * a + 1)
  set eb := multiplicity 2 (3 * b + 1)
  set ec := multiplicity 2 (3 * c + 1)
  have hea : 1 ≤ ea := Nat.one_le_multiplicity_two_three_mul_add_one ha_odd
  have heb : 1 ≤ eb := Nat.one_le_multiplicity_two_three_mul_add_one hb_odd
  have hec : 1 ≤ ec := Nat.one_le_multiplicity_two_three_mul_add_one hc_odd
  have hha : 2 ^ ea * b = 3 * a + 1 := hab_step ▸ Nat.two_pow_mul_collatzSyracuseStep a
  have hhb : 2 ^ eb * c = 3 * b + 1 := hbc_step ▸ Nat.two_pow_mul_collatzSyracuseStep b
  have hhc : 2 ^ ec * a = 3 * c + 1 := hca_step ▸ Nat.two_pow_mul_collatzSyracuseStep c
  have hea1 : ea = 1 := by
    by_contra hne
    have h4 : 4 ≤ 2 ^ ea := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ ea)
    nlinarith
  have hha' : 2 * b = 3 * a + 1 := by simpa [hea1] using hha
  have hhb' : 2 ^ (eb + 1) * c = 9 * a + 5 := by
    rw [pow_succ', mul_assoc, hhb]
    omega
  have heb_le : eb ≤ 2 := by
    by_contra hgt
    have h16 : 16 ≤ 2 ^ (eb + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 4 ≤ eb + 1)
    nlinarith
  have hc_eq : 2 ^ (1 + eb + ec) * a = 27 * a + 15 + 2 ^ (1 + eb) := by
    have he1' : 2 ^ (1 + eb) * c = 9 * a + 5 := by
      rw [add_comm] at hhb'
      exact hhb'
    calc
      2 ^ (1 + eb + ec) * a = 2 ^ (1 + eb) * (2 ^ ec * a) := by rw [pow_add, mul_assoc]
      _ = 2 ^ (1 + eb) * (3 * c + 1) := by rw [hhc]
      _ = 3 * (2 ^ (1 + eb) * c) + 2 ^ (1 + eb) := by ring
      _ = 3 * (9 * a + 5) + 2 ^ (1 + eb) := by rw [he1']
      _ = 27 * a + 15 + 2 ^ (1 + eb) := by ring
  rcases (by omega : eb = 1 ∨ eb = 2) with heb1 | heb2
  · rw [heb1] at hc_eq
    have hec_le : ec ≤ 3 := by
      by_contra hge
      have h64 : 64 ≤ 2 ^ (1 + 1 + ec) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 6 ≤ 1 + 1 + ec)
      have h2' : 2 ^ (1 + 1) = 4 := by norm_num
      rw [h2'] at hc_eq
      nlinarith
    rcases (by omega : ec = 1 ∨ ec = 2 ∨ ec = 3) with hec1 | hec2 | hec3
    · rw [hec1] at hc_eq; norm_num at hc_eq; omega
    · rw [hec2] at hc_eq; norm_num at hc_eq; omega
    · rw [hec3] at hc_eq; norm_num at hc_eq; omega
  · rw [heb2] at hc_eq
    have hec_le : ec ≤ 2 := by
      by_contra hge
      have h64 : 64 ≤ 2 ^ (1 + 2 + ec) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 6 ≤ 1 + 2 + ec)
      have h2' : 2 ^ (1 + 2) = 8 := by norm_num
      rw [h2'] at hc_eq
      nlinarith
    rcases (by omega : ec = 1 ∨ ec = 2) with hec1 | hec2
    · rw [hec1] at hc_eq; norm_num at hc_eq; omega
    · rw [hec2] at hc_eq; norm_num at hc_eq; omega

/-- There are no nontrivial 3-cycles of `Nat.collatzSyracuseStep` on odd integers. -/
theorem iterate_three_collatzSyracuseStep_eq_self_iff {m : ℕ} (hm : Odd m) :
    Nat.collatzSyracuseStep^[3] m = m ↔ m = 1 := by
  constructor
  · intro h
    by_cases hm1 : m = 1
    · exact hm1
    · exfalso
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one] at h
      set m₁ := Nat.collatzSyracuseStep m
      set m₂ := Nat.collatzSyracuseStep m₁
      have hm₁ : Odd m₁ := Nat.odd_collatzSyracuseStep m
      have hm₂ : Odd m₂ := Nat.odd_collatzSyracuseStep m₁
      have h_ne1 : ∀ x, Odd x → Nat.collatzSyracuseStep x = 1 →
          Nat.collatzSyracuseStep (Nat.collatzSyracuseStep (Nat.collatzSyracuseStep x)) = x →
          x = 1 := by
        intro x _ hx1 h3x
        have hstep3 :
            Nat.collatzSyracuseStep (Nat.collatzSyracuseStep (Nat.collatzSyracuseStep x)) = 1 := by
          rw [hx1, Nat.collatzSyracuseStep_one, Nat.collatzSyracuseStep_one]
        omega
      have hm3 : 3 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
      have hm1_3 : 3 ≤ m₁ := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.collatzSyracuseStep_pos m)) with h1' | hlt
        · exact absurd (h_ne1 m hm h1'.symm h) hm1
        · rcases hm₁ with ⟨t, ht⟩; omega
      have hm2_3 : 3 ≤ m₂ := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.collatzSyracuseStep_pos m₁)) with h1' | hlt
        · have h3m1 :
              Nat.collatzSyracuseStep (Nat.collatzSyracuseStep (Nat.collatzSyracuseStep m₁)) =
                m₁ := by
            change Nat.collatzSyracuseStep (Nat.collatzSyracuseStep m₂) = m₁
            rw [h]
          have hm1_eq1 := h_ne1 m₁ hm₁ h1'.symm h3m1
          omega
        · rcases hm₂ with ⟨t, ht⟩; omega
      have hle_cases : (m ≤ m₁ ∧ m ≤ m₂) ∨ (m₁ ≤ m ∧ m₁ ≤ m₂) ∨ (m₂ ≤ m ∧ m₂ ≤ m₁) := by
        omega
      rcases hle_cases with ⟨h12, h13⟩ | ⟨h21, h23⟩ | ⟨h31, h32⟩
      · exact no_three_cycle_min m m₁ m₂ hm3 hm1_3 hm2_3 h12 h13 rfl rfl h
      · exact no_three_cycle_min m₁ m₂ m hm1_3 hm2_3 hm3 h23 h21 rfl h rfl
      · exact no_three_cycle_min m₂ m m₁ hm2_3 hm3 hm1_3 h31 h32 h rfl rfl
  · rintro rfl
    exact Nat.collatzSyracuseStep_iterate_one 3

/-! ### 3. Equivalences with Classical and Shortcut Collatz Maps ($C$ and $C_1$) -/

/-- Classical Collatz function $C(m)$ equals `Nat.collatzClassicStep`. -/
theorem collatzClassicStep_eq_cases (m : ℕ) :
    Nat.collatzClassicStep m = if Even m then m / 2 else 3 * m + 1 :=
  Nat.collatzClassicStep_def m

/-- Shortcut Collatz function $C_1(m)$ equals `Nat.collatzStep`. -/
theorem collatzStep_eq_cases (m : ℕ) :
    collatzStep m = if Even m then m / 2 else (3 * m + 1) / 2 :=
  collatzStep_def m

/-- Equivalent Collatz conjecture for odd integers via $C$ (`Nat.collatzClassicStep`). -/
theorem collatzConjecture_iff_classic_odd :
    CollatzConjecture ↔
      ∀ m : ℕ, Odd m → ∃ k : ℕ, 1 ≤ k ∧ Nat.collatzClassicStep^[k] m = 1 := by
  rw [Nat.collatzConjecture_iff_classic]
  constructor
  · intro h m hm
    have hpos := pos_of_mem_omegaSet hm
    rcases h m hpos with ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [Function.iterate_zero_apply] at hk
      subst hk
      exact ⟨3, by omega, by decide⟩
    · exact ⟨k, hkpos, hk⟩
  · intro h m hm
    obtain ⟨e, d, hd_odd, rfl⟩ : ∃ e d : ℕ, Odd d ∧ m = 2 ^ e * d := by
      have hm0 : m ≠ 0 := by omega
      refine ⟨multiplicity 2 m, m.divMaxPow 2, ?_, (Nat.pow_multiplicity_mul_divMaxPow 2 m).symm⟩
      exact Nat.not_even_iff_odd.mp fun hev ↦
        Nat.not_dvd_divMaxPow (by omega : 1 < 2) hm0 (even_iff_two_dvd.mp hev)
    obtain ⟨k, _, hk⟩ := h d hd_odd
    refine ⟨e + k, ?_⟩
    rw [add_comm e k, Function.iterate_add_apply, Nat.iterate_collatzClassicStep_two_pow_mul, hk]

/-- Equivalent Collatz conjecture for odd integers via $C_1$ (`Nat.collatzStep`). -/
theorem collatzConjecture_iff_step_odd :
    CollatzConjecture ↔
      ∀ m : ℕ, Odd m → ∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] m = 1 := by
  rw [collatzConjecture_iff]
  constructor
  · intro h m hm
    exact h m (pos_of_mem_omegaSet hm)
  · intro h m hm
    obtain ⟨e, d, hd_odd, rfl⟩ : ∃ e d : ℕ, Odd d ∧ m = 2 ^ e * d := by
      have hm0 : m ≠ 0 := by omega
      refine ⟨multiplicity 2 m, m.divMaxPow 2, ?_, (Nat.pow_multiplicity_mul_divMaxPow 2 m).symm⟩
      exact Nat.not_even_iff_odd.mp fun hev ↦
        Nat.not_dvd_divMaxPow (by omega : 1 < 2) hm0 (even_iff_two_dvd.mp hev)
    obtain ⟨k, hk1, hk⟩ := h d hd_odd
    refine ⟨e + k, by omega, ?_⟩
    rw [add_comm e k, Function.iterate_add_apply, Nat.iterate_collatzStep_two_pow_mul, hk]

/-- Equivalent Collatz conjecture for odd integers via $S$ (`Nat.collatzSyracuseStep`) with
positive iteration count `1 ≤ r`. -/
theorem collatzConjecture_iff_syracuse_odd :
    CollatzConjecture ↔
      ∀ m : ℕ, Odd m → ∃ r : ℕ, 1 ≤ r ∧ Nat.collatzSyracuseStep^[r] m = 1 := by
  rw [Nat.collatzConjecture_iff_syracuse]
  constructor
  · intro h m hm
    obtain ⟨r, hr⟩ := h m hm
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp only [Function.iterate_zero_apply] at hr
      subst hr
      exact ⟨1, le_rfl, Nat.collatzSyracuseStep_iterate_one 1⟩
    · exact ⟨r, hrpos, hr⟩
  · intro h m hm
    obtain ⟨r, _, hr⟩ := h m hm
    exact ⟨r, hr⟩

/-! ### 4. Increasing-Decreasing Patterns and Dropping Time -/

/-- Increasing-decreasing pattern `V` along iterates of `S` starting at `m`. -/
def HasIncDecPattern (S : ℕ → ℕ) (V : List ℕ) (m : ℕ) : Prop :=
  (∀ v ∈ V, 0 < v) ∧
    ∀ i : Fin V.length,
      let start := (V.take i.1).sum
      ∀ j : Fin V[i.1],
        if Even i.1 then S^[start + j.1] m < S^[start + j.1 + 1] m
        else S^[start + j.1 + 1] m < S^[start + j.1] m

/-- Definitional unfolding of `HasIncDecPattern`. -/
lemma hasIncDecPattern_def (S : ℕ → ℕ) (V : List ℕ) (m : ℕ) :
    HasIncDecPattern S V m =
      ((∀ v ∈ V, 0 < v) ∧
        ∀ i : Fin V.length,
          let start := (V.take i.1).sum
          ∀ j : Fin V[i.1],
            if Even i.1 then S^[start + j.1] m < S^[start + j.1 + 1] m
            else S^[start + j.1 + 1] m < S^[start + j.1] m) := by
  rfl

/-- An arithmetic function `S` is wildly increasing-decreasing on `A` if every finite sequence of
positive integers occurs as an increasing-decreasing pattern in `A`. -/
def IsWildlyIncDec (S : ℕ → ℕ) (A : Set ℕ) : Prop :=
  ∀ V : List ℕ, (∀ v ∈ V, 0 < v) → ∃ m ∈ A, HasIncDecPattern S V m

/-- Definitional unfolding of `IsWildlyIncDec`. -/
lemma isWildlyIncDec_def (S : ℕ → ℕ) (A : Set ℕ) :
    IsWildlyIncDec S A =
      (∀ V : List ℕ, (∀ v ∈ V, 0 < v) → ∃ m ∈ A, HasIncDecPattern S V m) := by
  rfl

/-- Concrete witness: `m = 7` has increasing-decreasing pattern `[2, 1]` under
`Nat.collatzSyracuseStep` (`7 < 11 < 17 > 13`). -/
theorem hasIncDecPattern_collatzSyracuseStep_seven :
    HasIncDecPattern Nat.collatzSyracuseStep [2, 1] 7 := by
  have hs1 : Nat.collatzSyracuseStep 7 = 11 :=
    collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 1) ⟨5, by omega⟩ (by norm_num)
  have hs2 : Nat.collatzSyracuseStep 11 = 17 :=
    collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 1) ⟨8, by omega⟩ (by norm_num)
  have hs3 : Nat.collatzSyracuseStep 17 = 13 :=
    collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 2) ⟨6, by omega⟩ (by norm_num)
  have hi1 : Nat.collatzSyracuseStep^[1] 7 = 11 := by
    simpa only [Function.iterate_one] using hs1
  have hi2 : Nat.collatzSyracuseStep^[2] 7 = 17 := by
    rw [Function.iterate_succ_apply', hi1, hs2]
  have hi3 : Nat.collatzSyracuseStep^[3] 7 = 13 := by
    rw [Function.iterate_succ_apply', hi2, hs3]
  refine ⟨?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> omega
  · intro i
    fin_cases i
    · dsimp only
      intro j
      fin_cases j <;> simp_all
    · dsimp only
      intro j
      fin_cases j
      simp_all

/-- Syracuse dropping time $D(m) = \inf \{k \ge 1 : S^k(m) < m\}$ (taking `⊤` for $\infty$). -/
noncomputable def droppingTime (m : ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ k = (n : ℕ∞) ∧ Nat.collatzSyracuseStep^[n] m < m}

/-- Definitional unfolding of `droppingTime`. -/
lemma droppingTime_def (m : ℕ) :
    droppingTime m =
      sInf {k : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ k = (n : ℕ∞) ∧ Nat.collatzSyracuseStep^[n] m < m} := by
  rfl

/-- Characterization of `droppingTime m ≤ k` for finite `k : ℕ`. -/
theorem droppingTime_le_coe_iff (m k : ℕ) :
    droppingTime m ≤ (k : ℕ∞) ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ k ∧ Nat.collatzSyracuseStep^[n] m < m := by
  let S : Set ℕ∞ :=
    {x : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℕ∞) ∧ Nat.collatzSyracuseStep^[n] m < m}
  change sInf S ≤ (k : ℕ∞) ↔ _
  constructor
  · intro hle
    by_contra hnot
    push Not at hnot
    have hsucc : ((k + 1 : ℕ) : ℕ∞) ≤ sInf S := by
      refine le_sInf fun x hx ↦ ?_
      rcases hx with ⟨n, hn1, rfl, hnlt⟩
      have hkn : k + 1 ≤ n := by
        by_contra hle'
        exact Nat.not_le.mpr hnlt (hnot n hn1 (by omega))
      exact Nat.cast_le.mpr hkn
    have hbad : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hsucc.trans hle
    rw [Nat.cast_le] at hbad
    omega
  · rintro ⟨n, hn1, hnk, hnlt⟩
    have hmem : (n : ℕ∞) ∈ S := ⟨n, hn1, rfl, hnlt⟩
    exact (sInf_le hmem).trans (Nat.cast_le.mpr hnk)

/-- Characterization of `(k : ℕ∞) < droppingTime m` for finite `k : ℕ`. -/
theorem coe_lt_droppingTime_iff (m k : ℕ) :
    (k : ℕ∞) < droppingTime m ↔ ∀ n : ℕ, 1 ≤ n → n ≤ k → m ≤ Nat.collatzSyracuseStep^[n] m := by
  rw [← not_le, droppingTime_le_coe_iff]
  push Not
  rfl

/-- Characterization of `droppingTime m < ⊤`. -/
theorem droppingTime_lt_top_iff (m : ℕ) :
    droppingTime m < ⊤ ↔ ∃ n : ℕ, 1 ≤ n ∧ Nat.collatzSyracuseStep^[n] m < m := by
  constructor
  · intro hlt
    rw [lt_top_iff_ne_top] at hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt
    have hle : droppingTime m ≤ (k : ℕ∞) := hk.symm.le
    rcases (droppingTime_le_coe_iff m k).mp hle with ⟨n, hn1, _, hnlt⟩
    exact ⟨n, hn1, hnlt⟩
  · rintro ⟨n, hn1, hnlt⟩
    exact lt_of_le_of_lt ((droppingTime_le_coe_iff m n).mpr ⟨n, hn1, le_rfl, hnlt⟩)
      (ENat.natCast_lt_top n)

/-- Exact characterization of `droppingTime m = (k : ℕ∞)` for `1 ≤ k`: `k` is the smallest
positive integer with `S^k(m) < m`, and `m < S^j(m)` for all `1 ≤ j < k`. -/
theorem droppingTime_eq_coe_iff {m k : ℕ} (hk : 1 ≤ k) :
    droppingTime m = (k : ℕ∞) ↔
      Nat.collatzSyracuseStep^[k] m < m ∧
        ∀ j : ℕ, 1 ≤ j → j < k → m < Nat.collatzSyracuseStep^[j] m := by
  constructor
  · intro hdrop
    have hle : droppingTime m ≤ (k : ℕ∞) := hdrop.le
    have hlt_prev : ((k - 1 : ℕ) : ℕ∞) < droppingTime m := by
      rw [hdrop]
      exact Nat.cast_lt.mpr (by omega)
    have hge_prev := (coe_lt_droppingTime_iff m (k - 1)).mp hlt_prev
    refine ⟨?_, ?_⟩
    · rcases (droppingTime_le_coe_iff m k).mp hle with ⟨n, hn1, hnk, hnlt⟩
      have hneq : n = k := by
        by_contra hne
        exact Nat.not_le.mpr hnlt (hge_prev n hn1 (by omega))
      rwa [hneq] at hnlt
    · intro j hj1 hjk
      have hmj : m ≤ Nat.collatzSyracuseStep^[j] m := hge_prev j hj1 (by omega)
      refine lt_of_le_of_ne hmj ?_
      intro heq
      rcases (droppingTime_le_coe_iff m k).mp hle with ⟨n, hn1, hnk, hnlt⟩
      have hneq : n = k := by
        by_contra hne
        exact Nat.not_le.mpr hnlt (hge_prev n hn1 (by omega))
      rw [hneq] at hnlt
      have hsplit : Nat.collatzSyracuseStep^[k] m = Nat.collatzSyracuseStep^[k - j] m := by
        conv_lhs => rw [show k = (k - j) + j by omega, Function.iterate_add_apply, ← heq]
      rw [hsplit] at hnlt
      exact Nat.not_le.mpr hnlt (hge_prev (k - j) (by omega) (by omega))
  · rintro ⟨hltk, hgt⟩
    have hle : droppingTime m ≤ (k : ℕ∞) :=
      (droppingTime_le_coe_iff m k).mpr ⟨k, hk, le_rfl, hltk⟩
    have hlt_prev : ((k - 1 : ℕ) : ℕ∞) < droppingTime m :=
      (coe_lt_droppingTime_iff m (k - 1)).mpr fun n hn1 hnk ↦
        le_of_lt (hgt n hn1 (by omega))
    have hne_top : droppingTime m ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hle (ENat.natCast_lt_top k))
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne_top
    rw [← hd] at hle hlt_prev ⊢
    have hd_le : d ≤ k := Nat.cast_le.mp hle
    have hd_gt : k - 1 < d := Nat.cast_lt.mp hlt_prev
    congr 1
    omega

/-- Exact characterization of `droppingTime m = ⊤`. -/
theorem droppingTime_eq_top_iff (m : ℕ) :
    droppingTime m = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → m ≤ Nat.collatzSyracuseStep^[n] m := by
  constructor
  · intro htop
    have hnot : ¬droppingTime m < ⊤ := by simp [htop]
    rw [droppingTime_lt_top_iff] at hnot
    push Not at hnot
    exact hnot
  · intro hall
    rw [← not_ne_iff]
    intro hne
    have hlt : droppingTime m < ⊤ := lt_top_iff_ne_top.mpr hne
    rcases (droppingTime_lt_top_iff m).mp hlt with ⟨n, hn1, hnlt⟩
    exact Nat.not_le.mpr hnlt (hall n hn1)

/-- Equivalence of the Collatz conjecture with finiteness of `droppingTime m` for all odd
integers $m > 1$. -/
theorem collatzConjecture_iff_droppingTime_lt_top :
    CollatzConjecture ↔ ∀ m : ℕ, Odd m → 1 < m → droppingTime m < ⊤ := by
  rw [Nat.collatzConjecture_iff_syracuse]
  constructor
  · intro h m hm hm1
    obtain ⟨k, hk⟩ := h m hm
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at hk
        omega
      · exact hkpos
    exact (droppingTime_lt_top_iff m).mpr ⟨k, hk1, by omega⟩
  · intro hdrop m hm
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases Nat.eq_or_lt_of_le (pos_of_mem_omegaSet hm) with rfl | hm1
      · exact ⟨0, rfl⟩
      · obtain ⟨k, _, hlt⟩ := (droppingTime_lt_top_iff m).mp (hdrop m hm hm1)
        have hodd_k : Odd (Nat.collatzSyracuseStep^[k] m) :=
          Nat.odd_iterate_collatzSyracuseStep hm k
        obtain ⟨r, hr⟩ := ih (Nat.collatzSyracuseStep^[k] m) hlt hodd_k
        exact ⟨r + k, by rw [Function.iterate_add_apply, hr]⟩

end Papers.arxiv_2308_00644
