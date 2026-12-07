module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Gábriel, Máté Jánosik, Dávid
   Melján, Benedek Nádor, "The extensible no-$(k(n)+1)$-in-line problem", arXiv:2606.02843v1,
   https://arxiv.org/abs/2606.02843v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02843.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Modular Lattice Patterns and Period Bounds

This module defines the periodic modular lattice patterns `rationalPattern`, `unitFracSet`, and
`rationalLinearSet` used for linear limiters $k(n) = (p / q) n$ ($1 \le p \le q$) and unit-fraction
limiters $k(n) = n / m$ ($m \ge 1$), and establishes their quadrant containment, initial empty strip
$[1, 2 m^2]$, $m^2$-periodicity, exact horizontal/vertical period counts, and rectangular lower
bounds under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_02843.rationalPattern`: full $q^2$-periodic modular pattern
  $\{(x, y) \in \mathbb{Z}^2 \mid (x - q y) \bmod q^2 < p q\}$.
- `Papers.arxiv_2606_02843.unitFracGap`, `Papers.arxiv_2606_02843.unitFracSet`,
  `Papers.arxiv_2606_02843.rationalLinearSet`: the initial gap $A = 2 q^2$ and shifted periodic
  lattice configurations in $\mathbb{Z}_{> 2 q^2}^2$.
- `Papers.arxiv_2606_02843.isPositiveQuadrant_unitFracSet`,
  `Papers.arxiv_2606_02843.isPositiveQuadrant_rationalLinearSet`,
  `Papers.arxiv_2606_02843.unitFracSet_disjoint_initial_rows_cols`: quadrant containment and
  disjointness from rows and columns $[1, 2 m^2]$.
- `Papers.arxiv_2606_02843.mem_unitFracSet_add_sq_fst`,
  `Papers.arxiv_2606_02843.mem_unitFracSet_add_sq_snd`: $m^2$-periodicity in both coordinates.
- `Papers.arxiv_2606_02843.ncard_rationalPattern_row_period`,
  `Papers.arxiv_2606_02843.ncard_rationalPattern_col_period`,
  `Papers.arxiv_2606_02843.ncard_unitFracSet_horizontal_period`,
  `Papers.arxiv_2606_02843.ncard_rationalPattern_row_ge`,
  `Papers.arxiv_2606_02843.ncard_rationalPattern_col_ge`,
  `Papers.arxiv_2606_02843.ncard_rationalPattern_rect_ge`: exact period counts and rectangular
  lower bounds.

## Source correspondence

- `toarxiv.tex` (`arXiv:2606.02843v1`):
  - Definition 2.2 (lines 275–278): `unitFracGap`, `unitFracSet`.
  - Notes 2.3–2.4 (lines 279–284): `unitFracSet_disjoint_initial_rows_cols`,
    `mem_unitFracSet_add_sq_fst`, `mem_unitFracSet_add_sq_snd`,
    `ncard_unitFracSet_horizontal_period`.
  - Claim 2.1 (lines 310–312) and Claim 2.5 (lines 353–356):
    `rationalPattern`, `rationalLinearSet`, `ncard_rationalPattern_rect_ge`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_02843

open Finset Set

/-! ### Periodic Modular Pattern and Unit-Fraction Construction -/

/-- The full $q^2$-periodic lattice pattern $\{(x, y) \in \mathbb{Z}^2 \mid (x - q y) \bmod q^2 <
p q\}$ underlying the rational linear construction for $c = p / q$. -/
@[nolint defsWithUnderscore]
def rationalPattern (p q : ℕ) : Set (ℤ × ℤ) :=
  {z : ℤ × ℤ | (z.1 - (q : ℤ) * z.2) % ((q : ℤ) ^ 2) < (p : ℤ) * (q : ℤ)}

lemma rationalPattern_def (p q : ℕ) :
    rationalPattern p q =
      {z : ℤ × ℤ | (z.1 - (q : ℤ) * z.2) % ((q : ℤ) ^ 2) < (p : ℤ) * (q : ℤ)} := by
  rfl

@[simp, grind =]
lemma mem_rationalPattern {p q : ℕ} {z : ℤ × ℤ} :
    z ∈ rationalPattern p q ↔
      (z.1 - (q : ℤ) * z.2) % ((q : ℤ) ^ 2) < (p : ℤ) * (q : ℤ) := by
  rfl

/-- Width $A = 2 m^2$ of the initial empty row and column strip in the unit-fraction linear
construction. -/
@[nolint defsWithUnderscore]
def unitFracGap (m : ℕ) : ℕ :=
  2 * m ^ 2

lemma unitFracGap_def (m : ℕ) : unitFracGap m = 2 * m ^ 2 := by
  rfl

@[simp, grind =]
lemma unitFracGap_eq (m : ℕ) : unitFracGap m = 2 * m ^ 2 := by
  rfl

/-- Periodic lattice configuration $S \subseteq \mathbb{Z}_{> 2 m^2}^2$ for the linear limiter
$k(n) = n / m$. -/
@[nolint defsWithUnderscore]
def unitFracSet (m : ℕ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | (unitFracGap m : ℤ) < p.1 ∧ (unitFracGap m : ℤ) < p.2 ∧
    (p.1 - (m : ℤ) * p.2) % ((m : ℤ) ^ 2) < (m : ℤ)}

lemma unitFracSet_def (m : ℕ) :
    unitFracSet m =
      {p : ℤ × ℤ | (unitFracGap m : ℤ) < p.1 ∧ (unitFracGap m : ℤ) < p.2 ∧
        (p.1 - (m : ℤ) * p.2) % ((m : ℤ) ^ 2) < (m : ℤ)} := by
  rfl

@[simp, grind =]
lemma mem_unitFracSet {m : ℕ} {p : ℤ × ℤ} :
    p ∈ unitFracSet m ↔
      (unitFracGap m : ℤ) < p.1 ∧ (unitFracGap m : ℤ) < p.2 ∧
        (p.1 - (m : ℤ) * p.2) % ((m : ℤ) ^ 2) < (m : ℤ) := by
  rfl

/-- Periodic lattice configuration $S \subseteq \mathbb{Z}_{> 2 q^2}^2$ for the rational linear
limiter $k(n) = (p / q) n$. -/
@[nolint defsWithUnderscore]
def rationalLinearSet (p q : ℕ) : Set (ℤ × ℤ) :=
  {z : ℤ × ℤ | (unitFracGap q : ℤ) < z.1 ∧ (unitFracGap q : ℤ) < z.2 ∧
    z ∈ rationalPattern p q}

lemma rationalLinearSet_def (p q : ℕ) :
    rationalLinearSet p q =
      {z : ℤ × ℤ | (unitFracGap q : ℤ) < z.1 ∧ (unitFracGap q : ℤ) < z.2 ∧
        z ∈ rationalPattern p q} := by
  rfl

@[simp, grind =]
lemma mem_rationalLinearSet {p q : ℕ} {z : ℤ × ℤ} :
    z ∈ rationalLinearSet p q ↔
      (unitFracGap q : ℤ) < z.1 ∧ (unitFracGap q : ℤ) < z.2 ∧ z ∈ rationalPattern p q := by
  rfl

/-- The $p = 1$ case of `rationalLinearSet` coincides with `unitFracSet`. -/
lemma rationalLinearSet_one (m : ℕ) : rationalLinearSet 1 m = unitFracSet m := by
  ext p
  simp [unitFracSet_def, rationalLinearSet_def, rationalPattern_def]

/-- Every point of `unitFracSet m` lies in the positive quadrant $\mathbb{N}^+ \times
\mathbb{N}^+$. -/
theorem isPositiveQuadrant_unitFracSet (m : ℕ) : IsPositiveQuadrant (unitFracSet m) := by
  rw [isPositiveQuadrant_iff]
  intro p hp
  rw [mem_unitFracSet] at hp
  have h0 : (0 : ℤ) ≤ (unitFracGap m : ℤ) := Nat.cast_nonneg _
  omega

/-- Every point of `rationalLinearSet p q` lies in the positive quadrant $\mathbb{N}^+ \times
\mathbb{N}^+$. -/
theorem isPositiveQuadrant_rationalLinearSet (p q : ℕ) :
    IsPositiveQuadrant (rationalLinearSet p q) := by
  rw [isPositiveQuadrant_iff]
  intro z hz
  rw [mem_rationalLinearSet] at hz
  have h0 : (0 : ℤ) ≤ (unitFracGap q : ℤ) := Nat.cast_nonneg _
  omega

/-- No point of `unitFracSet m` lies in the first $A = 2 m^2$ rows or columns. -/
theorem unitFracSet_disjoint_initial_rows_cols (m : ℕ) :
    Disjoint (unitFracSet m)
      {p : ℤ × ℤ | p.1 ≤ (unitFracGap m : ℤ) ∨ p.2 ≤ (unitFracGap m : ℤ)} := by
  rw [Set.disjoint_left]
  intro p hp hle
  rw [mem_unitFracSet] at hp
  rcases hle with h1 | h2 <;> omega

/-! ### Modular Arithmetic Identities and Periodicity -/

/-- Cardinality of a finite pairwise-disjoint indexed union of finite sets equals the sum of their
cardinalities. -/
lemma ncard_biUnion_finset_disjoint {ι α : Type*} (I : Finset ι) (f : ι → Set α)
    (hdisj : PairwiseDisjoint (I : Set ι) f) (hfin : ∀ i ∈ I, (f i).Finite) :
    (⋃ i ∈ I, f i).ncard = ∑ i ∈ I, (f i).ncard := by
  classical
  let F : ι → Finset α := fun i ↦ if hi : i ∈ I then (hfin i hi).toFinset else ∅
  have hunion : (⋃ i ∈ I, f i) = ((I.biUnion F : Finset α) : Set α) := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      exact ⟨i, hi, by simp [F, hi, hx]⟩
    · rintro ⟨i, hi, hx⟩
      exact ⟨i, hi, by simpa [F, hi] using hx⟩
  have hdisj' : PairwiseDisjoint (I : Set ι) F := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    have h1 : x ∈ f i := by simpa [F, Finset.mem_coe.mp hi] using hxi
    have h2 : x ∈ f j := by simpa [F, Finset.mem_coe.mp hj] using hxj
    exact Set.disjoint_left.mp (hdisj hi hj hij) h1 h2
  rw [hunion, Set.ncard_coe_finset, Finset.card_biUnion hdisj']
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [F, hi, Set.ncard_eq_toFinset_card _ (hfin i hi)]

private lemma int_emod_sq_decomp {q : ℕ} (hq : 1 ≤ q) (x y : ℤ) :
    (x - (q : ℤ) * y) % ((q : ℤ) ^ 2) =
      (q : ℤ) * ((x / (q : ℤ) - y) % (q : ℤ)) + x % (q : ℤ) := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := by positivity
  let d1 : ℤ := x / (q : ℤ) - y
  let d2 : ℤ := d1 / (q : ℤ)
  let r2 : ℤ := d1 % (q : ℤ)
  have hx_div : (q : ℤ) * (x / (q : ℤ)) + x % (q : ℤ) = x := Int.mul_ediv_add_emod x (q : ℤ)
  have hd_div : (q : ℤ) * d2 + r2 = d1 := Int.mul_ediv_add_emod d1 (q : ℤ)
  have hx_nn : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x hq_pos.ne'
  have hx_lt : x % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos x hq_pos
  have hd_nn : 0 ≤ r2 := Int.emod_nonneg d1 hq_pos.ne'
  have hd_lt : r2 < (q : ℤ) := Int.emod_lt_of_pos d1 hq_pos
  set r := (q : ℤ) * r2 + x % (q : ℤ)
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < (q : ℤ) ^ 2 := by
    have hd_le : r2 ≤ (q : ℤ) - 1 := by omega
    have hmul : (q : ℤ) * r2 ≤ (q : ℤ) * ((q : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left hd_le hq_pos.le
    nlinarith
  have heq : x - (q : ℤ) * y = r + ((q : ℤ) ^ 2) * d2 := by
    have hsub : d1 = x / (q : ℤ) - y := rfl
    nlinarith
  rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr_nn hr_lt]

private lemma mem_rationalPattern_iff_ediv_emod {p q : ℕ} (hq : 1 ≤ q) {z : ℤ × ℤ} :
    z ∈ rationalPattern p q ↔ (z.1 / (q : ℤ) - z.2) % (q : ℤ) < (p : ℤ) := by
  rw [mem_rationalPattern, int_emod_sq_decomp hq]
  have hq_pos : (0 : ℤ) < (q : ℤ) := by positivity
  have hx_nn : 0 ≤ z.1 % (q : ℤ) := Int.emod_nonneg z.1 hq_pos.ne'
  have hx_lt : z.1 % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z.1 hq_pos
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hmul : (q : ℤ) * (p : ℤ) ≤ (q : ℤ) * ((z.1 / (q : ℤ) - z.2) % (q : ℤ)) :=
      mul_le_mul_of_nonneg_left hge hq_pos.le
    linarith
  · intro hlt
    have hle : (z.1 / (q : ℤ) - z.2) % (q : ℤ) ≤ (p : ℤ) - 1 := by omega
    have hmul : (q : ℤ) * ((z.1 / (q : ℤ) - z.2) % (q : ℤ)) ≤ (q : ℤ) * ((p : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left hle hq_pos.le
    nlinarith

/-- Divisibility characterization of the unit-fraction modular pattern:
$(x - m y) \bmod m^2 < m$ holds if and only if $m \mid (\lfloor x / m \rfloor - y)$. -/
lemma unitFrac_mod_iff_dvd {m : ℕ} (hm : 1 ≤ m) {x y : ℤ} :
    (x - (m : ℤ) * y) % ((m : ℤ) ^ 2) < (m : ℤ) ↔ (m : ℤ) ∣ (x / (m : ℤ) - y) := by
  have h := @mem_rationalPattern_iff_ediv_emod 1 m hm (x, y)
  simp only [mem_rationalPattern, Nat.cast_one, one_mul] at h
  rw [h, Int.dvd_iff_emod_eq_zero]
  have hm_pos : (0 : ℤ) < (m : ℤ) := by positivity
  have hnn : 0 ≤ (x / (m : ℤ) - y) % (m : ℤ) := Int.emod_nonneg _ hm_pos.ne'
  omega

/-- Horizontal periodicity of `unitFracSet m` with period $m^2$ inside $(2 m^2, \infty)^2$. -/
theorem mem_unitFracSet_add_sq_fst {m : ℕ} {x y : ℤ} (hx : (unitFracGap m : ℤ) < x) :
    (x + (m : ℤ) ^ 2, y) ∈ unitFracSet m ↔ (x, y) ∈ unitFracSet m := by
  simp only [mem_unitFracSet]
  have hsq_nn : (0 : ℤ) ≤ (m : ℤ) ^ 2 := sq_nonneg _
  have hmod : (x + (m : ℤ) ^ 2 - (m : ℤ) * y) % ((m : ℤ) ^ 2) =
      (x - (m : ℤ) * y) % ((m : ℤ) ^ 2) := by
    have hrew : x + (m : ℤ) ^ 2 - (m : ℤ) * y = (x - (m : ℤ) * y) + (m : ℤ) ^ 2 := by ring
    rw [hrew, Int.add_emod_right]
  rw [hmod]
  constructor <;> rintro ⟨_, hy, hm⟩ <;> exact ⟨by omega, hy, hm⟩

/-- Vertical periodicity of `unitFracSet m` with period $m^2$ inside $(2 m^2, \infty)^2$. -/
theorem mem_unitFracSet_add_sq_snd {m : ℕ} {x y : ℤ} (hy : (unitFracGap m : ℤ) < y) :
    (x, y + (m : ℤ) ^ 2) ∈ unitFracSet m ↔ (x, y) ∈ unitFracSet m := by
  simp only [mem_unitFracSet]
  have hsq_nn : (0 : ℤ) ≤ (m : ℤ) ^ 2 := sq_nonneg _
  have hmod : (x - (m : ℤ) * (y + (m : ℤ) ^ 2)) % ((m : ℤ) ^ 2) =
      (x - (m : ℤ) * y) % ((m : ℤ) ^ 2) := by
    have hrew : x - (m : ℤ) * (y + (m : ℤ) ^ 2) =
        (x - (m : ℤ) * y) + (-(m : ℤ)) * ((m : ℤ) ^ 2) := by ring
    rw [hrew, Int.add_mul_emod_self_right]
  rw [hmod]
  constructor <;> rintro ⟨hx, _, hm⟩ <;> exact ⟨hx, by omega, hm⟩

/-! ### Exact Period Counts and Rectangular Lower Bounds -/

private lemma card_filter_emod_add_Icc {M K : ℕ} (hM : 1 ≤ M) (hKM : K ≤ M) (a b : ℤ) :
    ((Finset.Icc (a + 1) (a + (M : ℤ))).filter
      (fun t : ℤ ↦ (b + t) % (M : ℤ) < (K : ℤ))).card = K := by
  have hM_pos : (0 : ℤ) < (M : ℤ) := by positivity
  let target : Finset ℤ := Finset.Ico 0 (K : ℤ)
  have hcard_target : target.card = K := by simp [target]
  refine (Finset.card_bij (fun t _ ↦ (b + t) % (M : ℤ)) ?_ ?_ ?_).trans hcard_target
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht
    simp only [target, Finset.mem_Ico]
    exact ⟨Int.emod_nonneg _ hM_pos.ne', ht.2⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht₁ ht₂
    have hmod : b + t₁ ≡ b + t₂ [ZMOD (M : ℤ)] := heq
    obtain ⟨k, hk⟩ := Int.ModEq.dvd hmod.symm
    have hsub : t₁ - t₂ = (M : ℤ) * k := by linarith
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hsub
    omega
  · intro r hr
    simp only [target, Finset.mem_Ico] at hr
    let d := (r - (b + a + 1)) % (M : ℤ)
    have hd_nn : 0 ≤ d := Int.emod_nonneg _ hM_pos.ne'
    have hd_lt : d < (M : ℤ) := Int.emod_lt_of_pos _ hM_pos
    have hdiv : (M : ℤ) * ((r - (b + a + 1)) / (M : ℤ)) + d = r - (b + a + 1) :=
      Int.mul_ediv_add_emod (r - (b + a + 1)) (M : ℤ)
    have hrem : (b + (a + 1 + d)) % (M : ℤ) = r := by
      have hrew : b + (a + 1 + d) = r + (M : ℤ) * (-((r - (b + a + 1)) / (M : ℤ))) := by linarith
      have hrM : r < (M : ℤ) := lt_of_lt_of_le hr.2 (by exact_mod_cast hKM)
      rw [hrew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.1 hrM]
    refine ⟨a + 1 + d, ?_, hrem⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hrem ▸ hr.2⟩

private lemma card_filter_emod_sub_Icc {M K : ℕ} (hM : 1 ≤ M) (hKM : K ≤ M) (a b : ℤ) :
    ((Finset.Icc (a + 1) (a + (M : ℤ))).filter
      (fun t : ℤ ↦ (b - t) % (M : ℤ) < (K : ℤ))).card = K := by
  have hbij :
      ((Finset.Icc (a + 1) (a + (M : ℤ))).filter
        (fun t : ℤ ↦ (b - t) % (M : ℤ) < (K : ℤ))).card =
      ((Finset.Icc ((-a - (M : ℤ) - 1) + 1) ((-a - (M : ℤ) - 1) + (M : ℤ))).filter
        (fun u : ℤ ↦ (b + u) % (M : ℤ) < (K : ℤ))).card := by
    refine Finset.card_bij (fun t _ ↦ -t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      have hrew : b + (-t) = b - t := by ring
      exact ⟨⟨by omega, by omega⟩, hrew ▸ ht.2⟩
    · intro t₁ _ t₂ _ heq
      linarith
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_Icc] at hu
      refine ⟨-u, ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hrew : b - (-u) = b + u := by ring
      exact ⟨⟨by omega, by omega⟩, hrew ▸ hu.2⟩
  rw [hbij, card_filter_emod_add_Icc hM hKM]

/-- Every horizontal segment $(x_0, x_0 + q^2] \times \{y\}$ of length $q^2$ contains exactly
$p q$ points of `rationalPattern p q` when $1 \le q$ and $p \le q$. -/
theorem ncard_rationalPattern_row_period {p q : ℕ} (hq : 1 ≤ q) (hpq : p ≤ q) (x₀ y : ℤ) :
    {z : ℤ × ℤ | z.2 = y ∧ x₀ < z.1 ∧ z.1 ≤ x₀ + (q : ℤ) ^ 2 ∧
      z ∈ rationalPattern p q}.ncard = p * q := by
  let F : Finset (ℤ × ℤ) :=
    ((Finset.Icc (x₀ + 1) (x₀ + (q ^ 2 : ℕ))).filter
      (fun x : ℤ ↦ (-(q : ℤ) * y + x) % ((q ^ 2 : ℕ) : ℤ) < ((p * q : ℕ) : ℤ))).map
      ⟨fun x ↦ (x, y), fun x₁ x₂ h ↦ congrArg Prod.fst h⟩
  have hset :
      {z : ℤ × ℤ | z.2 = y ∧ x₀ < z.1 ∧ z.1 ≤ x₀ + (q : ℤ) ^ 2 ∧
        z ∈ rationalPattern p q} = (F : Set (ℤ × ℤ)) := by
    ext ⟨x, y'⟩
    simp only [F, Set.mem_ofPred_eq, mem_rationalPattern, Finset.mem_coe, Finset.mem_map,
      Finset.mem_filter, Finset.mem_Icc, Nat.cast_pow, Nat.cast_mul]
    constructor
    · rintro ⟨rfl, hx1, hx2, hmod⟩
      refine ⟨x, ⟨⟨by omega, hx2⟩, ?_⟩, rfl⟩
      have hrew : -(q : ℤ) * y' + x = x - (q : ℤ) * y' := by ring
      rwa [hrew]
    · rintro ⟨x', ⟨⟨hx1, hx2⟩, hmod⟩, heq⟩
      have hx_eq : x' = x := congrArg Prod.fst heq
      have hy_eq : y = y' := congrArg Prod.snd heq
      subst hx_eq hy_eq
      refine ⟨rfl, by omega, hx2, ?_⟩
      have hrew : x' - (q : ℤ) * y = -(q : ℤ) * y + x' := by ring
      rwa [hrew]
  rw [hset, Set.ncard_coe_finset]
  simp only [F, Finset.card_map]
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hpq2 : p * q ≤ q ^ 2 := by nlinarith
  exact card_filter_emod_add_Icc hq2 hpq2 x₀ (-(q : ℤ) * y)

/-- Every vertical segment $\{x\} \times (y_0, y_0 + q]$ of length $q$ contains exactly $p$ points
of `rationalPattern p q` when $1 \le q$ and $p \le q$. -/
theorem ncard_rationalPattern_col_period {p q : ℕ} (hq : 1 ≤ q) (hpq : p ≤ q) (x y₀ : ℤ) :
    {z : ℤ × ℤ | z.1 = x ∧ y₀ < z.2 ∧ z.2 ≤ y₀ + (q : ℤ) ∧
      z ∈ rationalPattern p q}.ncard = p := by
  let F : Finset (ℤ × ℤ) :=
    ((Finset.Icc (y₀ + 1) (y₀ + (q : ℤ))).filter
      (fun y : ℤ ↦ (x / (q : ℤ) - y) % (q : ℤ) < (p : ℤ))).map
      ⟨fun y ↦ (x, y), fun y₁ y₂ h ↦ congrArg Prod.snd h⟩
  have hset :
      {z : ℤ × ℤ | z.1 = x ∧ y₀ < z.2 ∧ z.2 ≤ y₀ + (q : ℤ) ∧
        z ∈ rationalPattern p q} = (F : Set (ℤ × ℤ)) := by
    ext ⟨x', y⟩
    simp only [F, Set.mem_ofPred_eq, mem_rationalPattern_iff_ediv_emod hq, Finset.mem_coe,
      Finset.mem_map, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨rfl, hy1, hy2, hmod⟩
      exact ⟨y, ⟨⟨by omega, hy2⟩, hmod⟩, rfl⟩
    · rintro ⟨y', ⟨⟨hy1, hy2⟩, hmod⟩, heq⟩
      have hx_eq : x = x' := congrArg Prod.fst heq
      have hy_eq : y' = y := congrArg Prod.snd heq
      subst hx_eq hy_eq
      exact ⟨rfl, by omega, hy2, hmod⟩
  rw [hset, Set.ncard_coe_finset]
  simp only [F, Finset.card_map]
  exact card_filter_emod_sub_Icc hq hpq y₀ (x / (q : ℤ))

/-- Every horizontal row segment $(x_0, x_0 + m^2] \times \{y\}$ inside $(2 m^2, \infty)^2$
contains exactly $m$ points of `unitFracSet m`. -/
theorem ncard_unitFracSet_horizontal_period {m : ℕ} (hm : 1 ≤ m) {x₀ y : ℤ}
    (hx₀ : (unitFracGap m : ℤ) ≤ x₀) (hy : (unitFracGap m : ℤ) < y) :
    {p ∈ unitFracSet m | p.2 = y ∧ x₀ < p.1 ∧ p.1 ≤ x₀ + (m : ℤ) ^ 2}.ncard = m := by
  have hset :
      {p ∈ unitFracSet m | p.2 = y ∧ x₀ < p.1 ∧ p.1 ≤ x₀ + (m : ℤ) ^ 2} =
        {z : ℤ × ℤ | z.2 = y ∧ x₀ < z.1 ∧ z.1 ≤ x₀ + (m : ℤ) ^ 2 ∧
          z ∈ rationalPattern 1 m} := by
    ext ⟨x, y'⟩
    simp only [Set.mem_ofPred_eq, mem_unitFracSet, mem_rationalPattern, Nat.cast_one, one_mul]
    constructor
    · rintro ⟨⟨_, _, hmod⟩, rfl, hx1, hx2⟩
      exact ⟨rfl, hx1, hx2, hmod⟩
    · rintro ⟨rfl, hx1, hx2, hmod⟩
      exact ⟨⟨by omega, hy, hmod⟩, rfl, hx1, hx2⟩
  rw [hset, ncard_rationalPattern_row_period hm hm]
  ring

/-- Lower bound on the number of points of `rationalPattern p q` in any horizontal segment
$(x_0, x_0 + L] \times \{y\}$. -/
theorem ncard_rationalPattern_row_ge {p q : ℕ} (hq : 1 ≤ q) (hpq : p ≤ q)
    (x₀ y : ℤ) (L : ℕ) :
    (L / (q ^ 2)) * (p * q) ≤
      {z : ℤ × ℤ | z.2 = y ∧ x₀ < z.1 ∧ z.1 ≤ x₀ + (L : ℤ) ∧
        z ∈ rationalPattern p q}.ncard := by
  classical
  let K := L / (q ^ 2)
  set target : Set (ℤ × ℤ) :=
    {z : ℤ × ℤ | z.2 = y ∧ x₀ < z.1 ∧ z.1 ≤ x₀ + (L : ℤ) ∧ z ∈ rationalPattern p q}
  have htarget_fin : target.Finite := by
    refine ((Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)) ×ˢ {y}).finite_toSet).subset ?_
    rintro ⟨x, y'⟩ ⟨rfl, hx1, hx2, _⟩
    simp only [Finset.coe_product, Finset.coe_Icc, Finset.coe_singleton, Set.mem_prod,
      Set.mem_Icc, Set.mem_singleton_iff]
    exact ⟨⟨by omega, hx2⟩, trivial⟩
  let block (t : ℕ) : Set (ℤ × ℤ) :=
    {z : ℤ × ℤ | z.2 = y ∧ x₀ + (t : ℤ) * ((q : ℤ) ^ 2) < z.1 ∧
      z.1 ≤ x₀ + (t : ℤ) * ((q : ℤ) ^ 2) + (q : ℤ) ^ 2 ∧ z ∈ rationalPattern p q}
  have hsub : (⋃ t ∈ Finset.range K, block t) ⊆ target := by
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_range] at hz
    obtain ⟨t, ht, hy_eq, hx1, hx2, hpat⟩ := hz
    have ht1 : (t + 1) * (q ^ 2) ≤ L := by
      have hmul : K * (q ^ 2) ≤ L := Nat.div_mul_le_self L (q ^ 2)
      have hle : t + 1 ≤ K := ht
      nlinarith
    have ht1_z : ((t : ℤ) + 1) * ((q : ℤ) ^ 2) ≤ (L : ℤ) := by exact_mod_cast ht1
    have hnn : (0 : ℤ) ≤ (t : ℤ) * ((q : ℤ) ^ 2) := by positivity
    exact ⟨hy_eq, by linarith, by linarith, hpat⟩
  have hdisj : PairwiseDisjoint (Finset.range K : Set ℕ) block := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨_, hx1₁, hx2₁, _⟩ ⟨_, hx1₂, hx2₂, _⟩
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have hle : (t₁ : ℤ) + 1 ≤ (t₂ : ℤ) := by omega
      have hmul : ((t₁ : ℤ) + 1) * ((q : ℤ) ^ 2) ≤ (t₂ : ℤ) * ((q : ℤ) ^ 2) :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      linarith
    · exact hne rfl
    · have hle : (t₂ : ℤ) + 1 ≤ (t₁ : ℤ) := by omega
      have hmul : ((t₂ : ℤ) + 1) * ((q : ℤ) ^ 2) ≤ (t₁ : ℤ) * ((q : ℤ) ^ 2) :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      linarith
  have hfin_b : ∀ t ∈ Finset.range K, (block t).Finite :=
    fun t ht ↦ htarget_fin.subset (fun z hz ↦ hsub (Set.mem_biUnion ht hz))
  have hle_ncard : (⋃ t ∈ Finset.range K, block t).ncard ≤ target.ncard :=
    Set.ncard_le_ncard hsub htarget_fin
  rw [ncard_biUnion_finset_disjoint (Finset.range K) block hdisj hfin_b] at hle_ncard
  have hsum : ∑ t ∈ Finset.range K, (block t).ncard = K * (p * q) := by
    have hterm : ∀ t ∈ Finset.range K, (block t).ncard = p * q := fun t _ ↦
      ncard_rationalPattern_row_period hq hpq (x₀ + (t : ℤ) * ((q : ℤ) ^ 2)) y
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact hsum ▸ hle_ncard

/-- Lower bound on the number of points of `rationalPattern p q` in any vertical segment
$\{x\} \times (y_0, y_0 + H]$. -/
theorem ncard_rationalPattern_col_ge {p q : ℕ} (hq : 1 ≤ q) (hpq : p ≤ q)
    (x y₀ : ℤ) (H : ℕ) :
    (H / q) * p ≤
      {z : ℤ × ℤ | z.1 = x ∧ y₀ < z.2 ∧ z.2 ≤ y₀ + (H : ℤ) ∧
        z ∈ rationalPattern p q}.ncard := by
  classical
  let K := H / q
  set target : Set (ℤ × ℤ) :=
    {z : ℤ × ℤ | z.1 = x ∧ y₀ < z.2 ∧ z.2 ≤ y₀ + (H : ℤ) ∧ z ∈ rationalPattern p q}
  have htarget_fin : target.Finite := by
    refine (({x} ×ˢ Finset.Icc (y₀ + 1) (y₀ + (H : ℤ))).finite_toSet).subset ?_
    rintro ⟨x', y⟩ ⟨rfl, hy1, hy2, _⟩
    simp only [Finset.coe_product, Finset.coe_singleton, Finset.coe_Icc, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_Icc]
    exact ⟨trivial, ⟨by omega, hy2⟩⟩
  let block (t : ℕ) : Set (ℤ × ℤ) :=
    {z : ℤ × ℤ | z.1 = x ∧ y₀ + (t : ℤ) * (q : ℤ) < z.2 ∧
      z.2 ≤ y₀ + (t : ℤ) * (q : ℤ) + (q : ℤ) ∧ z ∈ rationalPattern p q}
  have hsub : (⋃ t ∈ Finset.range K, block t) ⊆ target := by
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_range] at hz
    obtain ⟨t, ht, hx_eq, hy1, hy2, hpat⟩ := hz
    have ht1 : (t + 1) * q ≤ H := by
      have hmul : K * q ≤ H := Nat.div_mul_le_self H q
      have hle : t + 1 ≤ K := ht
      nlinarith
    have ht1_z : ((t : ℤ) + 1) * (q : ℤ) ≤ (H : ℤ) := by exact_mod_cast ht1
    have hnn : (0 : ℤ) ≤ (t : ℤ) * (q : ℤ) := by positivity
    exact ⟨hx_eq, by linarith, by linarith, hpat⟩
  have hdisj : PairwiseDisjoint (Finset.range K : Set ℕ) block := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨_, hy1₁, hy2₁, _⟩ ⟨_, hy1₂, hy2₂, _⟩
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have hle : (t₁ : ℤ) + 1 ≤ (t₂ : ℤ) := by omega
      have hmul : ((t₁ : ℤ) + 1) * (q : ℤ) ≤ (t₂ : ℤ) * (q : ℤ) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      linarith
    · exact hne rfl
    · have hle : (t₂ : ℤ) + 1 ≤ (t₁ : ℤ) := by omega
      have hmul : ((t₂ : ℤ) + 1) * (q : ℤ) ≤ (t₁ : ℤ) * (q : ℤ) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      linarith
  have hfin_b : ∀ t ∈ Finset.range K, (block t).Finite :=
    fun t ht ↦ htarget_fin.subset (fun z hz ↦ hsub (Set.mem_biUnion ht hz))
  have hle_ncard : (⋃ t ∈ Finset.range K, block t).ncard ≤ target.ncard :=
    Set.ncard_le_ncard hsub htarget_fin
  rw [ncard_biUnion_finset_disjoint (Finset.range K) block hdisj hfin_b] at hle_ncard
  have hsum : ∑ t ∈ Finset.range K, (block t).ncard = K * p := by
    have hterm : ∀ t ∈ Finset.range K, (block t).ncard = p := fun t _ ↦
      ncard_rationalPattern_col_period hq hpq x (y₀ + (t : ℤ) * (q : ℤ))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact hsum ▸ hle_ncard

/-- Lower bound on the number of points of `rationalPattern p q` in any axis-aligned rectangle
$(x_0, x_0 + L] \times (y_0, y_0 + H]$. -/
theorem ncard_rationalPattern_rect_ge {p q : ℕ} (hq : 1 ≤ q) (hpq : p ≤ q)
    (x₀ y₀ : ℤ) (L H : ℕ) :
    H * ((L / (q ^ 2)) * (p * q)) ≤
      {z : ℤ × ℤ | x₀ < z.1 ∧ z.1 ≤ x₀ + (L : ℤ) ∧
        y₀ < z.2 ∧ z.2 ≤ y₀ + (H : ℤ) ∧ z ∈ rationalPattern p q}.ncard := by
  classical
  set rect : Set (ℤ × ℤ) :=
    {z : ℤ × ℤ | x₀ < z.1 ∧ z.1 ≤ x₀ + (L : ℤ) ∧
      y₀ < z.2 ∧ z.2 ≤ y₀ + (H : ℤ) ∧ z ∈ rationalPattern p q}
  have hrect_fin : rect.Finite := by
    refine ((Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)) ×ˢ
        Finset.Icc (y₀ + 1) (y₀ + (H : ℤ))).finite_toSet).subset ?_
    rintro ⟨x, y⟩ ⟨hx1, hx2, hy1, hy2, _⟩
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by omega, hx2⟩, ⟨by omega, hy2⟩⟩
  let row (y : ℤ) : Set (ℤ × ℤ) :=
    {z : ℤ × ℤ | z.2 = y ∧ x₀ < z.1 ∧ z.1 ≤ x₀ + (L : ℤ) ∧ z ∈ rationalPattern p q}
  let Y : Finset ℤ := Finset.Icc (y₀ + 1) (y₀ + (H : ℤ))
  have hY_card : Y.card = H := by
    rw [Int.card_Icc]
    omega
  have heq : rect = ⋃ y ∈ Y, row y := by
    ext z
    simp only [rect, row, Y, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hx1, hx2, hy1, hy2, hmod⟩
      exact ⟨z.2, ⟨by omega, hy2⟩, rfl, hx1, hx2, hmod⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl, hx1, hx2, hmod⟩
      exact ⟨hx1, hx2, by omega, hy2, hmod⟩
  have hdisj : PairwiseDisjoint (Y : Set ℤ) row := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    exact hne (hz₁.1.symm.trans hz₂.1)
  have hfin_r : ∀ y ∈ Y, (row y).Finite :=
    fun y hy ↦ hrect_fin.subset (fun z hz ↦ heq ▸ Set.mem_biUnion hy hz)
  rw [heq, ncard_biUnion_finset_disjoint Y row hdisj hfin_r]
  calc
    H * ((L / (q ^ 2)) * (p * q)) =
        ∑ _y ∈ Y, (L / (q ^ 2)) * (p * q) := by
      rw [Finset.sum_const, hY_card, smul_eq_mul]
    _ ≤ ∑ y ∈ Y, (row y).ncard :=
      Finset.sum_le_sum fun y _ ↦ ncard_rationalPattern_row_ge hq hpq x₀ y L

end Papers.arxiv_2606_02843
