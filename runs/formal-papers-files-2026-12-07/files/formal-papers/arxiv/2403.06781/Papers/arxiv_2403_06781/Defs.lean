module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "Weak multiset
   sequenceability and weak BHR conjecture", arXiv:2403.06781, https://arxiv.org/abs/2403.06781.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Sequenceable.WeakSequenceable
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Definitions and Order Helpers for Weak Multiset Sequenceability and Weak BHR

Shared definitions and prime-divisor group-order lemmas for the formalization of Simone Costa,
*Weak multiset sequenceability and weak BHR conjecture* (`arXiv:2403.06781`):

1. **Smallest prime-divisor order and scaling injectivity**: for a finite additive group `G`, if
   every prime divisor of `Nat.card G` exceeds `B`, then every nonzero `a : G` has
   `B < addOrderOf a` (so `k • a ≠ 0` for `1 ≤ k ≤ B`) and `x ↦ k • x` is injective on `G` for
   `1 ≤ k ≤ B`.
2. **Cayley multiset graph and $t$-weak walk realizations**: `cayleyMultisetGraph G M`
   ($\mathrm{Cay}[G : \pm M]$), `IsMultisetRealization M w` ($\Delta(W) = \pm M$),
   `HasTWeakWalk t w` ($w_i \neq w_j$ for $1 \le |i - j| \le t$), `IsTWeakMultisetRealization`,
   `walkGlue`, and bridges to `SimpleGraph.Walk`, `Sequenceable.prefixSum`, and
   `Sequenceable.IsAddTWeakMultisetSequencing`.

## Main declarations

- `Papers.arxiv_2403_06781.forall_prime_dvd_lt_iff_lt_minFac`
- `Papers.arxiv_2403_06781.addOrderOf_gt_of_prime_dvd_gt`
- `Papers.arxiv_2403_06781.nsmul_ne_zero_of_prime_dvd_gt`
- `Papers.arxiv_2403_06781.nsmul_injective_of_prime_dvd_gt`
- `Papers.arxiv_2403_06781.cayleyMultisetGraph`
- `Papers.arxiv_2403_06781.IsMultisetRealization`
- `Papers.arxiv_2403_06781.HasTWeakWalk`
- `Papers.arxiv_2403_06781.IsTWeakMultisetRealization`
- `Papers.arxiv_2403_06781.walkGlue`

## Source correspondence

- `main.tex`: Section 1 (`Cay[G : ±M]`, $\Delta(W) = \pm M$,
  realization, $t$-weak walk) and Sections 2–3 (order and prime-divisor bounds on $|G|$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_06781

/-! ### 1. Prime-Divisor Order and Power-Injectivity Lemmas -/

section PrimeDivisor

/-- In a nontrivial finite type `G`, having every prime divisor of `Nat.card G` exceed `B` is
equivalent to `B < (Nat.card G).minFac`. -/
theorem forall_prime_dvd_lt_iff_lt_minFac {G : Type*} [Finite G] [Nontrivial G]
    (B : ℕ) :
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G → B < p) ↔ B < (Nat.card G).minFac := by
  have h1 : 1 < Nat.card G := Finite.one_lt_card
  have hne1 : Nat.card G ≠ 1 := by omega
  constructor
  · intro hp
    exact hp _ (Nat.minFac_prime hne1) (Nat.minFac_dvd _)
  · intro hmin p hp hdvd
    exact lt_of_lt_of_le hmin (Nat.minFac_le_of_dvd hp.two_le hdvd)

/-- If every prime divisor of `Nat.card G` exceeds `B`, then every nonzero `a : G` has
`B < addOrderOf a`. -/
theorem addOrderOf_gt_of_prime_dvd_gt {G : Type*} [AddGroup G] [Finite G] {B : ℕ}
    (hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → B < p) {a : G} (ha : a ≠ 0) :
    B < addOrderOf a := by
  have hpos : 0 < addOrderOf a := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite a)
  have hne1 : addOrderOf a ≠ 1 := fun h1 ↦
    ha (by simpa [h1] using addOrderOf_nsmul_eq_zero a)
  have hdvd : (addOrderOf a).minFac ∣ Nat.card G :=
    (Nat.minFac_dvd (addOrderOf a)).trans (addOrderOf_dvd_natCard a)
  have hprime : (addOrderOf a).minFac.Prime := Nat.minFac_prime hne1
  exact lt_of_lt_of_le (hp _ hprime hdvd) (Nat.minFac_le hpos)

/-- If every prime divisor of `Nat.card G` exceeds `B` and `a ≠ 0`, then `k • a ≠ 0` for all
`1 ≤ k ≤ B`. -/
theorem nsmul_ne_zero_of_prime_dvd_gt {G : Type*} [AddGroup G] [Finite G] {B : ℕ}
    (hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → B < p) {a : G} (ha : a ≠ 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hkB : k ≤ B) : k • a ≠ 0 := by
  intro h0
  have hdvd : addOrderOf a ∣ k := addOrderOf_dvd_of_nsmul_eq_zero h0
  have hle : addOrderOf a ≤ k := Nat.le_of_dvd hk1 hdvd
  have hgt : B < addOrderOf a := addOrderOf_gt_of_prime_dvd_gt hp ha
  omega

/-- If every prime divisor of `Nat.card G` exceeds `B` and `1 ≤ k ≤ B`, then `k` is coprime to
`Nat.card G`. -/
theorem coprime_natCard_of_prime_dvd_gt {G : Type*} {B : ℕ}
    (hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → B < p) {k : ℕ} (hk1 : 1 ≤ k) (hkB : k ≤ B) :
    Nat.Coprime k (Nat.card G) := by
  refine Nat.coprime_of_dvd fun p hprime hpk hpG ↦ ?_
  have hlt : B < p := hp p hprime hpG
  have hle : p ≤ k := Nat.le_of_dvd hk1 hpk
  omega

private lemma natCard_nsmul_eq_zero {G : Type*} [AddGroup G] (z : G) :
    Nat.card G • z = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard z)

/-- If every prime divisor of `Nat.card G` exceeds `B` and `1 ≤ k ≤ B`, then `x ↦ k • x` is
injective on `G`. -/
theorem nsmul_injective_of_prime_dvd_gt {G : Type*} [AddGroup G] [Finite G] {B : ℕ}
    (hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → B < p) {k : ℕ} (hk1 : 1 ≤ k) (hkB : k ≤ B) :
    Function.Injective (fun x : G ↦ k • x) := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  rcases Nat.eq_or_lt_of_le hpos with h1 | hgt
  · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp h1.symm.le
    exact fun x y _ ↦ Subsingleton.elim x y
  · have hcop : Nat.Coprime k (Nat.card G) := coprime_natCard_of_prime_dvd_gt hp hk1 hkB
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hgt
    have hdiv : Nat.card G * (k * m / Nat.card G) + 1 = k * m := by
      have := Nat.div_add_mod (k * m) (Nat.card G)
      omega
    have hinv : ∀ z : G, m • (k • z) = z := fun z ↦ by
      rw [← mul_nsmul', mul_comm m k, ← hdiv, add_nsmul, mul_nsmul', natCard_nsmul_eq_zero,
        zero_add, one_nsmul]
    intro x y hxy
    have := congrArg (fun z : G ↦ m • z) hxy
    simpa only [hinv] using this

end PrimeDivisor

/-! ### 2. Cayley Multiset Graph, Realizations, and $t$-Weak Walks -/

section CayleyWalks

/-- The undirected Cayley graph `Cay[G : ±M]` on `G` generated by a multiset `M : Multiset G`,
with `{x, y}` adjacent iff `x ≠ y` and `-x + y ∈ M ∨ -y + x ∈ M`. -/
def cayleyMultisetGraph (G : Type*) [AddGroup G] (M : Multiset G) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (-x + y ∈ M ∨ -y + x ∈ M)
  symm := Std.Symm.mk fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
  loopless := Std.Irrefl.mk fun _ h ↦ h.1 rfl

lemma cayleyMultisetGraph_def (G : Type*) [AddGroup G] (M : Multiset G) :
    cayleyMultisetGraph G M =
      { Adj := fun x y ↦ x ≠ y ∧ (-x + y ∈ M ∨ -y + x ∈ M)
        symm := Std.Symm.mk fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
        loopless := Std.Irrefl.mk fun _ h ↦ h.1 rfl } := by rfl

/-- A walk `w : Fin (ℓ + 1) → G` is $t$-weak (`HasTWeakWalk t w`) if `w i ≠ w j` whenever
`i < j` and `j.1 - i.1 ≤ t`. -/
def HasTWeakWalk {G : Type*} (t : ℕ) {ℓ : ℕ} (w : Fin (ℓ + 1) → G) : Prop :=
  ∀ i j : Fin (ℓ + 1), i < j → j.1 - i.1 ≤ t → w i ≠ w j

lemma hasTWeakWalk_def {G : Type*} (t : ℕ) {ℓ : ℕ} (w : Fin (ℓ + 1) → G) :
    HasTWeakWalk t w = (∀ i j : Fin (ℓ + 1), i < j → j.1 - i.1 ≤ t → w i ≠ w j) := by rfl

@[simp]
lemma hasTWeakWalk_iff {G : Type*} (t : ℕ) {ℓ : ℕ} (w : Fin (ℓ + 1) → G) :
    HasTWeakWalk t w ↔ ∀ i j : Fin (ℓ + 1), i < j → j.1 - i.1 ≤ t → w i ≠ w j := by
  exact Iff.rfl

theorem hasTWeakWalk_zero {G : Type*} {ℓ : ℕ} (w : Fin (ℓ + 1) → G) : HasTWeakWalk 0 w := by
  intro i j hij hle
  have hlt : i.1 < j.1 := hij
  omega

theorem HasTWeakWalk.mono {G : Type*} {s t ℓ : ℕ} {w : Fin (ℓ + 1) → G} (hst : s ≤ t)
    (hw : HasTWeakWalk t w) : HasTWeakWalk s w :=
  fun i j hij hle ↦ hw i j hij (hle.trans hst)

variable {G : Type*} [AddGroup G]

@[simp]
lemma cayleyMultisetGraph_adj (M : Multiset G) (x y : G) :
    (cayleyMultisetGraph G M).Adj x y ↔ x ≠ y ∧ (-x + y ∈ M ∨ -y + x ∈ M) := by rfl

/-- A walk `w : Fin (ℓ + 1) → G` is a realization of `M : Multiset G` (`Δ(W) = ±M`) if there is
an enumeration `y : Fin ℓ → G` of `M` such that each step `-(w i.castSucc) + w i.succ` equals
either `y i` or `-(y i)`. -/
def IsMultisetRealization (M : Multiset G) {ℓ : ℕ} (w : Fin (ℓ + 1) → G) : Prop :=
  ∃ y : Fin ℓ → G, Multiset.ofList (List.ofFn y) = M ∧
    ∀ i : Fin ℓ, -(w i.castSucc) + w i.succ = y i ∨ -(w i.castSucc) + w i.succ = -(y i)

lemma isMultisetRealization_def (M : Multiset G) {ℓ : ℕ} (w : Fin (ℓ + 1) → G) :
    IsMultisetRealization M w =
      (∃ y : Fin ℓ → G, Multiset.ofList (List.ofFn y) = M ∧
        ∀ i : Fin ℓ, -(w i.castSucc) + w i.succ = y i ∨ -(w i.castSucc) + w i.succ = -(y i)) := by
  rfl

@[simp]
lemma isMultisetRealization_iff (M : Multiset G) {ℓ : ℕ} (w : Fin (ℓ + 1) → G) :
    IsMultisetRealization M w ↔
      ∃ y : Fin ℓ → G, Multiset.ofList (List.ofFn y) = M ∧
        ∀ i : Fin ℓ, -(w i.castSucc) + w i.succ = y i ∨ -(w i.castSucc) + w i.succ = -(y i) := by
  exact Iff.rfl

lemma IsMultisetRealization.card_eq {M : Multiset G} {ℓ : ℕ} {w : Fin (ℓ + 1) → G}
    (hw : IsMultisetRealization M w) : ℓ = M.card := by
  rcases hw with ⟨y, hy, -⟩
  rw [← hy, Multiset.coe_card, List.length_ofFn]

/-- Every step of a realization of a zero-free multiset `M` is an edge of
`cayleyMultisetGraph G M`. -/
theorem IsMultisetRealization.adj_cayleyMultisetGraph {M : Multiset G} (hM : (0 : G) ∉ M)
    {ℓ : ℕ} {w : Fin (ℓ + 1) → G} (hw : IsMultisetRealization M w) (i : Fin ℓ) :
    (cayleyMultisetGraph G M).Adj (w i.castSucc) (w i.succ) := by
  rcases hw with ⟨y, hy, hstep⟩
  have hymem : y i ∈ M := by
    rw [← hy, Multiset.mem_coe, List.mem_ofFn]
    exact Set.mem_range_self i
  have hyne : y i ≠ 0 := fun h0 ↦ hM (h0 ▸ hymem)
  rw [cayleyMultisetGraph_adj]
  rcases hstep i with hpos | hneg
  · refine ⟨fun heq ↦ hyne ?_, Or.inl (hpos ▸ hymem)⟩
    rw [← hpos, heq, neg_add_cancel]
  · refine ⟨fun heq ↦ hyne ?_, Or.inr ?_⟩
    · have h0 : -(y i) = 0 := by rw [← hneg, heq, neg_add_cancel]
      exact neg_eq_zero.mp h0
    · have hrev : -(w i.succ) + w i.castSucc = y i := by
        have := congrArg Neg.neg hneg
        simpa [neg_add_rev, neg_neg] using this
      exact hrev ▸ hymem

private def toWalkAux (M : Multiset G) {ℓ : ℕ} (w : Fin (ℓ + 1) → G)
    (hadj : ∀ i : Fin ℓ, (cayleyMultisetGraph G M).Adj (w i.castSucc) (w i.succ)) :
    ∀ d : ℕ, d ≤ ℓ → (cayleyMultisetGraph G M).Walk (w ⟨ℓ - d, by omega⟩) (w (Fin.last ℓ))
  | 0, _ => SimpleGraph.Walk.nil
  | d + 1, hd =>
    have hlt : ℓ - (d + 1) < ℓ := by omega
    have hadj_step : (cayleyMultisetGraph G M).Adj (w ⟨ℓ - (d + 1), by omega⟩)
        (w ⟨ℓ - d, by omega⟩) := by
      have hc : (⟨ℓ - (d + 1), hlt⟩ : Fin ℓ).castSucc = ⟨ℓ - (d + 1), by omega⟩ := rfl
      have hs : (⟨ℓ - (d + 1), hlt⟩ : Fin ℓ).succ = ⟨ℓ - d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h := hadj ⟨ℓ - (d + 1), hlt⟩
      rwa [hc, hs] at h
    SimpleGraph.Walk.cons hadj_step (toWalkAux M w hadj d (by omega))

/-- Converting a finite realization `w : Fin (ℓ + 1) → G` of a zero-free multiset `M` into a
`SimpleGraph.Walk` in `cayleyMultisetGraph G M` from `w 0` to `w (Fin.last ℓ)`. -/
def IsMultisetRealization.toWalk {M : Multiset G} (hM : (0 : G) ∉ M)
    {ℓ : ℕ} (w : Fin (ℓ + 1) → G) (hw : IsMultisetRealization M w) :
    (cayleyMultisetGraph G M).Walk (w 0) (w (Fin.last ℓ)) :=
  have h0 : (⟨ℓ - ℓ, by omega⟩ : Fin (ℓ + 1)) = 0 := Fin.ext (by simp)
  h0 ▸ toWalkAux M w (hw.adj_cayleyMultisetGraph hM) ℓ le_rfl

/-- Left translation preserves `IsMultisetRealization`. -/
theorem IsMultisetRealization.translate_left {M : Multiset G} {ℓ : ℕ} {w : Fin (ℓ + 1) → G}
    (hw : IsMultisetRealization M w) (c : G) :
    IsMultisetRealization M (fun i ↦ c + w i) := by
  rcases hw with ⟨y, hy, hstep⟩
  refine ⟨y, hy, fun i ↦ ?_⟩
  simpa [neg_add_rev, add_assoc] using hstep i

/-- Any enumeration `a : Fin n → G` of `M` yields a realization via `Sequenceable.prefixSum a`. -/
theorem IsMultisetRealization.of_multiset_eq {M : Multiset G} {n : ℕ} {a : Fin n → G}
    (ha : Multiset.ofList (List.ofFn a) = M) :
    IsMultisetRealization M (Sequenceable.prefixSum a) := by
  refine ⟨a, ha, fun i ↦ Or.inl ?_⟩
  rw [Sequenceable.prefixSum_succ, neg_add_cancel_left]

/-- The trivial $1$-vertex walk realizes the empty multiset `0`. -/
theorem isMultisetRealization_zero_empty :
    IsMultisetRealization (0 : Multiset G) (fun _ : Fin 1 ↦ (0 : G)) := by
  refine ⟨Fin.elim0, ?_, fun i ↦ Fin.elim0 i⟩
  simp

theorem HasTWeakWalk.translate_left {t ℓ : ℕ} {w : Fin (ℓ + 1) → G}
    (hw : HasTWeakWalk t w) (c : G) : HasTWeakWalk t (fun i ↦ c + w i) :=
  fun i j hij hle heq ↦ hw i j hij hle (add_left_cancel heq)

theorem hasTWeakWalk_prefixSum_iff {t n : ℕ} (a : Fin n → G) :
    HasTWeakWalk t (Sequenceable.prefixSum a) ↔ Sequenceable.HasTWeakPartialSum t a := by
  rw [hasTWeakWalk_iff, Sequenceable.hasTWeakPartialSum_iff]

/-- A walk `w : Fin (ℓ + 1) → G` is a $t$-weak realization of `M : Multiset G` if it realizes `M`
and satisfies `HasTWeakWalk t w`. -/
def IsTWeakMultisetRealization (t : ℕ) (M : Multiset G) {ℓ : ℕ} (w : Fin (ℓ + 1) → G) : Prop :=
  IsMultisetRealization M w ∧ HasTWeakWalk t w

lemma isTWeakMultisetRealization_def (t : ℕ) (M : Multiset G) {ℓ : ℕ} (w : Fin (ℓ + 1) → G) :
    IsTWeakMultisetRealization t M w = (IsMultisetRealization M w ∧ HasTWeakWalk t w) := by rfl

@[simp]
lemma isTWeakMultisetRealization_iff (t : ℕ) (M : Multiset G) {ℓ : ℕ} (w : Fin (ℓ + 1) → G) :
    IsTWeakMultisetRealization t M w ↔ IsMultisetRealization M w ∧ HasTWeakWalk t w := by
  exact Iff.rfl

/-- An additive $t$-weak multiset sequencing `a` yields a $t$-weak multiset realization
`Sequenceable.prefixSum a`. -/
theorem IsTWeakMultisetRealization.of_isAddTWeakMultisetSequencing {t : ℕ} {M : Multiset G}
    {n : ℕ} {a : Fin n → G} (ha : Sequenceable.IsAddTWeakMultisetSequencing t M a) :
    IsTWeakMultisetRealization t M (Sequenceable.prefixSum a) :=
  ⟨IsMultisetRealization.of_multiset_eq ha.multiset_eq,
    (hasTWeakWalk_prefixSum_iff a).mpr ha.hasTWeakPartialSum⟩

/-! ### 3. Walk Gluing -/

/-- Concatenate two walks `w₁ : Fin (ℓ₁ + 1) → G` and `w₂ : Fin (ℓ₂ + 1) → G` by translating `w₂`
by `w₁ (Fin.last ℓ₁)` (identifying `w₂ 0 = 0` with the endpoint `w₁ (Fin.last ℓ₁)`). -/
def walkGlue {ℓ₁ ℓ₂ : ℕ} (w₁ : Fin (ℓ₁ + 1) → G) (w₂ : Fin (ℓ₂ + 1) → G) :
    Fin (ℓ₁ + ℓ₂ + 1) → G :=
  fun k ↦
    if hk : k.1 ≤ ℓ₁ then w₁ ⟨k.1, Nat.lt_succ_of_le hk⟩
    else w₁ (Fin.last ℓ₁) + w₂ ⟨k.1 - ℓ₁, by omega⟩

lemma walkGlue_def {ℓ₁ ℓ₂ : ℕ} (w₁ : Fin (ℓ₁ + 1) → G) (w₂ : Fin (ℓ₂ + 1) → G) :
    walkGlue w₁ w₂ = fun k ↦
      if hk : k.1 ≤ ℓ₁ then w₁ ⟨k.1, Nat.lt_succ_of_le hk⟩
      else w₁ (Fin.last ℓ₁) + w₂ ⟨k.1 - ℓ₁, by omega⟩ := by rfl

lemma walkGlue_left {ℓ₁ ℓ₂ : ℕ} (w₁ : Fin (ℓ₁ + 1) → G) (w₂ : Fin (ℓ₂ + 1) → G)
    (i : Fin (ℓ₁ + 1)) :
    walkGlue w₁ w₂ ⟨i.1, by omega⟩ = w₁ i := by
  have hi : i.1 ≤ ℓ₁ := Nat.le_of_lt_succ i.2
  simp [walkGlue, hi]

lemma walkGlue_right {ℓ₁ ℓ₂ : ℕ} (w₁ : Fin (ℓ₁ + 1) → G) (w₂ : Fin (ℓ₂ + 1) → G)
    (hw₂0 : w₂ 0 = 0) (j : Fin (ℓ₂ + 1)) :
    walkGlue w₁ w₂ ⟨ℓ₁ + j.1, by omega⟩ = w₁ (Fin.last ℓ₁) + w₂ j := by
  by_cases hj : j.1 = 0
  · have hlast : (⟨ℓ₁, Nat.lt_succ_self ℓ₁⟩ : Fin (ℓ₁ + 1)) = Fin.last ℓ₁ := rfl
    have hj0 : j = 0 := Fin.ext hj
    simp [walkGlue, hj0, hw₂0, hlast]
  · have hnot : ¬ (ℓ₁ + j.1 ≤ ℓ₁) := by omega
    simp only [walkGlue, hnot, ↓reduceDIte]
    congr 2
    exact Fin.ext (Nat.add_sub_cancel_left ℓ₁ j.1)

@[simp]
lemma walkGlue_zero {ℓ₁ ℓ₂ : ℕ} (w₁ : Fin (ℓ₁ + 1) → G) (w₂ : Fin (ℓ₂ + 1) → G) :
    walkGlue w₁ w₂ 0 = w₁ 0 :=
  walkGlue_left w₁ w₂ 0

@[simp]
lemma walkGlue_last {ℓ₁ ℓ₂ : ℕ} (w₁ : Fin (ℓ₁ + 1) → G) (w₂ : Fin (ℓ₂ + 1) → G)
    (hw₂0 : w₂ 0 = 0) :
    walkGlue w₁ w₂ (Fin.last (ℓ₁ + ℓ₂)) = w₁ (Fin.last ℓ₁) + w₂ (Fin.last ℓ₂) := by
  simpa [Fin.last] using walkGlue_right w₁ w₂ hw₂0 (Fin.last ℓ₂)

/-- Gluing realizations `w₁` of `M₁` and `w₂` of `M₂` (with `w₂ 0 = 0`) yields a realization of
`M₁ + M₂`. -/
theorem IsMultisetRealization.glue {M₁ M₂ : Multiset G} {ℓ₁ ℓ₂ : ℕ}
    {w₁ : Fin (ℓ₁ + 1) → G} {w₂ : Fin (ℓ₂ + 1) → G}
    (hw₁ : IsMultisetRealization M₁ w₁) (hw₂ : IsMultisetRealization M₂ w₂)
    (hw₂0 : w₂ 0 = 0) :
    IsMultisetRealization (M₁ + M₂) (walkGlue w₁ w₂) := by
  rcases hw₁ with ⟨y₁, hy₁, hs₁⟩
  rcases hw₂ with ⟨y₂, hy₂, hs₂⟩
  refine ⟨Fin.append y₁ y₂, ?_, fun i ↦ ?_⟩
  · rw [← hy₁, ← hy₂]
    have happ : List.ofFn (Fin.append y₁ y₂) = List.ofFn y₁ ++ List.ofFn y₂ := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.length_ofFn] at hk1
        rw [List.getElem_ofFn]
        by_cases hkl : k < ℓ₁
        · rw [List.getElem_append_left (by simpa using hkl), List.getElem_ofFn]
          exact Fin.append_left y₁ y₂ ⟨k, hkl⟩
        · have hge : (List.ofFn y₁).length ≤ k := by simpa using Nat.le_of_not_lt hkl
          simp only [List.getElem_append_right hge, List.length_ofFn, List.getElem_ofFn]
          have hfin : (⟨k, hk1⟩ : Fin (ℓ₁ + ℓ₂)) = Fin.natAdd ℓ₁ ⟨k - ℓ₁, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin, Fin.append_right]
    rw [happ, Multiset.coe_add]
  · by_cases hi : i.1 < ℓ₁
    · have hc : (⟨i.1, Nat.lt_succ_of_le (Nat.le_of_lt hi)⟩ : Fin (ℓ₁ + 1)) =
          (⟨i.1, hi⟩ : Fin ℓ₁).castSucc := rfl
      have hs : (⟨i.1 + 1, Nat.succ_lt_succ hi⟩ : Fin (ℓ₁ + 1)) =
          (⟨i.1, hi⟩ : Fin ℓ₁).succ := rfl
      have hL := walkGlue_left w₁ w₂ ⟨i.1, Nat.lt_succ_of_le (Nat.le_of_lt hi)⟩
      have hR := walkGlue_left w₁ w₂ ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
      have hcast : (⟨i.1, by omega⟩ : Fin (ℓ₁ + ℓ₂ + 1)) = i.castSucc := rfl
      have hsucc : (⟨i.1 + 1, by omega⟩ : Fin (ℓ₁ + ℓ₂ + 1)) = i.succ := rfl
      rw [← hcast, ← hsucc, hL, hR, hc, hs]
      have hApp : Fin.append y₁ y₂ i = y₁ ⟨i.1, hi⟩ := by
        rw [← Fin.append_left y₁ y₂ ⟨i.1, hi⟩]
        rfl
      rw [hApp]
      exact hs₁ ⟨i.1, hi⟩
    · have hi_ge : ℓ₁ ≤ i.1 := Nat.le_of_not_lt hi
      let r : Fin ℓ₂ := ⟨i.1 - ℓ₁, by omega⟩
      have hL := walkGlue_right w₁ w₂ hw₂0 r.castSucc
      have hR := walkGlue_right w₁ w₂ hw₂0 r.succ
      have hc1 : (⟨ℓ₁ + r.castSucc.1, by omega⟩ : Fin (ℓ₁ + ℓ₂ + 1)) = i.castSucc :=
        Fin.ext (by dsimp [r]; omega)
      have hs1 : (⟨ℓ₁ + r.succ.1, by omega⟩ : Fin (ℓ₁ + ℓ₂ + 1)) = i.succ :=
        Fin.ext (by dsimp [r]; omega)
      rw [hc1] at hL
      rw [hs1] at hR
      rw [hL, hR]
      have hstepEq : -(w₁ (Fin.last ℓ₁) + w₂ r.castSucc) + (w₁ (Fin.last ℓ₁) + w₂ r.succ) =
          -(w₂ r.castSucc) + w₂ r.succ := by
        simp [neg_add_rev, add_assoc]
      have hApp : Fin.append y₁ y₂ i = y₂ r := by
        have hfin : i = Fin.natAdd ℓ₁ r := Fin.ext (by dsimp [r]; omega)
        rw [hfin, Fin.append_right]
      rw [hstepEq, hApp]
      exact hs₂ r

/-- Gluing two $t$-weak walks sharing a tail/head block of constant steps `a₁` of length `t`
preserves `HasTWeakWalk t` whenever `t < addOrderOf a₁` (or `∀ k, 1 ≤ k → k ≤ t → k • a₁ ≠ 0`). -/
theorem HasTWeakWalk.glue {t ℓ₁ ℓ₂ : ℕ} {w₁ : Fin (ℓ₁ + 1) → G} {w₂ : Fin (ℓ₂ + 1) → G}
    {a₁ : G} (hw₁ : HasTWeakWalk t w₁) (hw₂ : HasTWeakWalk t w₂) (hw₂0 : w₂ 0 = 0)
    (ht₁ : t ≤ ℓ₁) (ht₂ : t ≤ ℓ₂)
    (hlast : ∀ i : Fin ℓ₁, ℓ₁ - t ≤ i.1 → -(w₁ i.castSucc) + w₁ i.succ = a₁)
    (hfirst : ∀ j : Fin ℓ₂, j.1 < t → -(w₂ j.castSucc) + w₂ j.succ = a₁)
    (hord : ∀ k : ℕ, 1 ≤ k → k ≤ t → k • a₁ ≠ 0) :
    HasTWeakWalk t (walkGlue w₁ w₂) := by
  have hw₁_tail : ∀ a : ℕ, a ≤ t → w₁ (Fin.last ℓ₁) = w₁ ⟨ℓ₁ - a, by omega⟩ + a • a₁ := by
    intro a ha
    induction a with
    | zero => simp [Fin.last]
    | succ a ih =>
      have ha' : a ≤ t := Nat.le_of_succ_le ha
      have hih := ih ha'
      have idx_lt : ℓ₁ - (a + 1) < ℓ₁ := by omega
      have hstep := hlast ⟨ℓ₁ - (a + 1), idx_lt⟩ (by dsimp; omega)
      have hnext : (⟨ℓ₁ - (a + 1), idx_lt⟩ : Fin ℓ₁).succ = ⟨ℓ₁ - a, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hcast : (⟨ℓ₁ - (a + 1), idx_lt⟩ : Fin ℓ₁).castSucc = ⟨ℓ₁ - (a + 1), by omega⟩ := rfl
      rw [hcast, hnext] at hstep
      have hadd : w₁ ⟨ℓ₁ - a, by omega⟩ = w₁ ⟨ℓ₁ - (a + 1), by omega⟩ + a₁ := by
        have := congrArg (w₁ ⟨ℓ₁ - (a + 1), by omega⟩ + ·) hstep
        simpa [add_assoc] using this
      rw [hih, hadd, succ_nsmul', add_assoc]
  have hw₂_head : ∀ (b : ℕ) (hb : b ≤ t), w₂ ⟨b, by omega⟩ = b • a₁ := by
    intro b
    induction b with
    | zero => intro _; simpa using hw₂0
    | succ b ih =>
      intro hb
      have hb' : b ≤ t := Nat.le_of_succ_le hb
      have hih := ih hb'
      have hb_lt : b < ℓ₂ := by omega
      have hstep := hfirst ⟨b, hb_lt⟩ (by dsimp; omega)
      have hc : (⟨b, hb_lt⟩ : Fin ℓ₂).castSucc = ⟨b, by omega⟩ := rfl
      have hs : (⟨b, hb_lt⟩ : Fin ℓ₂).succ = ⟨b + 1, by omega⟩ := rfl
      rw [hc, hs] at hstep
      have hadd : w₂ ⟨b + 1, by omega⟩ = w₂ ⟨b, by omega⟩ + a₁ := by
        have := congrArg (w₂ ⟨b, by omega⟩ + ·) hstep
        simpa [add_assoc] using this
      rw [hadd, hih, succ_nsmul]
  intro i j hij hle
  by_cases hj : j.1 ≤ ℓ₁
  · have hi : i.1 ≤ ℓ₁ := by have : i.1 < j.1 := hij; omega
    have hL : walkGlue w₁ w₂ i = w₁ ⟨i.1, Nat.lt_succ_of_le hi⟩ :=
      (congrArg (walkGlue w₁ w₂) (Fin.ext rfl)).trans
        (walkGlue_left w₁ w₂ ⟨i.1, Nat.lt_succ_of_le hi⟩)
    have hR : walkGlue w₁ w₂ j = w₁ ⟨j.1, Nat.lt_succ_of_le hj⟩ :=
      (congrArg (walkGlue w₁ w₂) (Fin.ext rfl)).trans
        (walkGlue_left w₁ w₂ ⟨j.1, Nat.lt_succ_of_le hj⟩)
    rw [hL, hR]
    exact hw₁ ⟨i.1, Nat.lt_succ_of_le hi⟩ ⟨j.1, Nat.lt_succ_of_le hj⟩ hij hle
  · by_cases hi : ℓ₁ ≤ i.1
    · have hi' : i.1 - ℓ₁ < j.1 - ℓ₁ := by have : i.1 < j.1 := hij; omega
      have hL : walkGlue w₁ w₂ i = w₁ (Fin.last ℓ₁) + w₂ ⟨i.1 - ℓ₁, by omega⟩ :=
        (congrArg (walkGlue w₁ w₂) (Fin.ext (by dsimp; omega))).trans
          (walkGlue_right w₁ w₂ hw₂0 ⟨i.1 - ℓ₁, by omega⟩)
      have hR : walkGlue w₁ w₂ j = w₁ (Fin.last ℓ₁) + w₂ ⟨j.1 - ℓ₁, by omega⟩ :=
        (congrArg (walkGlue w₁ w₂) (Fin.ext (by dsimp; omega))).trans
          (walkGlue_right w₁ w₂ hw₂0 ⟨j.1 - ℓ₁, by omega⟩)
      rw [hL, hR]
      intro heq
      exact hw₂ ⟨i.1 - ℓ₁, by omega⟩ ⟨j.1 - ℓ₁, by omega⟩ hi' (by dsimp; omega)
        (add_left_cancel heq)
    · have hi_lt : i.1 < ℓ₁ := Nat.lt_of_not_le hi
      have hj_gt : ℓ₁ < j.1 := Nat.lt_of_not_le hj
      let a := ℓ₁ - i.1
      let b := j.1 - ℓ₁
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      have hab : a + b ≤ t := by dsimp [a, b]; omega
      have hL : walkGlue w₁ w₂ i = w₁ ⟨i.1, by omega⟩ :=
        (congrArg (walkGlue w₁ w₂) (Fin.ext rfl)).trans
          (walkGlue_left w₁ w₂ ⟨i.1, by omega⟩)
      have hR : walkGlue w₁ w₂ j = w₁ (Fin.last ℓ₁) + w₂ ⟨b, by dsimp [b]; omega⟩ :=
        (congrArg (walkGlue w₁ w₂) (Fin.ext (by dsimp [b]; omega))).trans
          (walkGlue_right w₁ w₂ hw₂0 ⟨b, by dsimp [b]; omega⟩)
      rw [hL, hR, hw₁_tail a (by omega), hw₂_head b (by omega)]
      intro heq
      have hidx : (⟨ℓ₁ - a, by omega⟩ : Fin (ℓ₁ + 1)) = ⟨i.1, by omega⟩ :=
        Fin.ext (by dsimp [a]; omega)
      rw [hidx] at heq
      have hsum : (a + b) • a₁ = 0 := by
        have h1 : w₁ ⟨i.1, by omega⟩ + 0 =
            w₁ ⟨i.1, by omega⟩ + (a + b) • a₁ := by
          simpa [add_assoc, add_nsmul] using heq
        exact (add_left_cancel h1).symm
      exact hord (a + b) (by omega) hab hsum

end CayleyWalks

end Papers.arxiv_2403_06781
