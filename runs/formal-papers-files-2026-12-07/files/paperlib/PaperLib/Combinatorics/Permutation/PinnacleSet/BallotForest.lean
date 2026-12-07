module

public import PaperLib.Combinatorics.Permutation.PinnacleSet.Permutation
public import PaperLib.Combinatorics.PlanarBinaryTree.OverUnder

/-!
# Admissible Pinnacle Sets, Ballot Sequences, and Complete Binary Forests

This module establishes the Davis--Nelson--Petersen--Tenner ballot characterization of admissible
pinnacle sets and the explicit three-way bijection between $n$-admissible pinnacle sets, strict
ballot binary words of length $n$, and ordered forests of complete planar binary trees on $n$
total vertices.

## Main declarations

- `PaperLib.Finset.IsPinnacleBallot`, `PaperLib.Finset.isPinnacleBallot_empty`,
  `PaperLib.Finset.not_zero_mem_of_isPinnacleBallot`,
  `PaperLib.Finset.not_one_mem_of_isPinnacleBallot`,
  `PaperLib.Finset.not_two_mem_of_isPinnacleBallot`,
  `PaperLib.Finset.two_mul_card_add_one_le_of_isPinnacleBallot`: pinnacle ballot condition on
  `Finset ℕ`, computable decidability, and elementary value/cardinality bounds.
- `PaperLib.List.IsStrictBallotWord`, `PaperLib.List.isStrictBallotWord_iff_take`,
  `PaperLib.List.two_mul_count_true_lt_of_isStrictBallotWord`, `PaperLib.Finset.pinnacleIndicator`,
  `PaperLib.List.supportOne`,
  `PaperLib.Finset.isPinnacleBallot_iff_isStrictBallotWord_pinnacleIndicator`,
  `PaperLib.Finset.isStrictBallotWord_pinnacleIndicator_iff_of_le`,
  `PaperLib.Finset.isStrictBallotWord_pinnacleIndicator_mono`: strict ballot binary words,
  indicator words, 1-support finsets, and round-trip equivalence with pinnacle ballot subsets.
- `PaperLib.Finset.isAdmissiblePinnacleSet_iff_isPinnacleBallot`,
  `PaperLib.Finset.isAdmissiblePinnacleSet_iff_isStrictBallotWord`,
  `PaperLib.Finset.isAdmissiblePinnacleSet_of_le`,
  `PaperLib.Finset.isAdmissiblePinnacleSet_iff_max'_le_of_nonempty`: the
  Davis--Nelson--Petersen--Tenner characterization via subword filtering + cyclic balance and
  sorted interleaving.
- `PaperLib.BinaryTree.totalVertices`, `PaperLib.BinaryTree.postOrderCode`,
  `PaperLib.List.forestTotalVertices`, `PaperLib.List.forestNumNodes`,
  `PaperLib.List.forestNumLeaves`, `PaperLib.List.forestPostOrderCode`,
  `PaperLib.BinaryTree.labelPostOrder`, `PaperLib.BinaryTree.internalLabels`,
  `PaperLib.List.forestInternalLabels`: complete planar binary trees and ordered forests,
  left-suffix post-order codes, and offset post-order internal-node labelings
  (`forestInternalLabels F = supportOne (forestPostOrderCode F)`).
- `PaperLib.BinaryTree.parseStep`, `PaperLib.BinaryTree.parseForestAux`,
  `PaperLib.List.parseBallotForest`, `PaperLib.BinaryTree.parseForestAux_postOrderCode`,
  `PaperLib.List.parseBallotForest_forestPostOrderCode`,
  `PaperLib.List.forestPostOrderCode_parseForestAux`, `PaperLib.List.forestEquivStrictBallotWord`,
  `PaperLib.List.forestEquivAdmissiblePinnacleSet`: stack/post-order parsing, inversion laws, the
  three-way bijection, and exact node/leaf/tree counts (`P.card`, `n - P.card`, `n - 2 * P.card`).

## References

- R. Davis, S. A. Nelson, T. K. Petersen, and B. E. Tenner, *The pinnacle set of a permutation*,
  Discrete Mathematics (2018), DOI: 10.1016/j.disc.2018.08.011.
- T. K. Petersen, *Enriched P-partitions and peak algebras*, Advances in Mathematics (2007),
  DOI: 10.1016/j.aim.2006.05.016.
- T. K. Petersen, *Eulerian Numbers*, Birkhäuser Advanced Texts Basler Lehrbücher, Birkhäuser
  (2015), DOI: 10.1007/978-1-4939-3091-3.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge Studies in Advanced Mathematics 62,
  Cambridge University Press (1999), DOI: 10.1017/cbo9780511609589.
-/

public section

private lemma count_true_add_count_false (w : List Bool) :
    w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp <;> omega

private lemma isPrefix_append_cases {α : Type*} {v a b : List α} (h : v <+: a ++ b) :
    v <+: a ∨ ∃ v', v' <+: b ∧ v' ≠ [] ∧ v = a ++ v' := by
  rcases h with ⟨t, ht⟩
  by_cases hlen : v.length ≤ a.length
  · left
    have htake : v = a.take v.length := by
      calc v = (v ++ t).take v.length := List.take_left.symm
        _ = (a ++ b).take v.length := by rw [ht]
        _ = a.take v.length := List.take_append_of_le_length hlen
    rw [htake]; exact List.take_prefix v.length a
  · right
    have hgt : a.length < v.length := Nat.lt_of_not_le hlen
    have ha : a = v.take a.length := by
      calc a = (a ++ b).take a.length := List.take_left.symm
        _ = (v ++ t).take a.length := by rw [← ht]
        _ = v.take a.length := List.take_append_of_le_length hgt.le
    refine ⟨v.drop a.length, ⟨t, ?_⟩, fun hnil ↦ ?_, ?_⟩
    · have hdrop : (v ++ t).drop a.length = v.drop a.length ++ t :=
        List.drop_append_of_le_length hgt.le
      rw [← hdrop, ht, List.drop_left]
    · have hdl : (v.drop a.length).length = 0 := by rw [hnil]; rfl
      rw [List.length_drop] at hdl; omega
    · conv_lhs => rw [← List.take_append_drop a.length v, ← ha]

private lemma card_Icc_one (n : ℕ) : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega

/-! ### Pinnacle ballot condition, strict ballot words, and indicator bridge -/

namespace PaperLib.Finset

/-- A finite subset `P : Finset ℕ` satisfies the pinnacle ballot condition when at every `p ∈ P`,
the elements of `P` at most `p` are strictly outnumbered by the elements of `{1, ..., p}` outside
`P`. -/
@[expose] def IsPinnacleBallot (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, (P.filter (· ≤ p)).card < ((_root_.Finset.Icc 1 p).filter (· ∉ P)).card

theorem isPinnacleBallot_def (P : Finset ℕ) :
    IsPinnacleBallot P ↔
      ∀ p ∈ P, (P.filter (· ≤ p)).card < ((_root_.Finset.Icc 1 p).filter (· ∉ P)).card := Iff.rfl

/-- Computable decidability of `PaperLib.Finset.IsPinnacleBallot`. -/
instance instDecidableIsPinnacleBallot (P : Finset ℕ) : Decidable (IsPinnacleBallot P) :=
  decidable_of_iff
    (∀ p ∈ P, (P.filter (· ≤ p)).card < ((_root_.Finset.Icc 1 p).filter (· ∉ P)).card)
    (isPinnacleBallot_def P).symm

@[simp] theorem isPinnacleBallot_empty : IsPinnacleBallot (∅ : Finset ℕ) :=
  fun p hp ↦ absurd hp (_root_.Finset.notMem_empty p)

/-- Zero cannot belong to a finset satisfying the pinnacle ballot condition. -/
theorem not_zero_mem_of_isPinnacleBallot {P : Finset ℕ} (hP : IsPinnacleBallot P) : 0 ∉ P := by
  intro h0
  have hlt := hP 0 h0
  have hzero : (_root_.Finset.Icc 1 0).filter (· ∉ P) = ∅ := by simp
  rw [hzero, _root_.Finset.card_empty] at hlt
  exact Nat.not_lt_zero _ hlt

/-- One cannot belong to a finset satisfying the pinnacle ballot condition. -/
theorem not_one_mem_of_isPinnacleBallot {P : Finset ℕ} (hP : IsPinnacleBallot P) : 1 ∉ P := by
  intro h1
  have hlt := hP 1 h1
  have hle : 1 ≤ (P.filter (· ≤ 1)).card :=
    _root_.Finset.card_pos.mpr ⟨1, _root_.Finset.mem_filter.mpr ⟨h1, le_rfl⟩⟩
  have heq : (_root_.Finset.Icc 1 1).filter (· ∉ P) = ∅ := by
    ext x
    simp only [_root_.Finset.mem_filter, _root_.Finset.mem_Icc, _root_.Finset.notMem_empty,
      iff_false, not_and]
    intro hx; have : x = 1 := by omega
    subst this; exact not_not.mpr h1
  rw [heq, _root_.Finset.card_empty] at hlt; omega

/-- Two cannot belong to a finset satisfying the pinnacle ballot condition. -/
theorem not_two_mem_of_isPinnacleBallot {P : Finset ℕ} (hP : IsPinnacleBallot P) : 2 ∉ P := by
  intro h2
  have hlt := hP 2 h2
  have h1 : 1 ∉ P := not_one_mem_of_isPinnacleBallot hP
  have hle : 1 ≤ (P.filter (· ≤ 2)).card :=
    _root_.Finset.card_pos.mpr ⟨2, _root_.Finset.mem_filter.mpr ⟨h2, le_rfl⟩⟩
  have heq : (_root_.Finset.Icc 1 2).filter (· ∉ P) = {1} := by
    ext x; simp only [_root_.Finset.mem_filter, _root_.Finset.mem_Icc, _root_.Finset.mem_singleton]
    exact ⟨fun ⟨⟨_, _⟩, hx⟩ ↦ by have : x ≠ 2 := fun h ↦ hx (h ▸ h2); omega,
      by rintro rfl; exact ⟨⟨by omega, by omega⟩, h1⟩⟩
  rw [heq, _root_.Finset.card_singleton] at hlt; omega

private theorem two_mul_card_add_one_le_max'_of_isPinnacleBallot {P : Finset ℕ}
    (hP : IsPinnacleBallot P) (hne : P.Nonempty) : 2 * P.card + 1 ≤ P.max' hne := by
  set p := P.max' hne
  have hlt := hP p (_root_.Finset.max'_mem P hne)
  have hfilt : P.filter (· ≤ p) = P :=
    _root_.Finset.filter_true_of_mem fun x hx ↦ _root_.Finset.le_max' P x hx
  have h0 : 0 ∉ P := not_zero_mem_of_isPinnacleBallot hP
  have hPsub : P ⊆ _root_.Finset.Icc 1 p := fun x hx ↦
    _root_.Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun hzx ↦ h0 (hzx ▸ hx),
      _root_.Finset.le_max' P x hx⟩
  have hsdiff : (_root_.Finset.Icc 1 p).filter (· ∉ P) = _root_.Finset.Icc 1 p \ P := by
    ext x; simp [_root_.Finset.mem_sdiff]
  rw [hfilt, hsdiff, _root_.Finset.card_sdiff_of_subset hPsub, card_Icc_one] at hlt; omega

/-- Any nonempty subset `P ⊆ {1, ..., n}` satisfying `IsPinnacleBallot` has `2 * P.card + 1 ≤ n`.
-/
theorem two_mul_card_add_one_le_of_isPinnacleBallot {n : ℕ} {P : Finset ℕ}
    (hP : IsPinnacleBallot P) (hsub : P ⊆ _root_.Finset.Icc 1 n) (hne : P.Nonempty) :
    2 * P.card + 1 ≤ n :=
  (two_mul_card_add_one_le_max'_of_isPinnacleBallot hP hne).trans
    (_root_.Finset.mem_Icc.mp (hsub (_root_.Finset.max'_mem P hne))).2

end PaperLib.Finset

namespace PaperLib.List

/-- A binary word `w : List Bool` is a strict ballot word when every nonempty prefix contains
strictly more `false` (`0`) entries than `true` (`1`) entries. -/
@[expose] def IsStrictBallotWord (w : List Bool) : Prop :=
  ∀ u : List Bool, u <+: w → u ≠ [] → u.count true < u.count false

theorem isStrictBallotWord_def (w : List Bool) :
    IsStrictBallotWord w ↔
      ∀ u : List Bool, u <+: w → u ≠ [] → u.count true < u.count false := Iff.rfl

/-- Computable prefix-index characterization of `PaperLib.List.IsStrictBallotWord`. -/
theorem isStrictBallotWord_iff_take (w : List Bool) :
    IsStrictBallotWord w ↔
      ∀ i ∈ Finset.Icc 1 w.length, (w.take i).count true < (w.take i).count false := by
  constructor
  · intro hw i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    refine hw (w.take i) (_root_.List.take_prefix i w) fun hnil ↦ ?_
    have hlen : (w.take i).length = 0 := by rw [hnil]; rfl
    rw [_root_.List.length_take, Nat.min_eq_left hi2] at hlen; omega
  · intro htake u hu hne
    rcases hu with ⟨t, rfl⟩
    have hlt := htake u.length (Finset.mem_Icc.mpr ⟨_root_.List.length_pos_of_ne_nil hne, by simp⟩)
    simpa [_root_.List.take_left] using hlt

/-- Computable decidability of `PaperLib.List.IsStrictBallotWord`. -/
instance instDecidableIsStrictBallotWord (w : List Bool) : Decidable (IsStrictBallotWord w) :=
  decidable_of_iff
    (∀ i ∈ Finset.Icc 1 w.length, (w.take i).count true < (w.take i).count false)
    (isStrictBallotWord_iff_take w).symm

@[simp] theorem isStrictBallotWord_nil : IsStrictBallotWord ([] : List Bool) :=
  fun _ hu hne ↦ absurd (_root_.List.prefix_nil.mp hu) hne

/-- Any nonempty strict ballot word has `2 * w.count true < w.length`. -/
theorem two_mul_count_true_lt_of_isStrictBallotWord {w : List Bool} (hw : IsStrictBallotWord w)
    (hne : w ≠ []) : 2 * w.count true < w.length := by
  have hlt := hw w (_root_.List.prefix_refl w) hne
  have hsum := count_true_add_count_false w
  omega

end PaperLib.List

namespace PaperLib.Finset

/-- The length-`n` binary indicator word `χₙ(P)` of `P : Finset ℕ`, with entry `true` at
0-based index `i` iff `i + 1 ∈ P`. -/
@[expose] def pinnacleIndicator (n : ℕ) (P : Finset ℕ) : List Bool :=
  (List.finRange n).map fun i ↦ decide (i.val + 1 ∈ P)

theorem pinnacleIndicator_def (n : ℕ) (P : Finset ℕ) :
    pinnacleIndicator n P = (List.finRange n).map fun i ↦ decide (i.val + 1 ∈ P) := rfl

@[simp, grind =] theorem length_pinnacleIndicator (n : ℕ) (P : Finset ℕ) :
    (pinnacleIndicator n P).length = n := by simp [pinnacleIndicator_def]

@[simp, grind =] theorem pinnacleIndicator_zero (P : Finset ℕ) :
    pinnacleIndicator 0 P = [] := rfl

@[simp, grind =] theorem pinnacleIndicator_empty (n : ℕ) :
    pinnacleIndicator n ∅ = List.replicate n false := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [length_pinnacleIndicator] at hi; simp [pinnacleIndicator_def]

@[simp] theorem getElem_pinnacleIndicator (n : ℕ) (P : Finset ℕ) (i : ℕ)
    (hi : i < (pinnacleIndicator n P).length) :
    (pinnacleIndicator n P)[i] = decide (i + 1 ∈ P) := by simp [pinnacleIndicator_def]

theorem pinnacleIndicator_succ (n : ℕ) (P : Finset ℕ) :
    pinnacleIndicator (n + 1) P = pinnacleIndicator n P ++ [decide (n + 1 ∈ P)] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [length_pinnacleIndicator] at hi
  by_cases hil : i < n
  · have hi' : i < (pinnacleIndicator n P).length := by simp [hil]
    rw [getElem_pinnacleIndicator, List.getElem_append_left hi', getElem_pinnacleIndicator]
  · have hieq : i = n := by omega
    subst hieq; simp [pinnacleIndicator_def]

theorem take_pinnacleIndicator {k n : ℕ} (hkn : k ≤ n) (P : Finset ℕ) :
    (pinnacleIndicator n P).take k = pinnacleIndicator k P := by
  refine List.ext_getElem (by simp [Nat.min_eq_left hkn]) fun i hi _ ↦ ?_
  simp only [List.length_take, length_pinnacleIndicator, Nat.min_eq_left hkn] at hi
  rw [List.getElem_take, getElem_pinnacleIndicator, getElem_pinnacleIndicator]

private lemma count_pinnacleIndicator (n : ℕ) (P : Finset ℕ) (b : Bool) :
    (pinnacleIndicator n P).count b =
      ((_root_.Finset.Icc 1 n).filter (fun x ↦ decide (x ∈ P) = b)).card := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pinnacleIndicator_succ, List.count_append, ih, List.count_singleton]
    have hIcc : _root_.Finset.Icc 1 (k + 1) = insert (k + 1) (_root_.Finset.Icc 1 k) := by
      ext x; simp only [_root_.Finset.mem_Icc, _root_.Finset.mem_insert]; omega
    have hnot : k + 1 ∉ _root_.Finset.Icc 1 k := by simp
    rw [hIcc, _root_.Finset.filter_insert]
    by_cases hkb : decide (k + 1 ∈ P) = b
    · have hnotf : k + 1 ∉ (_root_.Finset.Icc 1 k).filter (fun x ↦ decide (x ∈ P) = b) :=
        fun h ↦ hnot (_root_.Finset.mem_filter.mp h).1
      simp [hkb, _root_.Finset.card_insert_of_notMem hnotf]
    · simp [hkb]

theorem count_true_pinnacleIndicator (n : ℕ) (P : Finset ℕ) :
    (pinnacleIndicator n P).count true = ((_root_.Finset.Icc 1 n).filter (· ∈ P)).card := by
  simpa using count_pinnacleIndicator n P true

theorem count_false_pinnacleIndicator (n : ℕ) (P : Finset ℕ) :
    (pinnacleIndicator n P).count false = ((_root_.Finset.Icc 1 n).filter (· ∉ P)).card := by
  simpa using count_pinnacleIndicator n P false

end PaperLib.Finset

namespace PaperLib.List

/-- The 1-based support `{i + 1 | i < w.length, w[i] = true}` of a binary word `w : List Bool`.
-/
@[expose] def supportOne (w : List Bool) : Finset ℕ :=
  ((Finset.univ : Finset (Fin w.length)).filter (fun i : Fin w.length ↦ w[i.val] = true)).image
    (fun i : Fin w.length ↦ i.val + 1)

theorem supportOne_def (w : List Bool) :
    supportOne w =
      ((Finset.univ : Finset (Fin w.length)).filter
        (fun i : Fin w.length ↦ w[i.val] = true)).image (fun i : Fin w.length ↦ i.val + 1) :=
  rfl

@[grind =] theorem mem_supportOne_iff (w : List Bool) (x : ℕ) :
    x ∈ supportOne w ↔ ∃ (i : ℕ) (hi : i < w.length), w[i] = true ∧ i + 1 = x := by
  simp only [supportOne_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hw, hx⟩ ↦ ⟨i.val, i.isLt, hw, hx⟩, fun ⟨i, hi, hw, hx⟩ ↦ ⟨⟨i, hi⟩, hw, hx⟩⟩

@[simp, grind =] theorem supportOne_nil : supportOne ([] : List Bool) = ∅ := by
  ext x; simp [mem_supportOne_iff]

@[simp, grind =] theorem supportOne_singleton (b : Bool) :
    supportOne [b] = if b = true then {1} else ∅ := by
  cases b <;> ext x <;> simp [mem_supportOne_iff, eq_comm]

theorem supportOne_subset_Icc (w : List Bool) : supportOne w ⊆ Finset.Icc 1 w.length := by
  intro x hx; rcases (mem_supportOne_iff w x).mp hx with ⟨i, hi, _, rfl⟩
  exact Finset.mem_Icc.mpr ⟨Nat.succ_pos i, hi⟩

theorem not_zero_mem_supportOne (w : List Bool) : 0 ∉ supportOne w := fun hx ↦ by
  have := (Finset.mem_Icc.mp (supportOne_subset_Icc w hx)).1; omega

@[simp, grind =] theorem card_supportOne (w : List Bool) : (supportOne w).card = w.count true := by
  rw [supportOne_def, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Nat.succ.inj h))]
  induction w with
  | nil => simp
  | cons b w ih =>
    simp only [_root_.List.length_cons, Finset.card_filter, Fin.sum_univ_succ,
      _root_.List.count_cons]
    have htail :
        (∑ i : Fin w.length, if (b :: w)[i.succ.val] = true then 1 else 0) =
          (Finset.univ.filter (fun i : Fin w.length ↦ w[i.val] = true)).card := by
      rw [Finset.card_filter]; rfl
    rw [htail, ih]; cases b <;> simp [Nat.add_comm]

theorem supportOne_append (u v : List Bool) :
    supportOne (u ++ v) = supportOne u ∪ (supportOne v).image (· + u.length) := by
  ext x
  simp only [mem_supportOne_iff, Finset.mem_union, Finset.mem_image, _root_.List.length_append]
  constructor
  · rintro ⟨i, hi, hget, rfl⟩
    by_cases hiu : i < u.length
    · left; rw [_root_.List.getElem_append_left hiu] at hget; exact ⟨i, hiu, hget, rfl⟩
    · right; rw [_root_.List.getElem_append_right (Nat.le_of_not_lt hiu)] at hget
      exact ⟨i - u.length + 1, ⟨i - u.length, by omega, hget, rfl⟩, by omega⟩
  · rintro (⟨i, hi, hget, rfl⟩ | ⟨y, ⟨j, hj, hget, rfl⟩, rfl⟩)
    · refine ⟨i, by omega, ?_, rfl⟩; rw [_root_.List.getElem_append_left hi]; exact hget
    · refine ⟨u.length + j, by omega, ?_, by omega⟩
      rw [_root_.List.getElem_append_right (Nat.le_add_right _ _)]
      simpa [Nat.add_sub_cancel_left] using hget

@[simp, grind =] theorem supportOne_pinnacleIndicator {n : ℕ} {P : Finset ℕ}
    (hP : P ⊆ Finset.Icc 1 n) : supportOne (PaperLib.Finset.pinnacleIndicator n P) = P := by
  ext x; simp only [mem_supportOne_iff, PaperLib.Finset.length_pinnacleIndicator]
  constructor
  · rintro ⟨i, hi, hget, rfl⟩
    rw [PaperLib.Finset.getElem_pinnacleIndicator n P i (by simpa using hi)] at hget
    exact of_decide_eq_true hget
  · intro hx; rcases Finset.mem_Icc.mp (hP hx) with ⟨hx1, hxn⟩
    refine ⟨x - 1, by omega, ?_, by omega⟩
    rw [PaperLib.Finset.getElem_pinnacleIndicator n P (x - 1) (by simp; omega)]
    exact decide_eq_true (by simpa [Nat.sub_add_cancel hx1] using hx)

@[simp, grind =] theorem pinnacleIndicator_supportOne (w : List Bool) :
    PaperLib.Finset.pinnacleIndicator w.length (supportOne w) = w := by
  refine _root_.List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [PaperLib.Finset.length_pinnacleIndicator] at hi
  rw [PaperLib.Finset.getElem_pinnacleIndicator w.length (supportOne w) i (by simpa using hi)]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, mem_supportOne_iff]
  exact ⟨fun ⟨j, _, hj, heq⟩ ↦ (Nat.succ.inj heq) ▸ hj, fun hw ↦ ⟨i, hi, hw, rfl⟩⟩

end PaperLib.List

namespace PaperLib.Finset

private theorem filter_Icc_eq_filter_le {P : Finset ℕ} (h0 : 0 ∉ P) (k : ℕ) :
    (_root_.Finset.Icc 1 k).filter (· ∈ P) = P.filter (· ≤ k) := by
  ext x; simp only [_root_.Finset.mem_filter, _root_.Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hxk⟩, hxP⟩ ↦ ⟨hxP, hxk⟩,
    fun ⟨hxP, hxk⟩ ↦ ⟨⟨Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hxP), hxk⟩, hxP⟩⟩

/-- A subset `P ⊆ {1, ..., n}` satisfies the pinnacle ballot condition iff its indicator word
`χₙ(P)` is a strict ballot word. -/
theorem isPinnacleBallot_iff_isStrictBallotWord_pinnacleIndicator {n : ℕ} {P : Finset ℕ}
    (hP : P ⊆ _root_.Finset.Icc 1 n) :
    IsPinnacleBallot P ↔ PaperLib.List.IsStrictBallotWord (pinnacleIndicator n P) := by
  have h0 : 0 ∉ P := fun h ↦ by have := (_root_.Finset.mem_Icc.mp (hP h)).1; omega
  rw [isPinnacleBallot_def, PaperLib.List.isStrictBallotWord_iff_take, length_pinnacleIndicator]
  constructor
  · intro hball k hk
    rcases _root_.Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    rw [take_pinnacleIndicator hkn, count_true_pinnacleIndicator, count_false_pinnacleIndicator,
      filter_Icc_eq_filter_le h0 k]
    by_cases hne : (P.filter (· ≤ k)).Nonempty
    · set p := (P.filter (· ≤ k)).max' hne
      have hp_mem := _root_.Finset.max'_mem _ hne
      have hp : p ∈ P := (_root_.Finset.mem_filter.mp hp_mem).1
      have hpk : p ≤ k := (_root_.Finset.mem_filter.mp hp_mem).2
      have hfilt : P.filter (· ≤ k) = P.filter (· ≤ p) := by
        ext x; simp only [_root_.Finset.mem_filter]
        exact ⟨fun ⟨hx, hxk⟩ ↦
            ⟨hx, _root_.Finset.le_max' _ x (_root_.Finset.mem_filter.mpr ⟨hx, hxk⟩)⟩,
          fun ⟨hx, hxp⟩ ↦ ⟨hx, hxp.trans hpk⟩⟩
      have hsub_false :
          (_root_.Finset.Icc 1 p).filter (· ∉ P) ⊆ (_root_.Finset.Icc 1 k).filter (· ∉ P) :=
        fun x hx ↦ _root_.Finset.mem_filter.mpr
          ⟨_root_.Finset.Icc_subset_Icc_right hpk (_root_.Finset.mem_filter.mp hx).1,
            (_root_.Finset.mem_filter.mp hx).2⟩
      rw [hfilt]; exact (hball p hp).trans_le (_root_.Finset.card_le_card hsub_false)
    · rw [_root_.Finset.not_nonempty_iff_eq_empty.mp hne, _root_.Finset.card_empty]
      have hall : (_root_.Finset.Icc 1 k).filter (· ∉ P) = _root_.Finset.Icc 1 k :=
        _root_.Finset.filter_true_of_mem fun x hx hxp ↦ _root_.Finset.notMem_empty x
          (_root_.Finset.not_nonempty_iff_eq_empty.mp hne ▸
            _root_.Finset.mem_filter.mpr ⟨hxp, (_root_.Finset.mem_Icc.mp hx).2⟩)
      rw [hall, card_Icc_one]; omega
  · intro htake p hp
    have hpI := _root_.Finset.mem_Icc.mp (hP hp)
    have hlt := htake p (_root_.Finset.mem_Icc.mpr hpI)
    rw [take_pinnacleIndicator hpI.2, count_true_pinnacleIndicator, count_false_pinnacleIndicator,
      filter_Icc_eq_filter_le h0 p] at hlt
    exact hlt

/-- Extending the ambient length `n ≤ m` preserves strict ballotness of `χₙ(P)` iff `P ⊆ Icc 1 n`.
-/
theorem isStrictBallotWord_pinnacleIndicator_iff_of_le {n m : ℕ} (hnm : n ≤ m) {P : Finset ℕ}
    (hP : P ⊆ _root_.Finset.Icc 1 n) :
    PaperLib.List.IsStrictBallotWord (pinnacleIndicator n P) ↔
      PaperLib.List.IsStrictBallotWord (pinnacleIndicator m P) := by
  rw [← isPinnacleBallot_iff_isStrictBallotWord_pinnacleIndicator hP,
    ← isPinnacleBallot_iff_isStrictBallotWord_pinnacleIndicator
      (hP.trans (_root_.Finset.Icc_subset_Icc_right hnm))]

/-- Monotonicity of strict ballotness of `χₙ(P)` under ambient length enlargement `n ≤ m`. -/
theorem isStrictBallotWord_pinnacleIndicator_mono {n m : ℕ} (hnm : n ≤ m) {P : Finset ℕ}
    (hP : P ⊆ _root_.Finset.Icc 1 n)
    (hw : PaperLib.List.IsStrictBallotWord (pinnacleIndicator n P)) :
    PaperLib.List.IsStrictBallotWord (pinnacleIndicator m P) :=
  (isStrictBallotWord_pinnacleIndicator_iff_of_le hnm hP).mp hw

end PaperLib.Finset

/-! ### Davis--Nelson--Petersen--Tenner characterization of admissible pinnacle sets -/

private lemma pinnacleSet_filter_le_subset {α : Type*} [LinearOrder α] (w : List α) (p : α) :
    (PaperLib.List.pinnacleFinset w).filter (· ≤ p) ⊆
      PaperLib.List.pinnacleFinset (w.filter (fun x ↦ decide (x ≤ p))) := by
  intro q hq
  rcases Finset.mem_filter.mp hq with ⟨hq_pin, hqp⟩
  rw [PaperLib.List.mem_pinnacleFinset_iff, List.mem_peakWord_iff] at hq_pin
  rcases hq_pin with ⟨k, hk, hpk, rfl⟩
  rw [List.isPeakAt_def] at hpk
  rcases hpk with ⟨hk0, hk1, hlt1, hlt2⟩
  let u₁ := w.take (k - 1)
  let u₂ := w.drop (k + 2)
  have hw_split : w = u₁ ++ [w[k - 1], w[k], w[k + 1]] ++ u₂ := by
    have h1 : w.drop (k - 1) = w[k - 1] :: w.drop k := by
      rw [List.drop_eq_getElem_cons (by omega), show k - 1 + 1 = k by omega]
    have h2 : w.drop k = w[k] :: w.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
    have h3 : w.drop (k + 1) = w[k + 1] :: u₂ := List.drop_eq_getElem_cons (by omega)
    have h4 := (List.take_append_drop (k - 1) w).symm
    rw [h1, h2, h3] at h4; simpa [u₁, List.append_assoc] using h4
  have hfilt : w.filter (fun x ↦ decide (x ≤ p)) =
      u₁.filter (fun x ↦ decide (x ≤ p)) ++ ([w[k - 1], w[k], w[k + 1]] ++
        u₂.filter (fun x ↦ decide (x ≤ p))) := by
    conv_lhs => rw [hw_split, List.filter_append, List.filter_append]
    simp [decide_eq_true (hlt1.le.trans hqp), decide_eq_true hqp,
      decide_eq_true (hlt2.le.trans hqp), List.append_assoc]
  rw [hfilt, PaperLib.List.mem_pinnacleFinset_iff, List.mem_peakWord_iff]
  set l₁ := u₁.filter (fun x ↦ decide (x ≤ p))
  set l₂ := u₂.filter (fun x ↦ decide (x ≤ p))
  have hi0 : (l₁ ++ ([w[k - 1], w[k], w[k + 1]] ++ l₂))[l₁.length]'(by simp) =
      w[k - 1] := by
    rw [List.getElem_append_right (le_refl _)]; simp
  have hi1 : (l₁ ++ ([w[k - 1], w[k], w[k + 1]] ++ l₂))[l₁.length + 1]'(by simp) =
      w[k] := by
    rw [List.getElem_append_right (by omega)]; simp
  have hi2 : (l₁ ++ ([w[k - 1], w[k], w[k + 1]] ++ l₂))[l₁.length + 1 + 1]'(by simp; omega) =
      w[k + 1] := by
    rw [List.getElem_append_right (by omega)]; simp [Nat.add_assoc]
  refine ⟨l₁.length + 1, by simp, ⟨Nat.succ_pos _, by simp; omega, ?_, ?_⟩, hi1⟩
  · simpa [Nat.add_sub_cancel, hi0, hi1] using hlt1
  · rw [hi2, hi1]; exact hlt2

private lemma pinnacleSet_cons_cons_cons_of_lt {α : Type*} [LinearOrder α] (a b c : α)
    (w : List α) (ha : a < b) (hc : c < b) :
    PaperLib.List.pinnacleFinset (a :: b :: c :: w) =
      insert b (PaperLib.List.pinnacleFinset (c :: w)) := by
  ext v
  simp only [Finset.mem_insert, PaperLib.List.mem_pinnacleFinset_iff, List.mem_peakWord_iff]
  constructor
  · rintro ⟨k, hk, hpk, rfl⟩
    rw [List.isPeakAt_def] at hpk
    rcases hpk with ⟨hk0, hk1, hlt1, hlt2⟩
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
    · left; rfl
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlt1
      exact absurd hlt1 (asymm hc)
    · right
      have he0 : (a :: b :: c :: w)[k - 1] =
          (c :: w)[k - 2 - 1]'(by simp only [List.length_cons] at hk ⊢; omega) := by
        have h : (a :: b :: c :: w)[k - 1] =
            (a :: b :: c :: w)[k - 2 - 1 + 2]'(by simp only [List.length_cons] at hk ⊢; omega) :=
          by congr 1; omega
        exact h
      have he1 : (a :: b :: c :: w)[k] =
          (c :: w)[k - 2]'(by simp only [List.length_cons] at hk ⊢; omega) := by
        have h : (a :: b :: c :: w)[k] =
            (a :: b :: c :: w)[k - 2 + 2]'(by simp only [List.length_cons] at hk ⊢; omega) :=
          by congr 1; omega
        exact h
      have he2 : (a :: b :: c :: w)[k + 1] =
          (c :: w)[k - 2 + 1]'(by simp only [List.length_cons] at hk1 ⊢; omega) := by
        have h : (a :: b :: c :: w)[k + 1] =
            (a :: b :: c :: w)[k - 2 + 1 + 2]'(by simp only [List.length_cons] at hk1 ⊢; omega) :=
          by congr 1; omega
        exact h
      refine ⟨k - 2, by simp only [List.length_cons] at hk ⊢; omega, ?_, he1.symm⟩
      rw [List.isPeakAt_def]
      refine ⟨by omega, by simp only [List.length_cons] at hk1 ⊢; omega, ?_, ?_⟩
      · rwa [← he0, ← he1]
      · rwa [← he2, ← he1]
  · rintro (rfl | ⟨k, hk, hpk, rfl⟩)
    · refine ⟨1, by simp, ?_, rfl⟩
      rw [List.isPeakAt_def]
      exact ⟨Nat.one_pos, by simp, by simpa using ha, by simpa using hc⟩
    · rw [List.isPeakAt_def] at hpk
      rcases hpk with ⟨hk0, hk1, hlt1, hlt2⟩
      have hidx0 : k + 2 - 1 = k - 1 + 2 := by omega
      refine ⟨k + 2, by simp only [List.length_cons] at hk ⊢; omega, ?_, by simp⟩
      rw [List.isPeakAt_def]
      exact ⟨by omega, by simp only [List.length_cons] at hk1 ⊢; omega,
        by simpa only [hidx0, List.getElem_cons_succ] using hlt1,
        by simpa only [List.getElem_cons_succ] using hlt2⟩

private lemma pinnacleSet_eq_empty_of_pairwise_lt {α : Type*} [LinearOrder α] {w : List α}
    (hw : w.Pairwise (· < ·)) : PaperLib.List.pinnacleFinset w = ∅ := by
  ext v
  simp only [PaperLib.List.mem_pinnacleFinset_iff, List.mem_peakWord_iff, Finset.notMem_empty,
    iff_false, not_exists]
  rintro k hk ⟨hpk, _⟩
  rw [List.isPeakAt_def] at hpk
  rcases hpk with ⟨_, hk1, _, hlt2⟩
  exact asymm (hw.rel_get_of_lt (a := ⟨k, hk⟩) (b := ⟨k + 1, hk1⟩) (Nat.lt_succ_self k)) hlt2

private def interleavePinnacles : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, y :: ys => y :: x :: interleavePinnacles xs ys
  | x :: _, [] => [x]

private lemma interleavePinnacles_perm (xs ys : List ℕ) (h : xs.length ≤ ys.length) :
    (interleavePinnacles xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [interleavePinnacles]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [interleavePinnacles, List.length_cons] at h ⊢
      exact (((ih ys (Nat.le_of_succ_le_succ h)).cons x).cons y).trans
        ((List.Perm.swap x y _).trans ((List.perm_middle.symm).cons x))

private lemma pinnacleSet_interleavePinnacles (xs ys : List ℕ) (hys : ys.Pairwise (· < ·))
    (hlen : xs.length < ys.length)
    (hrel : ∀ (i : ℕ) (hi : i < xs.length), ys[i + 1]'(by omega) < xs[i]) :
    PaperLib.List.pinnacleFinset (interleavePinnacles xs ys) = xs.toFinset := by
  induction xs generalizing ys with
  | nil =>
    simp only [interleavePinnacles, List.toFinset_nil]
    exact pinnacleSet_eq_empty_of_pairwise_lt hys
  | cons x xs ih =>
    rcases ys with _ | ⟨y₀, ys'⟩; · simp at hlen
    rcases ys' with _ | ⟨y₁, ys''⟩; · simp at hlen
    have hy01 : y₀ < y₁ :=
      hys.rel_get_of_lt (a := ⟨0, by simp⟩) (b := ⟨1, by simp⟩) Nat.zero_lt_one
    have hy1x : y₁ < x := hrel 0 (Nat.succ_pos _)
    have hlen' : xs.length < (y₁ :: ys'').length := by simp at hlen ⊢; omega
    have ihp := ih (y₁ :: ys'') (List.Pairwise.of_cons hys) hlen'
      fun i hi ↦ hrel (i + 1) (Nat.succ_lt_succ hi)
    have ⟨rest, hrest⟩ : ∃ rest, interleavePinnacles xs (y₁ :: ys'') = y₁ :: rest := by
      cases xs <;> exact ⟨_, rfl⟩
    simp only [interleavePinnacles, hrest, List.toFinset_cons]
    rw [pinnacleSet_cons_cons_cons_of_lt y₀ x y₁ rest (hy01.trans hy1x) hy1x, ← hrest, ihp]

private lemma card_sort_filter_le (P : Finset ℕ) (i : ℕ) (hi : i < P.sort.length) :
    (P.filter (· ≤ P.sort[i])).card = i + 1 := by
  have hs := Finset.sortedLT_sort P
  have hsub : P.filter (· ≤ P.sort[i]) = (P.sort.take (i + 1)).toFinset := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_iff_getElem, List.length_take]
    constructor
    · rintro ⟨hxP, hxle⟩
      rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxP) with ⟨j, hj, rfl⟩
      have hji : j < i + 1 := by
        by_contra hge
        exact absurd hxle (not_le_of_gt
          (hs.pairwise.rel_get_of_lt (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) (Fin.mk_lt_mk.mpr (by omega))))
      exact ⟨j, Nat.lt_min.mpr ⟨hji, hj⟩, by rw [List.getElem_take]⟩
    · rintro ⟨j, hj, rfl⟩
      rw [List.getElem_take]
      have hjl : j < P.sort.length := (Nat.lt_min.mp hj).2
      refine ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hjl), ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Nat.lt_min.mp hj).1) with hij | rfl
      · exact (hs.pairwise.rel_get_of_lt (a := ⟨j, hjl⟩) (b := ⟨i, hi⟩)
          (Fin.mk_lt_mk.mpr hij)).le
      · exact le_rfl
  rw [hsub, List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)),
    List.length_take, Nat.min_eq_left (by omega)]

private lemma sort_succ_lt_of_card_filter_lt {N : Finset ℕ} {i p : ℕ}
    (hi : i + 1 < N.sort.length) (hlt : i + 2 ≤ (N.filter (· < p)).card) :
    N.sort[i + 1] < p := by
  by_contra hle
  have hp_le : p ≤ N.sort[i + 1] := Nat.le_of_not_lt hle
  have hs := Finset.sortedLT_sort N
  have hsub : N.filter (· < p) ⊆ (N.sort.take (i + 1)).toFinset := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxN, hxp⟩
    rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxN) with ⟨j, hj, rfl⟩
    have hj_lt : j < i + 1 := by
      by_contra hge
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt_idx
      · omega
      · exact absurd (hxp.trans_le hp_le) (not_lt_of_gt
          (hs.pairwise.rel_get_of_lt (a := ⟨i + 1, hi⟩) (b := ⟨j, hj⟩)
            (Fin.mk_lt_mk.mpr hlt_idx)))
    rw [List.mem_toFinset, List.mem_iff_getElem]
    exact ⟨j, by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hj_lt, hj⟩, by simp⟩
  have hcard : (N.filter (· < p)).card ≤ i + 1 :=
    (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))
  omega

namespace PaperLib.Finset

/-- **Davis--Nelson--Petersen--Tenner characterization**: a finset `P : Finset ℕ` is `n`-admissible
iff `P ⊆ Finset.Icc 1 n` and `P` satisfies the pinnacle ballot condition. -/
theorem isAdmissiblePinnacleSet_iff_isPinnacleBallot {n : ℕ} {P : Finset ℕ} :
    IsAdmissiblePinnacleSet n P ↔ P ⊆ _root_.Finset.Icc 1 n ∧ IsPinnacleBallot P := by
  constructor
  · rintro ⟨ω, rfl⟩
    refine ⟨PaperLib.Equiv.Perm.pinnacleSet_subset_Icc ω, fun p hp ↦ ?_⟩
    rw [PaperLib.Equiv.Perm.pinnacleSet_eq_permOneBasedList_pinnacleFinset] at hp ⊢
    set w := PaperLib.Combinatorics.permOneBasedList ω
    have hw_perm : w.Perm (List.range' 1 n) := PaperLib.Combinatorics.permOneBasedList_perm ω
    have hw_nd : w.Nodup := PaperLib.Combinatorics.permOneBasedList_nodup ω
    let u := w.filter (fun x ↦ decide (x ≤ p))
    have hpI : p ∈ _root_.Finset.Icc 1 n := by
      rw [← PaperLib.Equiv.Perm.pinnacleSet_eq_permOneBasedList_pinnacleFinset] at hp
      exact PaperLib.Equiv.Perm.pinnacleSet_subset_Icc ω hp
    have hp1n : 1 ≤ p ∧ p ≤ n := _root_.Finset.mem_Icc.mp hpI
    have hu_toFinset : u.toFinset = _root_.Finset.Icc 1 p := by
      ext x
      simp only [u, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, _root_.Finset.mem_Icc]
      rw [hw_perm.mem_iff, List.mem_range'_1]; omega
    have hu_ne : u ≠ [] := fun hnil ↦ by
      have hcard : u.toFinset.card = 0 := by rw [hnil]; simp
      rw [hu_toFinset, card_Icc_one] at hcard; omega
    have htop : ∀ x ∈ u, x < p + 1 := fun x hx ↦ by
      have := of_decide_eq_true (List.mem_filter.mp hx).2; omega
    have hu_top_nd : ((p + 1) :: u).Nodup :=
      List.nodup_cons.mpr ⟨fun hm ↦ Nat.lt_irrefl _ (htop _ hm), hw_nd.filter _⟩
    have hp1_not_u : p + 1 ∉ PaperLib.List.pinnacleFinset u := fun hm ↦
      Nat.lt_irrefl _
        (htop _ (List.mem_toFinset.mp (PaperLib.List.pinnacleFinset_subset_toFinset u hm)))
    have hcval : (PaperLib.List.cyclicValeSet ((p + 1) :: u)).card =
        (PaperLib.List.pinnacleFinset u).card + 1 := by
      rw [← PaperLib.List.card_cyclicPinnacleSet_eq_card_cyclicValeSet_of_nodup hu_top_nd,
        PaperLib.List.cyclicPinnacleSet_cons_of_lt hu_ne (p + 1) htop,
        _root_.Finset.card_insert_of_notMem hp1_not_u]
    have hsub_val :
        PaperLib.List.cyclicValeSet ((p + 1) :: u) ⊆
          (_root_.Finset.Icc 1 p).filter (· ∉ PaperLib.List.pinnacleFinset w) := by
      intro v hv
      have hv_not_cp : v ∉ PaperLib.List.cyclicPinnacleSet ((p + 1) :: u) :=
        _root_.Finset.disjoint_right.mp
          (PaperLib.List.disjoint_cyclicPinnacleSet_cyclicValeSet_of_nodup hu_top_nd) hv
      have hv_mem : v ∈ ((p + 1) :: u).toFinset := by
        rw [PaperLib.List.mem_cyclicValeSet_iff, PaperLib.List.mem_cyclicValeWord_iff] at hv
        rcases hv with ⟨k, hk, _, rfl⟩; exact List.mem_toFinset.mpr (List.getElem_mem hk)
      have hv_ne_top : v ≠ p + 1 := fun hveq ↦ by
        subst hveq; apply hv_not_cp
        rw [PaperLib.List.cyclicPinnacleSet_cons_of_lt hu_ne (p + 1) htop]
        exact _root_.Finset.mem_insert_self _ _
      have hvI : v ∈ _root_.Finset.Icc 1 p := by
        rw [List.toFinset_cons, hu_toFinset, _root_.Finset.mem_insert] at hv_mem
        exact hv_mem.resolve_left hv_ne_top
      have hv_not_w : v ∉ PaperLib.List.pinnacleFinset w := fun hvw ↦ by
        apply hv_not_cp
        rw [PaperLib.List.cyclicPinnacleSet_cons_of_lt hu_ne (p + 1) htop]
        exact _root_.Finset.mem_insert_of_mem (pinnacleSet_filter_le_subset w p
          (_root_.Finset.mem_filter.mpr ⟨hvw, (_root_.Finset.mem_Icc.mp hvI).2⟩))
      exact _root_.Finset.mem_filter.mpr ⟨hvI, hv_not_w⟩
    have hcard_pin : ((PaperLib.List.pinnacleFinset w).filter (· ≤ p)).card ≤
        (PaperLib.List.pinnacleFinset u).card :=
      _root_.Finset.card_le_card (pinnacleSet_filter_le_subset w p)
    have hcard_val : (PaperLib.List.cyclicValeSet ((p + 1) :: u)).card ≤
        ((_root_.Finset.Icc 1 p).filter (· ∉ PaperLib.List.pinnacleFinset w)).card :=
      _root_.Finset.card_le_card hsub_val
    omega
  · rintro ⟨hsub, hball⟩
    by_cases hne : P.Nonempty
    · let N := _root_.Finset.Icc 1 n \ P
      let ps := P.sort
      let qs := N.sort
      have hcard_le := two_mul_card_add_one_le_of_isPinnacleBallot hball hsub hne
      have hN_card : N.card = n - P.card := by
        rw [_root_.Finset.card_sdiff_of_subset hsub, card_Icc_one]
      have hlen : ps.length < qs.length := by
        simp only [ps, qs, _root_.Finset.length_sort, hN_card]; omega
      have hrel : ∀ (i : ℕ) (hi : i < ps.length), qs[i + 1]'(by omega) < ps[i] := by
        intro i hi
        have hp_mem : ps[i] ∈ P := (_root_.Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
        have hball_i := hball ps[i] hp_mem
        rw [card_sort_filter_le P i hi] at hball_i
        have hp_le_n : ps[i] ≤ n := (_root_.Finset.mem_Icc.mp (hsub hp_mem)).2
        have hsub_N : (_root_.Finset.Icc 1 ps[i]).filter (· ∉ P) ⊆ N.filter (· < ps[i]) := by
          intro x hx; rcases _root_.Finset.mem_filter.mp hx with ⟨hxI, hxP⟩
          have hxle := (_root_.Finset.mem_Icc.mp hxI).2
          have hne_p : x ≠ ps[i] := fun h ↦ hxP (h ▸ hp_mem)
          exact _root_.Finset.mem_filter.mpr
            ⟨_root_.Finset.mem_sdiff.mpr ⟨_root_.Finset.Icc_subset_Icc_right hp_le_n hxI, hxP⟩,
              by omega⟩
        exact sort_succ_lt_of_card_filter_lt (by simpa [qs] using show i + 1 < qs.length by omega)
          (Nat.succ_le_of_lt (hball_i.trans_le (_root_.Finset.card_le_card hsub_N)))
      have hpq_nodup : (ps ++ qs).Nodup := by
        refine List.nodup_append.mpr
          ⟨_root_.Finset.sort_nodup _ _, _root_.Finset.sort_nodup _ _, ?_⟩
        intro x hx1 y hx2 hxy; subst hxy
        exact (_root_.Finset.mem_sdiff.mp ((_root_.Finset.mem_sort (· ≤ ·)).mp hx2)).2
          ((_root_.Finset.mem_sort (· ≤ ·)).mp hx1)
      have hpq_perm : (ps ++ qs).Perm (List.range' 1 n) := by
        refine (List.perm_ext_iff_of_nodup hpq_nodup (List.nodup_range')).mpr fun x ↦ ?_
        dsimp only [ps, qs, N]
        simp only [List.mem_append, _root_.Finset.mem_sort, _root_.Finset.mem_sdiff,
          _root_.Finset.mem_Icc, List.mem_range'_1]
        constructor
        · rintro (hxP | ⟨⟨hx1, _⟩, _⟩)
          · have hxI := _root_.Finset.mem_Icc.mp (hsub hxP); exact ⟨hxI.1, by omega⟩
          · exact ⟨hx1, by omega⟩
        · rintro ⟨hx1, _⟩
          by_cases hxP : x ∈ P
          · exact Or.inl hxP
          · exact Or.inr ⟨⟨hx1, by omega⟩, hxP⟩
      obtain ⟨ω, hω⟩ := PaperLib.Combinatorics.exists_perm_permOneBasedList_eq
        ((interleavePinnacles_perm ps qs hlen.le).trans hpq_perm)
      refine ⟨ω, ?_⟩
      rw [PaperLib.Equiv.Perm.pinnacleSet_eq_permOneBasedList_pinnacleFinset, hω,
        pinnacleSet_interleavePinnacles ps qs (_root_.Finset.sortedLT_sort N).pairwise hlen hrel,
        _root_.Finset.sort_toFinset]
    · rw [_root_.Finset.not_nonempty_iff_eq_empty.mp hne]; exact isAdmissiblePinnacleSet_empty n

/-- `P` is `n`-admissible iff `P ⊆ {1, ..., n}` and `χₙ(P)` is a strict ballot word. -/
theorem isAdmissiblePinnacleSet_iff_isStrictBallotWord {n : ℕ} {P : Finset ℕ} :
    IsAdmissiblePinnacleSet n P ↔
      P ⊆ _root_.Finset.Icc 1 n ∧ PaperLib.List.IsStrictBallotWord (pinnacleIndicator n P) := by
  rw [isAdmissiblePinnacleSet_iff_isPinnacleBallot]
  exact ⟨fun ⟨hsub, hball⟩ ↦
      ⟨hsub, (isPinnacleBallot_iff_isStrictBallotWord_pinnacleIndicator hsub).mp hball⟩,
    fun ⟨hsub, hw⟩ ↦
      ⟨hsub, (isPinnacleBallot_iff_isStrictBallotWord_pinnacleIndicator hsub).mpr hw⟩⟩

/-- Upward stability: every `n`-admissible pinnacle set is `m`-admissible for all `m ≥ n`. -/
theorem isAdmissiblePinnacleSet_of_le {n m : ℕ} (hnm : n ≤ m) {P : Finset ℕ}
    (hadm : IsAdmissiblePinnacleSet n P) : IsAdmissiblePinnacleSet m P := by
  rcases isAdmissiblePinnacleSet_iff_isPinnacleBallot.mp hadm with ⟨hsub, hball⟩
  exact isAdmissiblePinnacleSet_iff_isPinnacleBallot.mpr
    ⟨hsub.trans (_root_.Finset.Icc_subset_Icc_right hnm), hball⟩

/-- A nonempty finset `P` is `n`-admissible iff `P.max' hne ≤ n` and `IsPinnacleBallot P`. -/
theorem isAdmissiblePinnacleSet_iff_max'_le_of_nonempty {n : ℕ} {P : Finset ℕ}
    (hne : P.Nonempty) :
    IsAdmissiblePinnacleSet n P ↔ P.max' hne ≤ n ∧ IsPinnacleBallot P := by
  rw [isAdmissiblePinnacleSet_iff_isPinnacleBallot]
  constructor
  · rintro ⟨hsub, hball⟩
    exact ⟨(_root_.Finset.mem_Icc.mp (hsub (_root_.Finset.max'_mem P hne))).2, hball⟩
  · rintro ⟨hmax, hball⟩
    refine ⟨fun x hx ↦
      _root_.Finset.mem_Icc.mpr ⟨?_, (_root_.Finset.le_max' P x hx).trans hmax⟩, hball⟩
    exact Nat.pos_of_ne_zero fun h ↦ not_zero_mem_of_isPinnacleBallot hball (h ▸ hx)

/-- Canonical equivalence between length-`n` strict ballot words and `n`-admissible pinnacle sets.
-/
@[expose] def strictBallotWordEquivAdmissiblePinnacleSet (n : ℕ) :
    { w : List Bool // w.length = n ∧ PaperLib.List.IsStrictBallotWord w } ≃
      { P : Finset ℕ // IsAdmissiblePinnacleSet n P } where
  toFun := fun w ↦ ⟨PaperLib.List.supportOne w.1, by
    rcases w with ⟨w, rfl, hwb⟩
    rw [isAdmissiblePinnacleSet_iff_isStrictBallotWord]
    exact ⟨PaperLib.List.supportOne_subset_Icc w,
      by simpa only [PaperLib.List.pinnacleIndicator_supportOne] using hwb⟩⟩
  invFun := fun P ↦ ⟨pinnacleIndicator n P.1,
    ⟨length_pinnacleIndicator n P.1,
      (isAdmissiblePinnacleSet_iff_isStrictBallotWord.mp P.2).2⟩⟩
  left_inv := fun w ↦ Subtype.ext (by
    rcases w with ⟨w, rfl, _⟩
    exact PaperLib.List.pinnacleIndicator_supportOne w)
  right_inv := fun P ↦ Subtype.ext
    (PaperLib.List.supportOne_pinnacleIndicator
      (isAdmissiblePinnacleSet_iff_isPinnacleBallot.mp P.2).1)

@[simp, grind =] theorem strictBallotWordEquivAdmissiblePinnacleSet_apply (n : ℕ)
    (w : { w : List Bool // w.length = n ∧ PaperLib.List.IsStrictBallotWord w }) :
    (strictBallotWordEquivAdmissiblePinnacleSet n w).1 = PaperLib.List.supportOne w.1 := rfl

@[simp, grind =] theorem strictBallotWordEquivAdmissiblePinnacleSet_symm_apply (n : ℕ)
    (P : { P : Finset ℕ // IsAdmissiblePinnacleSet n P }) :
    ((strictBallotWordEquivAdmissiblePinnacleSet n).symm P).1 = pinnacleIndicator n P.1 := rfl

end PaperLib.Finset

/-! ### Complete planar binary trees, post-order codes, labelings, and stack parsing -/

namespace PaperLib.BinaryTree

open scoped _root_.BinaryTree

/-- Total number of vertices (internal nodes plus leaves) of a planar binary tree. -/
@[expose] def totalVertices (t : BinaryTree Unit) : ℕ := t.numNodes + t.numLeaves

theorem totalVertices_def (t : BinaryTree Unit) :
    totalVertices t = t.numNodes + t.numLeaves := rfl

@[simp, grind =] theorem totalVertices_nil : totalVertices (.nil : BinaryTree Unit) = 1 := rfl

@[simp, grind =] theorem totalVertices_node (l r : BinaryTree Unit) :
    totalVertices (l △ r) = totalVertices l + totalVertices r + 1 := by
  simp only [totalVertices_def, _root_.BinaryTree.numNodes, _root_.BinaryTree.numLeaves]; omega

/-- Every complete planar binary tree `t` has `2 * t.numNodes + 1` total vertices. -/
theorem totalVertices_eq_two_mul_numNodes_add_one (t : BinaryTree Unit) :
    totalVertices t = 2 * t.numNodes + 1 := by
  rw [totalVertices_def, _root_.BinaryTree.numLeaves_eq_numNodes_succ]; omega

theorem totalVertices_pos (t : BinaryTree Unit) : 0 < totalVertices t := by
  rw [totalVertices_eq_two_mul_numNodes_add_one]; exact Nat.succ_pos _

/-- Left-suffix (post-order) binary code of `t : BinaryTree Unit`, emitting `false` (`0`) for
leaves and `true` (`1`) after left and right subtrees at internal nodes. -/
@[expose] def postOrderCode : BinaryTree Unit → List Bool
  | .nil => [false]
  | .node _ l r => postOrderCode l ++ postOrderCode r ++ [true]

@[simp, grind =] theorem postOrderCode_nil : postOrderCode (.nil : BinaryTree Unit) = [false] :=
  rfl

@[simp, grind =] theorem postOrderCode_node (l r : BinaryTree Unit) :
    postOrderCode (l △ r) = postOrderCode l ++ postOrderCode r ++ [true] := rfl

@[simp, grind =] theorem length_postOrderCode (t : BinaryTree Unit) :
    (postOrderCode t).length = totalVertices t := by
  induction t using _root_.BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl ihr => simp [ihl, ihr, Nat.add_assoc]

@[simp, grind =] theorem count_false_postOrderCode (t : BinaryTree Unit) :
    (postOrderCode t).count false = t.numLeaves := by
  induction t using _root_.BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl ihr => simp [List.count_append, ihl, ihr]

@[simp, grind =] theorem count_true_postOrderCode (t : BinaryTree Unit) :
    (postOrderCode t).count true = t.numNodes := by
  induction t using _root_.BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl ihr => simp [List.count_append, ihl, ihr, Nat.add_assoc]

theorem postOrderCode_ne_nil (t : BinaryTree Unit) : postOrderCode t ≠ [] := fun h ↦
  (totalVertices_pos t).ne' (by rw [← length_postOrderCode, h]; rfl)

private lemma eq_singleton_of_prefix_singleton {α : Type*} {u : List α} {a : α}
    (hu : u <+: [a]) (hne : u ≠ []) : u = [a] := by
  rcases hu with ⟨s, hs⟩
  have h1 : 1 ≤ u.length := List.length_pos_of_ne_nil hne
  have htake := congrArg (List.take u.length) hs
  rw [List.take_left, List.take_of_length_le (by simpa using h1)] at htake
  exact htake

/-- The post-order code of any complete planar binary tree is a strict ballot word. -/
theorem isStrictBallotWord_postOrderCode (t : BinaryTree Unit) :
    PaperLib.List.IsStrictBallotWord (postOrderCode t) := by
  induction t using _root_.BinaryTree.unitRecOn with
  | base =>
    intro u hu hne; rw [postOrderCode_nil] at hu
    rw [eq_singleton_of_prefix_singleton hu hne]; simp
  | ind l r ihl ihr =>
    intro v hv hne
    rw [postOrderCode_node, List.append_assoc] at hv
    rcases isPrefix_append_cases hv with hleft | ⟨v', hv', hv'ne, rfl⟩
    · exact ihl v hleft hne
    · rcases isPrefix_append_cases hv' with hright | ⟨v'', hv'', hv''ne, rfl⟩
      · have hl_cnt := _root_.BinaryTree.numLeaves_eq_numNodes_succ l
        have hr_lt := ihr v' hright hv'ne
        simp only [List.count_append, count_false_postOrderCode, count_true_postOrderCode]; omega
      · rw [eq_singleton_of_prefix_singleton hv'' hv''ne]
        have hl_cnt := _root_.BinaryTree.numLeaves_eq_numNodes_succ l
        have hr_cnt := _root_.BinaryTree.numLeaves_eq_numNodes_succ r
        simp only [List.count_append, count_false_postOrderCode, count_true_postOrderCode,
          List.count_singleton]
        simp; omega

/-- Offset post-order labeling of all vertices of `t : BinaryTree Unit` with `{m + 1, ..., m +
totalVertices t}`. -/
@[expose] def labelPostOrder (m : ℕ) : BinaryTree Unit → BinaryTree ℕ
  | .nil => .node (m + 1) .nil .nil
  | .node _ l r =>
    .node (m + totalVertices l + totalVertices r + 1)
      (labelPostOrder m l) (labelPostOrder (m + totalVertices l) r)

@[simp, grind =] theorem labelPostOrder_nil (m : ℕ) :
    labelPostOrder m (.nil : BinaryTree Unit) = .node (m + 1) .nil .nil := rfl

@[simp, grind =] theorem labelPostOrder_node (m : ℕ) (l r : BinaryTree Unit) :
    labelPostOrder m (l △ r) =
      .node (m + totalVertices l + totalVertices r + 1)
        (labelPostOrder m l) (labelPostOrder (m + totalVertices l) r) := rfl

theorem labelPostOrder_ne_nil (m : ℕ) (t : BinaryTree Unit) : labelPostOrder m t ≠ .nil := by
  induction t using _root_.BinaryTree.unitRecOn <;> simp

/-- Finset of values stored at internal nodes (`left ≠ .nil ∨ right ≠ .nil`) of a `BinaryTree ℕ`.
-/
@[expose] def internalLabels : BinaryTree ℕ → Finset ℕ
  | .nil => ∅
  | .node v l r =>
    if l = .nil ∧ r = .nil then ∅ else insert v (internalLabels l ∪ internalLabels r)

@[simp, grind =] theorem internalLabels_nil : internalLabels (.nil : BinaryTree ℕ) = ∅ := rfl

@[simp, grind =] theorem internalLabels_leaf (v : ℕ) :
    internalLabels (.node v .nil .nil : BinaryTree ℕ) = ∅ := rfl

theorem internalLabels_node_of_ne (v : ℕ) {l r : BinaryTree ℕ} (h : l ≠ .nil ∨ r ≠ .nil) :
    internalLabels (_root_.BinaryTree.node v l r) =
      insert v (internalLabels l ∪ internalLabels r) := by
  have hnot : ¬ (l = .nil ∧ r = .nil) := by tauto
  simp [internalLabels, hnot]

/-- The internal-node labels of `labelPostOrder m t` coincide with the shifted 1-support of
`postOrderCode t`. -/
theorem internalLabels_labelPostOrder (m : ℕ) (t : BinaryTree Unit) :
    internalLabels (labelPostOrder m t) =
      (PaperLib.List.supportOne (postOrderCode t)).image (· + m) := by
  induction t using _root_.BinaryTree.unitRecOn generalizing m with
  | base => simp
  | ind l r ihl ihr =>
    rw [labelPostOrder_node,
      internalLabels_node_of_ne _ (Or.inl (labelPostOrder_ne_nil m l)),
      ihl m, ihr (m + totalVertices l), postOrderCode_node, PaperLib.List.supportOne_append,
      PaperLib.List.supportOne_append, PaperLib.List.supportOne_singleton]
    ext x
    simp only [ite_true, List.length_append, length_postOrderCode, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨totalVertices l + totalVertices r + 1, Or.inr ⟨1, rfl, by omega⟩, by omega⟩
      · exact ⟨y, Or.inl (Or.inl hy), rfl⟩
      · exact ⟨y + totalVertices l, Or.inl (Or.inr ⟨y, hy, rfl⟩), by omega⟩
    · rintro ⟨z, (hy | ⟨y, hy, rfl⟩) | ⟨y, rfl, rfl⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨z, hy, rfl⟩)
      · exact Or.inr (Or.inr ⟨y, hy, by omega⟩)
      · exact Or.inl (by omega)

/-- One step of the left-to-right stack parser for complete binary forests (stack top on the
right). -/
@[expose] def parseStep (S : List (BinaryTree Unit)) : Bool → List (BinaryTree Unit)
  | false => S ++ [.nil]
  | true =>
    match S.reverse with
    | r :: l :: revRest => revRest.reverse ++ [l △ r]
    | _ => S

@[simp, grind =] theorem parseStep_false (S : List (BinaryTree Unit)) :
    parseStep S false = S ++ [.nil] := rfl

theorem parseStep_append_pair (S : List (BinaryTree Unit)) (l r : BinaryTree Unit) :
    parseStep (S ++ [l, r]) true = S ++ [l △ r] := by simp [parseStep, List.reverse_append]

/-- Iterate `parseStep` over a binary word `w` starting from stack `S`. -/
@[expose] def parseForestAux : List (BinaryTree Unit) → List Bool → List (BinaryTree Unit)
  | S, [] => S
  | S, b :: w => parseForestAux (parseStep S b) w

@[simp, grind =] theorem parseForestAux_nil (S : List (BinaryTree Unit)) :
    parseForestAux S [] = S := rfl

@[simp, grind =] theorem parseForestAux_cons (S : List (BinaryTree Unit)) (b : Bool)
    (w : List Bool) : parseForestAux S (b :: w) = parseForestAux (parseStep S b) w := rfl

theorem parseForestAux_append (S : List (BinaryTree Unit)) (u v : List Bool) :
    parseForestAux S (u ++ v) = parseForestAux (parseForestAux S u) v := by
  induction u generalizing S with
  | nil => simp
  | cons b u ih => simp [ih]

/-- Parsing `postOrderCode t` onto stack `S` pushes `t` onto the right of `S`. -/
theorem parseForestAux_postOrderCode (S : List (BinaryTree Unit)) (t : BinaryTree Unit) :
    parseForestAux S (postOrderCode t) = S ++ [t] := by
  induction t using _root_.BinaryTree.unitRecOn generalizing S with
  | base => simp
  | ind l r ihl ihr =>
    rw [postOrderCode_node, parseForestAux_append, parseForestAux_append, ihl, ihr]
    have happ : (S ++ [l]) ++ [r] = S ++ [l, r] := by simp
    rw [happ, parseForestAux_cons, parseForestAux_nil, parseStep_append_pair]

end PaperLib.BinaryTree

namespace PaperLib.List

open scoped _root_.BinaryTree

/-- Total number of vertices across an ordered forest of complete planar binary trees. -/
@[expose] def forestTotalVertices (F : List (BinaryTree Unit)) : ℕ :=
  (F.map PaperLib.BinaryTree.totalVertices).sum

theorem forestTotalVertices_def (F : List (BinaryTree Unit)) :
    forestTotalVertices F = (F.map PaperLib.BinaryTree.totalVertices).sum := rfl

@[simp, grind =] theorem forestTotalVertices_nil :
    forestTotalVertices ([] : List (BinaryTree Unit)) = 0 := rfl

@[simp, grind =] theorem forestTotalVertices_cons (t : BinaryTree Unit)
    (F : List (BinaryTree Unit)) :
    forestTotalVertices (t :: F) = PaperLib.BinaryTree.totalVertices t + forestTotalVertices F := by
  simp [forestTotalVertices_def]

@[simp, grind =] theorem forestTotalVertices_append (F₁ F₂ : List (BinaryTree Unit)) :
    forestTotalVertices (F₁ ++ F₂) = forestTotalVertices F₁ + forestTotalVertices F₂ := by
  simp [forestTotalVertices_def]

/-- Total number of internal nodes across an ordered complete binary forest. -/
@[expose] def forestNumNodes (F : List (BinaryTree Unit)) : ℕ :=
  (F.map _root_.BinaryTree.numNodes).sum

theorem forestNumNodes_def (F : List (BinaryTree Unit)) :
    forestNumNodes F = (F.map _root_.BinaryTree.numNodes).sum := rfl

@[simp, grind =] theorem forestNumNodes_nil :
    forestNumNodes ([] : List (BinaryTree Unit)) = 0 := rfl

@[simp, grind =] theorem forestNumNodes_cons (t : BinaryTree Unit) (F : List (BinaryTree Unit)) :
    forestNumNodes (t :: F) = t.numNodes + forestNumNodes F := by simp [forestNumNodes_def]

@[simp, grind =] theorem forestNumNodes_append (F₁ F₂ : List (BinaryTree Unit)) :
    forestNumNodes (F₁ ++ F₂) = forestNumNodes F₁ + forestNumNodes F₂ := by
  simp [forestNumNodes_def]

/-- Total number of leaves across an ordered complete binary forest. -/
@[expose] def forestNumLeaves (F : List (BinaryTree Unit)) : ℕ :=
  (F.map _root_.BinaryTree.numLeaves).sum

theorem forestNumLeaves_def (F : List (BinaryTree Unit)) :
    forestNumLeaves F = (F.map _root_.BinaryTree.numLeaves).sum := rfl

@[simp, grind =] theorem forestNumLeaves_nil :
    forestNumLeaves ([] : List (BinaryTree Unit)) = 0 := rfl

@[simp, grind =] theorem forestNumLeaves_cons (t : BinaryTree Unit) (F : List (BinaryTree Unit)) :
    forestNumLeaves (t :: F) = t.numLeaves + forestNumLeaves F := by simp [forestNumLeaves_def]

@[simp, grind =] theorem forestNumLeaves_append (F₁ F₂ : List (BinaryTree Unit)) :
    forestNumLeaves (F₁ ++ F₂) = forestNumLeaves F₁ + forestNumLeaves F₂ := by
  simp [forestNumLeaves_def]

theorem forestTotalVertices_eq_add (F : List (BinaryTree Unit)) :
    forestTotalVertices F = forestNumNodes F + forestNumLeaves F := by
  induction F with
  | nil => simp
  | cons t F ih => simp [PaperLib.BinaryTree.totalVertices_def, ih]; omega

theorem forestNumLeaves_eq_forestNumNodes_add_length
    (F : List (BinaryTree Unit)) : forestNumLeaves F = forestNumNodes F + F.length := by
  induction F with
  | nil => simp
  | cons t F ih => simp [_root_.BinaryTree.numLeaves_eq_numNodes_succ, ih]; omega

/-- Concatenated post-order binary code of an ordered complete binary forest. -/
@[expose] def forestPostOrderCode : List (BinaryTree Unit) → List Bool
  | [] => []
  | t :: F => PaperLib.BinaryTree.postOrderCode t ++ forestPostOrderCode F

@[simp, grind =] theorem forestPostOrderCode_nil :
    forestPostOrderCode ([] : List (BinaryTree Unit)) = [] := rfl

@[simp, grind =] theorem forestPostOrderCode_cons (t : BinaryTree Unit)
    (F : List (BinaryTree Unit)) :
    forestPostOrderCode (t :: F) = PaperLib.BinaryTree.postOrderCode t ++ forestPostOrderCode F :=
  rfl

@[simp, grind =] theorem forestPostOrderCode_append (F₁ F₂ : List (BinaryTree Unit)) :
    forestPostOrderCode (F₁ ++ F₂) = forestPostOrderCode F₁ ++ forestPostOrderCode F₂ := by
  induction F₁ with | nil => simp | cons t F₁ ih => simp [ih]

@[simp, grind =] theorem length_forestPostOrderCode (F : List (BinaryTree Unit)) :
    (forestPostOrderCode F).length = forestTotalVertices F := by
  induction F with
  | nil => simp
  | cons t F ih =>
    simp [ih, PaperLib.BinaryTree.totalVertices_def, _root_.BinaryTree.numLeaves_eq_numNodes_succ]

@[simp, grind =] theorem count_false_forestPostOrderCode (F : List (BinaryTree Unit)) :
    (forestPostOrderCode F).count false = forestNumLeaves F := by
  induction F with
  | nil => simp
  | cons t F ih => simp [_root_.List.count_append, ih, _root_.BinaryTree.numLeaves_eq_numNodes_succ]

@[simp, grind =] theorem count_true_forestPostOrderCode (F : List (BinaryTree Unit)) :
    (forestPostOrderCode F).count true = forestNumNodes F := by
  induction F with | nil => simp | cons t F ih => simp [_root_.List.count_append, ih]

/-- The post-order code of any ordered complete binary forest is a strict ballot word. -/
theorem isStrictBallotWord_forestPostOrderCode (F : List (BinaryTree Unit)) :
    IsStrictBallotWord (forestPostOrderCode F) := by
  induction F with
  | nil => simp
  | cons t F ih =>
    intro u hu hne; rw [forestPostOrderCode_cons] at hu
    rcases isPrefix_append_cases hu with hleft | ⟨u', hu', hu'ne, rfl⟩
    · exact PaperLib.BinaryTree.isStrictBallotWord_postOrderCode t u hleft hne
    · have ht_cnt := _root_.BinaryTree.numLeaves_eq_numNodes_succ t
      have hu'_lt := ih u' hu' hu'ne
      simp only [_root_.List.count_append, PaperLib.BinaryTree.count_false_postOrderCode,
        PaperLib.BinaryTree.count_true_postOrderCode]; omega

/-- Auxiliary offset post-order internal-node label finset starting at vertex offset `m`. -/
@[expose] def forestInternalLabelsAux (m : ℕ) : List (BinaryTree Unit) → Finset ℕ
  | [] => ∅
  | t :: F =>
    PaperLib.BinaryTree.internalLabels (PaperLib.BinaryTree.labelPostOrder m t) ∪
      forestInternalLabelsAux (m + PaperLib.BinaryTree.totalVertices t) F

@[simp, grind =] theorem forestInternalLabelsAux_nil (m : ℕ) :
    forestInternalLabelsAux m [] = ∅ := rfl

@[simp, grind =] theorem forestInternalLabelsAux_cons (m : ℕ) (t : BinaryTree Unit)
    (F : List (BinaryTree Unit)) :
    forestInternalLabelsAux m (t :: F) =
      PaperLib.BinaryTree.internalLabels (PaperLib.BinaryTree.labelPostOrder m t) ∪
        forestInternalLabelsAux (m + PaperLib.BinaryTree.totalVertices t) F := rfl

/-- Offset post-order internal-node labels across a forest `F : List (BinaryTree Unit)`. -/
@[expose] def forestInternalLabels (F : List (BinaryTree Unit)) : Finset ℕ :=
  forestInternalLabelsAux 0 F

theorem forestInternalLabels_def (F : List (BinaryTree Unit)) :
    forestInternalLabels F = forestInternalLabelsAux 0 F := rfl

@[simp, grind =] theorem forestInternalLabels_nil :
    forestInternalLabels ([] : List (BinaryTree Unit)) = ∅ := rfl

private theorem forestInternalLabelsAux_eq (m : ℕ) (F : List (BinaryTree Unit)) :
    forestInternalLabelsAux m F = (supportOne (forestPostOrderCode F)).image (· + m) := by
  induction F generalizing m with
  | nil => simp
  | cons t F ih =>
    rw [forestInternalLabelsAux_cons, PaperLib.BinaryTree.internalLabels_labelPostOrder,
      ih (m + PaperLib.BinaryTree.totalVertices t), forestPostOrderCode_cons, supportOne_append,
      PaperLib.BinaryTree.length_postOrderCode, Finset.image_union, Finset.image_image]
    congr 1; ext x; simp only [Finset.mem_image, Function.comp_apply]
    exact ⟨fun ⟨y, hy, heq⟩ ↦ ⟨y, hy, by omega⟩, fun ⟨y, hy, heq⟩ ↦ ⟨y, hy, by omega⟩⟩

/-- The internal-node labels of `F` coincide with `supportOne (forestPostOrderCode F)`. -/
theorem forestInternalLabels_eq_supportOne (F : List (BinaryTree Unit)) :
    forestInternalLabels F = supportOne (forestPostOrderCode F) := by
  rw [forestInternalLabels_def, forestInternalLabelsAux_eq]; simp

@[simp, grind =] theorem forestInternalLabels_cons (t : BinaryTree Unit)
    (F : List (BinaryTree Unit)) :
    forestInternalLabels (t :: F) =
      PaperLib.BinaryTree.internalLabels (PaperLib.BinaryTree.labelPostOrder 0 t) ∪
        (forestInternalLabels F).image (· + PaperLib.BinaryTree.totalVertices t) := by
  rw [forestInternalLabels_eq_supportOne, forestInternalLabels_eq_supportOne,
    forestPostOrderCode_cons, supportOne_append, PaperLib.BinaryTree.length_postOrderCode,
    PaperLib.BinaryTree.internalLabels_labelPostOrder]
  simp

@[simp, grind =] theorem forestInternalLabels_append (F₁ F₂ : List (BinaryTree Unit)) :
    forestInternalLabels (F₁ ++ F₂) =
      forestInternalLabels F₁ ∪ (forestInternalLabels F₂).image (· + forestTotalVertices F₁) := by
  rw [forestInternalLabels_eq_supportOne, forestInternalLabels_eq_supportOne,
    forestInternalLabels_eq_supportOne, forestPostOrderCode_append, supportOne_append,
    length_forestPostOrderCode]

theorem forestInternalLabels_subset_Icc (F : List (BinaryTree Unit)) :
    forestInternalLabels F ⊆ Finset.Icc 1 (forestTotalVertices F) := by
  rw [forestInternalLabels_eq_supportOne, ← length_forestPostOrderCode]
  exact supportOne_subset_Icc (forestPostOrderCode F)

/-- Stack-based post-order parser sending a binary word `w` to a forest of complete planar binary
trees. -/
@[expose] def parseBallotForest (w : List Bool) : List (BinaryTree Unit) :=
  PaperLib.BinaryTree.parseForestAux [] w

theorem parseBallotForest_def (w : List Bool) :
    parseBallotForest w = PaperLib.BinaryTree.parseForestAux [] w := rfl

@[simp, grind =] theorem parseBallotForest_nil : parseBallotForest ([] : List Bool) = [] := rfl

theorem parseForestAux_forestPostOrderCode (S F : List (BinaryTree Unit)) :
    PaperLib.BinaryTree.parseForestAux S (forestPostOrderCode F) = S ++ F := by
  induction F generalizing S with
  | nil => simp
  | cons t F ih =>
    rw [forestPostOrderCode_cons, PaperLib.BinaryTree.parseForestAux_append,
      PaperLib.BinaryTree.parseForestAux_postOrderCode, ih]
    simp

/-- Parsing the post-order code of any forest `F` recovers `F` identically. -/
@[simp, grind =] theorem parseBallotForest_forestPostOrderCode (F : List (BinaryTree Unit)) :
    parseBallotForest (forestPostOrderCode F) = F := by
  rw [parseBallotForest_def, parseForestAux_forestPostOrderCode]; simp

private lemma decomp_append_pair {α : Type*} {S : List α} (h : 2 ≤ S.length) :
    ∃ S₀ l r, S = S₀ ++ [l, r] := by
  have hrev : 2 ≤ S.reverse.length := by simpa using h
  rcases _root_.List.exists_cons_of_length_pos (by omega : 0 < S.reverse.length) with ⟨r, t, ht⟩
  have ht_pos : 0 < t.length := by
    have := congrArg _root_.List.length ht; simp only [_root_.List.length_cons] at this; omega
  rcases _root_.List.exists_cons_of_length_pos ht_pos with ⟨l, revRest, htl⟩
  subst htl; refine ⟨revRest.reverse, l, r, ?_⟩
  have := congrArg _root_.List.reverse ht; simpa [_root_.List.reverse_reverse] using this

/-- Under the stack invariant `u.count true < S.length + u.count false` on every nonempty prefix
`u <+: w`, stack parsing preserves total vertices and concatenates `w` onto
`forestPostOrderCode S`. -/
theorem forestPostOrderCode_parseForestAux (S : List (BinaryTree Unit)) (w : List Bool)
    (hbal : ∀ u : List Bool, u <+: w → u ≠ [] → u.count true < S.length + u.count false) :
    forestTotalVertices (PaperLib.BinaryTree.parseForestAux S w) =
        forestTotalVertices S + w.length ∧
      forestPostOrderCode (PaperLib.BinaryTree.parseForestAux S w) =
        forestPostOrderCode S ++ w := by
  induction w generalizing S with
  | nil => simp
  | cons b w' ih =>
    cases b
    · have hbal' : ∀ u' : List Bool, u' <+: w' → u' ≠ [] →
          u'.count true < (PaperLib.BinaryTree.parseStep S false).length + u'.count false := by
        intro u' hu' _
        have hlt := hbal (false :: u') (_root_.List.cons_prefix_cons.mpr ⟨rfl, hu'⟩) (by simp)
        simp only [_root_.List.count_cons, PaperLib.BinaryTree.parseStep_false,
          _root_.List.length_append, _root_.List.length_singleton] at hlt ⊢
        simp at hlt; omega
      rcases ih (PaperLib.BinaryTree.parseStep S false) hbal' with ⟨hlen, hcode⟩
      rw [PaperLib.BinaryTree.parseForestAux_cons, hlen, hcode]
      simp [PaperLib.BinaryTree.parseStep_false]; omega
    · have h1 := hbal [true] (_root_.List.cons_prefix_cons.mpr ⟨rfl, _root_.List.nil_prefix⟩)
        (by simp)
      simp only [_root_.List.count_singleton] at h1
      have hlen2 : 2 ≤ S.length := by simp at h1; omega
      rcases decomp_append_pair hlen2 with ⟨S₀, l, r, rfl⟩
      have hstep : PaperLib.BinaryTree.parseStep (S₀ ++ [l, r]) true = S₀ ++ [l △ r] :=
        PaperLib.BinaryTree.parseStep_append_pair S₀ l r
      have hbal' : ∀ u' : List Bool, u' <+: w' → u' ≠ [] →
          u'.count true <
            (PaperLib.BinaryTree.parseStep (S₀ ++ [l, r]) true).length + u'.count false := by
        intro u' hu' _
        have hlt := hbal (true :: u') (_root_.List.cons_prefix_cons.mpr ⟨rfl, hu'⟩) (by simp)
        rw [hstep]
        simp only [_root_.List.count_cons, _root_.List.length_append, _root_.List.length_cons,
          _root_.List.length_nil] at hlt ⊢
        simp at hlt; omega
      rcases ih (PaperLib.BinaryTree.parseStep (S₀ ++ [l, r]) true) hbal' with ⟨hlen, hcode⟩
      rw [PaperLib.BinaryTree.parseForestAux_cons, hlen, hcode, hstep]
      simp only [forestTotalVertices_append, forestTotalVertices_cons, forestTotalVertices_nil,
        PaperLib.BinaryTree.totalVertices_node, add_zero, _root_.List.length_cons,
        forestPostOrderCode_append, forestPostOrderCode_cons, forestPostOrderCode_nil,
        PaperLib.BinaryTree.postOrderCode_node, _root_.List.append_nil, _root_.List.append_assoc]
      exact ⟨by omega, by simp⟩

/-- On any strict ballot word `w`, `parseBallotForest w` has total vertices `w.length` and
post-order code `w`. -/
theorem forestPostOrderCode_parseBallotForest {w : List Bool} (hw : IsStrictBallotWord w) :
    forestTotalVertices (parseBallotForest w) = w.length ∧
      forestPostOrderCode (parseBallotForest w) = w := by
  have h := forestPostOrderCode_parseForestAux [] w (fun u hu hne ↦ by simpa using hw u hu hne)
  simpa [parseBallotForest_def] using h

/-- Canonical equivalence between ordered complete binary forests on `n` total vertices and strict
ballot words of length `n`. -/
@[expose] def forestEquivStrictBallotWord (n : ℕ) :
    { F : List (BinaryTree Unit) // forestTotalVertices F = n } ≃
      { w : List Bool // w.length = n ∧ IsStrictBallotWord w } where
  toFun := fun F ↦ ⟨forestPostOrderCode F.1,
    (length_forestPostOrderCode F.1).trans F.2, isStrictBallotWord_forestPostOrderCode F.1⟩
  invFun := fun w ↦ ⟨parseBallotForest w.1,
    (forestPostOrderCode_parseBallotForest w.2.2).1.trans w.2.1⟩
  left_inv := fun F ↦ Subtype.ext (parseBallotForest_forestPostOrderCode F.1)
  right_inv := fun w ↦ Subtype.ext (forestPostOrderCode_parseBallotForest w.2.2).2

@[simp, grind =] theorem forestEquivStrictBallotWord_apply (n : ℕ)
    (F : { F : List (BinaryTree Unit) // forestTotalVertices F = n }) :
    (forestEquivStrictBallotWord n F).1 = forestPostOrderCode F.1 := rfl

@[simp, grind =] theorem forestEquivStrictBallotWord_symm_apply (n : ℕ)
    (w : { w : List Bool // w.length = n ∧ IsStrictBallotWord w }) :
    ((forestEquivStrictBallotWord n).symm w).1 = parseBallotForest w.1 := rfl

/-- Canonical equivalence between ordered complete binary forests on `n` total vertices and
`n`-admissible pinnacle sets, sending `F` to `forestInternalLabels F`. -/
@[expose] def forestEquivAdmissiblePinnacleSet (n : ℕ) :
    { F : List (BinaryTree Unit) // forestTotalVertices F = n } ≃
      { P : Finset ℕ // PaperLib.Finset.IsAdmissiblePinnacleSet n P } :=
  (forestEquivStrictBallotWord n).trans
    (PaperLib.Finset.strictBallotWordEquivAdmissiblePinnacleSet n)

@[simp, grind =] theorem forestEquivAdmissiblePinnacleSet_apply (n : ℕ)
    (F : { F : List (BinaryTree Unit) // forestTotalVertices F = n }) :
    (forestEquivAdmissiblePinnacleSet n F).1 = forestInternalLabels F.1 := by
  change supportOne (forestPostOrderCode F.1) = forestInternalLabels F.1
  exact (forestInternalLabels_eq_supportOne F.1).symm

@[simp, grind =] theorem forestEquivAdmissiblePinnacleSet_symm_apply (n : ℕ)
    (P : { P : Finset ℕ // PaperLib.Finset.IsAdmissiblePinnacleSet n P }) :
    ((forestEquivAdmissiblePinnacleSet n).symm P).1 =
      parseBallotForest (PaperLib.Finset.pinnacleIndicator n P.1) := rfl

/-- The internal-node count of `F` equals `(forestInternalLabels F).card`. -/
theorem forestNumNodes_eq_card_forestInternalLabels (F : List (BinaryTree Unit)) :
    forestNumNodes F = (forestInternalLabels F).card := by
  rw [← count_true_forestPostOrderCode, ← card_supportOne, forestInternalLabels_eq_supportOne]

/-- The leaf count of `F` equals `forestTotalVertices F - (forestInternalLabels F).card`. -/
theorem forestNumLeaves_eq_sub_card_forestInternalLabels (F : List (BinaryTree Unit)) :
    forestNumLeaves F = forestTotalVertices F - (forestInternalLabels F).card := by
  rw [forestTotalVertices_eq_add, forestNumNodes_eq_card_forestInternalLabels]; omega

/-- The tree count of `F` equals `forestTotalVertices F - 2 * (forestInternalLabels F).card`. -/
theorem length_eq_sub_two_mul_card_forestInternalLabels (F : List (BinaryTree Unit)) :
    F.length = forestTotalVertices F - 2 * (forestInternalLabels F).card := by
  have h1 := forestTotalVertices_eq_add F
  have h2 := forestNumLeaves_eq_forestNumNodes_add_length F
  rw [forestNumNodes_eq_card_forestInternalLabels] at h1 h2; omega

/-- Exact internal-node, leaf, and tree counts for the forest corresponding to an `n`-admissible
pinnacle set `P`. -/
theorem forest_counts_of_admissiblePinnacleSet {n : ℕ} {P : Finset ℕ}
    (hP : PaperLib.Finset.IsAdmissiblePinnacleSet n P) :
    let F := parseBallotForest (PaperLib.Finset.pinnacleIndicator n P)
    forestNumNodes F = P.card ∧ forestNumLeaves F = n - P.card ∧ F.length = n - 2 * P.card := by
  intro F
  have hw := (PaperLib.Finset.isAdmissiblePinnacleSet_iff_isStrictBallotWord.mp hP).2
  have hsub := PaperLib.Finset.subset_Icc_of_isAdmissiblePinnacleSet hP
  have hparse := forestPostOrderCode_parseBallotForest hw
  have htot : forestTotalVertices F = n := by
    rw [hparse.1, PaperLib.Finset.length_pinnacleIndicator]
  have hint : forestInternalLabels F = P := by
    rw [forestInternalLabels_eq_supportOne, hparse.2, supportOne_pinnacleIndicator hsub]
  refine ⟨?_, ?_, ?_⟩
  · rw [forestNumNodes_eq_card_forestInternalLabels, hint]
  · rw [forestNumLeaves_eq_sub_card_forestInternalLabels, htot, hint]
  · rw [length_eq_sub_two_mul_card_forestInternalLabels, htot, hint]

end PaperLib.List

/-! ### Concrete benchmark and sharpness witnesses -/

namespace PaperLib.Combinatorics

section PinnacleSetForestWitnesses

open scoped _root_.BinaryTree

/-- Concrete witnesses for the `n = 7, P = {4, 6}` benchmark forest, its permutation realization
`[1, 4, 2, 6, 3, 5, 7]`, the `n = 4, P = {3, 4}` ballot-failure comparison, and the `n = 1`
(`[false]`) and `n = 0` (`[]`) base cases. -/
private theorem pinnacleSet_forest_benchmark_witnesses :
    let w7 : List Bool := [false, false, false, true, false, true, false]
    let F7 : List (BinaryTree Unit) := [.nil, (.nil △ .nil) △ .nil, .nil]
    let ω7 : Equiv.Perm (Fin 7) :=
      Equiv.swap (1 : Fin 7) 3 * Equiv.swap 3 5 * Equiv.swap 5 4 * Equiv.swap 4 2
    PaperLib.Finset.IsAdmissiblePinnacleSet 7 {4, 6} ∧
      PaperLib.Finset.pinnacleIndicator 7 {4, 6} = w7 ∧
      PaperLib.List.parseBallotForest w7 = F7 ∧
      PaperLib.List.forestPostOrderCode F7 = w7 ∧
      PaperLib.List.forestTotalVertices F7 = 7 ∧
      PaperLib.List.forestNumNodes F7 = 2 ∧
      PaperLib.List.forestNumLeaves F7 = 5 ∧
      F7.length = 3 ∧
      PaperLib.List.forestInternalLabels F7 = {4, 6} ∧
      PaperLib.Combinatorics.permOneBasedList ω7 = [1, 4, 2, 6, 3, 5, 7] ∧
      PaperLib.Equiv.Perm.pinnacleSet ω7 = {4, 6} ∧
      ¬ PaperLib.Finset.IsPinnacleBallot ({3, 4} : Finset ℕ) ∧
      ¬ PaperLib.Finset.IsAdmissiblePinnacleSet 4 {3, 4} ∧
      ¬ PaperLib.List.IsStrictBallotWord ([false, false, true, true] : List Bool) ∧
      PaperLib.Finset.IsAdmissiblePinnacleSet 1 ∅ ∧
      PaperLib.Finset.pinnacleIndicator 1 ∅ = [false] ∧
      PaperLib.List.IsStrictBallotWord ([false] : List Bool) ∧
      PaperLib.List.parseBallotForest [false] = [.nil] ∧
      PaperLib.List.forestInternalLabels ([.nil] : List (BinaryTree Unit)) = ∅ ∧
      PaperLib.Finset.IsAdmissiblePinnacleSet 0 ∅ ∧
      PaperLib.Finset.pinnacleIndicator 0 ∅ = [] ∧
      PaperLib.List.IsStrictBallotWord ([] : List Bool) ∧
      PaperLib.List.parseBallotForest [] = [] ∧
      PaperLib.List.forestInternalLabels ([] : List (BinaryTree Unit)) = ∅ := by
  intro w7 F7 ω7
  have hω7_list : PaperLib.Combinatorics.permOneBasedList ω7 = [1, 4, 2, 6, 3, 5, 7] := by decide
  have hω7_pin : PaperLib.Equiv.Perm.pinnacleSet ω7 = {4, 6} := by
    rw [PaperLib.Equiv.Perm.pinnacleSet_eq_permOneBasedList_pinnacleFinset, hω7_list]; decide
  have h7_adm : PaperLib.Finset.IsAdmissiblePinnacleSet 7 {4, 6} := ⟨ω7, hω7_pin⟩
  have h4_not_ball : ¬ PaperLib.Finset.IsPinnacleBallot ({3, 4} : Finset ℕ) := by decide
  have h4_not_adm : ¬ PaperLib.Finset.IsAdmissiblePinnacleSet 4 {3, 4} := fun h ↦
    h4_not_ball (PaperLib.Finset.isAdmissiblePinnacleSet_iff_isPinnacleBallot.mp h).2
  refine ⟨h7_adm, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, hω7_list, hω7_pin, h4_not_ball, h4_not_adm, by decide,
    PaperLib.Finset.isAdmissiblePinnacleSet_empty 1, by decide, by decide, by decide, by decide,
    PaperLib.Finset.isAdmissiblePinnacleSet_empty 0, by decide, by decide, by decide, by decide⟩

end PinnacleSetForestWitnesses

end PaperLib.Combinatorics
