module
/-
Source paper attribution (adapted work):
Authors: Abha Tripathi and S. P. Tiwari.
Title: "On categories of spaces with L-fuzzy partitions, L-fuzzy closure system spaces and
coalgebras (dialgebras)", arXiv:2212.08520 (v1), https://arxiv.org/abs/2212.08520.
Copyright (c) 2022 Abha Tripathi and S. P. Tiwari. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties of any kind
(CC BY 4.0, Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
from the source preprint; nothing herein implies endorsement by the original authors or licensors.
-/

public import Papers.arxiv_2212_08520.Defs
public import Mathlib.Topology.UnitInterval

/-!
# Spaces with $L$-Fuzzy Partitions (`arXiv:2212.08520v1`, Section 3.1)

Formalization of Section 3.1 of Abha Tripathi and S. P. Tiwari, *On categories of spaces with
$L$-fuzzy partitions, $L$-fuzzy closure system spaces and coalgebras (dialgebras)*
(`arXiv:2212.08520v1`), covering:
- Basic API for `LFuzzyPartitionSpace` (`Definition 3.1`, `\label{FP}`), the onto core-index
  function $\xi : X \to J$, and equivalence with Mathlib's `Setoid.IsPartition` on crisp cores.
- Cartesian meet products of $L$-fuzzy sets and $L$-fuzzy partition spaces (`Remark 3.1`) over
  integral complete lattices (`1 = ⊤`).
- Concrete parity $L$-fuzzy partition spaces on `ℕ`, `ℤ`, and `ℕ × ℤ` valued in `unitInterval`
  (`Example 3.1`).
-/

namespace Papers.arxiv_2212_08520

public section

open scoped Quantale

/-! ### 1. Basic API and Crisp-Core Partition Theorem (`Definition 3.1`) -/

namespace LFuzzyPartitionSpace

section Basic

variable {L : Type*} [CompleteLattice L] [One L] (P : LFuzzyPartitionSpace L)

/-- Every block `P.part j` of an $L$-fuzzy partition is a normal $L$-fuzzy set. -/
theorem isNormalFuzzySet_part (j : P.idx) : IsNormalFuzzySet (P.part j) :=
  P.normal j

/-- Distinct indices determine distinct $L$-fuzzy blocks in an $L$-fuzzy partition. -/
theorem part_injective : Function.Injective P.part := fun j₁ _ h ↦
  let ⟨x, hx⟩ := isNormalFuzzySet_iff.mp (P.normal j₁)
  (P.unique_core x).unique hx (h ▸ hx)

/-- The collection $\mathcal{P}_X = \{A_j : j \in J\} \subseteq L^X$ of partition blocks. -/
@[expose] def partSet : Set (FuzzySet.LFuzzySet L P.carrier) := Set.range P.part

/-- Definitional unfolding of `LFuzzyPartitionSpace.partSet`. -/
lemma partSet_def : P.partSet = Set.range P.part := rfl

/-- The `j`-th block `P.part j` bundled as an element of `P.partSet`. -/
@[expose] def partMem (j : P.idx) : P.partSet := ⟨P.part j, j, rfl⟩

/-- Definitional unfolding of `LFuzzyPartitionSpace.partMem`. -/
lemma partMem_def (j : P.idx) : P.partMem j = ⟨P.part j, j, rfl⟩ := rfl

@[simp] lemma coe_partMem (j : P.idx) :
    (P.partMem j : FuzzySet.LFuzzySet L P.carrier) = P.part j := rfl

/-- The canonical indexing map `P.partMem : P.idx → P.partSet` is injective. -/
theorem partMem_injective : Function.Injective P.partMem :=
  fun _ _ h ↦ P.part_injective (Subtype.ext_iff.mp h)

/-- The canonical indexing map `P.partMem : P.idx → P.partSet` is surjective. -/
theorem partMem_surjective : Function.Surjective P.partMem :=
  fun ⟨_, j, hj⟩ ↦ ⟨j, Subtype.ext hj⟩

@[simp] lemma partMem_inj {j₁ j₂ : P.idx} :
    P.partMem j₁ = P.partMem j₂ ↔ j₁ = j₂ := P.partMem_injective.eq_iff

/-- The onto core-index function $\xi : X \to J$ sending each `x : P.carrier` to the unique index
`j : P.idx` with `x ∈ fuzzyCore (P.part j)`. -/
noncomputable def indexMap (x : P.carrier) : P.idx := (P.unique_core x).choose

/-- Every point `x` belongs to the crisp core of its own indexed block `P.part (P.indexMap x)`. -/
@[simp] theorem indexMap_spec (x : P.carrier) : P.part (P.indexMap x) x = 1 :=
  mem_fuzzyCore_iff.mp (P.unique_core x).choose_spec.1

/-- Characterization of the core-index map: `P.indexMap x = j` if and only if `P.part j x = 1`. -/
@[simp] theorem indexMap_eq_iff {x : P.carrier} {j : P.idx} :
    P.indexMap x = j ↔ P.part j x = 1 :=
  ⟨fun h ↦ h ▸ P.indexMap_spec x,
    fun hj ↦ ((P.unique_core x).choose_spec.2 j (mem_fuzzyCore_iff.mpr hj)).symm⟩

/-- Membership in the crisp core of `P.part j` is equivalent to `P.indexMap x = j`. -/
@[grind =] lemma mem_fuzzyCore_part_iff {x : P.carrier} {j : P.idx} :
    x ∈ fuzzyCore (P.part j) ↔ P.indexMap x = j := by
  rw [mem_fuzzyCore_iff, indexMap_eq_iff]

/-- The core-index function `P.indexMap : P.carrier → P.idx` is surjective. -/
theorem indexMap_surjective : Function.Surjective P.indexMap := fun j ↦
  let ⟨x, hx⟩ := isNormalFuzzySet_iff.mp (P.normal j)
  ⟨x, P.indexMap_eq_iff.mpr (mem_fuzzyCore_iff.mp hx)⟩

/-- The crisp cores of the blocks of an $L$-fuzzy partition cover `P.carrier`. -/
theorem iUnion_fuzzyCore_part : (⋃ j : P.idx, fuzzyCore (P.part j)) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨P.indexMap x, by simp⟩

/-- Distinct blocks of an $L$-fuzzy partition have disjoint crisp cores. -/
theorem pairwise_disjoint_fuzzyCore_part :
    Pairwise (fun j₁ j₂ : P.idx ↦ Disjoint (fuzzyCore (P.part j₁)) (fuzzyCore (P.part j₂))) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne ((P.mem_fuzzyCore_part_iff.mp hx₁).symm.trans (P.mem_fuzzyCore_part_iff.mp hx₂))

/-- The crisp cores `{core(A_j) : j ∈ J}` of an $L$-fuzzy partition form an ordinary set
partition of `P.carrier` in the sense of `Setoid.IsPartition`. -/
theorem isPartition_range_fuzzyCore :
    Setoid.IsPartition (Set.range fun j : P.idx ↦ fuzzyCore (P.part j)) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro ⟨j, hj⟩
    dsimp only at hj
    obtain ⟨x, hx⟩ := isNormalFuzzySet_iff.mp (P.normal j)
    rw [hj] at hx
    exact hx
  · refine ⟨fuzzyCore (P.part (P.indexMap x)),
      ⟨⟨P.indexMap x, rfl⟩, P.mem_fuzzyCore_part_iff.mpr rfl⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hx⟩
    rw [P.mem_fuzzyCore_part_iff.mp hx]

end Basic

end LFuzzyPartitionSpace

/-! ### 2. Cartesian Product of $L$-Fuzzy Sets and Partition Spaces (`Remark 3.1`) -/

section ProductPartition

/-- The Cartesian meet product `A × B` of two $L$-fuzzy sets `A : FuzzySet.LFuzzySet L X` and
`B : FuzzySet.LFuzzySet L Y`, defined by `(A × B)(x, y) = A x ⊓ B y`. -/
@[expose] def prodFuzzySet {X Y L : Type*} [SemilatticeInf L]
    (A : FuzzySet.LFuzzySet L X) (B : FuzzySet.LFuzzySet L Y) : FuzzySet.LFuzzySet L (X × Y) :=
  ⟨fun p ↦ A p.1 ⊓ B p.2⟩

/-- Definitional unfolding of `prodFuzzySet`. -/
lemma prodFuzzySet_def {X Y L : Type*} [SemilatticeInf L]
    (A : FuzzySet.LFuzzySet L X) (B : FuzzySet.LFuzzySet L Y) :
    prodFuzzySet A B = ⟨fun p ↦ A p.1 ⊓ B p.2⟩ := rfl

@[simp, grind =] lemma prodFuzzySet_apply {X Y L : Type*} [SemilatticeInf L]
    (A : FuzzySet.LFuzzySet L X) (B : FuzzySet.LFuzzySet L Y) (p : X × Y) :
    prodFuzzySet A B p = A p.1 ⊓ B p.2 := rfl

/-- Over an integral complete lattice (`1 = ⊤`), the crisp core of `prodFuzzySet A B` is the
Cartesian product `fuzzyCore A ×ˢ fuzzyCore B`. -/
theorem fuzzyCore_prodFuzzySet {X Y L : Type*} [CompleteLattice L] [One L]
    [MultiplicativeLattice.IsIntegral L]
    (A : FuzzySet.LFuzzySet L X) (B : FuzzySet.LFuzzySet L Y) :
    fuzzyCore (prodFuzzySet A B) = fuzzyCore A ×ˢ fuzzyCore B := by
  ext ⟨x, y⟩
  simp only [mem_fuzzyCore_iff, prodFuzzySet_apply, Set.mem_prod,
    MultiplicativeLattice.one_eq_top, inf_eq_top_iff]

/-- The Cartesian meet product of two normal $L$-fuzzy sets over an integral complete lattice is
normal. -/
theorem IsNormalFuzzySet.prodFuzzySet {X Y L : Type*} [CompleteLattice L] [One L]
    [MultiplicativeLattice.IsIntegral L]
    {A : FuzzySet.LFuzzySet L X} {B : FuzzySet.LFuzzySet L Y}
    (hA : IsNormalFuzzySet A) (hB : IsNormalFuzzySet B) :
    IsNormalFuzzySet (prodFuzzySet A B) := by
  rw [isNormalFuzzySet_iff, fuzzyCore_prodFuzzySet]
  exact (isNormalFuzzySet_iff.mp hA).prod (isNormalFuzzySet_iff.mp hB)

/-- Cartesian product of two spaces with $L$-fuzzy partitions over an integral complete lattice,
with carrier `P.carrier × Q.carrier`, index set `P.idx × Q.idx`, and blocks
`prodFuzzySet (P.part jk.1) (Q.part jk.2)`. -/
@[expose] def LFuzzyPartitionSpace.prod.{u, v} {L : Type u} [CompleteLattice L] [One L]
    [MultiplicativeLattice.IsIntegral L]
    (P Q : LFuzzyPartitionSpace.{u, v} L) : LFuzzyPartitionSpace.{u, v} L where
  carrier := P.carrier × Q.carrier
  idx := P.idx × Q.idx
  part jk := prodFuzzySet (P.part jk.1) (Q.part jk.2)
  normal jk := (P.normal jk.1).prodFuzzySet (Q.normal jk.2)
  unique_core xy :=
    ⟨(P.indexMap xy.1, Q.indexMap xy.2),
      by
        dsimp only
        rw [mem_fuzzyCore_iff, prodFuzzySet_apply, P.indexMap_spec, Q.indexMap_spec, inf_idem],
      fun ⟨j, k⟩ hjk ↦ by
        dsimp only at hjk
        rw [fuzzyCore_prodFuzzySet, Set.mem_prod, P.mem_fuzzyCore_part_iff,
          Q.mem_fuzzyCore_part_iff] at hjk
        exact Prod.ext hjk.1.symm hjk.2.symm⟩

namespace LFuzzyPartitionSpace

variable {L : Type*} [CompleteLattice L] [One L] [MultiplicativeLattice.IsIntegral L]
  (P Q : LFuzzyPartitionSpace L)

@[simp] lemma prod_carrier : (P.prod Q).carrier = (P.carrier × Q.carrier) := rfl
@[simp] lemma prod_idx : (P.prod Q).idx = (P.idx × Q.idx) := rfl

@[simp, grind =] lemma prod_part (jk : P.idx × Q.idx) :
    (P.prod Q).part jk = prodFuzzySet (P.part jk.1) (Q.part jk.2) := rfl

@[simp, grind =] theorem indexMap_prod (xy : P.carrier × Q.carrier) :
    (P.prod Q).indexMap xy = (P.indexMap xy.1, Q.indexMap xy.2) :=
  ((P.prod Q).indexMap_eq_iff (x := xy) (j := (P.indexMap xy.1, Q.indexMap xy.2))).mpr (by
    rw [prod_part, prodFuzzySet_apply, P.indexMap_spec, Q.indexMap_spec, inf_idem])

end LFuzzyPartitionSpace

end ProductPartition

/-! ### 3. Parity $L$-Fuzzy Partition Spaces on `ℕ`, `ℤ`, and `ℕ × ℤ` (`Example 3.1`) -/

section ExampleParityPartitions

private lemma twoFifths_ne_one : (⟨2 / 5, by norm_num, by norm_num⟩ : unitInterval) ≠ 1 :=
  fun h ↦ by have hv := congr_arg Subtype.val h; norm_num at hv

private lemma oneFifth_ne_one : (⟨1 / 5, by norm_num, by norm_num⟩ : unitInterval) ≠ 1 :=
  fun h ↦ by have hv := congr_arg Subtype.val h; norm_num at hv

private lemma parity_unique {p : Prop} [Decidable p] {a b : unitInterval} (ha : a ≠ 1)
    (hb : b ≠ 1) :
    ∃! j : Fin 2, (if j = 0 then (if p then 1 else a) else (if p then b else 1)) = 1 := by
  by_cases hp : p
  · refine ⟨0, by simp [hp], fun j hj ↦ ?_⟩
    fin_cases j <;> [rfl; exact False.elim (hb (by simpa [hp] using hj))]
  · refine ⟨1, by simp [hp], fun j hj ↦ ?_⟩
    fin_cases j <;> [exact False.elim (ha (by simpa [hp] using hj)); rfl]

/-- Two-block `unitInterval`-fuzzy parity partition of `ℕ` with off-core values `2/5` (`0.4`) and
`1/5` (`0.2`). -/
@[expose] noncomputable def natParityPartition : LFuzzyPartitionSpace unitInterval where
  carrier := ℕ
  idx := Fin 2
  part j := ⟨fun n ↦ if j = 0 then (if Even n then 1 else ⟨2 / 5, by norm_num, by norm_num⟩)
    else (if Even n then ⟨1 / 5, by norm_num, by norm_num⟩ else 1)⟩
  normal j := by
    fin_cases j
    · exact isNormalFuzzySet_iff.mpr ⟨0, by simp⟩
    · exact isNormalFuzzySet_iff.mpr ⟨1, by simp⟩
  unique_core n := by
    simpa [mem_fuzzyCore_iff] using
      (parity_unique (p := Even n) twoFifths_ne_one oneFifth_ne_one)

/-- Two-block `unitInterval`-fuzzy parity partition of `ℤ` with off-core value `2/5` (`0.4`). -/
@[expose] noncomputable def intParityPartition : LFuzzyPartitionSpace unitInterval where
  carrier := ℤ
  idx := Fin 2
  part j := ⟨fun m ↦ if j = 0 then (if Even m then 1 else ⟨2 / 5, by norm_num, by norm_num⟩)
    else (if Even m then ⟨2 / 5, by norm_num, by norm_num⟩ else 1)⟩
  normal j := by
    fin_cases j
    · exact isNormalFuzzySet_iff.mpr ⟨0, by simp⟩
    · exact isNormalFuzzySet_iff.mpr ⟨1, by simp⟩
  unique_core m := by
    simpa [mem_fuzzyCore_iff] using
      (parity_unique (p := Even m) twoFifths_ne_one twoFifths_ne_one)

private lemma fuzzyCore_natParity_zero :
    fuzzyCore (natParityPartition.part (0 : Fin 2)) = {n : ℕ | Even n} := by
  dsimp [natParityPartition]; ext n; rw [mem_fuzzyCore_iff]
  by_cases hn : Even n <;> simp [hn, twoFifths_ne_one]

private lemma fuzzyCore_natParity_one :
    fuzzyCore (natParityPartition.part (1 : Fin 2)) = {n : ℕ | Odd n} := by
  dsimp [natParityPartition]; ext n; rw [mem_fuzzyCore_iff]
  by_cases hn : Even n
  · simp only [↓reduceIte, hn, Set.mem_ofPred_eq, Nat.not_odd_iff_even.mpr hn, iff_false]
    exact oneFifth_ne_one
  · simp [hn, Nat.not_even_iff_odd.mp hn]

private lemma fuzzyCore_intParity_zero :
    fuzzyCore (intParityPartition.part (0 : Fin 2)) = {m : ℤ | Even m} := by
  dsimp [intParityPartition]; ext m; rw [mem_fuzzyCore_iff]
  by_cases hm : Even m <;> simp [hm, twoFifths_ne_one]

private lemma fuzzyCore_intParity_one :
    fuzzyCore (intParityPartition.part (1 : Fin 2)) = {m : ℤ | Odd m} := by
  dsimp [intParityPartition]; ext m; rw [mem_fuzzyCore_iff]
  by_cases hm : Even m
  · simp [hm, Int.not_odd_iff_even.mpr hm, twoFifths_ne_one]
  · simp [hm, Int.not_even_iff_odd.mp hm]

private lemma fuzzyCore_natIntParity_eq (j k : Fin 2) {P₁ : ℕ → Prop} {P₂ : ℤ → Prop}
    (h₁ : fuzzyCore (natParityPartition.part j) = {n : ℕ | P₁ n})
    (h₂ : fuzzyCore (intParityPartition.part k) = {m : ℤ | P₂ m}) :
    let _ : MultiplicativeLattice.IsIntegral unitInterval := ⟨rfl⟩
    fuzzyCore ((natParityPartition.prod intParityPartition).part (j, k)) =
      {p : ℕ × ℤ | P₁ p.1 ∧ P₂ p.2} := by
  intro _
  change fuzzyCore (prodFuzzySet (natParityPartition.part j) (intParityPartition.part k)) = _
  rw [fuzzyCore_prodFuzzySet, h₁, h₂]
  rfl

/-- Crisp core of the `(0, 0)` block of `natParityPartition.prod intParityPartition`. -/
theorem fuzzyCore_natIntParityPartition_zero_zero :
    let _ : MultiplicativeLattice.IsIntegral unitInterval := ⟨rfl⟩
    fuzzyCore ((natParityPartition.prod intParityPartition).part ((0 : Fin 2), (0 : Fin 2))) =
      {p : ℕ × ℤ | Even p.1 ∧ Even p.2} :=
  fuzzyCore_natIntParity_eq 0 0 fuzzyCore_natParity_zero fuzzyCore_intParity_zero

/-- Crisp core of the `(0, 1)` block of `natParityPartition.prod intParityPartition`. -/
theorem fuzzyCore_natIntParityPartition_zero_one :
    let _ : MultiplicativeLattice.IsIntegral unitInterval := ⟨rfl⟩
    fuzzyCore ((natParityPartition.prod intParityPartition).part ((0 : Fin 2), (1 : Fin 2))) =
      {p : ℕ × ℤ | Even p.1 ∧ Odd p.2} :=
  fuzzyCore_natIntParity_eq 0 1 fuzzyCore_natParity_zero fuzzyCore_intParity_one

/-- Crisp core of the `(1, 0)` block of `natParityPartition.prod intParityPartition`. -/
theorem fuzzyCore_natIntParityPartition_one_zero :
    let _ : MultiplicativeLattice.IsIntegral unitInterval := ⟨rfl⟩
    fuzzyCore ((natParityPartition.prod intParityPartition).part ((1 : Fin 2), (0 : Fin 2))) =
      {p : ℕ × ℤ | Odd p.1 ∧ Even p.2} :=
  fuzzyCore_natIntParity_eq 1 0 fuzzyCore_natParity_one fuzzyCore_intParity_zero

/-- Crisp core of the `(1, 1)` block of `natParityPartition.prod intParityPartition`. -/
theorem fuzzyCore_natIntParityPartition_one_one :
    let _ : MultiplicativeLattice.IsIntegral unitInterval := ⟨rfl⟩
    fuzzyCore ((natParityPartition.prod intParityPartition).part ((1 : Fin 2), (1 : Fin 2))) =
      {p : ℕ × ℤ | Odd p.1 ∧ Odd p.2} :=
  fuzzyCore_natIntParity_eq 1 1 fuzzyCore_natParity_one fuzzyCore_intParity_one

/-- The crisp cores of the product parity partition of `ℕ × ℤ` form a `Setoid.IsPartition`. -/
theorem isPartition_natIntParityPartition :
    let _ : MultiplicativeLattice.IsIntegral unitInterval := ⟨rfl⟩
    Setoid.IsPartition
      (Set.range fun jk ↦ fuzzyCore ((natParityPartition.prod intParityPartition).part jk)) := by
  intro _
  exact (natParityPartition.prod intParityPartition).isPartition_range_fuzzyCore

end ExampleParityPartitions

end

end Papers.arxiv_2212_08520
