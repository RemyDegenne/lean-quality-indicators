module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Yu. Uteshev and Elizaveta A. Semenova,
   "Length of a Full Steiner Tree as a Function of Terminal Coordinates", arXiv:2102.03303 (v1),
   https://arxiv.org/abs/2102.03303 (2021). Original paper copyright (c) 2021 Alexei Yu. Uteshev
   and Elizaveta A. Semenova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_03303.PlanarFoundations
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.LabeledTree.Cayley

/-!
# Full Steiner Trees, Terminal Directions, and Melzak Cherry Reduction

This module formalizes planar full Steiner trees on `Fin n ⊕ ι` and develops the structural
combinatorics, angular $6$th-root spacing, and Melzak–Ptolemy cherry reduction needed for the
length theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Full Steiner tree predicate and cardinality**: `IsFullSteinerTree` on
   `T : SimpleGraph (Fin n ⊕ ι)` with `pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)`, together
   with `Fintype.card ι = n - 2` and `2 ≤ n` via `SimpleGraph.IsTree.sum_ncard_neighborSet_sub_one`.
2. **Euclidean tree length**: `steinerTreeLength` over `T.edgeFinset`, nonnegativity, and the
   double-counting vertex-neighborhood sum identity.
3. **Edge unit vectors, Steiner balance, and $6$th-root walk spacing**: `edgeUnitDir`,
   `terminalNeighbor`, `terminalDir`, the zero-sum force-balance and cube-root rotation properties
   at each Steiner vertex, walk-induction $6$th-root spacing of clockwise angles, and the relative
   $6$th-root assignment `terminalRootIdx` / `terminalRoot`.
4. **Steiner cherry existence and Melzak reduction**: existence of a two-terminal Steiner cherry
   for `4 ≤ n`, the orientation-selected auxiliary vertex `melzakAuxPoint` via `torricelliAuxPoint`
   and Ptolemy's identity `dist_torricelliAuxPoint_eq_add_dist`, and the length- and root-preserving
   `(n - 1)`-terminal reduced full Steiner tree.

## Source correspondence

* Section 1: full Steiner tree definition (`n` degree-`1` terminals, `n - 2` degree-`3` Steiner
  points meeting at `2π / 3`).
* Section 3 (`\label{direction}`, `\label{QalterN}`, `scheme1`, `scheme2`): `terminalDir`,
  $6$th-root spacing along tree walks, cherry existence, `melzakAuxPoint`, and the
  `(n - 1)`-terminal Melzak reduction.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace
open EuclideanGeometry SimpleGraph

namespace Papers.arxiv_2102_03303

/-! ### Section 1: Full Steiner Trees and Steiner Vertex Cardinality -/

/-- A planar graph `T` on `n` terminals (`Sum.inl j`) and Steiner vertices (`Sum.inr s`) equipped
with planar positions `pos` is a **full Steiner tree** when `T` is a tree, every terminal has
degree `1`, every Steiner vertex has degree `3`, adjacent vertices have distinct positions, and
distinct edges meeting at any Steiner vertex form an angle of `2π / 3`. -/
def IsFullSteinerTree {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  T.IsTree ∧ (∀ j : Fin n, (T.neighborSet (Sum.inl j)).ncard = 1) ∧
    (∀ s : ι, (T.neighborSet (Sum.inr s)).ncard = 3) ∧
    (∀ ⦃u v : Fin n ⊕ ι⦄, T.Adj u v → pos u ≠ pos v) ∧
    (∀ (s : ι) ⦃u v : Fin n ⊕ ι⦄, T.Adj (Sum.inr s) u → T.Adj (Sum.inr s) v → u ≠ v →
      ∠ (pos u) (pos (Sum.inr s)) (pos v) = 2 * Real.pi / 3)

/-- Definitional characterization of `IsFullSteinerTree`. -/
theorem isFullSteinerTree_def {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) :
    IsFullSteinerTree T pos ↔
      T.IsTree ∧ (∀ j : Fin n, (T.neighborSet (Sum.inl j)).ncard = 1) ∧
        (∀ s : ι, (T.neighborSet (Sum.inr s)).ncard = 3) ∧
        (∀ ⦃u v : Fin n ⊕ ι⦄, T.Adj u v → pos u ≠ pos v) ∧
        (∀ (s : ι) ⦃u v : Fin n ⊕ ι⦄, T.Adj (Sum.inr s) u → T.Adj (Sum.inr s) v → u ≠ v →
          ∠ (pos u) (pos (Sum.inr s)) (pos v) = 2 * Real.pi / 3) := Iff.rfl

@[simp, grind =] theorem isFullSteinerTree_iff {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) :
    IsFullSteinerTree T pos ↔
      T.IsTree ∧ (∀ j : Fin n, (T.neighborSet (Sum.inl j)).ncard = 1) ∧
        (∀ s : ι, (T.neighborSet (Sum.inr s)).ncard = 3) ∧
        (∀ ⦃u v : Fin n ⊕ ι⦄, T.Adj u v → pos u ≠ pos v) ∧
        (∀ (s : ι) ⦃u v : Fin n ⊕ ι⦄, T.Adj (Sum.inr s) u → T.Adj (Sum.inr s) v → u ≠ v →
          ∠ (pos u) (pos (Sum.inr s)) (pos v) = 2 * Real.pi / 3) := Iff.rfl

namespace IsFullSteinerTree

section Basic
variable {n : ℕ} {ι : Type*}
  {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
/-- Underlying combinatorial tree of a full Steiner tree. -/
theorem isTree (h : IsFullSteinerTree T pos) : T.IsTree := h.1
/-- Every terminal vertex in a full Steiner tree has neighborhood cardinality `1`. -/
theorem terminal_deg (h : IsFullSteinerTree T pos) (j : Fin n) :
    (T.neighborSet (Sum.inl j)).ncard = 1 := h.2.1 j
/-- Every Steiner vertex in a full Steiner tree has neighborhood cardinality `3`. -/
theorem steiner_deg (h : IsFullSteinerTree T pos) (s : ι) :
    (T.neighborSet (Sum.inr s)).ncard = 3 := h.2.2.1 s
/-- Adjacent vertices in a full Steiner tree have distinct planar positions. -/
theorem pos_ne (h : IsFullSteinerTree T pos) {u v : Fin n ⊕ ι} (hadj : T.Adj u v) :
    pos u ≠ pos v := h.2.2.2.1 hadj
/-- Distinct edges meeting at a Steiner vertex in a full Steiner tree form an angle `2π / 3`. -/
theorem steiner_angle (h : IsFullSteinerTree T pos) (s : ι) {u v : Fin n ⊕ ι}
    (hu : T.Adj (Sum.inr s) u) (hv : T.Adj (Sum.inr s) v) (huv : u ≠ v) :
    ∠ (pos u) (pos (Sum.inr s)) (pos v) = 2 * Real.pi / 3 := h.2.2.2.2 s hu hv huv
/-- Every full Steiner tree has a nontrivial vertex type. -/
theorem nontrivial (h : IsFullSteinerTree T pos) : Nontrivial (Fin n ⊕ ι) := by
  obtain ⟨v⟩ := h.isTree.connected.nonempty
  by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
  have hempty : T.neighborSet v = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hw.ne (Subsingleton.elim v w)
  cases v with
  | inl j => have := h.terminal_deg j; rw [hempty, Set.ncard_empty] at this; omega
  | inr s => have := h.steiner_deg s; rw [hempty, Set.ncard_empty] at this; omega
end Basic

/-- A full Steiner tree has `Fintype.card ι = n - 2` Steiner vertices. -/
theorem card_steiner_eq {n : ℕ} {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (h : IsFullSteinerTree T pos) : Fintype.card ι = n - 2 := by
  have _ : Nontrivial (Fin n ⊕ ι) := h.nontrivial
  have hsum := h.isTree.sum_ncard_neighborSet_sub_one
  rw [Fintype.sum_sum_type, Fintype.card_sum, Fintype.card_fin] at hsum
  have hterm : ∑ j : Fin n, ((T.neighborSet (Sum.inl j)).ncard - 1) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [h.terminal_deg j]; rfl
  have hstein : ∑ s : ι, ((T.neighborSet (Sum.inr s)).ncard - 1) = 2 * Fintype.card ι := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ 2) fun s _ ↦ by rw [h.steiner_deg s]]; simp [mul_comm]
  have hlt := Fintype.one_lt_card (α := Fin n ⊕ ι)
  simp only [Fintype.card_sum, Fintype.card_fin] at hlt
  rw [hterm, zero_add, hstein] at hsum; omega

section FiniteSteiner
variable {n : ℕ} {ι : Type*} [Finite ι]
  {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
/-- Every full Steiner tree has at least `2` terminals. -/
theorem two_le_terminals (h : IsFullSteinerTree T pos) : 2 ≤ n := by
  let _ := Fintype.ofFinite ι; have _ : Nontrivial (Fin n ⊕ ι) := h.nontrivial
  have hlt := Fintype.one_lt_card (α := Fin n ⊕ ι)
  simp only [Fintype.card_sum, Fintype.card_fin] at hlt; have := h.card_steiner_eq; omega
/-- If a full Steiner tree has at least one Steiner vertex, then `3 ≤ n`. -/
theorem three_le_terminals_of_nonempty (h : IsFullSteinerTree T pos) (_ : Nonempty ι) : 3 ≤ n := by
  let _ := Fintype.ofFinite ι; have := Fintype.card_pos (α := ι); have := h.card_steiner_eq; omega
/-- If a full Steiner tree has `3 ≤ n` terminals, then its Steiner vertex type is nonempty. -/
theorem nonempty_steiner_of_three_le (h : IsFullSteinerTree T pos) (hn : 3 ≤ n) : Nonempty ι := by
  let _ := Fintype.ofFinite ι; exact Fintype.card_pos_iff.mp (by rw [h.card_steiner_eq]; omega)
end FiniteSteiner

end IsFullSteinerTree

/-! ### Section 2: Euclidean Steiner Tree Length -/

/-- Total Euclidean length of a planar graph `T` with vertex positions `pos`, summed over all
undirected edges in `T.edgeFinset`. -/
noncomputable def steinerTreeLength {n : ℕ} {ι : Type*} [Fintype ι]
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let _ := Classical.decEq (Fin n ⊕ ι); let _ := Classical.decRel T.Adj
  ∑ e ∈ T.edgeFinset, Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v), fun _ _ ↦ dist_comm _ _⟩ e

/-- Explicit summation formula for `steinerTreeLength` for any `Fintype T.edgeSet` instance. -/
theorem steinerTreeLength_def {n : ℕ} {ι : Type*} [Fintype ι]
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2))
    [Fintype T.edgeSet] :
    steinerTreeLength T pos = ∑ e ∈ T.edgeFinset,
      Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v), fun _ _ ↦ dist_comm _ _⟩ e := by
  classical
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- `steinerTreeLength` is nonnegative. -/
theorem steinerTreeLength_nonneg {n : ℕ} {ι : Type*} [Fintype ι]
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ steinerTreeLength T pos := by
  classical
  rw [steinerTreeLength_def]
  exact Finset.sum_nonneg fun e _ ↦
    Sym2.ind (fun (u v : Fin n ⊕ ι) ↦ (dist_nonneg : 0 ≤ dist (pos u) (pos v))) e

/-- Double-counting formula: twice `steinerTreeLength T pos` equals the sum over all vertices `u`
and neighbors `v ∈ T.neighborFinset u` of `dist (pos u) (pos v)`. -/
theorem two_mul_steinerTreeLength_eq_sum_neighborFinset {n : ℕ} {ι : Type*} [Fintype ι]
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2))
    [∀ u, Fintype (T.neighborSet u)] :
    2 * steinerTreeLength T pos =
      ∑ u : Fin n ⊕ ι, ∑ v ∈ T.neighborFinset u, dist (pos u) (pos v) := by
  classical
  rw [steinerTreeLength_def]
  have hdart : ∑ d : T.Dart, dist (pos d.fst) (pos d.snd) =
      ∑ u : Fin n ⊕ ι, ∑ v ∈ T.neighborFinset u, dist (pos u) (pos v) := by
    let eDart : T.Dart ≃ Σ u : Fin n ⊕ ι, T.neighborFinset u :=
      ⟨fun d ↦ ⟨d.fst, ⟨d.snd, (T.mem_neighborFinset _ _).mpr d.adj⟩⟩,
       fun ⟨u, v, hv⟩ ↦ ⟨(u, v), (T.mem_neighborFinset _ _).mp hv⟩,
       fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    rw [Fintype.sum_equiv eDart (fun d : T.Dart ↦ dist (pos d.fst) (pos d.snd))
      (fun p ↦ dist (pos p.1) (pos p.2.1)) fun _ ↦ rfl, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun u _ ↦
      Finset.sum_coe_sort (T.neighborFinset u) (fun v ↦ dist (pos u) (pos v))
  rw [← hdart, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T.edgeFinset)
    (g := Dart.edge) (fun d _ ↦ T.mem_edgeFinset.mpr d.edge_mem) _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he_set : e ∈ T.edgeSet := T.mem_edgeFinset.mp he
  induction e using Sym2.ind with | _ u v =>
    let d₀ : T.Dart := ⟨(u, v), he_set⟩
    have hfilt : (Finset.univ.filter fun d : T.Dart ↦ d.edge = s(u, v)) = {d₀, d₀.symm} :=
      d₀.edge_fiber
    rw [hfilt, Finset.sum_pair d₀.symm_ne.symm]
    change 2 * dist (pos u) (pos v) = dist (pos u) (pos v) + dist (pos v) (pos u)
    rw [_root_.dist_comm (pos v) (pos u), two_mul]

/-! ### Section 3: Edge Unit Vectors, Steiner Balance, and 6th-Root Walk Spacing -/

/-- Unit direction vector from `pos u` to `pos v` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def edgeUnitDir {V : Type*} (pos : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    EuclideanSpace ℝ (Fin 2) := (1 / dist (pos u) (pos v)) • (pos v - pos u)

/-- Unapplied definitional unfolding of `edgeUnitDir`. -/
theorem edgeUnitDir_def {V : Type*} (pos : V → EuclideanSpace ℝ (Fin 2)) :
    edgeUnitDir pos = fun u v ↦ (1 / dist (pos u) (pos v)) • (pos v - pos u) := (rfl)

@[simp, grind =] theorem edgeUnitDir_apply {V : Type*} (pos : V → EuclideanSpace ℝ (Fin 2))
    (u v : V) : edgeUnitDir pos u v = (1 / dist (pos u) (pos v)) • (pos v - pos u) := (rfl)

/-- `edgeUnitDir pos u v` has norm `1` whenever `pos u ≠ pos v`. -/
theorem norm_edgeUnitDir {V : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)} {u v : V}
    (huv : pos u ≠ pos v) : ‖edgeUnitDir pos u v‖ = 1 := by
  have hd : 0 < dist (pos u) (pos v) := dist_pos.mpr huv
  rw [edgeUnitDir_apply, norm_smul, Real.norm_of_nonneg (by positivity), one_div,
    ← dist_eq_norm' (pos u) (pos v), inv_mul_cancel₀ hd.ne']

/-- `edgeUnitDir pos u v` is nonzero whenever `pos u ≠ pos v`. -/
theorem edgeUnitDir_ne_zero {V : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)} {u v : V}
    (huv : pos u ≠ pos v) : edgeUnitDir pos u v ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_edgeUnitDir huv]; exact one_ne_zero)

/-- Reversing endpoints negates `edgeUnitDir`. -/
theorem edgeUnitDir_symm {V : Type*} (pos : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    edgeUnitDir pos v u = -edgeUnitDir pos u v := by
  rw [edgeUnitDir_apply, edgeUnitDir_apply, _root_.dist_comm (pos v) (pos u),
    ← neg_sub (pos v) (pos u), smul_neg]

/-- Displacement `pos v - pos u` equals `dist (pos u) (pos v) • edgeUnitDir pos u v`. -/
theorem pos_sub_eq_dist_smul_edgeUnitDir {V : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)}
    {u v : V} (huv : pos u ≠ pos v) :
    pos v - pos u = dist (pos u) (pos v) • edgeUnitDir pos u v := by
  rw [edgeUnitDir_apply, smul_smul, one_div, mul_inv_cancel₀ (dist_ne_zero.mpr huv), one_smul]

/-- The unoriented angle between `edgeUnitDir pos b a` and `edgeUnitDir pos b c` equals
`∠ (pos a) (pos b) (pos c)` whenever `pos a ≠ pos b` and `pos c ≠ pos b`. -/
theorem angle_edgeUnitDir {V : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)} {a b c : V}
    (hab : pos b ≠ pos a) (hbc : pos b ≠ pos c) :
    InnerProductGeometry.angle (edgeUnitDir pos b a) (edgeUnitDir pos b c) =
      ∠ (pos a) (pos b) (pos c) := by
  rw [edgeUnitDir_apply, edgeUnitDir_apply,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (one_div_pos.mpr (dist_pos.mpr hab)),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (one_div_pos.mpr (dist_pos.mpr hbc))]; rfl

/-- Unique neighbor of a terminal vertex `Sum.inl j` in `T` (defaulting to `Sum.inl j` when
isolated). -/
noncomputable def terminalNeighbor {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (j : Fin n) : Fin n ⊕ ι :=
  let _ := Classical.propDecidable
  if h : ∃ v, T.Adj (Sum.inl j) v then h.choose else Sum.inl j

/-- In a full Steiner tree, `terminalNeighbor T j` equals any neighbor `v` of `Sum.inl j`. -/
theorem terminalNeighbor_eq_of_adj {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) {j : Fin n} {v : Fin n ⊕ ι} (hv : T.Adj (Sum.inl j) v) :
    terminalNeighbor T j = v := by
  classical
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp (hT.terminal_deg j)
  have hmem_v : v ∈ T.neighborSet (Sum.inl j) := hv
  rw [hu, Set.mem_singleton_iff] at hmem_v
  dsimp only [terminalNeighbor]; split_ifs with h
  · have hc : h.choose ∈ T.neighborSet (Sum.inl j) := h.choose_spec
    rw [hu, Set.mem_singleton_iff] at hc; exact hc.trans hmem_v.symm
  · exact (h ⟨v, hv⟩).elim

/-- In a full Steiner tree, `Sum.inl j` is adjacent to `terminalNeighbor T j`. -/
theorem adj_terminalNeighbor {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j : Fin n) : T.Adj (Sum.inl j) (terminalNeighbor T j) := by
  classical
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp (hT.terminal_deg j)
  have hadj : T.Adj (Sum.inl j) u := by rw [← mem_neighborSet, hu]; exact Set.mem_singleton u
  rwa [terminalNeighbor_eq_of_adj hT hadj]

/-- In a full Steiner tree, the neighbor set of terminal `Sum.inl j` is `{terminalNeighbor T j}`. -/
theorem neighborSet_terminal_eq_singleton {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j : Fin n) :
    T.neighborSet (Sum.inl j) = {terminalNeighbor T j} := by
  ext v; rw [mem_neighborSet, Set.mem_singleton_iff]
  exact ⟨fun hv ↦ (terminalNeighbor_eq_of_adj hT hv).symm, fun hv ↦ hv ▸ adj_terminalNeighbor hT j⟩

/-- In a full Steiner tree, `v` is adjacent to `Sum.inl j` iff `v = terminalNeighbor T j`. -/
theorem terminalNeighbor_eq_iff {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j : Fin n) (v : Fin n ⊕ ι) :
    T.Adj (Sum.inl j) v ↔ v = terminalNeighbor T j := by
  rw [← mem_neighborSet, neighborSet_terminal_eq_singleton hT j, Set.mem_singleton_iff]

/-- When `3 ≤ n`, the unique neighbor of any terminal `Sum.inl j` is a Steiner vertex. -/
theorem terminalNeighbor_mem_inr {n : ℕ} {ι : Type*} [Finite ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (hn : 3 ≤ n) (j : Fin n) :
    ∃ s : ι, terminalNeighbor T j = Sum.inr s := by
  let _ := Fintype.ofFinite ι
  cases h : terminalNeighbor T j with
  | inr s => exact ⟨s, rfl⟩
  | inl k =>
    have hcard_V : 3 ≤ Nat.card (Fin n ⊕ ι) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]; omega
    have := hT.isTree.two_le_ncard_neighborSet_of_ncard_neighborSet_eq_one hcard_V
      (hT.terminal_deg j) (h ▸ adj_terminalNeighbor hT j)
    have := hT.terminal_deg k; omega

/-- Outward unit direction of terminal `j`: the unit vector pointing from `terminalNeighbor T j`
to `Sum.inl j`. -/
noncomputable def terminalDir {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j : Fin n) :
    EuclideanSpace ℝ (Fin 2) := edgeUnitDir pos (terminalNeighbor T j) (Sum.inl j)

/-- Unapplied definitional unfolding of `terminalDir`. -/
theorem terminalDir_def {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) :
    terminalDir T pos = fun j ↦ edgeUnitDir pos (terminalNeighbor T j) (Sum.inl j) := (rfl)

@[simp, grind =] theorem terminalDir_apply {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j : Fin n) :
    terminalDir T pos j = edgeUnitDir pos (terminalNeighbor T j) (Sum.inl j) := (rfl)

/-- Every terminal direction in a full Steiner tree has norm `1`. -/
theorem norm_terminalDir {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j : Fin n) : ‖terminalDir T pos j‖ = 1 :=
  norm_edgeUnitDir (hT.pos_ne (adj_terminalNeighbor hT j).symm)

/-- Every terminal direction in a full Steiner tree is nonzero. -/
theorem terminalDir_ne_zero {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j : Fin n) : terminalDir T pos j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_terminalDir hT j]; exact one_ne_zero)

/-- Any three unit vectors with pairwise unoriented angles `2π / 3` sum to `0`. -/
theorem sum_eq_zero_of_norm_eq_one_of_angle {u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1)
    (h₁₂ : InnerProductGeometry.angle u₁ u₂ = 2 * Real.pi / 3)
    (h₂₃ : InnerProductGeometry.angle u₂ u₃ = 2 * Real.pi / 3)
    (h₃₁ : InnerProductGeometry.angle u₃ u₁ = 2 * Real.pi / 3) : u₁ + u₂ + u₃ = 0 := by
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hi₁₂ : ⟪u₁, u₂⟫ = -(1 / 2 : ℝ) := by
    rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu₁ hu₂, h₁₂, hcos]
  have hi₂₃ : ⟪u₂, u₃⟫ = -(1 / 2 : ℝ) := by
    rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu₂ hu₃, h₂₃, hcos]
  have hi₃₁ : ⟪u₃, u₁⟫ = -(1 / 2 : ℝ) := by
    rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu₃ hu₁, h₃₁, hcos]
  have hsq : ‖u₁ + u₂ + u₃‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, hu₁, hu₂, hu₃, hi₁₂,
      hi₂₃, hi₃₁, real_inner_comm u₁ u₂, real_inner_comm u₂ u₃, real_inner_comm u₃ u₁]; norm_num
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Force-balance at a Steiner vertex `s`: if `u, v, w` are three distinct neighbors of `Sum.inr s`,
the three outward unit edge vectors sum to `0`. -/
theorem steiner_neighbor_edgeUnitDir_sum_eq_zero {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (s : ι) {u v w : Fin n ⊕ ι}
    (hu : T.Adj (Sum.inr s) u) (hv : T.Adj (Sum.inr s) v) (hw : T.Adj (Sum.inr s) w)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    edgeUnitDir pos (Sum.inr s) u + edgeUnitDir pos (Sum.inr s) v +
      edgeUnitDir pos (Sum.inr s) w = 0 :=
  sum_eq_zero_of_norm_eq_one_of_angle
    (norm_edgeUnitDir (hT.pos_ne hu)) (norm_edgeUnitDir (hT.pos_ne hv))
    (norm_edgeUnitDir (hT.pos_ne hw))
    ((angle_edgeUnitDir (hT.pos_ne hu) (hT.pos_ne hv)).trans (hT.steiner_angle s hu hv huv))
    ((angle_edgeUnitDir (hT.pos_ne hv) (hT.pos_ne hw)).trans (hT.steiner_angle s hv hw hvw))
    ((angle_edgeUnitDir (hT.pos_ne hw) (hT.pos_ne hu)).trans (hT.steiner_angle s hw hu hwu))

/-- Two unit planar vectors meeting at unoriented angle `2π / 3` have clockwise oriented angle
either `2π / 3` (`υ₂`) or `4π / 3` (`υ₄`). -/
theorem clockwiseAngle_eq_two_pi_div_three_or_four_pi_div_three_of_angle
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hang : InnerProductGeometry.angle u v = 2 * Real.pi / 3) :
    clockwiseAngle u v = ((((2 : ℕ) : ℝ) * Real.pi / 3 : ℝ) : Real.Angle) ∨
      clockwiseAngle u v = ((((4 : ℕ) : ℝ) * Real.pi / 3 : ℝ) : Real.Angle) := by
  let _ := Complex.finrank_real_complex_fact
  have hzu : planarToComplex u ≠ 0 :=
    planarToComplex.map_ne_zero_iff.mpr (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))
  have hzv : planarToComplex v ≠ 0 :=
    planarToComplex.map_ne_zero_iff.mpr (norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero))
  have hvu : InnerProductGeometry.angle (planarToComplex v) (planarToComplex u) =
      2 * Real.pi / 3 := by
    change InnerProductGeometry.angle (planarToComplex.toLinearIsometry v)
      (planarToComplex.toLinearIsometry u) = 2 * Real.pi / 3
    rw [LinearIsometry.angle_map, InnerProductGeometry.angle_comm, hang]
  rcases Complex.orientation.oangle_eq_angle_or_eq_neg_angle hzv hzu with h | h
  · exact Or.inl (by simpa [clockwiseAngle_def, hvu] using h)
  · right
    rw [clockwiseAngle_def, h, hvu,
      show ((4 : ℕ) : ℝ) * Real.pi / 3 = -(2 * Real.pi / 3) + 2 * Real.pi by push_cast; ring,
      Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, Real.Angle.coe_neg]

/-- Two unit planar vectors meeting at unoriented angle `2π / 3` satisfy
`planarToComplex v = thirdRoot 1 * planarToComplex u` or
`planarToComplex v = thirdRoot 2 * planarToComplex u`. -/
theorem planarToComplex_eq_thirdRoot_mul_of_angle {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hang : InnerProductGeometry.angle u v = 2 * Real.pi / 3) :
    planarToComplex v = thirdRoot 1 * planarToComplex u ∨
      planarToComplex v = thirdRoot 2 * planarToComplex u := by
  have hu_mul : starRingEnd ℂ (planarToComplex u) * planarToComplex u = 1 := by
    rw [mul_comm, Complex.mul_conj', norm_planarToComplex, hu, Complex.ofReal_one, one_pow]
  have hconj : ∀ {ω : ℂ}, planarToComplex u * starRingEnd ℂ (planarToComplex v) = ω →
      planarToComplex v = starRingEnd ℂ ω * planarToComplex u := fun hω ↦ by
    have hc := congr_arg (starRingEnd ℂ) hω; rw [map_mul, starRingEnd_self_apply] at hc
    linear_combination (planarToComplex v) * hu_mul.symm + (planarToComplex u) * hc
  rcases clockwiseAngle_eq_two_pi_div_three_or_four_pi_div_three_of_angle hu hv hang with h | h
  · right
    have heq : planarToComplex u * starRingEnd ℂ (planarToComplex v) = thirdRoot 1 := by
      rw [(planarToComplex_mul_conj_eq_exp_clockwiseAngle hu hv _).mp h, thirdRoot_one,
        show ((2 : ℕ) : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast; ring
    have hc1 : starRingEnd ℂ (thirdRoot 1) = thirdRoot 2 := by
      rw [thirdRoot_eq_sixthRoot, ← sixthRoot_neg, thirdRoot_eq_sixthRoot]; rfl
    rw [← hc1]; exact hconj heq
  · left
    have heq : planarToComplex u * starRingEnd ℂ (planarToComplex v) = thirdRoot 2 := by
      rw [(planarToComplex_mul_conj_eq_exp_clockwiseAngle hu hv _).mp h, thirdRoot_two,
        show ((4 : ℕ) : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi by push_cast; ring,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast; ring
    have hc2 : starRingEnd ℂ (thirdRoot 2) = thirdRoot 1 := by
      rw [thirdRoot_eq_sixthRoot, ← sixthRoot_neg, thirdRoot_eq_sixthRoot]; rfl
    rw [← hc2]; exact hconj heq

/-- At any Steiner vertex `s`, distinct adjacent outward unit vectors are related in `ℂ` by
multiplication by `thirdRoot 1` or `thirdRoot 2`. -/
theorem steiner_edgeUnitDir_planarToComplex_eq_thirdRoot_mul {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (s : ι) {u v : Fin n ⊕ ι}
    (hu : T.Adj (Sum.inr s) u) (hv : T.Adj (Sum.inr s) v) (huv : u ≠ v) :
    planarToComplex (edgeUnitDir pos (Sum.inr s) v) =
        thirdRoot 1 * planarToComplex (edgeUnitDir pos (Sum.inr s) u) ∨
      planarToComplex (edgeUnitDir pos (Sum.inr s) v) =
        thirdRoot 2 * planarToComplex (edgeUnitDir pos (Sum.inr s) u) :=
  planarToComplex_eq_thirdRoot_mul_of_angle
    (norm_edgeUnitDir (hT.pos_ne hu)) (norm_edgeUnitDir (hT.pos_ne hv))
    ((angle_edgeUnitDir (hT.pos_ne hu) (hT.pos_ne hv)).trans (hT.steiner_angle s hu hv huv))

private lemma coe_sixthRootAngle_add (m₁ m₂ : Fin 6) :
    ((((m₁ : ℕ) : ℝ) * Real.pi / 3 : ℝ) : Real.Angle) +
        ((((m₂ : ℕ) : ℝ) * Real.pi / 3 : ℝ) : Real.Angle) =
      ((((m₁ + m₂ : Fin 6) : ℕ) : ℝ) * Real.pi / 3 : ℝ) := by
  rw [← Real.Angle.coe_add]
  by_cases hlt : (m₁ : ℕ) + (m₂ : ℕ) < 6
  · congr 1; rw [Fin.val_add, Nat.mod_eq_of_lt hlt]; push_cast; ring
  · have hcast : ((m₁ : ℝ) + (m₂ : ℝ)) = ((m₁ + m₂ : Fin 6) : ℝ) + 6 := by
      exact_mod_cast (show ((m₁ + m₂ : Fin 6) : ℕ) + 6 = m₁ + m₂ by rw [Fin.val_add]; omega).symm
    rw [show (m₁ : ℝ) * Real.pi / 3 + (m₂ : ℝ) * Real.pi / 3 =
        ((m₁ + m₂ : Fin 6) : ℝ) * Real.pi / 3 + 2 * Real.pi by
      linear_combination (Real.pi / 3) * hcast,
      Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

private lemma exists_clockwiseAngle_edgeUnitDir_vertex_step {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) {a b c : Fin n ⊕ ι} (hab : T.Adj a b) (hbc : T.Adj b c) :
    ∃ m : Fin 6, clockwiseAngle (edgeUnitDir pos a b) (edgeUnitDir pos b c) =
      ((((m : ℕ) : ℝ) * Real.pi / 3 : ℝ) : Real.Angle) := by
  by_cases hac : a = c
  · subst hac; refine ⟨3, ?_⟩
    rw [edgeUnitDir_symm pos a b, clockwiseAngle_neg_right (edgeUnitDir_ne_zero (hT.pos_ne hab))
      (edgeUnitDir_ne_zero (hT.pos_ne hab)), clockwiseAngle_self, zero_add]; congr 1; simp
  · obtain ⟨s, rfl⟩ : ∃ s : ι, b = Sum.inr s := by
      cases b with
      | inr s => exact ⟨s, rfl⟩
      | inl j => exact (hac (((terminalNeighbor_eq_iff hT j a).mp hab.symm).trans
          ((terminalNeighbor_eq_iff hT j c).mp hbc).symm)).elim
    have hang : InnerProductGeometry.angle
        (edgeUnitDir pos (Sum.inr s) a) (edgeUnitDir pos (Sum.inr s) c) = 2 * Real.pi / 3 :=
      (angle_edgeUnitDir (hT.pos_ne hab.symm) (hT.pos_ne hbc)).trans
        (hT.steiner_angle s hab.symm hbc hac)
    have hshift : clockwiseAngle (edgeUnitDir pos a (Sum.inr s)) (edgeUnitDir pos (Sum.inr s) c) =
        clockwiseAngle (edgeUnitDir pos (Sum.inr s) a) (edgeUnitDir pos (Sum.inr s) c) +
          Real.pi := by
      rw [edgeUnitDir_symm pos (Sum.inr s) a]
      exact clockwiseAngle_neg_left (edgeUnitDir_ne_zero (hT.pos_ne hab.symm))
        (edgeUnitDir_ne_zero (hT.pos_ne hbc))
    rcases clockwiseAngle_eq_two_pi_div_three_or_four_pi_div_three_of_angle
        (norm_edgeUnitDir (hT.pos_ne hab.symm)) (norm_edgeUnitDir (hT.pos_ne hbc)) hang with h | h
    · refine ⟨5, ?_⟩; rw [hshift, h, ← Real.Angle.coe_add]; congr 1
      change ((2 : ℕ) : ℝ) * Real.pi / 3 + Real.pi = ((5 : ℕ) : ℝ) * Real.pi / 3; push_cast; ring
    · refine ⟨1, ?_⟩
      rw [hshift, h, ← Real.Angle.coe_add,
        show ((4 : ℕ) : ℝ) * Real.pi / 3 + Real.pi =
          (((1 : Fin 6) : ℕ) : ℝ) * Real.pi / 3 + 2 * Real.pi by
          change ((4 : ℕ) : ℝ) * Real.pi / 3 + Real.pi = ((1 : ℕ) : ℝ) * Real.pi / 3 + 2 * Real.pi
          push_cast; ring,
        Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

private lemma exists_clockwiseAngle_edgeUnitDir_walk {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) :
    ∀ {b c : Fin n ⊕ ι}, T.Walk b c → ∀ {a d : Fin n ⊕ ι}, T.Adj a b → T.Adj c d →
      ∃ m : Fin 6, clockwiseAngle (edgeUnitDir pos a b) (edgeUnitDir pos c d) =
        ((((m : ℕ) : ℝ) * Real.pi / 3 : ℝ) : Real.Angle) := by
  intro b c p; induction p with
  | nil => intro _ _ hab hbd; exact exists_clockwiseAngle_edgeUnitDir_vertex_step hT hab hbd
  | @cons b b' c hbb' _ ih =>
    intro a d hab hcd
    obtain ⟨m₁, hm₁⟩ := exists_clockwiseAngle_edgeUnitDir_vertex_step hT hab hbb'
    obtain ⟨m₂, hm₂⟩ := ih hbb' hcd
    exact ⟨m₁ + m₂, by rw [← clockwiseAngle_add (edgeUnitDir_ne_zero (hT.pos_ne hab))
      (edgeUnitDir_ne_zero (hT.pos_ne hbb')) (edgeUnitDir_ne_zero (hT.pos_ne hcd)),
      hm₁, hm₂, coe_sixthRootAngle_add]⟩

/-- Any two directed edges in a full Steiner tree meet at a clockwise angle that is an integer
multiple of `π / 3`. -/
theorem exists_clockwiseAngle_edgeUnitDir_eq {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) {a b c d : Fin n ⊕ ι} (hab : T.Adj a b) (hcd : T.Adj c d) :
    ∃ m : Fin 6, clockwiseAngle (edgeUnitDir pos a b) (edgeUnitDir pos c d) =
      ((((m : ℕ) : ℝ) * Real.pi / 3 : ℝ) : Real.Angle) :=
  let ⟨p⟩ := hT.isTree.connected b c
  exists_clockwiseAngle_edgeUnitDir_walk hT p hab hcd

/-- For any two terminals `j, k : Fin n` in a full Steiner tree, the clockwise angle from
`terminalDir T pos j` to `terminalDir T pos k` is an integer multiple `m * π / 3`. -/
theorem exists_clockwiseAngle_terminalDir_eq {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j k : Fin n) :
    ∃ m : Fin 6, clockwiseAngle (terminalDir T pos j) (terminalDir T pos k) =
      ((((m : ℕ) : ℝ) * Real.pi / 3 : ℝ) : Real.Angle) :=
  exists_clockwiseAngle_edgeUnitDir_eq hT
    (adj_terminalNeighbor hT j).symm (adj_terminalNeighbor hT k).symm

/-- Index `k : Fin 6` such that the clockwise angle from `terminalDir T pos j₀` to
`terminalDir T pos j` equals `k * π / 3` (defaulting to `0` if none exists). -/
noncomputable def terminalRootIdx {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2))
    (j₀ j : Fin n) : Fin 6 := by
  classical
  exact if h : ∃ m : Fin 6, clockwiseAngle (terminalDir T pos j₀) (terminalDir T pos j) =
      ((((m : ℕ) : ℝ) * Real.pi / 3 : ℝ) : Real.Angle) then h.choose else 0

/-- Relative $6$th-root assignment `U_j = υ_k` (`sixthRoot (terminalRootIdx T pos j₀ j)`)
with respect to base terminal `j₀`. -/
noncomputable def terminalRoot {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2))
    (j₀ j : Fin n) : ℂ := sixthRoot (terminalRootIdx T pos j₀ j)

/-- Unapplied definitional characterization of `terminalRoot`. -/
theorem terminalRoot_def {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ : Fin n) :
    terminalRoot T pos j₀ = fun j ↦ sixthRoot (terminalRootIdx T pos j₀ j) := (rfl)

/-- Applied unfolding of `terminalRoot` in terms of `sixthRoot` and `terminalRootIdx`. -/
@[grind =] theorem terminalRoot_apply {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ j : Fin n) :
    terminalRoot T pos j₀ j = sixthRoot (terminalRootIdx T pos j₀ j) := (rfl)

private lemma sixthRoot_toCircle_eq (m : Fin 6) :
    ((((((m : ℕ) : ℝ) * Real.pi / 3 : ℝ) : Real.Angle).toCircle : Circle) : ℂ) = sixthRoot m := by
  rw [Real.Angle.toCircle_coe, Circle.coe_exp, sixthRoot_eq_exp]; congr 1; push_cast; ring

@[simp, grind =] theorem terminalRootIdx_self {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ : Fin n) :
    terminalRootIdx T pos j₀ j₀ = 0 := by
  classical
  dsimp only [terminalRootIdx]; split_ifs with hneg
  · have hc := congr_arg (fun θ : Real.Angle ↦ ((θ.toCircle : Circle) : ℂ))
      ((clockwiseAngle_self _).symm.trans hneg.choose_spec)
    rw [sixthRoot_toCircle_eq, Real.Angle.toCircle_zero, Circle.coe_one, ← sixthRoot_zero] at hc
    exact sixthRoot_injective hc.symm
  · exact (hneg ⟨0, by simp⟩).elim

@[simp, grind =] theorem terminalRoot_self {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ : Fin n) :
    terminalRoot T pos j₀ j₀ = 1 := by
  rw [terminalRoot_apply, terminalRootIdx_self, sixthRoot_zero]

/-- In a full Steiner tree, `clockwiseAngle (terminalDir T pos j₀) (terminalDir T pos j)` equals
`terminalRootIdx T pos j₀ j * π / 3`. -/
theorem clockwiseAngle_terminalDir_eq_terminalRootIdx {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j₀ j : Fin n) :
    clockwiseAngle (terminalDir T pos j₀) (terminalDir T pos j) =
      ((((terminalRootIdx T pos j₀ j : ℕ) : ℝ) * Real.pi / 3 : ℝ) : Real.Angle) := by
  classical
  dsimp only [terminalRootIdx]; split_ifs with hneg
  · exact hneg.choose_spec
  · exact (hneg (exists_clockwiseAngle_terminalDir_eq hT j₀ j)).elim

/-- Characterization of `terminalRootIdx`: `terminalRootIdx T pos j₀ j = m` iff the clockwise
angle from `terminalDir T pos j₀` to `terminalDir T pos j` is `m * π / 3`. -/
theorem terminalRootIdx_eq_iff {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j₀ j : Fin n) (m : Fin 6) :
    terminalRootIdx T pos j₀ j = m ↔
      clockwiseAngle (terminalDir T pos j₀) (terminalDir T pos j) =
        ((((m : ℕ) : ℝ) * Real.pi / 3 : ℝ) : Real.Angle) := by
  refine ⟨fun h ↦ h ▸ clockwiseAngle_terminalDir_eq_terminalRootIdx hT j₀ j, fun hm ↦ ?_⟩
  have hc := congr_arg (fun θ : Real.Angle ↦ ((θ.toCircle : Circle) : ℂ))
    ((clockwiseAngle_terminalDir_eq_terminalRootIdx hT j₀ j).symm.trans hm)
  rw [sixthRoot_toCircle_eq, sixthRoot_toCircle_eq] at hc; exact sixthRoot_injective hc

/-- Unit-circle image of `clockwiseAngle (terminalDir T pos j₀) (terminalDir T pos j)` equals
`terminalRoot T pos j₀ j`. -/
theorem toCircle_clockwiseAngle_terminalDir {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j₀ j : Fin n) :
    ((clockwiseAngle (terminalDir T pos j₀) (terminalDir T pos j)).toCircle : ℂ) =
      terminalRoot T pos j₀ j := by
  rw [clockwiseAngle_terminalDir_eq_terminalRootIdx hT j₀ j, sixthRoot_toCircle_eq,
    terminalRoot_apply]

/-- Complex Hermitian product formula for `terminalRoot`. -/
theorem terminalRoot_eq_mul_conj {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j₀ j : Fin n) :
    terminalRoot T pos j₀ j = planarToComplex (terminalDir T pos j₀) *
      starRingEnd ℂ (planarToComplex (terminalDir T pos j)) := by
  rw [← toCircle_clockwiseAngle_terminalDir hT j₀ j,
    toCircle_clockwiseAngle (norm_terminalDir hT j₀) (norm_terminalDir hT j)]

@[simp, grind =] theorem norm_terminalRoot {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ j : Fin n) :
    ‖terminalRoot T pos j₀ j‖ = 1 := norm_sixthRoot _

@[simp, grind =] theorem terminalRoot_pow_six {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ j : Fin n) :
    terminalRoot T pos j₀ j ^ 6 = 1 := sixthRoot_pow_six _

/-- Changing the base terminal scales `terminalRoot` uniformly by a $6$th root of unity. -/
theorem terminalRoot_change_base {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (k j₀ j : Fin n) :
    terminalRoot T pos k j = terminalRoot T pos k j₀ * terminalRoot T pos j₀ j := by
  rw [terminalRoot_eq_mul_conj hT k j, terminalRoot_eq_mul_conj hT k j₀,
    terminalRoot_eq_mul_conj hT j₀ j]
  have hw0 : starRingEnd ℂ (planarToComplex (terminalDir T pos j₀)) *
      planarToComplex (terminalDir T pos j₀) = 1 := by
    rw [mul_comm, Complex.mul_conj', norm_planarToComplex, norm_terminalDir hT j₀,
      Complex.ofReal_one, one_pow]
  linear_combination -(planarToComplex (terminalDir T pos k) *
    starRingEnd ℂ (planarToComplex (terminalDir T pos j))) * hw0

/-! ### Section 4: Steiner Cherry Existence and Melzak–Ptolemy Reduction -/

private lemma walk_support_inr_of_isPath {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) {a b : ι}
    {p : T.Walk (Sum.inr a) (Sum.inr b)} (hp : p.IsPath) :
    ∀ v ∈ p.support, ∃ s : ι, v = Sum.inr s := by
  rintro (j | s) hv
  · exfalso; classical
    let p₁ := p.takeUntil (Sum.inl j) hv; let p₂ := p.dropUntil (Sum.inl j) hv
    have hnil₁ : ¬p₁.Nil := Walk.not_nil_of_ne (by simp)
    have hnil₂ : ¬p₂.Nil := Walk.not_nil_of_ne (by simp)
    have heq : p₁.penultimate = p₂.snd :=
      ((terminalNeighbor_eq_iff hT j p₁.penultimate).mp (p₁.adj_penultimate hnil₁).symm).trans
        ((terminalNeighbor_eq_iff hT j p₂.snd).mp (p₂.adj_snd hnil₂)).symm
    have hnodup : (p₁.support ++ p₂.support.tail).Nodup := by
      rw [← Walk.support_append, Walk.take_spec p hv]; exact hp.support_nodup
    have hmem : p₁.penultimate ∈ p₂.support.tail := by rw [heq]; exact p₂.snd_mem_tail_support hnil₂
    exact List.disjoint_of_nodup_append hnodup (p₁.getVert_mem_support (p₁.length - 1)) hmem
  · exact ⟨s, rfl⟩

private def walkComapInr {n : ℕ} {ι : Type*} (T : SimpleGraph (Fin n ⊕ ι)) :
    ∀ {x y : Fin n ⊕ ι} (q : T.Walk x y) (a b : ι),
      x = Sum.inr a → y = Sum.inr b → (∀ v ∈ q.support, ∃ s : ι, v = Sum.inr s) →
      (T.comap (Function.Embedding.inr : ι ↪ Fin n ⊕ ι)).Walk a b
  | _, _, .nil, _, _, hx, hy, _ => Sum.inr.inj (hx.symm.trans hy) ▸ Walk.nil
  | _, _, .cons (v := Sum.inl _) hadj rest, _, _, _, _, hsupp =>
    False.elim (by
      obtain ⟨_, hs⟩ := hsupp _ (Walk.support_subset_support_cons rest hadj rest.start_mem_support)
      cases hs)
  | _, _, .cons (v := Sum.inr c) hadj rest, a, b, hx, hy, hsupp =>
    Walk.cons (by simpa [SimpleGraph.comap_adj, hx] using hadj)
      (walkComapInr T rest c b rfl hy fun v hv ↦
        hsupp v (Walk.support_subset_support_cons rest hadj hv))

/-- **Cherry existence**: every full Steiner tree with `4 ≤ n` terminals contains a Steiner
vertex `s₀` adjacent to two distinct terminals `j₁ ≠ j₂` and one other Steiner vertex `s₁ ≠ s₀`. -/
theorem exists_steiner_cherry {n : ℕ} {ι : Type*} [Finite ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (hn : 4 ≤ n) :
    ∃ (s₀ s₁ : ι) (j₁ j₂ : Fin n),
      s₁ ≠ s₀ ∧ j₁ ≠ j₂ ∧
      T.neighborSet (Sum.inr s₀) = {Sum.inl j₁, Sum.inl j₂, Sum.inr s₁} := by
  classical
  let _ := Fintype.ofFinite ι
  have hcardι : 2 ≤ Fintype.card ι := by rw [hT.card_steiner_eq]; omega
  have _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let TS : SimpleGraph ι := T.comap Function.Embedding.inr
  have hTS_tree : TS.IsTree := ⟨Connected.mk fun a b ↦
    let ⟨p, hp⟩ := hT.isTree.connected.exists_isPath (Sum.inr a) (Sum.inr b)
    ⟨walkComapInr T p a b rfl rfl (walk_support_inr_of_isPath hT hp)⟩,
    hT.isTree.isAcyclic.of_comap Function.Embedding.inr⟩
  obtain ⟨s₀, hdeg_s₀⟩ := hTS_tree.exists_vert_degree_one_of_nontrivial
  obtain ⟨s₁, hs₁_set⟩ := Set.ncard_eq_one.mp (TS.ncard_neighborSet s₀ ▸ hdeg_s₀)
  have hadj_s₀s₁ : T.Adj (Sum.inr s₀) (Sum.inr s₁) :=
    show s₁ ∈ TS.neighborSet s₀ from hs₁_set ▸ Set.mem_singleton s₁
  have hs₁_ne : s₁ ≠ s₀ := fun h ↦ hadj_s₀s₁.ne (by subst h; rfl)
  let S : Finset (Fin n ⊕ ι) := T.neighborFinset (Sum.inr s₀) \ {Sum.inr s₁}
  have hS_card : S.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((T.mem_neighborFinset _ _).mpr hadj_s₀s₁)), Finset.card_singleton,
      T.card_neighborFinset_eq_degree, ← T.ncard_neighborSet, hT.steiner_deg s₀]
  obtain ⟨v₁, v₂, hv₁₂, hS_eq⟩ := Finset.card_eq_two.mp hS_card
  have hv_inl : ∀ v ∈ S, ∃ j : Fin n, v = Sum.inl j := by
    rintro (j | s) hv
    · exact ⟨j, rfl⟩
    · rw [Finset.mem_sdiff, T.mem_neighborFinset, Finset.mem_singleton] at hv
      have hmem : s ∈ TS.neighborSet s₀ := hv.1
      rw [hs₁_set, Set.mem_singleton_iff] at hmem
      exact (hv.2 (by subst hmem; rfl)).elim
  obtain ⟨j₁, hj₁⟩ := hv_inl v₁ (hS_eq ▸ Finset.mem_insert_self _ _)
  obtain ⟨j₂, hj₂⟩ := hv_inl v₂ (hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨s₀, s₁, j₁, j₂, hs₁_ne, fun h ↦ hv₁₂ (hj₁.trans (h ▸ hj₂.symm)), ?_⟩
  ext x; rw [mem_neighborSet]; constructor
  · intro hx
    by_cases hxs₁ : x = Sum.inr s₁
    · simp [hxs₁]
    · have hxS : x ∈ S := Finset.mem_sdiff.mpr
        ⟨(T.mem_neighborFinset _ _).mpr hx, Finset.notMem_singleton.mpr hxs₁⟩
      rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with rfl | rfl <;> simp [hj₁, hj₂]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact hj₁ ▸ (T.mem_neighborFinset _ _).mp
        (Finset.sdiff_subset (hS_eq ▸ Finset.mem_insert_self _ _))
    · exact hj₂ ▸ (T.mem_neighborFinset _ _).mp
        (Finset.sdiff_subset (hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · exact hadj_s₀s₁

/-- Orientation-selected Torricelli–Simpson auxiliary vertex: chooses `torricelliAuxPoint P₁ P₂`
when `(P₁, P₂, S₀)` is positively oriented and `torricelliAuxPoint P₂ P₁` otherwise. -/
noncomputable def melzakAuxPoint (P₁ P₂ S₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if 0 < (starRingEnd ℂ (planarToComplex P₂ - planarToComplex P₁) *
      (planarToComplex S₀ - planarToComplex P₁)).im
  then torricelliAuxPoint P₁ P₂ else torricelliAuxPoint P₂ P₁

/-- Definitional unfolding of `melzakAuxPoint`. -/
theorem melzakAuxPoint_def (P₁ P₂ S₀ : EuclideanSpace ℝ (Fin 2)) :
    melzakAuxPoint P₁ P₂ S₀ =
      if 0 < (starRingEnd ℂ (planarToComplex P₂ - planarToComplex P₁) *
          (planarToComplex S₀ - planarToComplex P₁)).im
      then torricelliAuxPoint P₁ P₂ else torricelliAuxPoint P₂ P₁ := (rfl)

private lemma area_cyclic_im_eq (z₁ z₂ zs₀ : ℂ) :
    (starRingEnd ℂ (z₂ - z₁) * (zs₀ - z₁)).im = (starRingEnd ℂ (z₁ - zs₀) * (z₂ - zs₀)).im := by
  simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring

private lemma melzak_cospherical_aux {P₁ P₂ S₀ : EuclideanSpace ℝ (Fin 2)}
    {r₁ r₂ : ℝ} {ζ₁ : ℂ} (hζ₁ : ‖ζ₁‖ = 1)
    (hz₁ : planarToComplex P₁ - planarToComplex S₀ = (r₁ : ℂ) * ζ₁)
    (hz₂ : planarToComplex P₂ - planarToComplex S₀ = (r₂ : ℂ) * (thirdRoot 1 * ζ₁)) :
    Cospherical ({P₁, P₂, torricelliAuxPoint P₁ P₂, S₀} : Set (EuclideanSpace ℝ (Fin 2))) := by
  set z₁ := planarToComplex P₁; set z₂ := planarToComplex P₂; set zs₀ := planarToComplex S₀
  set c : ℂ := (Complex.I / Real.sqrt 3) * (thirdRoot 2 * z₂ - thirdRoot 1 * z₁)
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3_pos.ne'
  have hs3_csq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by exact_mod_cast hs3_sq
  have hmod_pm : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖(s * (1 / 2 : ℝ) - Complex.I * (1 / (2 * Real.sqrt 3) : ℝ) : ℂ)‖ = 1 / Real.sqrt 3 := by
    rintro s (rfl | rfl) <;>
    · rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
      simp; field_simp [hs3_pos.ne']; nlinarith [hs3_sq]
  refine ⟨planarToComplex.symm c, ‖z₁ - z₂‖ / Real.sqrt 3, fun x hx ↦ ?_⟩
  rw [← dist_planarToComplex, planarToComplex.apply_symm_apply, dist_eq_norm]
  rcases hx with rfl | rfl | rfl | rfl
  · have hz₁c : z₁ - c = ((1 : ℝ) * (1 / 2 : ℝ) -
        Complex.I * (1 / (2 * Real.sqrt 3) : ℝ)) * (z₁ - z₂) := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs3_ne)
      dsimp [c]; rw [thirdRoot_one, thirdRoot_two]; push_cast; field_simp [hs3_ne]
      linear_combination ((Real.sqrt 3 : ℂ) * (z₁ + z₂)) * Complex.I_sq
    rw [hz₁c, norm_mul, hmod_pm 1 (Or.inl rfl)]; ring
  · have hz₂c : z₂ - c = ((-1 : ℝ) * (1 / 2 : ℝ) -
        Complex.I * (1 / (2 * Real.sqrt 3) : ℝ)) * (z₁ - z₂) := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs3_ne)
      dsimp [c]; rw [thirdRoot_one, thirdRoot_two]; push_cast; field_simp [hs3_ne]
      linear_combination ((Real.sqrt 3 : ℂ) * (z₁ + z₂)) * Complex.I_sq
    rw [hz₂c, norm_mul, hmod_pm (-1) (Or.inr rfl)]; ring
  · have hqc : planarToComplex (torricelliAuxPoint P₁ P₂) - c =
        (Complex.I / Real.sqrt 3) * (z₁ - z₂) := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs3_ne)
      dsimp [c]; rw [planarToComplex_torricelliAuxPoint, torricelliAuxComplex_eq_neg_thirdRoot,
        thirdRoot_one, thirdRoot_two]; field_simp [hs3_ne]
      linear_combination (Complex.I * (z₁ - z₂)) * hs3_csq +
        ((Real.sqrt 3 : ℂ) * (z₁ + z₂)) * Complex.I_sq
    rw [hqc, norm_mul, norm_div, Complex.norm_I, Complex.norm_of_nonneg hs3_pos.le]; ring
  · have hdiff_e : (Complex.I / Real.sqrt 3) * (thirdRoot 2 - thirdRoot 1) = 1 := by
      rw [thirdRoot_one, thirdRoot_two, show (Complex.I / Real.sqrt 3) *
        ((-1 / 2 - Complex.I * (Real.sqrt 3 / 2)) - (-1 / 2 + Complex.I * (Real.sqrt 3 / 2))) =
        -(Complex.I ^ 2) * ((Real.sqrt 3 : ℂ) / Real.sqrt 3) by ring,
        Complex.I_sq, div_self hs3_ne]; ring
    have hsc : zs₀ - c = -(Complex.I / Real.sqrt 3) * (r₂ - r₁ * thirdRoot 1) * ζ₁ := by
      rw [show zs₀ - c = (1 - (Complex.I / Real.sqrt 3) * (thirdRoot 2 - thirdRoot 1)) * zs₀ -
        (Complex.I / Real.sqrt 3) * (thirdRoot 2 * (z₂ - zs₀) - thirdRoot 1 * (z₁ - zs₀)) by
        dsimp [c]; ring, hdiff_e, sub_self, zero_mul, zero_sub, hz₁, hz₂]
      linear_combination -((Complex.I / Real.sqrt 3) * (r₂ : ℂ) * ζ₁) *
        thirdRoot_one_mul_thirdRoot_two
    have hz₁₂ : z₁ - z₂ = (r₁ - r₂ * thirdRoot 1) * ζ₁ := by linear_combination hz₁ - hz₂
    have hnorm_eq : ‖(r₂ - r₁ * thirdRoot 1 : ℂ)‖ = ‖(r₁ - r₂ * thirdRoot 1 : ℂ)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, thirdRoot_one]; simp; nlinarith [hs3_sq]
    rw [hsc, hz₁₂, norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_I,
      Complex.norm_of_nonneg hs3_pos.le, hnorm_eq, norm_mul, hζ₁, mul_one]; ring

private lemma cherry_orient_aux {P₁ P₂ S₀ : EuclideanSpace ℝ (Fin 2)}
    (hP₁ : P₁ ≠ S₀) (hP₂ : P₂ ≠ S₀) (h12 : ∠ P₁ S₀ P₂ = 2 * Real.pi / 3) :
    let u₁ := (1 / dist S₀ P₁) • (P₁ - S₀)
    let u₂ := (1 / dist S₀ P₂) • (P₂ - S₀)
    (starRingEnd ℂ (planarToComplex P₂ - planarToComplex P₁) *
      (planarToComplex S₀ - planarToComplex P₁)).im ≠ 0 ∧
    (0 < (starRingEnd ℂ (planarToComplex P₂ - planarToComplex P₁) *
        (planarToComplex S₀ - planarToComplex P₁)).im →
      planarToComplex u₂ = thirdRoot 1 * planarToComplex u₁) := by
  intro u₁ u₂
  have hr₁ : 0 < dist S₀ P₁ := dist_pos.mpr hP₁.symm
  have hr₂ : 0 < dist S₀ P₂ := dist_pos.mpr hP₂.symm
  have hu₁ : ‖u₁‖ = 1 := norm_edgeUnitDir (pos := id) hP₁.symm
  have hu₂ : ‖u₂‖ = 1 := norm_edgeUnitDir (pos := id) hP₂.symm
  have ha12 : InnerProductGeometry.angle u₁ u₂ = 2 * Real.pi / 3 := by
    simpa [u₁, u₂] using (angle_edgeUnitDir (pos := id) hP₁.symm hP₂.symm).trans h12
  have hp₁ : P₁ - S₀ = dist S₀ P₁ • u₁ := pos_sub_eq_dist_smul_edgeUnitDir (pos := id) hP₁.symm
  have hp₂ : P₂ - S₀ = dist S₀ P₂ • u₂ := pos_sub_eq_dist_smul_edgeUnitDir (pos := id) hP₂.symm
  have hz₁s : planarToComplex P₁ - planarToComplex S₀ = (dist S₀ P₁ : ℂ) * planarToComplex u₁ := by
    rw [← map_sub, hp₁, map_smul, Complex.real_smul]
  have hz₂s : planarToComplex P₂ - planarToComplex S₀ = (dist S₀ P₂ : ℂ) * planarToComplex u₂ := by
    rw [← map_sub, hp₂, map_smul, Complex.real_smul]
  have him_eq : (starRingEnd ℂ (planarToComplex P₂ - planarToComplex P₁) *
      (planarToComplex S₀ - planarToComplex P₁)).im =
      dist S₀ P₁ * dist S₀ P₂ * (starRingEnd ℂ (planarToComplex u₁) * planarToComplex u₂).im := by
    rw [area_cyclic_im_eq, hz₁s, hz₂s]
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hζ₁_sq : (planarToComplex u₁).re ^ 2 + (planarToComplex u₁).im ^ 2 = 1 := by
    have hn : ‖planarToComplex u₁‖ = 1 := by rw [norm_planarToComplex, hu₁]
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply] at hn
    linear_combination hn
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases planarToComplex_eq_thirdRoot_mul_of_angle hu₁ hu₂ ha12 with h | h
  · have him_pos : 0 < (starRingEnd ℂ (planarToComplex u₁) * planarToComplex u₂).im := by
      rw [show (starRingEnd ℂ (planarToComplex u₁) * planarToComplex u₂).im =
        (Real.sqrt 3 / 2) * ((planarToComplex u₁).re ^ 2 + (planarToComplex u₁).im ^ 2) by
        rw [h, thirdRoot_one]; simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring,
        hζ₁_sq, mul_one]; positivity
    rw [him_eq]; exact ⟨(mul_pos (mul_pos hr₁ hr₂) him_pos).ne', fun _ ↦ h⟩
  · have him_neg : (starRingEnd ℂ (planarToComplex u₁) * planarToComplex u₂).im < 0 := by
      rw [show (starRingEnd ℂ (planarToComplex u₁) * planarToComplex u₂).im =
        -(Real.sqrt 3 / 2) * ((planarToComplex u₁).re ^ 2 + (planarToComplex u₁).im ^ 2) by
        rw [h, thirdRoot_two]; simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring,
        hζ₁_sq, mul_one]; linarith
    rw [him_eq]
    have hp := mul_neg_of_pos_of_neg (mul_pos hr₁ hr₂) him_neg
    exact ⟨hp.ne, fun hor ↦ (lt_asymm hor hp).elim⟩

private lemma melzak_cherry_pos_aux {P₁ P₂ S₀ S₁ : EuclideanSpace ℝ (Fin 2)}
    (hP₁ : P₁ ≠ S₀) (hP₂ : P₂ ≠ S₀) (hS₁ : S₁ ≠ S₀)
    (h12 : ∠ P₁ S₀ P₂ = 2 * Real.pi / 3) (h23 : ∠ P₂ S₀ S₁ = 2 * Real.pi / 3)
    (h31 : ∠ S₁ S₀ P₁ = 2 * Real.pi / 3)
    (horient : 0 < (starRingEnd ℂ (planarToComplex P₂ - planarToComplex P₁) *
      (planarToComplex S₀ - planarToComplex P₁)).im) :
    let Q := torricelliAuxPoint P₁ P₂
    let u₁ := (1 / dist S₀ P₁) • (P₁ - S₀)
    let u₂ := (1 / dist S₀ P₂) • (P₂ - S₀)
    let u₃ := (1 / dist S₀ S₁) • (S₁ - S₀)
    Sbtw ℝ S₁ S₀ Q ∧ dist S₀ Q = dist S₀ P₁ + dist S₀ P₂ ∧
      dist S₁ Q = dist S₁ S₀ + dist S₀ P₁ + dist S₀ P₂ ∧
      Q - S₁ = (dist S₁ S₀ + dist S₀ P₁ + dist S₀ P₂) • (-u₃) ∧
      planarToComplex (-u₃) = sixthRoot 1 * planarToComplex u₁ ∧
      planarToComplex (-u₃) = sixthRoot 5 * planarToComplex u₂ := by
  intro Q u₁ u₂ u₃
  set r₁ := dist S₀ P₁; set r₂ := dist S₀ P₂; set r₃ := dist S₀ S₁
  have hr₁ : 0 < r₁ := dist_pos.mpr hP₁.symm; have hr₂ : 0 < r₂ := dist_pos.mpr hP₂.symm
  have hr₃ : 0 < r₃ := dist_pos.mpr hS₁.symm
  have hu₁ : ‖u₁‖ = 1 := norm_edgeUnitDir (pos := id) hP₁.symm
  have hu₂ : ‖u₂‖ = 1 := norm_edgeUnitDir (pos := id) hP₂.symm
  have hu₃ : ‖u₃‖ = 1 := norm_edgeUnitDir (pos := id) hS₁.symm
  have hsum_u : u₁ + u₂ + u₃ = 0 := sum_eq_zero_of_norm_eq_one_of_angle hu₁ hu₂ hu₃
    (by simpa [u₁, u₂] using (angle_edgeUnitDir (pos := id) hP₁.symm hP₂.symm).trans h12)
    (by simpa [u₂, u₃] using (angle_edgeUnitDir (pos := id) hP₂.symm hS₁.symm).trans h23)
    (by simpa [u₃, u₁] using (angle_edgeUnitDir (pos := id) hS₁.symm hP₁.symm).trans h31)
  set z₁ := planarToComplex P₁; set z₂ := planarToComplex P₂; set zs₀ := planarToComplex S₀
  set ζ₁ := planarToComplex u₁; set ζ₂ := planarToComplex u₂; set ζ₃ := planarToComplex u₃
  have hp₁_sub : P₁ - S₀ = r₁ • u₁ := pos_sub_eq_dist_smul_edgeUnitDir (pos := id) hP₁.symm
  have hp₂_sub : P₂ - S₀ = r₂ • u₂ := pos_sub_eq_dist_smul_edgeUnitDir (pos := id) hP₂.symm
  have hz₁s : z₁ - zs₀ = (r₁ : ℂ) * ζ₁ := by rw [← map_sub, hp₁_sub, map_smul, Complex.real_smul]
  have hz₂s : z₂ - zs₀ = (r₂ : ℂ) * ζ₂ := by rw [← map_sub, hp₂_sub, map_smul, Complex.real_smul]
  have hζ₁_norm : ‖ζ₁‖ = 1 := by rw [norm_planarToComplex, hu₁]
  have hζ₂_eq : ζ₂ = thirdRoot 1 * ζ₁ := (cherry_orient_aux hP₁ hP₂ h12).2 horient
  have hsum_ζ : ζ₁ + ζ₂ + ζ₃ = 0 := by rw [← map_add, ← map_add, hsum_u, map_zero]
  have hζ₃_eq : ζ₃ = thirdRoot 2 * ζ₁ := by
    have hsum_e : 1 + thirdRoot 1 + thirdRoot 2 = 0 := by simpa using sum_thirdRoot_eq_zero
    linear_combination hsum_ζ - hζ₂_eq - ζ₁ * hsum_e
  have hnegζ₃_1 : planarToComplex (-u₃) = sixthRoot 1 * ζ₁ := by
    rw [map_neg]; change -ζ₃ = sixthRoot 1 * ζ₁
    rw [hζ₃_eq, sixthRoot_one_eq_neg_thirdRoot_two]; ring
  have h6_52 : sixthRoot 5 * thirdRoot 1 = sixthRoot 1 := by
    rw [thirdRoot_eq_sixthRoot]; change sixthRoot 5 * sixthRoot 2 = sixthRoot 1
    rw [← sixthRoot_add_mod]; rfl
  have hnegζ₃_2 : planarToComplex (-u₃) = sixthRoot 5 * ζ₂ := by
    rw [hnegζ₃_1, hζ₂_eq]; linear_combination -ζ₁ * h6_52
  have hQ_sub : planarToComplex Q - zs₀ = -((r₁ + r₂ : ℝ) : ℂ) * ζ₃ := by
    have h6_sum : sixthRoot 1 + sixthRoot 5 = 1 := by rw [sixthRoot_one, sixthRoot_five]; ring
    have hneg_e2 : -thirdRoot 2 = sixthRoot 1 := sixthRoot_one_eq_neg_thirdRoot_two.symm
    dsimp [Q]; rw [planarToComplex_torricelliAuxPoint, torricelliAuxComplex_def,
      show sixthRoot 1 * z₁ + sixthRoot 5 * z₂ - zs₀ =
        sixthRoot 1 * (z₁ - zs₀) + sixthRoot 5 * (z₂ - zs₀) +
          (sixthRoot 1 + sixthRoot 5 - 1) * zs₀ by ring,
      hz₁s, hz₂s, hζ₂_eq, h6_sum, hζ₃_eq, Complex.ofReal_add]
    linear_combination ((r₂ : ℂ) * ζ₁) * h6_52 - (((r₁ : ℂ) + (r₂ : ℂ)) * ζ₁) * hneg_e2
  have hQ_vec : Q - S₀ = (r₁ + r₂) • (-u₃) := planarToComplex.injective (by
    rw [map_sub, hQ_sub, map_smul, map_neg, Complex.real_smul]
    change -((r₁ + r₂ : ℝ) : ℂ) * ζ₃ = ((r₁ + r₂ : ℝ) : ℂ) * (-ζ₃); ring)
  have hS₁_vec : S₁ - S₀ = r₃ • u₃ := pos_sub_eq_dist_smul_edgeUnitDir (pos := id) hS₁.symm
  have hQS₁_vec : Q - S₁ = (r₃ + r₁ + r₂) • (-u₃) := by
    rw [show Q - S₁ = (Q - S₀) - (S₁ - S₀) by abel, hQ_vec, hS₁_vec, sub_eq_add_neg,
      ← smul_neg r₃ u₃, ← add_smul, add_comm (r₁ + r₂) r₃, add_assoc]
  have hu₃_ne : -u₃ ≠ 0 := neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hu₃]; exact one_ne_zero))
  have hS₁Q_ne : S₁ ≠ Q := fun h ↦
    hu₃_ne ((smul_eq_zero.mp (by rw [← hQS₁_vec, ← h, sub_self])).resolve_left (by linarith))
  have hS₀_sbtw : Sbtw ℝ S₁ S₀ Q := by
    set t : ℝ := r₃ / (r₃ + r₁ + r₂); have hden : 0 < r₃ + r₁ + r₂ := by linarith
    have hline : AffineMap.lineMap S₁ Q t = S₀ := by
      have hS₀S₁ : S₀ - S₁ = r₃ • (-u₃) := by rw [← neg_sub S₁ S₀, hS₁_vec, smul_neg]
      rw [AffineMap.lineMap_apply_module, ← sub_eq_zero,
        show (1 - t) • S₁ + t • Q - S₀ = t • (Q - S₁) - (S₀ - S₁) by
          simp only [sub_smul, one_smul, smul_sub]; abel,
        hQS₁_vec, hS₀S₁, smul_smul,
        show t * (r₃ + r₁ + r₂) = r₃ by dsimp [t]; field_simp [hden.ne'], sub_self]
    exact hline ▸ sbtw_lineMap_iff.mpr
      ⟨hS₁Q_ne, div_pos hr₃ hden, (div_lt_one hden).mpr (by linarith)⟩
  have hP₁P₂_ne : P₁ ≠ P₂ := fun h ↦ by
    have h0 : z₂ - z₁ = 0 := by dsimp [z₁, z₂]; rw [h, sub_self]
    rw [h0, map_zero, zero_mul, Complex.zero_im] at horient; exact lt_irrefl 0 horient
  have hdist_Q : dist S₀ Q = dist S₀ P₁ + dist S₀ P₂ := by
    have hden12 : 0 < r₁ + r₂ := add_pos hr₁ hr₂
    set p := AffineMap.lineMap P₁ P₂ (r₁ / (r₁ + r₂))
    have hp_PP : Sbtw ℝ P₁ p P₂ := sbtw_lineMap_iff.mpr
      ⟨hP₁P₂_ne, div_pos hr₁ hden12, (div_lt_one hden12).mpr (by linarith)⟩
    have hp_vec : p - S₀ = (r₁ * r₂ / (r₁ + r₂)) • (-u₃) := by
      rw [show p - S₀ = (1 - r₁ / (r₁ + r₂)) • (P₁ - S₀) + (r₁ / (r₁ + r₂)) • (P₂ - S₀) by
        dsimp [p]; rw [AffineMap.lineMap_apply_module]
        simp only [sub_smul, one_smul, smul_sub]; abel,
        hp₁_sub, hp₂_sub, smul_smul (1 - _) r₁ u₁, smul_smul (_ / _) r₂ u₂,
        show (1 - r₁ / (r₁ + r₂)) * r₁ = r₁ * r₂ / (r₁ + r₂) by field_simp [hden12.ne']; ring,
        show r₁ / (r₁ + r₂) * r₂ = r₁ * r₂ / (r₁ + r₂) by ring, ← smul_add,
        eq_neg_of_add_eq_zero_left hsum_u]
    have hp_QS : Sbtw ℝ Q p S₀ := by
      set s : ℝ := 1 - r₁ * r₂ / (r₁ + r₂) ^ 2
      have hline_q : AffineMap.lineMap Q S₀ s = p := sub_left_inj.mp (by
        rw [AffineMap.lineMap_apply_module, show ((1 - s) • Q + s • S₀) - S₀ = (1 - s) • (Q - S₀) by
          simp only [sub_smul, one_smul, smul_sub]; abel, hQ_vec, smul_smul,
          show (1 - s) * (r₁ + r₂) = r₁ * r₂ / (r₁ + r₂) by
            dsimp [s]; field_simp [hden12.ne']; ring, hp_vec])
      exact hline_q ▸ sbtw_lineMap_iff.mpr ⟨hS₀_sbtw.ne_right.symm,
        sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith)),
        sub_lt_self _ (by positivity)⟩
    simpa [Q, _root_.dist_comm] using dist_torricelliAuxPoint_eq_add_dist
      (melzak_cospherical_aux hζ₁_norm hz₁s (by rw [hz₂s, hζ₂_eq])) hp_QS hp_PP
  have hdist_S₁Q : dist S₁ Q = dist S₁ S₀ + dist S₀ P₁ + dist S₀ P₂ := by
    rw [dist_eq_add_dist_of_angle_eq_pi hS₀_sbtw.angle₁₂₃_eq_pi, _root_.dist_comm S₁ S₀,
      _root_.dist_comm Q S₀, hdist_Q]; ring
  have hr₃' : r₃ = dist S₁ S₀ := _root_.dist_comm S₀ S₁
  exact ⟨hS₀_sbtw, hdist_Q, hdist_S₁Q, by simpa [r₁, r₂, hr₃'] using hQS₁_vec, hnegζ₃_1, hnegζ₃_2⟩

private lemma melzak_root_sum_aux {z₁ z₂ ζ₁ ζ₂ ζQ : ℂ}
    (h1 : ζQ = sixthRoot 1 * ζ₁) (h5 : ζQ = sixthRoot 5 * ζ₂) :
    starRingEnd ℂ ζ₁ + starRingEnd ℂ ζ₂ = starRingEnd ℂ ζQ ∧
      z₁ * starRingEnd ℂ ζ₁ + z₂ * starRingEnd ℂ ζ₂ =
        torricelliAuxComplex z₁ z₂ * starRingEnd ℂ ζQ := by
  have h15 : sixthRoot 1 * sixthRoot 5 = 1 := by rw [← sixthRoot_add_mod]; exact sixthRoot_zero
  have hζ₁ : ζ₁ = sixthRoot 5 * ζQ := by rw [h1]; linear_combination -ζ₁ * h15
  have hζ₂ : ζ₂ = sixthRoot 1 * ζQ := by rw [h5]; linear_combination -ζ₂ * h15
  have hc1 : starRingEnd ℂ (sixthRoot 5) = sixthRoot 1 := by rw [← sixthRoot_neg]; rfl
  have hc5 : starRingEnd ℂ (sixthRoot 1) = sixthRoot 5 := by rw [← sixthRoot_neg]; rfl
  have hsum6 : sixthRoot 1 + sixthRoot 5 = 1 := by rw [sixthRoot_one, sixthRoot_five]; ring
  rw [hζ₁, hζ₂, map_mul, map_mul, hc1, hc5, torricelliAuxComplex_def]
  exact ⟨by linear_combination (starRingEnd ℂ ζQ) * hsum6, by ring⟩

/-- Orientation-independent Melzak cherry lemma: given a Steiner vertex `S₀` with neighbors
`P₁, P₂, S₁` meeting at `2π / 3`, `Q := melzakAuxPoint P₁ P₂ S₀` lies strictly beyond `S₀` on the
ray from `S₁` through `S₀`, satisfies `dist S₁ Q = dist S₁ S₀ + dist S₀ P₁ + dist S₀ P₂`, and
preserves complex terminal-direction and position-weighted sums. -/
theorem melzakAuxPoint_cherry_spec {P₁ P₂ S₀ S₁ : EuclideanSpace ℝ (Fin 2)}
    (hP₁ : P₁ ≠ S₀) (hP₂ : P₂ ≠ S₀) (hS₁ : S₁ ≠ S₀)
    (h12 : ∠ P₁ S₀ P₂ = 2 * Real.pi / 3) (h23 : ∠ P₂ S₀ S₁ = 2 * Real.pi / 3)
    (h31 : ∠ S₁ S₀ P₁ = 2 * Real.pi / 3) :
    let Q := melzakAuxPoint P₁ P₂ S₀
    let u₁ := (1 / dist S₀ P₁) • (P₁ - S₀)
    let u₂ := (1 / dist S₀ P₂) • (P₂ - S₀)
    let u₃ := (1 / dist S₀ S₁) • (S₁ - S₀)
    Sbtw ℝ S₁ S₀ Q ∧ dist S₀ Q = dist S₀ P₁ + dist S₀ P₂ ∧
      dist S₁ Q = dist S₁ S₀ + dist S₀ P₁ + dist S₀ P₂ ∧
      Q - S₁ = (dist S₁ S₀ + dist S₀ P₁ + dist S₀ P₂) • (-u₃) ∧
      starRingEnd ℂ (planarToComplex u₁) + starRingEnd ℂ (planarToComplex u₂) =
        starRingEnd ℂ (planarToComplex (-u₃)) ∧
      planarToComplex P₁ * starRingEnd ℂ (planarToComplex u₁) +
          planarToComplex P₂ * starRingEnd ℂ (planarToComplex u₂) =
        planarToComplex Q * starRingEnd ℂ (planarToComplex (-u₃)) := by
  intro Q u₁ u₂ u₃
  have him_ne := (cherry_orient_aux hP₁ hP₂ h12).1
  dsimp only [Q, melzakAuxPoint]; split_ifs with hor
  · obtain ⟨hsbtw, hd0, hd1, hvec, h61, h65⟩ :=
      melzak_cherry_pos_aux hP₁ hP₂ hS₁ h12 h23 h31 hor
    obtain ⟨hc_sum, hz_sum⟩ := melzak_root_sum_aux h61 h65
    exact ⟨hsbtw, hd0, hd1, hvec, hc_sum,
      by simpa only [planarToComplex_torricelliAuxPoint] using hz_sum⟩
  · have hor2 : 0 < (starRingEnd ℂ (planarToComplex P₁ - planarToComplex P₂) *
        (planarToComplex S₀ - planarToComplex P₂)).im := by
      rw [show (starRingEnd ℂ (planarToComplex P₁ - planarToComplex P₂) *
        (planarToComplex S₀ - planarToComplex P₂)).im =
        -(starRingEnd ℂ (planarToComplex P₂ - planarToComplex P₁) *
          (planarToComplex S₀ - planarToComplex P₁)).im by
        simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hor) him_ne)
    obtain ⟨hsbtw, hd0, hd1, hvec, h61, h65⟩ :=
      melzak_cherry_pos_aux hP₂ hP₁ hS₁ (by rw [angle_comm]; exact h12)
        (by rw [angle_comm]; exact h31) (by rw [angle_comm]; exact h23) hor2
    obtain ⟨hc_sum, hz_sum⟩ :=
      melzak_root_sum_aux (z₁ := planarToComplex P₂) (z₂ := planarToComplex P₁) h61 h65
    rw [add_comm] at hc_sum
    rw [add_comm, ← planarToComplex_torricelliAuxPoint] at hz_sum
    rw [add_comm (dist S₀ P₂) (dist S₀ P₁)] at hd0
    rw [add_assoc (dist S₁ S₀) (dist S₀ P₂) (dist S₀ P₁),
      add_comm (dist S₀ P₂) (dist S₀ P₁), ← add_assoc] at hd1 hvec
    exact ⟨hsbtw, hd0, hd1, hvec, hc_sum, hz_sum⟩

private noncomputable def melzakRedEmb {n : ℕ} {ι : Type*} (s₀ : ι) (j₁ j₂ : Fin n)
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit) :
    Fin (n - 1) ⊕ {s : ι // s ≠ s₀} ↪ Fin n ⊕ ι :=
  (Equiv.sumCongr eTerm (Equiv.refl _)).toEmbedding.trans
    { toFun := Sum.elim
        (Sum.elim (fun j ↦ Sum.inl j.1) (fun _ ↦ Sum.inr s₀)) (fun s ↦ Sum.inr s.1)
      inj' := by
        rintro ((a | ⟨⟩) | a) ((b | ⟨⟩) | b) h <;>
          simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
        · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext h)
        · rfl
        · exact (b.2 h.symm).elim
        · exact (a.2 h).elim
        · exact congrArg Sum.inr (Subtype.ext h) }

@[simp] private lemma melzakRedEmb_inl {n : ℕ} {ι : Type*} (s₀ : ι) (j₁ j₂ : Fin n)
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit) (j' : Fin (n - 1)) :
    melzakRedEmb s₀ j₁ j₂ eTerm (Sum.inl j') =
      Sum.elim (fun j ↦ Sum.inl j.1) (fun _ ↦ Sum.inr s₀) (eTerm j') := rfl

@[simp] private lemma melzakRedEmb_inr {n : ℕ} {ι : Type*} (s₀ : ι) (j₁ j₂ : Fin n)
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit) (s : {s : ι // s ≠ s₀}) :
    melzakRedEmb s₀ j₁ j₂ eTerm (Sum.inr s) = Sum.inr s.1 := rfl

private lemma melzakRedEmb_ne_j₁ {n : ℕ} {ι : Type*} (s₀ : ι) (j₁ j₂ : Fin n)
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit)
    (v : Fin (n - 1) ⊕ {s : ι // s ≠ s₀}) : melzakRedEmb s₀ j₁ j₂ eTerm v ≠ Sum.inl j₁ := by
  rcases v with j' | _; · rcases hj : eTerm j' with x | _ <;> [simp [hj, x.2.1]; simp [hj]]
  simp

private lemma melzakRedEmb_ne_j₂ {n : ℕ} {ι : Type*} (s₀ : ι) (j₁ j₂ : Fin n)
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit)
    (v : Fin (n - 1) ⊕ {s : ι // s ≠ s₀}) : melzakRedEmb s₀ j₁ j₂ eTerm v ≠ Sum.inl j₂ := by
  rcases v with j' | _; · rcases hj : eTerm j' with x | _ <;> [simp [hj, x.2.2]; simp [hj]]
  simp

private lemma melzakRedEmb_surj_of_ne {n : ℕ} {ι : Type*} (s₀ : ι) (j₁ j₂ : Fin n)
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit)
    {w : Fin n ⊕ ι} (hw₁ : w ≠ Sum.inl j₁) (hw₂ : w ≠ Sum.inl j₂) :
    ∃ v, melzakRedEmb s₀ j₁ j₂ eTerm v = w := by
  rcases w with j | s
  · exact ⟨Sum.inl (eTerm.symm (Sum.inl ⟨j, fun h ↦ hw₁ (by simp [h]),
      fun h ↦ hw₂ (by simp [h])⟩)), by simp⟩
  · by_cases hs : s = s₀
    · exact hs ▸ ⟨Sum.inl (eTerm.symm (Sum.inr ())), by simp⟩
    · exact ⟨Sum.inr ⟨s, hs⟩, by simp⟩

private noncomputable def melzakRedPos {n : ℕ} {ι : Type*} (s₀ : ι) (j₁ j₂ : Fin n)
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit)
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) :
    (Fin (n - 1) ⊕ {s : ι // s ≠ s₀}) → EuclideanSpace ℝ (Fin 2) :=
  Sum.elim (fun j' ↦ if j' = eTerm.symm (Sum.inr ())
    then melzakAuxPoint (pos (Sum.inl j₁)) (pos (Sum.inl j₂)) (pos (Sum.inr s₀))
    else pos (melzakRedEmb s₀ j₁ j₂ eTerm (Sum.inl j'))) (fun s ↦ pos (Sum.inr s.1))

@[simp] private lemma melzakRedPos_inr {n : ℕ} {ι : Type*} (s₀ : ι) (j₁ j₂ : Fin n)
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit)
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (s : {s : ι // s ≠ s₀}) :
    melzakRedPos s₀ j₁ j₂ eTerm pos (Sum.inr s) = pos (Sum.inr s.1) := rfl

@[simp] private lemma melzakRedPos_jQ {n : ℕ} {ι : Type*} (s₀ : ι) (j₁ j₂ : Fin n)
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit)
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) :
    melzakRedPos s₀ j₁ j₂ eTerm pos (Sum.inl (eTerm.symm (Sum.inr ()))) =
      melzakAuxPoint (pos (Sum.inl j₁)) (pos (Sum.inl j₂)) (pos (Sum.inr s₀)) := by
  dsimp [melzakRedPos]; simp

private lemma melzakRedPos_ne_jQ {n : ℕ} {ι : Type*} (s₀ : ι) (j₁ j₂ : Fin n)
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit)
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2))
    {v : Fin (n - 1) ⊕ {s : ι // s ≠ s₀}} (hv : v ≠ Sum.inl (eTerm.symm (Sum.inr ()))) :
    melzakRedPos s₀ j₁ j₂ eTerm pos v = pos (melzakRedEmb s₀ j₁ j₂ eTerm v) := by
  rcases v with j' | _
  · exact ite_eq_right_iff.mpr fun h ↦ (hv (congrArg Sum.inl h)).elim
  · rfl

private lemma melzakRed_isTree {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) {s₀ s₁ : ι} {j₁ j₂ : Fin n} (hj₁₂ : j₁ ≠ j₂)
    (hN_s₀ : T.neighborSet (Sum.inr s₀) = {Sum.inl j₁, Sum.inl j₂, Sum.inr s₁})
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit) :
    (T.comap (melzakRedEmb s₀ j₁ j₂ eTerm)).IsTree := by
  classical
  have hadj₁ : T.Adj (Sum.inl j₁) (Sum.inr s₀) :=
    ((T.mem_neighborSet _ _).mp (hN_s₀ ▸ Set.mem_insert _ _)).symm
  have hadj₂ : T.Adj (Sum.inl j₂) (Sum.inr s₀) :=
    ((T.mem_neighborSet _ _).mp (hN_s₀ ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))).symm
  have hN_j₁ : T.neighborSet (Sum.inl j₁) = {Sum.inr s₀} := by
    rw [neighborSet_terminal_eq_singleton hT j₁, terminalNeighbor_eq_of_adj hT hadj₁]
  have hN_j₂ : T.neighborSet (Sum.inl j₂) = {Sum.inr s₀} := by
    rw [neighborSet_terminal_eq_singleton hT j₂, terminalNeighbor_eq_of_adj hT hadj₂]
  have hT₁ := hT.isTree.induce_compl_singleton_of_neighborSet_eq_singleton hN_j₁
  let v₂ : ({Sum.inl j₁}ᶜ : Set (Fin n ⊕ ι)) := ⟨Sum.inl j₂, Set.mem_compl (by simp [hj₁₂.symm])⟩
  have hN_v₂ : (T.induce ({Sum.inl j₁}ᶜ : Set (Fin n ⊕ ι))).neighborSet v₂ =
      {⟨Sum.inr s₀, Set.mem_compl (by simp)⟩} := by
    ext ⟨x, _⟩; simp only [mem_neighborSet, induce_adj, Set.mem_singleton_iff, Subtype.ext_iff, v₂]
    rw [← mem_neighborSet, hN_j₂, Set.mem_singleton_iff]
  have hT₂ := hT₁.induce_compl_singleton_of_neighborSet_eq_singleton hN_v₂
  let ιRed := melzakRedEmb s₀ j₁ j₂ eTerm
  let eSubFun : Fin (n - 1) ⊕ {s : ι // s ≠ s₀} →
      ({v₂}ᶜ : Set ({Sum.inl j₁}ᶜ : Set (Fin n ⊕ ι))) := fun v ↦
    ⟨⟨ιRed v, Set.mem_compl (melzakRedEmb_ne_j₁ s₀ j₁ j₂ eTerm v)⟩,
      Set.mem_compl (fun h ↦ melzakRedEmb_ne_j₂ s₀ j₁ j₂ eTerm v (congrArg Subtype.val h))⟩
  have hsurj : Function.Surjective eSubFun := fun ⟨⟨w, hw₁⟩, hw₂⟩ ↦ by
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hw₁ hw₂
    obtain ⟨v, hv⟩ := melzakRedEmb_surj_of_ne s₀ j₁ j₂ eTerm hw₁ (fun h ↦ hw₂ (Subtype.ext h))
    exact ⟨v, Subtype.ext (Subtype.ext hv)⟩
  let iso : T.comap ιRed ≃g ((T.induce ({Sum.inl j₁}ᶜ : Set (Fin n ⊕ ι))).induce {v₂}ᶜ) :=
    { toEquiv := Equiv.ofBijective eSubFun
        ⟨fun _ _ h ↦ ιRed.injective (congrArg (fun z ↦ z.1.1) h), hsurj⟩, map_rel_iff' := Iff.rfl }
  exact iso.isTree_iff.mpr hT₂

private lemma melzakRed_neighborSet_jQ {n : ℕ} {ι : Type*} {T : SimpleGraph (Fin n ⊕ ι)}
    {s₀ s₁ : ι} {j₁ j₂ : Fin n} (hs₁_ne : s₁ ≠ s₀)
    (hN_s₀ : T.neighborSet (Sum.inr s₀) = {Sum.inl j₁, Sum.inl j₂, Sum.inr s₁})
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit) :
    (T.comap (melzakRedEmb s₀ j₁ j₂ eTerm)).neighborSet (Sum.inl (eTerm.symm (Sum.inr ()))) =
      {Sum.inr ⟨s₁, hs₁_ne⟩} := by
  let ιRed := melzakRedEmb s₀ j₁ j₂ eTerm
  ext w; simp only [mem_neighborSet, SimpleGraph.comap_adj, melzakRedEmb_inl,
    Equiv.apply_symm_apply, Sum.elim_inr, Set.mem_singleton_iff]
  rw [← mem_neighborSet, hN_s₀]; refine ⟨?_, fun h ↦ by subst h; simp⟩
  rintro (h | h | h)
  · exact (melzakRedEmb_ne_j₁ s₀ j₁ j₂ eTerm w h).elim
  · exact (melzakRedEmb_ne_j₂ s₀ j₁ j₂ eTerm w h).elim
  · exact ιRed.injective (h.trans (melzakRedEmb_inr s₀ j₁ j₂ eTerm ⟨s₁, hs₁_ne⟩).symm)

private lemma melzakRed_terminalNeighbor_rem {n : ℕ} {ι : Type*} [Finite ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (hn : 4 ≤ n) {s₀ s₁ : ι} {j₁ j₂ : Fin n}
    (hN_s₀ : T.neighborSet (Sum.inr s₀) = {Sum.inl j₁, Sum.inl j₂, Sum.inr s₁})
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit)
    (j : {j : Fin n // j ≠ j₁ ∧ j ≠ j₂}) :
    let j' := eTerm.symm (Sum.inl j)
    ∃ (s : ι) (hs : s ≠ s₀), terminalNeighbor T j.1 = Sum.inr s ∧
      (T.comap (melzakRedEmb s₀ j₁ j₂ eTerm)).neighborSet (Sum.inl j') = {Sum.inr ⟨s, hs⟩} ∧
      j' ≠ eTerm.symm (Sum.inr ()) := by
  intro j'; obtain ⟨s, hs⟩ := terminalNeighbor_mem_inr hT (by omega) j.1
  have hs_ne : s ≠ s₀ := fun h_eq ↦ by
    have hmem : Sum.inl j.1 ∈ T.neighborSet (Sum.inr s₀) :=
      ((h_eq ▸ hs) ▸ adj_terminalNeighbor hT j.1).symm
    rw [hN_s₀] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq] at hmem
    rcases hmem with h | h | h <;> [exact j.2.1 h; exact j.2.2 h; cases h]
  refine ⟨s, hs_ne, hs, ?_, fun h ↦ by cases eTerm.symm.injective h⟩
  let ιRed := melzakRedEmb s₀ j₁ j₂ eTerm
  ext w; simp only [mem_neighborSet, SimpleGraph.comap_adj, j', melzakRedEmb_inl,
    Equiv.apply_symm_apply, Sum.elim_inl, Set.mem_singleton_iff]
  rw [terminalNeighbor_eq_iff hT j.1 (ιRed w), hs]
  exact ⟨fun hw ↦ ιRed.injective (hw.trans (melzakRedEmb_inr s₀ j₁ j₂ eTerm ⟨s, hs_ne⟩).symm),
    fun hw ↦ by subst hw; simp [ιRed]⟩

private lemma melzakRed_image_neighborSet_inr {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) {s₀ s₁ : ι} {j₁ j₂ : Fin n}
    (hN_s₀ : T.neighborSet (Sum.inr s₀) = {Sum.inl j₁, Sum.inl j₂, Sum.inr s₁})
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit) (s : {s : ι // s ≠ s₀}) :
    melzakRedEmb s₀ j₁ j₂ eTerm ''
        (T.comap (melzakRedEmb s₀ j₁ j₂ eTerm)).neighborSet (Sum.inr s) =
      T.neighborSet (Sum.inr s.1) := by
  have hadj₁ : T.Adj (Sum.inr s₀) (Sum.inl j₁) := (T.mem_neighborSet _ _).mp (hN_s₀ ▸ by simp)
  have hadj₂ : T.Adj (Sum.inr s₀) (Sum.inl j₂) := (T.mem_neighborSet _ _).mp (hN_s₀ ▸ by simp)
  ext w; simp only [Set.mem_image, mem_neighborSet, SimpleGraph.comap_adj, melzakRedEmb_inr]
  refine ⟨fun ⟨_, hw', h⟩ ↦ h ▸ hw', fun hw ↦ ?_⟩
  have hw₁ : w ≠ Sum.inl j₁ := by
    rintro rfl; exact s.2 (Sum.inr.inj ((terminalNeighbor_eq_of_adj hT hw.symm).symm.trans
      (terminalNeighbor_eq_of_adj hT hadj₁.symm)))
  have hw₂ : w ≠ Sum.inl j₂ := by
    rintro rfl; exact s.2 (Sum.inr.inj ((terminalNeighbor_eq_of_adj hT hw.symm).symm.trans
      (terminalNeighbor_eq_of_adj hT hadj₂.symm)))
  obtain ⟨w', hw'⟩ := melzakRedEmb_surj_of_ne s₀ j₁ j₂ eTerm hw₁ hw₂
  exact ⟨w', hw'.symm ▸ hw, hw'⟩

private lemma melzakRed_isFullSteinerTree {n : ℕ} {ι : Type*} [Finite ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (hn : 4 ≤ n) {s₀ s₁ : ι} {j₁ j₂ : Fin n}
    (hs₁_ne : s₁ ≠ s₀) (hj₁₂ : j₁ ≠ j₂)
    (hN_s₀ : T.neighborSet (Sum.inr s₀) = {Sum.inl j₁, Sum.inl j₂, Sum.inr s₁})
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit) :
    IsFullSteinerTree (T.comap (melzakRedEmb s₀ j₁ j₂ eTerm))
      (melzakRedPos s₀ j₁ j₂ eTerm pos) := by
  classical
  set ιRed := melzakRedEmb s₀ j₁ j₂ eTerm; set jQ : Fin (n - 1) := eTerm.symm (Sum.inr ())
  set T' := T.comap ιRed
  have hadj₁ : T.Adj (Sum.inr s₀) (Sum.inl j₁) := (T.mem_neighborSet _ _).mp (hN_s₀ ▸ by simp)
  have hadj₂ : T.Adj (Sum.inr s₀) (Sum.inl j₂) := (T.mem_neighborSet _ _).mp (hN_s₀ ▸ by simp)
  have hadjs₁ : T.Adj (Sum.inr s₀) (Sum.inr s₁) := (T.mem_neighborSet _ _).mp (hN_s₀ ▸ by simp)
  have hN'_jQ := melzakRed_neighborSet_jQ hs₁_ne hN_s₀ eTerm
  have hsbtw := (melzakAuxPoint_cherry_spec (hT.pos_ne hadj₁.symm) (hT.pos_ne hadj₂.symm)
    (hT.pos_ne hadjs₁.symm) (hT.steiner_angle s₀ hadj₁ hadj₂ (by simp [hj₁₂]))
    (hT.steiner_angle s₀ hadj₂ hadjs₁ (by simp))
    (hT.steiner_angle s₀ hadjs₁ hadj₁ (by simp))).1
  refine ⟨melzakRed_isTree hT hj₁₂ hN_s₀ eTerm, fun j' ↦ ?_, fun s ↦ ?_, fun u v huv ↦ ?_,
    fun s u v hu hv huv ↦ ?_⟩
  · rcases hj' : eTerm j' with j | ⟨⟩
    · obtain ⟨_, _, _, hN, _⟩ := melzakRed_terminalNeighbor_rem hT hn hN_s₀ eTerm j
      rw [show j' = eTerm.symm (Sum.inl j) from eTerm.injective (by simp [hj']), hN,
        Set.ncard_singleton]
    · rw [show j' = jQ from eTerm.injective (by simp [jQ, hj']), hN'_jQ, Set.ncard_singleton]
  · rw [← Set.ncard_image_of_injective _ ιRed.injective,
      melzakRed_image_neighborSet_inr hT hN_s₀ eTerm s, hT.steiner_deg s.1]
  · have hv_of : ∀ {w}, T'.Adj (Sum.inl jQ) w → w = Sum.inr ⟨s₁, hs₁_ne⟩ := fun hw ↦ by
      have hm : _ ∈ T'.neighborSet (Sum.inl jQ) := hw; rwa [hN'_jQ, Set.mem_singleton_iff] at hm
    by_cases hu : u = Sum.inl jQ
    · subst hu; rw [hv_of huv, melzakRedPos_jQ, melzakRedPos_inr]; exact hsbtw.left_ne_right.symm
    · by_cases hv : v = Sum.inl jQ
      · subst hv; rw [hv_of huv.symm, melzakRedPos_jQ, melzakRedPos_inr]; exact hsbtw.left_ne_right
      · rw [melzakRedPos_ne_jQ _ _ _ _ _ hu, melzakRedPos_ne_jQ _ _ _ _ _ hv]; exact hT.pos_ne huv
  · have hι_jQ : ιRed (Sum.inl jQ) = Sum.inr s₀ := by simp [ιRed, jQ]
    have hs₁_of : ∀ {w}, w = Sum.inl jQ → T'.Adj (Sum.inr s) w → s.1 = s₁ := by
      rintro w rfl hw
      have hmem : Sum.inr s ∈ T'.neighborSet (Sum.inl jQ) := hw.symm
      rw [hN'_jQ, Set.mem_singleton_iff, Sum.inr.injEq, Subtype.ext_iff] at hmem; exact hmem
    rw [melzakRedPos_inr]
    have hang := hT.steiner_angle s.1 hu hv (fun h ↦ huv (ιRed.injective h))
    by_cases huQ : u = Sum.inl jQ
    · have hs₁ := hs₁_of huQ hu; subst huQ
      rw [melzakRedPos_jQ, melzakRedPos_ne_jQ _ _ _ _ _ (fun h ↦ huv h.symm), hs₁]
      rw [hι_jQ, hs₁] at hang; exact (hsbtw.angle_eq_left (pos (ιRed v))).symm.trans hang
    · by_cases hvQ : v = Sum.inl jQ
      · have hs₁ := hs₁_of hvQ hv; subst hvQ
        rw [melzakRedPos_ne_jQ _ _ _ _ _ huQ, melzakRedPos_jQ, hs₁]
        rw [hι_jQ, hs₁] at hang; exact (hsbtw.angle_eq_right (pos (ιRed u))).symm.trans hang
      · rw [melzakRedPos_ne_jQ _ _ _ _ _ huQ, melzakRedPos_ne_jQ _ _ _ _ _ hvQ]; exact hang

private lemma melzakRed_length {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) {s₀ s₁ : ι} {j₁ j₂ : Fin n}
    (hs₁_ne : s₁ ≠ s₀) (hj₁₂ : j₁ ≠ j₂)
    (hN_s₀ : T.neighborSet (Sum.inr s₀) = {Sum.inl j₁, Sum.inl j₂, Sum.inr s₁})
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit) :
    steinerTreeLength (T.comap (melzakRedEmb s₀ j₁ j₂ eTerm)) (melzakRedPos s₀ j₁ j₂ eTerm pos) =
      steinerTreeLength T pos := by
  classical
  set ιRed := melzakRedEmb s₀ j₁ j₂ eTerm; set jQ : Fin (n - 1) := eTerm.symm (Sum.inr ())
  set T' := T.comap ιRed; set pos' := melzakRedPos s₀ j₁ j₂ eTerm pos
  have hadj₁ : T.Adj (Sum.inr s₀) (Sum.inl j₁) := (T.mem_neighborSet _ _).mp (hN_s₀ ▸ by simp)
  have hadj₂ : T.Adj (Sum.inr s₀) (Sum.inl j₂) := (T.mem_neighborSet _ _).mp (hN_s₀ ▸ by simp)
  have hadjs₁ : T.Adj (Sum.inr s₀) (Sum.inr s₁) := (T.mem_neighborSet _ _).mp (hN_s₀ ▸ by simp)
  have hd_S₁Q := (melzakAuxPoint_cherry_spec (hT.pos_ne hadj₁.symm) (hT.pos_ne hadj₂.symm)
    (hT.pos_ne hadjs₁.symm) (hT.steiner_angle s₀ hadj₁ hadj₂ (by simp [hj₁₂]))
    (hT.steiner_angle s₀ hadj₂ hadjs₁ (by simp))
    (hT.steiner_angle s₀ hadjs₁ hadj₁ (by simp))).2.2.1
  have hN'_jQ := melzakRed_neighborSet_jQ hs₁_ne hN_s₀ eTerm
  have hι_jQ : ιRed (Sum.inl jQ) = Sum.inr s₀ := by simp [ιRed, jQ]
  set eQ : Sym2 (Fin (n - 1) ⊕ {s : ι // s ≠ s₀}) := s(Sum.inl jQ, Sum.inr ⟨s₁, hs₁_ne⟩)
  set e₁ : Sym2 (Fin n ⊕ ι) := s(Sum.inr s₀, Sum.inl j₁)
  set e₂ : Sym2 (Fin n ⊕ ι) := s(Sum.inr s₀, Sum.inl j₂)
  set e₃ : Sym2 (Fin n ⊕ ι) := s(Sum.inr s₀, Sum.inr s₁)
  have heQ_mem : {eQ} ⊆ T'.edgeFinset := Finset.singleton_subset_iff.mpr
    (T'.mem_edgeFinset.mpr ((T'.mem_neighborSet _ _).mp (hN'_jQ ▸ Set.mem_singleton _)))
  have he123_sub : {e₁, e₂, e₃} ⊆ T.edgeFinset := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact T.mem_edgeFinset.mpr ‹_›
  rw [steinerTreeLength_def, steinerTreeLength_def,
    ← Finset.sum_sdiff heQ_mem, ← Finset.sum_sdiff he123_sub]
  have hdiff : ∑ e ∈ T'.edgeFinset \ {eQ},
        Sym2.lift ⟨fun u v ↦ dist (pos' u) (pos' v), fun _ _ ↦ dist_comm _ _⟩ e =
      ∑ e ∈ T.edgeFinset \ {e₁, e₂, e₃},
        Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v), fun _ _ ↦ dist_comm _ _⟩ e := by
    refine Finset.sum_bij (fun e _ ↦ Sym2.map ιRed e) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective ιRed.injective h) ?_ ?_
    · intro e he; induction e using Sym2.ind with | _ u v =>
      rw [Finset.mem_sdiff, T'.mem_edgeFinset, Finset.mem_singleton] at he
      rw [Sym2.map_mk, Finset.mem_sdiff, T.mem_edgeFinset]; refine ⟨he.1, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases Sym2.mem_iff.mp (h ▸ by simp [e₁] : Sum.inl j₁ ∈ s(ιRed u, ιRed v)) with h' | h'
        · exact melzakRedEmb_ne_j₁ s₀ j₁ j₂ eTerm u h'.symm
        · exact melzakRedEmb_ne_j₁ s₀ j₁ j₂ eTerm v h'.symm
      · rcases Sym2.mem_iff.mp (h ▸ by simp [e₂] : Sum.inl j₂ ∈ s(ιRed u, ιRed v)) with h' | h'
        · exact melzakRedEmb_ne_j₂ s₀ j₁ j₂ eTerm u h'.symm
        · exact melzakRedEmb_ne_j₂ s₀ j₁ j₂ eTerm v h'.symm
      · rcases Sym2.eq_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact he.2 (by rw [ιRed.injective (hu.trans hι_jQ.symm),
            ιRed.injective (hv.trans (melzakRedEmb_inr s₀ j₁ j₂ eTerm ⟨s₁, hs₁_ne⟩).symm)])
        · exact he.2 (by rw [ιRed.injective (hu.trans
              (melzakRedEmb_inr s₀ j₁ j₂ eTerm ⟨s₁, hs₁_ne⟩).symm),
            ιRed.injective (hv.trans hι_jQ.symm), Sym2.eq_swap])
    · intro e he; induction e using Sym2.ind with | _ x y =>
      rw [Finset.mem_sdiff, T.mem_edgeFinset, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_singleton, not_or, not_or] at he
      have hne_term : ∀ (z w : Fin n ⊕ ι), T.Adj z w → s(z, w) ≠ e₁ → s(z, w) ≠ e₂ →
          z ≠ Sum.inl j₁ ∧ z ≠ Sum.inl j₂ := fun z w hzw hz₁ hz₂ ↦
        ⟨by rintro rfl; exact hz₁ (((terminalNeighbor_eq_of_adj hT hzw).symm.trans
            (terminalNeighbor_eq_of_adj hT hadj₁.symm)) ▸ Sym2.eq_swap),
         by rintro rfl; exact hz₂ (((terminalNeighbor_eq_of_adj hT hzw).symm.trans
            (terminalNeighbor_eq_of_adj hT hadj₂.symm)) ▸ Sym2.eq_swap)⟩
      have hx := hne_term x y he.1 he.2.1 he.2.2.1
      have hy := hne_term y x he.1.symm (Sym2.eq_swap ▸ he.2.1) (Sym2.eq_swap ▸ he.2.2.1)
      obtain ⟨u, rfl⟩ := melzakRedEmb_surj_of_ne s₀ j₁ j₂ eTerm hx.1 hx.2
      obtain ⟨v, rfl⟩ := melzakRedEmb_surj_of_ne s₀ j₁ j₂ eTerm hy.1 hy.2
      refine ⟨s(u, v), Finset.mem_sdiff.mpr ⟨T'.mem_edgeFinset.mpr he.1, ?_⟩, rfl⟩
      rw [Finset.mem_singleton]; intro hq; apply he.2.2.2
      rw [← Sym2.map_mk ιRed u v, hq]; simp [eQ, e₃, hι_jQ, ιRed]
    · intro e he; induction e using Sym2.ind with | _ u v =>
      rw [Finset.mem_sdiff, T'.mem_edgeFinset, Finset.mem_singleton] at he
      have hv_of : ∀ {w}, T'.Adj (Sum.inl jQ) w → w = Sum.inr ⟨s₁, hs₁_ne⟩ := fun hw ↦ by
        have hm : _ ∈ T'.neighborSet (Sum.inl jQ) := hw; rwa [hN'_jQ, Set.mem_singleton_iff] at hm
      have huQ : u ≠ Sum.inl jQ := fun h ↦ he.2 (by subst h; rw [hv_of (T'.mem_edgeSet.mp he.1)])
      have hvQ : v ≠ Sum.inl jQ := fun h ↦ he.2 (by
        subst h; rw [hv_of (T'.mem_edgeSet.mp he.1).symm, Sym2.eq_swap])
      rw [Sym2.map_mk, Sym2.lift_mk, Sym2.lift_mk]; dsimp only [pos']
      rw [melzakRedPos_ne_jQ _ _ _ _ _ huQ, melzakRedPos_ne_jQ _ _ _ _ _ hvQ]
  have he13 : e₁ ∉ ({e₂, e₃} : Finset (Sym2 (Fin n ⊕ ι))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hj₁₂ (Sum.inl.inj h')
      · cases h'
    · rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
  have he23 : e₂ ≠ e₃ := fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
  have htail : ∑ e ∈ ({eQ} : Finset (Sym2 (Fin (n - 1) ⊕ {s : ι // s ≠ s₀}))),
        Sym2.lift ⟨fun u v ↦ dist (pos' u) (pos' v), fun _ _ ↦ dist_comm _ _⟩ e =
      ∑ e ∈ ({e₁, e₂, e₃} : Finset (Sym2 (Fin n ⊕ ι))),
        Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v), fun _ _ ↦ dist_comm _ _⟩ e := by
    rw [Finset.sum_singleton, Finset.sum_insert he13, Finset.sum_pair he23]
    simp only [eQ, e₁, e₂, e₃, Sym2.lift_mk, pos', jQ, melzakRedPos_jQ, melzakRedPos_inr]
    rw [_root_.dist_comm _ (pos (Sum.inr s₁)), hd_S₁Q,
      _root_.dist_comm (pos (Sum.inr s₁)) (pos (Sum.inr s₀))]; ring
  rw [hdiff, htail]

private lemma sum_fin_sub_pair_aux {n : ℕ} {M : Type*} [AddCommMonoid M]
    {j₁ j₂ : Fin n} (hj₁₂ : j₁ ≠ j₂)
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit)
    (g : Fin (n - 1) → M) (f : Fin n → M)
    (hrem : ∀ j : {j : Fin n // j ≠ j₁ ∧ j ≠ j₂}, g (eTerm.symm (Sum.inl j)) = f j.1)
    (hjQ : g (eTerm.symm (Sum.inr ())) = f j₁ + f j₂) : ∑ j', g j' = ∑ j, f j := by
  classical
  rw [← Equiv.sum_comp eTerm.symm, Fintype.sum_sum_type,
    show (∑ u : Unit, g (eTerm.symm (Sum.inr u))) = g (eTerm.symm (Sum.inr ())) from
      Fintype.sum_unique _,
    ← Finset.sum_sdiff (Finset.subset_univ ({j₁, j₂} : Finset (Fin n))), Finset.sum_pair hj₁₂]
  have hs : ∑ j ∈ Finset.univ \ {j₁, j₂}, f j =
      ∑ j : {j : Fin n // j ≠ j₁ ∧ j ≠ j₂}, g (eTerm.symm (Sum.inl j)) :=
    (Finset.sum_subtype (Finset.univ \ {j₁, j₂})
      (by simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]) f).trans
      (Finset.sum_congr rfl fun j _ ↦ (hrem j).symm)
  rw [hs, hjQ]

private lemma melzakRed_terminalSums {n : ℕ} {ι : Type*} [Finite ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (hn : 4 ≤ n) {s₀ s₁ : ι} {j₁ j₂ : Fin n}
    (hs₁_ne : s₁ ≠ s₀) (hj₁₂ : j₁ ≠ j₂)
    (hN_s₀ : T.neighborSet (Sum.inr s₀) = {Sum.inl j₁, Sum.inl j₂, Sum.inr s₁})
    (eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit)
    (k₀ : Fin n) (hk₀ : k₀ ≠ j₁ ∧ k₀ ≠ j₂) :
    let T' := T.comap (melzakRedEmb s₀ j₁ j₂ eTerm)
    let pos' := melzakRedPos s₀ j₁ j₂ eTerm pos
    let j₀' := eTerm.symm (Sum.inl ⟨k₀, hk₀⟩)
    ∑ j', terminalRoot T' pos' j₀' j' = ∑ j, terminalRoot T pos k₀ j ∧
      ∑ j', planarToComplex (pos' (Sum.inl j')) * terminalRoot T' pos' j₀' j' =
        ∑ j, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos k₀ j := by
  classical
  intro T' pos' j₀'; set jQ : Fin (n - 1) := eTerm.symm (Sum.inr ())
  have hT' := melzakRed_isFullSteinerTree hT hn hs₁_ne hj₁₂ hN_s₀ eTerm
  have hadj₁ : T.Adj (Sum.inr s₀) (Sum.inl j₁) := (T.mem_neighborSet _ _).mp (hN_s₀ ▸ by simp)
  have hadj₂ : T.Adj (Sum.inr s₀) (Sum.inl j₂) := (T.mem_neighborSet _ _).mp (hN_s₀ ▸ by simp)
  have hadjs₁ : T.Adj (Sum.inr s₀) (Sum.inr s₁) := (T.mem_neighborSet _ _).mp (hN_s₀ ▸ by simp)
  obtain ⟨_, _, hd1, hvec_Q, hconj_sum, hzw_sum⟩ :=
    melzakAuxPoint_cherry_spec (hT.pos_ne hadj₁.symm) (hT.pos_ne hadj₂.symm)
      (hT.pos_ne hadjs₁.symm) (hT.steiner_angle s₀ hadj₁ hadj₂ (by simp [hj₁₂]))
      (hT.steiner_angle s₀ hadj₂ hadjs₁ (by simp))
      (hT.steiner_angle s₀ hadjs₁ hadj₁ (by simp))
  have hdir_rem : ∀ j : {j : Fin n // j ≠ j₁ ∧ j ≠ j₂},
      terminalDir T' pos' (eTerm.symm (Sum.inl j)) = terminalDir T pos j.1 := fun j ↦ by
    obtain ⟨s, hs, hns, hN, hj'_ne⟩ := melzakRed_terminalNeighbor_rem hT hn hN_s₀ eTerm j
    have hadj' : T'.Adj (Sum.inl (eTerm.symm (Sum.inl j))) (Sum.inr ⟨s, hs⟩) := by
      rw [← mem_neighborSet, hN]; exact Set.mem_singleton _
    rw [terminalDir_apply, terminalDir_apply, terminalNeighbor_eq_of_adj hT' hadj', hns,
      edgeUnitDir_apply, edgeUnitDir_apply]
    dsimp only [pos']; rw [melzakRedPos_inr, melzakRedPos_ne_jQ _ _ _ _ _ (by simp [hj'_ne])]; simp
  have hdir_j₀' : terminalDir T' pos' j₀' = terminalDir T pos k₀ := hdir_rem ⟨k₀, hk₀⟩
  have hN'_jQ := melzakRed_neighborSet_jQ hs₁_ne hN_s₀ eTerm
  have hdir_jQ : terminalDir T' pos' jQ =
      -((1 / dist (pos (Sum.inr s₀)) (pos (Sum.inr s₁))) •
        (pos (Sum.inr s₁) - pos (Sum.inr s₀))) := by
    have hadjQ : T'.Adj (Sum.inl jQ) (Sum.inr ⟨s₁, hs₁_ne⟩) := by
      rw [← mem_neighborSet, hN'_jQ]; exact Set.mem_singleton _
    have hd_pos : 0 < dist (pos (Sum.inr s₁)) (pos (Sum.inr s₀)) +
        dist (pos (Sum.inr s₀)) (pos (Sum.inl j₁)) +
        dist (pos (Sum.inr s₀)) (pos (Sum.inl j₂)) :=
      add_pos (add_pos (dist_pos.mpr (hT.pos_ne hadjs₁.symm))
        (dist_pos.mpr (hT.pos_ne hadj₁))) (dist_pos.mpr (hT.pos_ne hadj₂))
    rw [terminalDir_apply, terminalNeighbor_eq_of_adj hT' hadjQ, edgeUnitDir_apply]
    dsimp only [pos']; rw [melzakRedPos_jQ, melzakRedPos_inr, hvec_Q, hd1, smul_smul, one_div,
      inv_mul_cancel₀ hd_pos.ne', one_smul]
  have hdir_j₁ : terminalDir T pos j₁ = (1 / dist (pos (Sum.inr s₀)) (pos (Sum.inl j₁))) •
      (pos (Sum.inl j₁) - pos (Sum.inr s₀)) := by
    rw [terminalDir_apply, terminalNeighbor_eq_of_adj hT hadj₁.symm, edgeUnitDir_apply]
  have hdir_j₂ : terminalDir T pos j₂ = (1 / dist (pos (Sum.inr s₀)) (pos (Sum.inl j₂))) •
      (pos (Sum.inl j₂) - pos (Sum.inr s₀)) := by
    rw [terminalDir_apply, terminalNeighbor_eq_of_adj hT hadj₂.symm, edgeUnitDir_apply]
  have hroot_rem : ∀ j : {j : Fin n // j ≠ j₁ ∧ j ≠ j₂},
      terminalRoot T' pos' j₀' (eTerm.symm (Sum.inl j)) = terminalRoot T pos k₀ j.1 := fun j ↦ by
    rw [terminalRoot_eq_mul_conj hT', terminalRoot_eq_mul_conj hT, hdir_j₀', hdir_rem j]
  have hroot_jQ : terminalRoot T' pos' j₀' jQ =
      terminalRoot T pos k₀ j₁ + terminalRoot T pos k₀ j₂ := by
    rw [terminalRoot_eq_mul_conj hT', terminalRoot_eq_mul_conj hT,
      terminalRoot_eq_mul_conj hT, hdir_j₀', hdir_jQ, hdir_j₁, hdir_j₂, ← hconj_sum, mul_add]
  have hw_rem : ∀ j : {j : Fin n // j ≠ j₁ ∧ j ≠ j₂},
      planarToComplex (pos' (Sum.inl (eTerm.symm (Sum.inl j)))) *
          terminalRoot T' pos' j₀' (eTerm.symm (Sum.inl j)) =
        planarToComplex (pos (Sum.inl j.1)) * terminalRoot T pos k₀ j.1 := fun j ↦ by
    obtain ⟨_, _, _, _, hj'_ne⟩ := melzakRed_terminalNeighbor_rem hT hn hN_s₀ eTerm j
    dsimp only [pos']; rw [hroot_rem j, melzakRedPos_ne_jQ _ _ _ _ _ (by simp [hj'_ne])]; simp
  have hw_jQ : planarToComplex (pos' (Sum.inl jQ)) * terminalRoot T' pos' j₀' jQ =
      planarToComplex (pos (Sum.inl j₁)) * terminalRoot T pos k₀ j₁ +
        planarToComplex (pos (Sum.inl j₂)) * terminalRoot T pos k₀ j₂ := by
    rw [terminalRoot_eq_mul_conj hT', terminalRoot_eq_mul_conj hT, terminalRoot_eq_mul_conj hT]
    dsimp only [pos']; rw [melzakRedPos_jQ, hdir_j₀', hdir_jQ, hdir_j₁, hdir_j₂]
    linear_combination (planarToComplex (terminalDir T pos k₀)) * hzw_sum.symm
  exact ⟨sum_fin_sub_pair_aux hj₁₂ eTerm _ _ hroot_rem hroot_jQ,
    sum_fin_sub_pair_aux hj₁₂ eTerm _ _ hw_rem hw_jQ⟩

section
universe u

/-- **Melzak reduction step**: every full Steiner tree `T` with `4 ≤ n` terminals reduces to a full
Steiner tree `T'` with `n - 1` terminals having the exact same Euclidean length and the same
$6$th-root and position-weighted $6$th-root sums (for a base terminal `k₀` outside the cherry). -/
theorem exists_melzak_reduction {n : ℕ} {ι : Type u} [Fintype ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (hn : 4 ≤ n) :
    ∃ (ι' : Type u) (_ : Fintype ι') (T' : SimpleGraph (Fin (n - 1) ⊕ ι'))
      (pos' : (Fin (n - 1) ⊕ ι') → EuclideanSpace ℝ (Fin 2)) (k₀ : Fin n) (j₀' : Fin (n - 1)),
      IsFullSteinerTree T' pos' ∧ steinerTreeLength T' pos' = steinerTreeLength T pos ∧
      ∑ j', terminalRoot T' pos' j₀' j' = ∑ j, terminalRoot T pos k₀ j ∧
      ∑ j', planarToComplex (pos' (Sum.inl j')) * terminalRoot T' pos' j₀' j' =
        ∑ j, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos k₀ j := by
  classical
  obtain ⟨s₀, s₁, j₁, j₂, hs₁_ne, hj₁₂, hN_s₀⟩ := exists_steiner_cherry hT hn
  have hcard_rem : Fintype.card {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} = n - 2 := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun j : Fin n ↦ j ≠ j₁ ∧ j ≠ j₂) =
        (Finset.univ : Finset (Fin n)) \ {j₁, j₂} by
      ext j; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton],
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hj₁₂]
  have hcard_sum : Fintype.card ({j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit) = n - 1 := by
    rw [Fintype.card_sum, hcard_rem, Fintype.card_unit]; omega
  let eTerm : Fin (n - 1) ≃ {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} ⊕ Unit :=
    (Fintype.equivFinOfCardEq hcard_sum).symm
  obtain ⟨⟨k₀, hk₀⟩⟩ : Nonempty {j : Fin n // j ≠ j₁ ∧ j ≠ j₂} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hsum_r, hsum_w⟩ := melzakRed_terminalSums hT hn hs₁_ne hj₁₂ hN_s₀ eTerm k₀ hk₀
  exact ⟨{s : ι // s ≠ s₀}, inferInstance, T.comap (melzakRedEmb s₀ j₁ j₂ eTerm),
    melzakRedPos s₀ j₁ j₂ eTerm pos, k₀, eTerm.symm (Sum.inl ⟨k₀, hk₀⟩),
    melzakRed_isFullSteinerTree hT hn hs₁_ne hj₁₂ hN_s₀ eTerm,
    melzakRed_length hT hs₁_ne hj₁₂ hN_s₀ eTerm, hsum_r, hsum_w⟩

end

end Papers.arxiv_2102_03303
