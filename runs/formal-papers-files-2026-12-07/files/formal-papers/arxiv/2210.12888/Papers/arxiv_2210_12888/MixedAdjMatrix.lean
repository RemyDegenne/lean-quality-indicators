module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2210_12888.TuranDensityCoeff
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed Adjacency Matrices, Matrix Graphs, Weighted Density, and Condensed Submatrices

This module formalizes the mixed adjacency matrix structures, asymmetric blowups, `ρ`-weighted
quadratic forms and density, principal submatrices, and condensed matrices from Section 4.1 and
Appendix A.1 of Mani and Yu, *Turán Problems for Mixed Graphs* (`arXiv:2210.12888`), under
standard Lean axioms:

1. **Mixed adjacency matrices and matrix graphs**:
   `MixedAdjMatrix`, canonical size-1 matrices `zeroOne` and `cliqueOne`, template mixed graphs
   `toMixedGraph`, asymmetric blowups `matrixGraph` ($A\llbracket x \rrbracket$), and matrix
   freeness predicates `IsFree` and `IsFamilyFree`.
2. **Weighted matrices, quadratic forms, and `ρ`-density**:
   `weightedMat` ($A_\rho$), `symWeightedMat` ($\mathrm{sym}(A_\rho)$), `undirQuadForm`,
   `dirQuadForm`, `quadForm`, and `density` ($g_\rho(A)$), together with attainment on the
   standard simplex, the strict upper bound `density_lt_of_one_lt`, and `1`-Lipschitz continuity
   (`lipschitzWith_density`, `continuous_density`).
3. **Principal submatrices, condensed matrices, and size-2 witnesses**:
   `restrict`, `IsPrincipalSubmatrix`, `IsProperPrincipalSubmatrix`, `IsCondensed`,
   `exists_condensed_principal_submatrix`, and the concrete size-2 witnesses `dirEdgeTwo` and
   `zeroTwo`.

## Main declarations

All declarations reside in `Papers.arxiv_2210_12888` (with matrix API nested in
`Papers.arxiv_2210_12888.MixedAdjMatrix`):

- `MixedAdjMatrix`, `MixedAdjMatrix.zeroOne`, `MixedAdjMatrix.cliqueOne`,
  `MixedAdjMatrix.toMixedGraph`, `MixedAdjMatrix.matrixGraph`, `MixedAdjMatrix.IsFree`,
  `MixedAdjMatrix.IsFamilyFree`
- `MixedAdjMatrix.weightedMat`, `MixedAdjMatrix.symWeightedMat`, `MixedAdjMatrix.undirQuadForm`,
  `MixedAdjMatrix.dirQuadForm`, `MixedAdjMatrix.quadForm`, `MixedAdjMatrix.density`,
  `MixedAdjMatrix.density_lt_of_one_lt`, `MixedAdjMatrix.lipschitzWith_density`,
  `MixedAdjMatrix.continuous_density`
- `MixedAdjMatrix.restrict`, `MixedAdjMatrix.IsPrincipalSubmatrix`,
  `MixedAdjMatrix.IsProperPrincipalSubmatrix`, `MixedAdjMatrix.IsCondensed`,
  `MixedAdjMatrix.exists_condensed_principal_submatrix`, `MixedAdjMatrix.dirEdgeTwo`,
  `MixedAdjMatrix.zeroTwo`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{def.mixed-adj}`: `MixedAdjMatrix`, `zeroOne`, `cliqueOne`.
  - `\label{def.mat-graph}`: `matrixGraph`, `IsFree`, `IsFamilyFree`.
  - `\label{def.weighted}`, `\label{def.mat-density}`: `weightedMat`, `symWeightedMat`,
    `quadForm`, `density`.
  - `\label{def.principal-sub}`, `\label{def.dense-mat}`: `restrict`, `IsPrincipalSubmatrix`,
    `IsProperPrincipalSubmatrix`, `IsCondensed`, `exists_condensed_principal_submatrix`.
  - `\label{lemma.g-rho-continuous}`: `lipschitzWith_density`, `continuous_density`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Filter Finset Function Matrix Set
open scoped Combinatorics.MixedGraph Topology

/-- A **mixed adjacency matrix** of size `r`: an ordered pair `(U, D)` of `r × r` matrices with
symmetric `{0, 1}`-valued undirected part `U`, asymmetric `{0, 2}`-valued directed part `D`, and
at most one of `U i j` and `D i j` nonzero at each entry. -/
@[ext]
structure MixedAdjMatrix (r : ℕ) where
  /-- The symmetric `{0, 1}`-valued undirected part `U`. -/
  U : Matrix (Fin r) (Fin r) ℕ
  /-- The asymmetric `{0, 2}`-valued directed part `D`. -/
  D : Matrix (Fin r) (Fin r) ℕ
  /-- `U` is symmetric. -/
  U_symm : ∀ i j, U i j = U j i
  /-- Every entry of `U` lies in `{0, 1}`. -/
  U_mem : ∀ i j, U i j = 0 ∨ U i j = 1
  /-- Every entry of `D` lies in `{0, 2}`. -/
  D_mem : ∀ i j, D i j = 0 ∨ D i j = 2
  /-- `D` is asymmetric: `D i j ≠ 0` implies `D j i = 0`. -/
  D_asymm : ∀ i j, D i j ≠ 0 → D j i = 0
  /-- At most one of `U i j` and `D i j` is nonzero. -/
  disjoint_U_D : ∀ i j, U i j = 0 ∨ D i j = 0

namespace MixedAdjMatrix

section Basic
variable {r : ℕ}

/-- Every diagonal entry of the directed part `A.D` vanishes. -/
@[simp] theorem D_diag (A : MixedAdjMatrix r) (i : Fin r) : A.D i i = 0 := by
  by_contra h; exact h (A.D_asymm i i h)

/-- If `A.U i j = 1`, then `A.D i j = 0`. -/
theorem D_eq_zero_of_U_eq_one (A : MixedAdjMatrix r) {i j : Fin r} (h : A.U i j = 1) :
    A.D i j = 0 := (A.disjoint_U_D i j).resolve_left (by omega)

/-- If `A.U i j = 1`, then `A.D j i = 0`. -/
theorem D_transpose_eq_zero_of_U_eq_one (A : MixedAdjMatrix r) {i j : Fin r} (h : A.U i j = 1) :
    A.D j i = 0 := A.D_eq_zero_of_U_eq_one (A.U_symm i j ▸ h)

/-- If `A.D i j = 2`, then `A.U i j = 0`. -/
theorem U_eq_zero_of_D_eq_two (A : MixedAdjMatrix r) {i j : Fin r} (h : A.D i j = 2) :
    A.U i j = 0 := (A.disjoint_U_D i j).resolve_right (by omega)

/-- Every entry of `A.U` is at most `1`. -/
theorem U_le_one (A : MixedAdjMatrix r) (i j : Fin r) : A.U i j ≤ 1 := by
  rcases A.U_mem i j with h | h <;> omega

/-- At every entry `(i, j)`, `A.D i j + A.D j i ≤ 2`. -/
theorem D_add_D_transpose_le_two (A : MixedAdjMatrix r) (i j : Fin r) :
    A.D i j + A.D j i ≤ 2 := by
  rcases A.D_mem i j with h | h
  · rcases A.D_mem j i with h' | h' <;> omega
  · have := A.D_asymm i j (by omega); omega

/-- Complete four-way case split on `(A.U i j, A.D i j, A.D j i)`. -/
theorem entry_cases (A : MixedAdjMatrix r) (i j : Fin r) :
    (A.U i j = 1 ∧ A.D i j = 0 ∧ A.D j i = 0) ∨ (A.U i j = 0 ∧ A.D i j = 2 ∧ A.D j i = 0) ∨
      (A.U i j = 0 ∧ A.D i j = 0 ∧ A.D j i = 2) ∨ (A.U i j = 0 ∧ A.D i j = 0 ∧ A.D j i = 0) := by
  rcases A.U_mem i j with hU | hU
  · rcases A.D_mem i j with hD₁ | hD₁
    · rcases A.D_mem j i with hD₂ | hD₂
      · exact Or.inr (Or.inr (Or.inr ⟨hU, hD₁, hD₂⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hU, hD₁, hD₂⟩))
    · exact Or.inr (Or.inl ⟨hU, hD₁, A.D_asymm i j (by omega)⟩)
  · exact Or.inl ⟨hU, A.D_eq_zero_of_U_eq_one hU, A.D_transpose_eq_zero_of_U_eq_one hU⟩

/-- Decidable equality on `MixedAdjMatrix r`. -/
instance instDecidableEq : DecidableEq (MixedAdjMatrix r) := fun A B ↦
  decidable_of_iff (A.U = B.U ∧ A.D = B.D)
    ⟨fun ⟨hU, hD⟩ ↦ MixedAdjMatrix.ext hU hD, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Canonical embedding of `MixedAdjMatrix r` into pairs of Boolean `r × r` matrices. -/
def toBoolProdEmbedding (r : ℕ) :
    MixedAdjMatrix r ↪ (Fin r → Fin r → Bool) × (Fin r → Fin r → Bool) where
  toFun A := (fun i j ↦ decide (A.U i j = 1), fun i j ↦ decide (A.D i j = 2))
  inj' A B h := by
    ext i j
    · have hU := congrFun (congrFun (congrArg Prod.fst h) i) j
      rcases A.U_mem i j with hA | hA <;> rcases B.U_mem i j with hB | hB <;> simp_all
    · have hD := congrFun (congrFun (congrArg Prod.snd h) i) j
      rcases A.D_mem i j with hA | hA <;> rcases B.D_mem i j with hB | hB <;> simp_all

/-- `MixedAdjMatrix r` is finite for every size `r`. -/
noncomputable instance instFintype : Fintype (MixedAdjMatrix r) := by
  classical exact Fintype.ofInjective (toBoolProdEmbedding r) (toBoolProdEmbedding r).injective

/-- The size-1 zero mixed adjacency matrix `([0], [0])`. -/
def zeroOne : MixedAdjMatrix 1 where
  U := 0; D := 0; U_symm _ _ := rfl; U_mem _ _ := Or.inl rfl; D_mem _ _ := Or.inl rfl
  D_asymm _ _ h := (h rfl).elim; disjoint_U_D _ _ := Or.inl rfl

@[simp, grind =] theorem zeroOne_U (i j : Fin 1) : zeroOne.U i j = 0 := rfl
@[simp, grind =] theorem zeroOne_D (i j : Fin 1) : zeroOne.D i j = 0 := rfl

/-- The size-1 clique mixed adjacency matrix `K = ([1], [0])`. -/
def cliqueOne : MixedAdjMatrix 1 where
  U := Matrix.of fun _ _ ↦ 1; D := 0; U_symm _ _ := rfl; U_mem _ _ := Or.inr rfl
  D_mem _ _ := Or.inl rfl; D_asymm _ _ h := (h rfl).elim; disjoint_U_D _ _ := Or.inr rfl

@[simp, grind =] theorem cliqueOne_U (i j : Fin 1) : cliqueOne.U i j = 1 := rfl
@[simp, grind =] theorem cliqueOne_D (i j : Fin 1) : cliqueOne.D i j = 0 := rfl

/-- The template mixed graph on `Fin r` induced by off-diagonal entries of `A`. -/
def toMixedGraph (A : MixedAdjMatrix r) : MixedGraph (Fin r) where
  undir :=
    { Adj := fun i j ↦ i ≠ j ∧ A.U i j = 1
      symm := ⟨fun _ _ ⟨hne, hU⟩ ↦ ⟨hne.symm, A.U_symm _ _ ▸ hU⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  dir := ⟨fun i j ↦ A.D i j = 2⟩
  isOriented_dir := fun i j h₁ h₂ ↦ by have := A.D_asymm i j (by omega); omega
  disjoint_undir_dir := fun i j ⟨_, hU⟩ hD ↦ by have := A.D_eq_zero_of_U_eq_one hU; omega

@[simp, grind =] theorem toMixedGraph_undir_adj (A : MixedAdjMatrix r) (i j : Fin r) :
    A.toMixedGraph.undir.Adj i j ↔ i ≠ j ∧ A.U i j = 1 := .rfl

@[simp, grind =] theorem toMixedGraph_dir_adj (A : MixedAdjMatrix r) (i j : Fin r) :
    A.toMixedGraph.dir.Adj i j ↔ A.D i j = 2 := .rfl

end Basic

section MatrixGraph
variable {r : ℕ}

/-- The **mixed matrix graph** `A⟦x⟧` on disjoint parts `W_i = Fin (x i)` (`i : Fin r`):
distinct vertices `⟨i, a⟩` and `⟨j, b⟩` carry an undirected edge iff `A.U i j = 1`, and a
directed arc from `⟨i, a⟩` to `⟨j, b⟩` iff `A.D i j = 2`. -/
def matrixGraph (A : MixedAdjMatrix r) (x : Fin r → ℕ) : MixedGraph (Σ i : Fin r, Fin (x i)) where
  undir :=
    { Adj := fun u v ↦ u ≠ v ∧ A.U u.1 v.1 = 1
      symm := ⟨fun _ _ ⟨hne, hU⟩ ↦ ⟨hne.symm, A.U_symm _ _ ▸ hU⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  dir := ⟨fun u v ↦ A.D u.1 v.1 = 2⟩
  isOriented_dir := fun u v h₁ h₂ ↦ by have := A.D_asymm u.1 v.1 (by omega); omega
  disjoint_undir_dir := fun u v ⟨_, hU⟩ hD ↦ by have := A.D_eq_zero_of_U_eq_one hU; omega

@[simp, grind =] theorem matrixGraph_undir_adj (A : MixedAdjMatrix r) (x : Fin r → ℕ)
    (u v : Σ i : Fin r, Fin (x i)) :
    (A.matrixGraph x).undir.Adj u v ↔ u ≠ v ∧ A.U u.1 v.1 = 1 := .rfl

@[simp, grind =] theorem matrixGraph_dir_adj (A : MixedAdjMatrix r) (x : Fin r → ℕ)
    (u v : Σ i : Fin r, Fin (x i)) :
    (A.matrixGraph x).dir.Adj u v ↔ A.D u.1 v.1 = 2 := .rfl

/-- Intra-part vs. inter-part undirected adjacency characterization in `A.matrixGraph x`. -/
theorem matrixGraph_undir_adj_iff (A : MixedAdjMatrix r) (x : Fin r → ℕ)
    (i j : Fin r) (a : Fin (x i)) (b : Fin (x j)) :
    (A.matrixGraph x).undir.Adj ⟨i, a⟩ ⟨j, b⟩ ↔
      (i = j ∧ (⟨i, a⟩ : Σ k, Fin (x k)) ≠ ⟨j, b⟩ ∧ A.U i i = 1) ∨
        (i ≠ j ∧ A.U i j = 1) := by
  simp only [matrixGraph_undir_adj]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (⟨i, a⟩ : Σ k, Fin (x k)) ≠ ⟨j, b⟩ := fun h ↦ hij (congrArg Sigma.fst h)
    simp [hij, hne]

/-- For `K = cliqueOne`, `K⟦t · 1⟧` is isomorphic to the complete undirected graph `K_t`. -/
def matrixGraphCliqueOneIsoComplete (t : ℕ) :
    cliqueOne.matrixGraph (fun _ ↦ t) ≃ₘ ofSimpleGraph (⊤ : SimpleGraph (Fin t)) where
  toEquiv := ⟨fun p ↦ p.2, fun a ↦ ⟨0, a⟩, fun ⟨i, _⟩ ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
  map_undir_iff' := by
    rintro ⟨i, a⟩ ⟨j, b⟩; fin_cases i; fin_cases j; simp [SimpleGraph.top_adj]
  map_dir_iff' := by rintro ⟨i, a⟩ ⟨j, b⟩; simp

/-- For `0 = zeroOne`, `0⟦t · 1⟧` is isomorphic to the empty mixed graph on `Fin t`. -/
def matrixGraphZeroOneIsoEmpty (t : ℕ) :
    zeroOne.matrixGraph (fun _ ↦ t) ≃ₘ empty (Fin t) where
  toEquiv := ⟨fun p ↦ p.2, fun a ↦ ⟨0, a⟩, fun ⟨i, _⟩ ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
  map_undir_iff' := by rintro ⟨i, a⟩ ⟨j, b⟩; simp
  map_dir_iff' := by rintro ⟨i, a⟩ ⟨j, b⟩; simp

private lemma sigma_castLE_injective {s : ℕ} (f : Fin s ↪ Fin r) {x : Fin s → ℕ} {y : Fin r → ℕ}
    (hxy : ∀ i, x i ≤ y (f i)) :
    Injective (fun p : Σ i : Fin s, Fin (x i) ↦ (⟨f p.1, Fin.castLE (hxy p.1) p.2⟩ :
      Σ j : Fin r, Fin (y j))) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  obtain rfl : i = j := f.injective (congrArg Sigma.fst h)
  exact congrArg (Sigma.mk i) (Fin.castLE_injective (hxy i) (eq_of_heq (Sigma.mk.inj h).2))

/-- Coordinatewise monotonicity of mixed matrix graphs: `x ≤ y` implies `A⟦x⟧ ⊑ₘ A⟦y⟧`. -/
theorem matrixGraph_isContained_of_le (A : MixedAdjMatrix r) {x y : Fin r → ℕ}
    (hxy : ∀ i, x i ≤ y i) : A.matrixGraph x ⊑ₘ A.matrixGraph y := by
  have hinj := sigma_castLE_injective (Embedding.refl (Fin r)) hxy
  exact isContained_iff_exists_injective.mpr
    ⟨_, hinj, fun _ _ ⟨hne, hU⟩ ↦ Adj.of_undir ⟨fun h ↦ hne (hinj h), hU⟩, fun _ _ hD ↦ hD⟩

/-- When `A` has zero diagonal (`∀ i, A.U i i = 0`), the balanced mixed matrix graph `A⟦t · 1⟧`
is isomorphic to the balanced `t`-blowup `A.toMixedGraph.blowup t`. -/
def matrixGraphConstIsoBlowup (A : MixedAdjMatrix r) (hdiag : ∀ i, A.U i i = 0) (t : ℕ) :
    A.matrixGraph (fun _ ↦ t) ≃ₘ A.toMixedGraph.blowup t where
  toEquiv := Equiv.sigmaEquivProd (Fin r) (Fin t)
  map_undir_iff' := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    change (i ≠ j ∧ A.U i j = 1) ↔ ((⟨i, a⟩ : Σ _ : Fin r, Fin t) ≠ ⟨j, b⟩ ∧ A.U i j = 1)
    exact ⟨fun ⟨hij, hU⟩ ↦ ⟨fun h ↦ hij (congrArg Sigma.fst h), hU⟩,
      fun ⟨_, hU⟩ ↦ ⟨fun hij ↦ by subst hij; have := hdiag i; omega, hU⟩⟩
  map_dir_iff' := by rintro ⟨i, a⟩ ⟨j, b⟩; rfl

/-- A mixed adjacency matrix `A` is **`F`-free** if `A⟦t · 1⟧` is `F`-free for every `t ≥ 1`. -/
def IsFree (A : MixedAdjMatrix r) {W : Type*} (F : MixedGraph W) : Prop :=
  ∀ t : ℕ, 1 ≤ t → F.Free (A.matrixGraph (fun _ ↦ t))

lemma isFree_def (A : MixedAdjMatrix r) {W : Type*} (F : MixedGraph W) :
    A.IsFree F = ∀ t : ℕ, 1 ≤ t → F.Free (A.matrixGraph (fun _ ↦ t)) := rfl

@[grind =] theorem isFree_iff {A : MixedAdjMatrix r} {W : Type*} {F : MixedGraph W} :
    A.IsFree F ↔ ∀ t : ℕ, 1 ≤ t → F.Free (A.matrixGraph (fun _ ↦ t)) := .rfl

/-- A mixed adjacency matrix `A` is **`ℱ`-free** for an indexed family `ℱ` if `A⟦t · 1⟧` is
`ℱ`-free for every `t ≥ 1`. -/
def IsFamilyFree (A : MixedAdjMatrix r) {ι : Type*} {W : ι → Type*}
    (ℱ : (i : ι) → MixedGraph (W i)) : Prop :=
  ∀ t : ℕ, 1 ≤ t → Papers.arxiv_2210_12888.IsFamilyFree ℱ (A.matrixGraph (fun _ ↦ t))

lemma isFamilyFree_def (A : MixedAdjMatrix r) {ι : Type*} {W : ι → Type*}
    (ℱ : (i : ι) → MixedGraph (W i)) :
    A.IsFamilyFree ℱ =
      ∀ t : ℕ, 1 ≤ t → Papers.arxiv_2210_12888.IsFamilyFree ℱ (A.matrixGraph (fun _ ↦ t)) := rfl

@[grind =] theorem isFamilyFree_iff {A : MixedAdjMatrix r} {ι : Type*} {W : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (W i)} :
    A.IsFamilyFree ℱ ↔
      ∀ t : ℕ, 1 ≤ t → Papers.arxiv_2210_12888.IsFamilyFree ℱ (A.matrixGraph (fun _ ↦ t)) := .rfl

@[simp] theorem isFamilyFree_unit (A : MixedAdjMatrix r) {W : Type*} (F : MixedGraph W) :
    A.IsFamilyFree (fun _ : Unit ↦ F) ↔ A.IsFree F := by
  simp [isFamilyFree_iff, isFree_iff]

/-- If `A` is `F`-free, then `A⟦x⟧` is `F`-free for every allocation `x : Fin r → ℕ`. -/
theorem IsFree.free_matrixGraph {A : MixedAdjMatrix r} {W : Type*} {F : MixedGraph W}
    (h : A.IsFree F) (x : Fin r → ℕ) : F.Free (A.matrixGraph x) := fun hc ↦ by
  let t : ℕ := max 1 (Finset.univ.sup x)
  have hle : ∀ i : Fin r, x i ≤ t := fun i ↦
    le_trans (Finset.le_sup (f := x) (Finset.mem_univ i)) (le_max_right _ _)
  exact h t (le_max_left _ _) (hc.trans (A.matrixGraph_isContained_of_le hle))

/-- If `A` is `ℱ`-free, then `A⟦x⟧` is `ℱ`-free for every allocation `x : Fin r → ℕ`. -/
theorem IsFamilyFree.isFamilyFree_matrixGraph {A : MixedAdjMatrix r} {ι : Type*} {W : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (W i)} (h : A.IsFamilyFree ℱ) (x : Fin r → ℕ) :
    Papers.arxiv_2210_12888.IsFamilyFree ℱ (A.matrixGraph x) := fun i ↦
  IsFree.free_matrixGraph (fun t ht ↦ h t ht i) x

end MatrixGraph

section WeightedAndDensity
variable {r : ℕ}

/-- The `ρ`-weighted adjacency matrix `A_ρ = U + ρ · D` of a mixed adjacency matrix `A`. -/
def weightedMat (A : MixedAdjMatrix r) (ρ : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  A.U.map Nat.cast + ρ • A.D.map Nat.cast

lemma weightedMat_def (A : MixedAdjMatrix r) (ρ : ℝ) :
    A.weightedMat ρ = A.U.map Nat.cast + ρ • A.D.map Nat.cast := rfl

@[simp, grind =] theorem weightedMat_apply (A : MixedAdjMatrix r) (ρ : ℝ) (i j : Fin r) :
    A.weightedMat ρ i j = (A.U i j : ℝ) + ρ * (A.D i j : ℝ) := rfl

/-- The symmetric part `sym(A_ρ) = (1 / 2) • (A_ρ + A_ρᵀ)` of the weighted adjacency matrix. -/
noncomputable def symWeightedMat (A : MixedAdjMatrix r) (ρ : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (1 / 2 : ℝ) • (A.weightedMat ρ + (A.weightedMat ρ)ᵀ)

lemma symWeightedMat_def (A : MixedAdjMatrix r) (ρ : ℝ) :
    A.symWeightedMat ρ = (1 / 2 : ℝ) • (A.weightedMat ρ + (A.weightedMat ρ)ᵀ) := rfl

/-- Explicit entry formula for `A.symWeightedMat ρ`. -/
theorem symWeightedMat_apply (A : MixedAdjMatrix r) (ρ : ℝ) (i j : Fin r) :
    A.symWeightedMat ρ i j = (A.U i j : ℝ) + (ρ / 2) * ((A.D i j : ℝ) + (A.D j i : ℝ)) := by
  change (1 / 2 : ℝ) * (A.weightedMat ρ i j + A.weightedMat ρ j i) = _
  rw [weightedMat_apply, weightedMat_apply, A.U_symm j i]; ring

/-- `A.symWeightedMat ρ` is symmetric as a matrix. -/
theorem symWeightedMat_transpose (A : MixedAdjMatrix r) (ρ : ℝ) :
    (A.symWeightedMat ρ)ᵀ = A.symWeightedMat ρ := by
  ext i j; simp only [transpose_apply, symWeightedMat_apply, A.U_symm i j]; ring

/-- Entrywise symmetry of `A.symWeightedMat ρ`. -/
theorem symWeightedMat_symm (A : MixedAdjMatrix r) (ρ : ℝ) (i j : Fin r) :
    A.symWeightedMat ρ i j = A.symWeightedMat ρ j i := by
  rw [symWeightedMat_apply, symWeightedMat_apply, A.U_symm i j]; ring

@[simp] theorem symWeightedMat_diag (A : MixedAdjMatrix r) (ρ : ℝ) (i : Fin r) :
    A.symWeightedMat ρ i i = (A.U i i : ℝ) := by simp [symWeightedMat_apply]

/-- When `A.U i j = 1`, `A.symWeightedMat ρ i j = 1`. -/
theorem symWeightedMat_eq_one_of_U_eq_one (A : MixedAdjMatrix r) (ρ : ℝ) {i j : Fin r}
    (h : A.U i j = 1) : A.symWeightedMat ρ i j = 1 := by
  simp [symWeightedMat_apply, h, A.D_eq_zero_of_U_eq_one h, A.D_transpose_eq_zero_of_U_eq_one h]

/-- When `A.D i j = 2`, `A.symWeightedMat ρ i j = ρ`. -/
theorem symWeightedMat_eq_rho_of_D_eq_two (A : MixedAdjMatrix r) (ρ : ℝ) {i j : Fin r}
    (h : A.D i j = 2) : A.symWeightedMat ρ i j = ρ := by
  rw [symWeightedMat_apply, A.U_eq_zero_of_D_eq_two h, h, A.D_asymm i j (by omega)]; push_cast; ring

/-- When `A.U i j = 0`, `A.D i j = 0`, and `A.D j i = 0`, `A.symWeightedMat ρ i j = 0`. -/
theorem symWeightedMat_eq_zero (A : MixedAdjMatrix r) (ρ : ℝ) {i j : Fin r}
    (hU : A.U i j = 0) (hD₁ : A.D i j = 0) (hD₂ : A.D j i = 0) :
    A.symWeightedMat ρ i j = 0 := by simp [symWeightedMat_apply, hU, hD₁, hD₂]

/-- For `0 ≤ ρ`, every entry of `A.symWeightedMat ρ` is nonnegative. -/
theorem symWeightedMat_nonneg (A : MixedAdjMatrix r) {ρ : ℝ} (hρ : 0 ≤ ρ) (i j : Fin r) :
    0 ≤ A.symWeightedMat ρ i j := by rw [symWeightedMat_apply]; positivity

/-- For `1 ≤ ρ`, every entry of `A.symWeightedMat ρ` is at most `ρ`. -/
theorem symWeightedMat_le (A : MixedAdjMatrix r) {ρ : ℝ} (hρ : 1 ≤ ρ) (i j : Fin r) :
    A.symWeightedMat ρ i j ≤ ρ := by
  rcases A.entry_cases i j with ⟨hU, -, -⟩ | ⟨-, hD, -⟩ | ⟨-, -, hD⟩ | ⟨hU, hD₁, hD₂⟩
  · rw [A.symWeightedMat_eq_one_of_U_eq_one ρ hU]; exact hρ
  · rw [A.symWeightedMat_eq_rho_of_D_eq_two ρ hD]
  · rw [symWeightedMat_symm, A.symWeightedMat_eq_rho_of_D_eq_two ρ hD]
  · rw [A.symWeightedMat_eq_zero ρ hU hD₁ hD₂]; linarith

/-- The undirected quadratic form `yᵀ U y`. -/
def undirQuadForm (A : MixedAdjMatrix r) (y : Fin r → ℝ) : ℝ :=
  dotProduct y (A.U.map Nat.cast *ᵥ y)

lemma undirQuadForm_def (A : MixedAdjMatrix r) (y : Fin r → ℝ) :
    A.undirQuadForm y = dotProduct y (A.U.map Nat.cast *ᵥ y) := rfl

/-- The directed quadratic form `yᵀ D y`. -/
def dirQuadForm (A : MixedAdjMatrix r) (y : Fin r → ℝ) : ℝ :=
  dotProduct y (A.D.map Nat.cast *ᵥ y)

lemma dirQuadForm_def (A : MixedAdjMatrix r) (y : Fin r → ℝ) :
    A.dirQuadForm y = dotProduct y (A.D.map Nat.cast *ᵥ y) := rfl

/-- The `ρ`-weighted quadratic form `yᵀ A_ρ y`. -/
def quadForm (A : MixedAdjMatrix r) (ρ : ℝ) (y : Fin r → ℝ) : ℝ :=
  dotProduct y (A.weightedMat ρ *ᵥ y)

lemma quadForm_def (A : MixedAdjMatrix r) (ρ : ℝ) (y : Fin r → ℝ) :
    A.quadForm ρ y = dotProduct y (A.weightedMat ρ *ᵥ y) := rfl

/-- Linear decomposition `yᵀ A_ρ y = yᵀ U y + ρ · yᵀ D y`. -/
theorem quadForm_eq_add (A : MixedAdjMatrix r) (ρ : ℝ) (y : Fin r → ℝ) :
    A.quadForm ρ y = A.undirQuadForm y + ρ * A.dirQuadForm y := by
  simp only [quadForm_def, undirQuadForm_def, dirQuadForm_def, weightedMat_def, add_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- The quadratic form of `A_ρ` agrees with that of its symmetric part `sym(A_ρ)`. -/
theorem quadForm_eq_symWeightedMat (A : MixedAdjMatrix r) (ρ : ℝ) (y : Fin r → ℝ) :
    A.quadForm ρ y = dotProduct y (A.symWeightedMat ρ *ᵥ y) := by
  have htr : dotProduct y ((A.weightedMat ρ)ᵀ *ᵥ y) = dotProduct y (A.weightedMat ρ *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  simp only [quadForm_def, symWeightedMat_def, smul_mulVec, add_mulVec, dotProduct_smul,
    dotProduct_add, htr, smul_eq_mul]; ring

/-- Double-sum expansion of `A.quadForm ρ y` using `A.symWeightedMat ρ`. -/
theorem quadForm_eq_sum (A : MixedAdjMatrix r) (ρ : ℝ) (y : Fin r → ℝ) :
    A.quadForm ρ y = ∑ i : Fin r, ∑ j : Fin r, y i * A.symWeightedMat ρ i j * y j := by
  rw [quadForm_eq_symWeightedMat]; simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- For any nonnegative vector `y`, `0 ≤ A.dirQuadForm y`. -/
theorem dirQuadForm_nonneg (A : MixedAdjMatrix r) {y : Fin r → ℝ} (hy0 : ∀ i, 0 ≤ y i) :
    0 ≤ A.dirQuadForm y := by
  simp only [dirQuadForm_def, dotProduct, mulVec, map_apply, Finset.mul_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hy0 i) (mul_nonneg (Nat.cast_nonneg _) (hy0 j))

/-- On the standard simplex, `A.dirQuadForm y ≤ 1`. -/
theorem dirQuadForm_le_one (A : MixedAdjMatrix r) {y : Fin r → ℝ} (hy0 : ∀ i, 0 ≤ y i)
    (hysum : ∑ i, y i = 1) : A.dirQuadForm y ≤ 1 := by
  have hsym : A.dirQuadForm y =
      ∑ i : Fin r, ∑ j : Fin r, (y i * y j) * (((A.D i j : ℝ) + (A.D j i : ℝ)) / 2) := by
    have hq := A.quadForm_eq_add 1 y
    rw [one_mul, A.quadForm_eq_sum] at hq
    have hu : A.undirQuadForm y = ∑ i : Fin r, ∑ j : Fin r, y i * (A.U i j : ℝ) * y j := by
      simp only [undirQuadForm_def, dotProduct, mulVec, map_apply, Finset.mul_sum, mul_assoc]
    have hdiff : A.dirQuadForm y =
        (∑ i : Fin r, ∑ j : Fin r, y i * A.symWeightedMat 1 i j * y j) -
          ∑ i : Fin r, ∑ j : Fin r, y i * (A.U i j : ℝ) * y j := by linarith
    rw [hdiff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [symWeightedMat_apply]; ring
  rw [hsym]
  calc
    ∑ i : Fin r, ∑ j : Fin r, (y i * y j) * (((A.D i j : ℝ) + (A.D j i : ℝ)) / 2)
        ≤ ∑ i : Fin r, ∑ j : Fin r, (y i * y j) * 1 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left
              (by have h : (A.D i j : ℝ) + (A.D j i : ℝ) ≤ 2 := by
                    exact_mod_cast A.D_add_D_transpose_le_two i j
                  linarith)
              (mul_nonneg (hy0 i) (hy0 j))
    _ = 1 := by simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, hysum, mul_one]

/-- Quadratic homogeneity of `A.quadForm ρ`. -/
theorem quadForm_smul (A : MixedAdjMatrix r) (ρ c : ℝ) (y : Fin r → ℝ) :
    A.quadForm ρ (c • y) = c ^ 2 * A.quadForm ρ y := by
  simp only [quadForm_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

/-- Polarization expansion of `A.quadForm ρ (y + z)`. -/
theorem quadForm_add (A : MixedAdjMatrix r) (ρ : ℝ) (y z : Fin r → ℝ) :
    A.quadForm ρ (y + z) =
      A.quadForm ρ y + 2 * dotProduct z (A.symWeightedMat ρ *ᵥ y) + A.quadForm ρ z := by
  have hcross : dotProduct y (A.symWeightedMat ρ *ᵥ z) =
      dotProduct z (A.symWeightedMat ρ *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← A.symWeightedMat_transpose ρ, Matrix.vecMul_transpose,
      A.symWeightedMat_transpose, dotProduct_comm]
  simp only [quadForm_eq_symWeightedMat, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hcross]
  ring

/-- `A.quadForm ρ` is continuous on `Fin r → ℝ`. -/
@[fun_prop] theorem continuous_quadForm (A : MixedAdjMatrix r) (ρ : ℝ) :
    Continuous (A.quadForm ρ) := by
  have : A.quadForm ρ = fun y ↦ ∑ i : Fin r, ∑ j : Fin r, y i * A.symWeightedMat ρ i j * y j :=
    funext (A.quadForm_eq_sum ρ)
  rw [this]; fun_prop

/-- The **`ρ`-density** `g_ρ(A)` of a mixed adjacency matrix `A`, defined as the supremum of
`yᵀ A_ρ y` over `Convexity.StdSimplex ℝ (Fin r)` (`0` when `r = 0`). -/
noncomputable def density (A : MixedAdjMatrix r) (ρ : ℝ) : ℝ :=
  sSup (Set.range (fun y : Convexity.StdSimplex ℝ (Fin r) ↦ A.quadForm ρ y.weights))

lemma density_def (A : MixedAdjMatrix r) (ρ : ℝ) :
    A.density ρ =
      sSup (Set.range (fun y : Convexity.StdSimplex ℝ (Fin r) ↦ A.quadForm ρ y.weights)) := rfl

private lemma density_fin_zero (A : MixedAdjMatrix 0) (ρ : ℝ) : A.density ρ = 0 := by
  have he : Set.range (fun y : Convexity.StdSimplex ℝ (Fin 0) ↦ A.quadForm ρ y.weights) = ∅ := by
    ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨y, _⟩; exact Fin.elim0 y.nonempty.some
  rw [density_def, he, Real.sSup_empty]

/-- Set-theoretic expression for `A.density ρ` over probability vectors in `Fin r → ℝ`. -/
theorem density_eq_sSup_setOf (A : MixedAdjMatrix r) (ρ : ℝ) :
    A.density ρ =
      sSup ((fun y ↦ A.quadForm ρ y) '' {y : Fin r → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1}) := by
  rw [density_def]; congr 1
  have hS : {y : Fin r → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1} =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin r) ↦ ⇑t.weights) := by
    ext y; exact Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.symm
  rw [hS, ← Set.range_comp]; rfl

private lemma bddAbove_range_quadForm (A : MixedAdjMatrix r) (ρ : ℝ) :
    BddAbove (Set.range (fun y : Convexity.StdSimplex ℝ (Fin r) ↦ A.quadForm ρ y.weights)) :=
  (isCompact_range ((A.continuous_quadForm ρ).comp
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin r)).continuous)).bddAbove

/-- Every `y : Convexity.StdSimplex ℝ (Fin r)` satisfies `A.quadForm ρ y.weights ≤ A.density ρ`. -/
theorem quadForm_weights_le_density (A : MixedAdjMatrix r) (ρ : ℝ)
    (y : Convexity.StdSimplex ℝ (Fin r)) : A.quadForm ρ y.weights ≤ A.density ρ :=
  le_csSup (A.bddAbove_range_quadForm ρ) ⟨y, rfl⟩

/-- Every probability vector `y : Fin r → ℝ` satisfies `A.quadForm ρ y ≤ A.density ρ`. -/
theorem quadForm_le_density (A : MixedAdjMatrix r) (ρ : ℝ) {y : Fin r → ℝ}
    (hy0 : ∀ i, 0 ≤ y i) (hysum : ∑ i, y i = 1) : A.quadForm ρ y ≤ A.density ρ := by
  obtain ⟨t, rfl⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hy0, hysum⟩
  exact A.quadForm_weights_le_density ρ t

/-- For `0 < r`, `A.density ρ` is attained by a probability vector `y : Fin r → ℝ`. -/
theorem exists_quadForm_eq_density (hr : 0 < r) (A : MixedAdjMatrix r) (ρ : ℝ) :
    ∃ y : Fin r → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧ A.quadForm ρ y = A.density ρ := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hcont : Continuous (fun y : Convexity.StdSimplex ℝ (Fin r) ↦ A.quadForm ρ y.weights) :=
    (A.continuous_quadForm ρ).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin r)).continuous
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  exact ⟨t.weights, t.weights_nonneg, t.total_of_fintype,
    le_antisymm (A.quadForm_weights_le_density ρ t)
      (csSup_le (Set.range_nonempty _) fun _ ⟨s, hs⟩ ↦ hs ▸ ht (Set.mem_univ s))⟩

/-- Upper-bound characterization of `A.density ρ` for `0 < r`. -/
theorem density_le_iff (hr : 0 < r) (A : MixedAdjMatrix r) (ρ c : ℝ) :
    A.density ρ ≤ c ↔
      ∀ y : Fin r → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 → A.quadForm ρ y ≤ c :=
  ⟨fun h _ hy0 hysum ↦ (A.quadForm_le_density ρ hy0 hysum).trans h, fun h ↦
    let ⟨y, hy0, hysum, hy⟩ := A.exists_quadForm_eq_density hr ρ; hy ▸ h y hy0 hysum⟩

/-- `A.density ρ` is always nonnegative (evaluating at a basis vector uses `D_ii = 0`). -/
theorem density_nonneg (A : MixedAdjMatrix r) (ρ : ℝ) : 0 ≤ A.density ρ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [A.density_fin_zero]
  · let i₀ : Fin r := ⟨0, hr⟩
    have h0 : ∀ i : Fin r, 0 ≤ (Pi.single i₀ (1 : ℝ) : Fin r → ℝ) i := fun i ↦ by
      by_cases hi : i = i₀ <;> simp [hi]
    have hq : A.quadForm ρ (Pi.single i₀ (1 : ℝ)) = (A.U i₀ i₀ : ℝ) := by
      rw [quadForm_eq_sum]; simp [Pi.single_apply]
    exact (Nat.cast_nonneg _).trans (hq ▸ A.quadForm_le_density ρ h0 (by simp))

/-- Crude strict density bound: for `0 < r` and `1 < ρ`, `A.density ρ < ρ`. -/
theorem density_lt_of_one_lt (hr : 0 < r) (A : MixedAdjMatrix r) {ρ : ℝ} (hρ : 1 < ρ) :
    A.density ρ < ρ := by
  obtain ⟨y, hy0, hysum, hy⟩ := A.exists_quadForm_eq_density hr ρ
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, 0 < y i₀ := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hall i]
  rw [← hy, quadForm_eq_sum]
  have hterm : ∀ i j : Fin r, y i * A.symWeightedMat ρ i j * y j ≤ y i * ρ * y j := fun i j ↦ by
    have := mul_le_mul_of_nonneg_left (A.symWeightedMat_le hρ.le i j) (mul_nonneg (hy0 i) (hy0 j))
    linarith
  have hdiag : y i₀ * A.symWeightedMat ρ i₀ i₀ * y i₀ < y i₀ * ρ * y i₀ := by
    rw [symWeightedMat_diag]
    have hU : (A.U i₀ i₀ : ℝ) < ρ := lt_of_le_of_lt (by exact_mod_cast A.U_le_one i₀ i₀) hρ
    linarith [mul_lt_mul_of_pos_left hU (mul_pos hi₀ hi₀)]
  have hlt := Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j)
    ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ ↦ hterm i₀ j) ⟨i₀, Finset.mem_univ _, hdiag⟩⟩
  have hrhs : ∑ i : Fin r, ∑ j : Fin r, y i * ρ * y j = ρ := by
    simp_rw [← Finset.mul_sum, hysum, mul_one, ← Finset.sum_mul, hysum, one_mul]
  linarith

@[simp] theorem density_cliqueOne (ρ : ℝ) : cliqueOne.density ρ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [density_le_iff Nat.zero_lt_one]; intro y _ hysum
    rw [Fin.sum_univ_one] at hysum; simp [quadForm_eq_sum, symWeightedMat_apply, hysum]
  · have hq : cliqueOne.quadForm ρ (fun _ ↦ 1) = 1 := by
      simp [quadForm_eq_sum, symWeightedMat_apply]
    exact hq ▸ cliqueOne.quadForm_le_density ρ (fun _ ↦ zero_le_one) (by simp)

@[simp] theorem density_zeroOne (ρ : ℝ) : zeroOne.density ρ = 0 := by
  refine le_antisymm ?_ (zeroOne.density_nonneg ρ)
  rw [density_le_iff Nat.zero_lt_one]; intro y _ _; simp [quadForm_eq_sum, symWeightedMat_apply]

/-- `A.density` is monotone nondecreasing in `ρ`. -/
theorem monotone_density (A : MixedAdjMatrix r) : Monotone A.density := by
  intro ρ₁ ρ₂ hρ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [A.density_fin_zero, A.density_fin_zero]
  · rw [density_le_iff hr]; intro y hy0 hysum
    nlinarith [A.quadForm_eq_add ρ₁ y, A.quadForm_eq_add ρ₂ y, A.dirQuadForm_nonneg hy0,
      A.quadForm_le_density ρ₂ hy0 hysum]

/-- Step bound `g_{ρ + ε}(A) ≤ g_ρ(A) + ε` for every `0 ≤ ε`. -/
theorem density_add_le (A : MixedAdjMatrix r) {ρ ε : ℝ} (hε : 0 ≤ ε) :
    A.density (ρ + ε) ≤ A.density ρ + ε := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [A.density_fin_zero, A.density_fin_zero]; linarith
  · rw [density_le_iff hr]; intro y hy0 hysum
    have h1 : A.quadForm (ρ + ε) y = A.quadForm ρ y + ε * A.dirQuadForm y := by
      rw [quadForm_eq_add, quadForm_eq_add]; ring
    nlinarith [A.quadForm_le_density ρ hy0 hysum, A.dirQuadForm_le_one hy0 hysum]

/-- `A.density` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_density (A : MixedAdjMatrix r) : LipschitzWith 1 A.density := by
  rw [lipschitzWith_iff_dist_le_mul]; intro ρ₁ ρ₂
  wlog hle : ρ₁ ≤ ρ₂ generalizing ρ₁ ρ₂
  · rw [dist_comm, dist_comm ρ₁ ρ₂]; exact this ρ₂ ρ₁ (le_of_not_ge hle)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr (A.monotone_density hle)), abs_of_nonpos (sub_nonpos.mpr hle)]
  have h2 : A.density ρ₂ ≤ A.density ρ₁ + (ρ₂ - ρ₁) := by
    simpa [add_sub_cancel] using A.density_add_le (ρ := ρ₁) (sub_nonneg.mpr hle)
  linarith

/-- `g_ρ(A)` is continuous in `ρ` on all of `ℝ`. -/
@[fun_prop] theorem continuous_density (A : MixedAdjMatrix r) : Continuous A.density :=
  A.lipschitzWith_density.continuous

end WeightedAndDensity

section PrincipalAndCondensed
variable {r s : ℕ}

/-- Restriction of a mixed adjacency matrix `A` along an index embedding `f : Fin s ↪ Fin r`. -/
def restrict (A : MixedAdjMatrix r) (f : Fin s ↪ Fin r) : MixedAdjMatrix s where
  U := Matrix.of fun i j ↦ A.U (f i) (f j)
  D := Matrix.of fun i j ↦ A.D (f i) (f j)
  U_symm i j := A.U_symm (f i) (f j); U_mem i j := A.U_mem (f i) (f j)
  D_mem i j := A.D_mem (f i) (f j); D_asymm i j := A.D_asymm (f i) (f j)
  disjoint_U_D i j := A.disjoint_U_D (f i) (f j)

@[simp, grind =] theorem restrict_U (A : MixedAdjMatrix r) (f : Fin s ↪ Fin r) (i j : Fin s) :
    (A.restrict f).U i j = A.U (f i) (f j) := rfl

@[simp, grind =] theorem restrict_D (A : MixedAdjMatrix r) (f : Fin s ↪ Fin r) (i j : Fin s) :
    (A.restrict f).D i j = A.D (f i) (f j) := rfl

@[simp] theorem restrict_symWeightedMat_apply (A : MixedAdjMatrix r) (f : Fin s ↪ Fin r) (ρ : ℝ)
    (i j : Fin s) : (A.restrict f).symWeightedMat ρ i j = A.symWeightedMat ρ (f i) (f j) := by
  simp [symWeightedMat_apply]

private lemma sum_extend_zero (f : Fin s ↪ Fin r) (y : Fin s → ℝ) :
    ∑ j : Fin r, Function.extend f y 0 j = ∑ i : Fin s, y i := by
  classical
  have hsupp : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      j ∉ Finset.univ.map f → Function.extend f y 0 j = 0 := fun j _ hj ↦
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)
  rw [← Finset.sum_subset (Finset.subset_univ _) hsupp, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ f.injective.extend_apply y 0 i

/-- The quadratic form of `A.restrict f` at `y` equals that of `A` at `Function.extend f y 0`. -/
theorem quadForm_restrict (A : MixedAdjMatrix r) (f : Fin s ↪ Fin r) (ρ : ℝ) (y : Fin s → ℝ) :
    (A.restrict f).quadForm ρ y = A.quadForm ρ (Function.extend f y 0) := by
  classical
  rw [quadForm_eq_sum, quadForm_eq_sum]
  have hzero : ∀ a : Fin r, a ∉ Finset.univ.map f → Function.extend f y 0 a = 0 := fun a ha ↦
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ ha (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))
    (fun a _ ha ↦ by simp [hzero a ha]), Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))
    (fun b _ hb ↦ by simp [hzero b hb]), Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [f.injective.extend_apply]

/-- Restriction cannot increase `ρ`-density. -/
theorem density_restrict_le (A : MixedAdjMatrix r) (f : Fin s ↪ Fin r) (ρ : ℝ) :
    (A.restrict f).density ρ ≤ A.density ρ := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [(A.restrict f).density_fin_zero]; exact A.density_nonneg ρ
  · rw [density_le_iff hs]; intro y hy0 hysum
    rw [A.quadForm_restrict f ρ y]
    have h0 : ∀ j : Fin r, 0 ≤ Function.extend f y 0 j := fun j ↦ by
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := hj; rw [f.injective.extend_apply]; exact hy0 i
      · simp [Function.extend_apply' _ _ _ hj]
    exact A.quadForm_le_density ρ h0 (by rw [sum_extend_zero f y, hysum])

/-- Subgraph containment of a restricted mixed matrix graph into the parent mixed matrix graph. -/
theorem matrixGraph_restrict_isContained (A : MixedAdjMatrix r) (f : Fin s ↪ Fin r)
    (x : Fin s → ℕ) (y : Fin r → ℕ) (hxy : ∀ i, x i ≤ y (f i)) :
    (A.restrict f).matrixGraph x ⊑ₘ A.matrixGraph y := by
  have hinj := sigma_castLE_injective f hxy
  exact isContained_iff_exists_injective.mpr
    ⟨_, hinj, fun _ _ ⟨hne, hU⟩ ↦ Adj.of_undir ⟨fun h ↦ hne (hinj h), hU⟩, fun _ _ hD ↦ hD⟩

/-- `A'` is a **principal submatrix** of `A` if `A'` is obtained by restricting `A` along an
order-preserving embedding `Fin s ↪o Fin r`. -/
def IsPrincipalSubmatrix (A' : MixedAdjMatrix s) (A : MixedAdjMatrix r) : Prop :=
  ∃ f : Fin s ↪o Fin r, A' = A.restrict f.toEmbedding

lemma isPrincipalSubmatrix_def (A' : MixedAdjMatrix s) (A : MixedAdjMatrix r) :
    IsPrincipalSubmatrix A' A = ∃ f : Fin s ↪o Fin r, A' = A.restrict f.toEmbedding := rfl

/-- `A'` is a **proper principal submatrix** of `A` if `0 < s < r` and `A'` is a principal
submatrix of `A`. -/
def IsProperPrincipalSubmatrix (A' : MixedAdjMatrix s) (A : MixedAdjMatrix r) : Prop :=
  0 < s ∧ s < r ∧ IsPrincipalSubmatrix A' A

lemma isProperPrincipalSubmatrix_def (A' : MixedAdjMatrix s) (A : MixedAdjMatrix r) :
    IsProperPrincipalSubmatrix A' A = (0 < s ∧ s < r ∧ IsPrincipalSubmatrix A' A) := rfl

/-- A mixed adjacency matrix `A` of size `r > 0` is **condensed with respect to `ρ`** if every
nonempty proper principal submatrix has strictly smaller `ρ`-density. -/
def IsCondensed (A : MixedAdjMatrix r) (ρ : ℝ) : Prop :=
  0 < r ∧ ∀ (s : ℕ) (f : Fin s ↪o Fin r), 0 < s → s < r →
    (A.restrict f.toEmbedding).density ρ < A.density ρ

lemma isCondensed_def (A : MixedAdjMatrix r) (ρ : ℝ) :
    A.IsCondensed ρ =
      (0 < r ∧ ∀ (s : ℕ) (f : Fin s ↪o Fin r), 0 < s → s < r →
        (A.restrict f.toEmbedding).density ρ < A.density ρ) := rfl

/-- Characterization of `IsCondensed` via `IsProperPrincipalSubmatrix`. -/
theorem isCondensed_iff_forall_proper (A : MixedAdjMatrix r) (ρ : ℝ) :
    A.IsCondensed ρ ↔
      0 < r ∧ ∀ {s : ℕ} (A' : MixedAdjMatrix s),
        IsProperPrincipalSubmatrix A' A → A'.density ρ < A.density ρ :=
  ⟨fun ⟨hr, h⟩ ↦ ⟨hr, fun _ ⟨hs, hsr, f, hEq⟩ ↦ hEq ▸ h _ f hs hsr⟩,
    fun ⟨hr, h⟩ ↦ ⟨hr, fun _ f hs hsr ↦ h (A.restrict f.toEmbedding) ⟨hs, hsr, f, rfl⟩⟩⟩

/-- Every size-1 mixed adjacency matrix is condensed with respect to every `ρ`. -/
theorem isCondensed_of_size_one (A : MixedAdjMatrix 1) (ρ : ℝ) : A.IsCondensed ρ :=
  ⟨Nat.zero_lt_one, fun _ _ hs hsr ↦ by omega⟩

/-- Every mixed adjacency matrix of positive size admits a condensed principal submatrix with the
same `ρ`-density (`A ⟶_sub A'`). -/
theorem exists_condensed_principal_submatrix (hr : 0 < r) (A : MixedAdjMatrix r) (ρ : ℝ) :
    ∃ (s : ℕ) (f : Fin s ↪o Fin r),
      0 < s ∧ (A.restrict f.toEmbedding).IsCondensed ρ ∧
        (A.restrict f.toEmbedding).density ρ = A.density ρ := by
  classical
  let P : ℕ → Prop := fun k ↦
    0 < k ∧ ∃ f : Fin k ↪o Fin r, (A.restrict f.toEmbedding).density ρ = A.density ρ
  have hP : ∃ k, P k := ⟨r, hr, RelEmbedding.refl _, by
    have : A.restrict (RelEmbedding.refl (· ≤ ·) : Fin r ↪o Fin r).toEmbedding = A := by
      ext i j <;> rfl
    rw [this]⟩
  obtain ⟨hk, f, hf⟩ := Nat.find_spec hP
  refine ⟨Nat.find hP, f, hk, ⟨hk, fun k' g hk' hk'k ↦ ?_⟩, hf⟩
  have hle := (A.restrict f.toEmbedding).density_restrict_le g.toEmbedding ρ
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hcomp : A.restrict (g.trans f).toEmbedding =
      (A.restrict f.toEmbedding).restrict g.toEmbedding := by ext i j <;> rfl
  have hmin : Nat.find hP ≤ k' := Nat.find_min' hP ⟨hk', g.trans f, by rw [hcomp, heq, hf]⟩
  omega

end PrincipalAndCondensed

section SizeTwoWitnesses

/-- Concrete size-2 mixed adjacency matrix with a single directed arc `0 → 1`. -/
def dirEdgeTwo : MixedAdjMatrix 2 where
  U := 0; D := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0
  U_symm _ _ := rfl; U_mem _ _ := Or.inl rfl
  D_mem i j := by simp only [Matrix.of_apply]; split_ifs <;> simp
  D_asymm i j h := by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] at h ⊢
  disjoint_U_D _ _ := Or.inl rfl

/-- Concrete size-2 zero mixed adjacency matrix. -/
def zeroTwo : MixedAdjMatrix 2 where
  U := 0; D := 0; U_symm _ _ := rfl; U_mem _ _ := Or.inl rfl; D_mem _ _ := Or.inl rfl
  D_asymm _ _ h := (h rfl).elim; disjoint_U_D _ _ := Or.inl rfl

/-- Non-vacuity witness on `Fin 2`: `dirEdgeTwo` is condensed for every `ρ > 0`. -/
theorem isCondensed_dirEdgeTwo {ρ : ℝ} (hρ : 0 < ρ) : dirEdgeTwo.IsCondensed ρ := by
  refine ⟨by norm_num, fun s f hs hsr ↦ ?_⟩
  obtain rfl : s = 1 := by omega
  have hsub : dirEdgeTwo.restrict f.toEmbedding = zeroOne := by
    ext i j <;> (fin_cases i; fin_cases j; simp [zeroOne, dirEdgeTwo])
  rw [hsub, density_zeroOne]
  have hmid : dirEdgeTwo.quadForm ρ (fun _ ↦ (1 / 2 : ℝ)) = ρ / 2 := by
    rw [quadForm_eq_sum]; simp [Fin.sum_univ_two, symWeightedMat_apply, dirEdgeTwo]; ring
  linarith [hmid ▸ dirEdgeTwo.quadForm_le_density ρ (fun _ ↦ by norm_num) (by norm_num)]

/-- Non-tautology witness on `Fin 2`: `zeroTwo` is not condensed for any `ρ`. -/
theorem not_isCondensed_zeroTwo (ρ : ℝ) : ¬ zeroTwo.IsCondensed ρ := by
  intro ⟨_, h⟩
  let f : Fin 1 ↪o Fin 2 := ⟨⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩,
    fun {a b} ↦ by fin_cases a; fin_cases b; simp⟩
  have hlt := h 1 f Nat.zero_lt_one (by norm_num)
  have h0 : zeroTwo.density ρ = 0 := le_antisymm
    ((density_le_iff (by norm_num) zeroTwo ρ 0).mpr fun _ _ _ ↦ by
      simp [quadForm_eq_sum, symWeightedMat_apply, zeroTwo]) (zeroTwo.density_nonneg ρ)
  have h1 : (zeroTwo.restrict f.toEmbedding).density ρ = 0 := by
    have : zeroTwo.restrict f.toEmbedding = zeroOne := by ext i j <;> rfl
    rw [this, density_zeroOne]
  linarith

end SizeTwoWitnesses

end MixedAdjMatrix

end Papers.arxiv_2210_12888
