module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, "MAD Phase Transitions in
   the Oriented Chromatic Number", arXiv:2607.22915, https://arxiv.org/abs/2607.22915. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22915.SmallestCounterexample

/-!
# Extended Digraphs $\mathrm{ex}_d(G, \sigma)$ and Homomorphism Equivalence

This module formalizes the extended digraph construction $\mathrm{ex}_d(G, \sigma)$ from
Section 2 (`paper.tex:287-302`) and its structural and homomorphism properties from Section 3.1
(`Lemma: extendedEquiv`, `paper.tex:456-527`, and `paper.tex:662-675`) of Alexander Clow,
*MAD Phase Transitions in the Oriented Chromatic Number* (`arXiv:2607.22915`):

1. **Canonical order-independent extended digraph `exDigraph D d`**: replaces each vertex `u` with
   `3 ≤ digraphTotalDegree D u ≤ 3 * d - 1` by subdividing degree-`2` vertices `(u, v, w)` for
   all `v ∈ N⁻(u)` and `w ∈ N⁺(u)`.
2. **Iterative elimination process `exDigraphSeq D d ord` and ordering invariance**: defines the
   step-by-step elimination sequence along a vertex ordering `ord` (`paper.tex:287-296`) and
   proves `exDigraphSeq_iso_exDigraph` and `exDigraphSeq_iso_of_indep` (`paper.tex:299-300`).
3. **Vertex bound and `d`-degeneracy**: `exDigraph_card_le` proves
   `|V(ex_d(D))| ≤ (1 + 9 * d^2 / 4) * |V|` (`paper.tex:662-672`), and
   `exDigraph_isSubgraphDegenerate` proves `d`-degeneracy of `ex_d(D)` (`paper.tex:673`).
4. **Homomorphism equivalence (`Lemma: extendedEquiv`)**: `extendedEquiv` and
   `extendedEquiv_seq` prove `D → T` iff `ex_d(D) → T` for `(3 * d - 1, 1)`-comprehensive
   targets `T` when vertices of degree `≤ 3 * d - 1` form an independent set without sources/sinks.

## Main declarations

- `IsLowElimVertex`, `ExKeep`, `ExSubdiv`, `ExVertex`, `exDigraph`
- `exDigraph_isOriented`, `exDigraph_totalDegree_inr`, `exDigraph_totalDegree_inl_ge`
- `ExSeqState`, `exDigraphSeq`, `exDigraphSeq_iso_exDigraph`, `exDigraphSeq_iso_of_indep`
- `exDigraph_card_le`, `exDigraph_isSubgraphDegenerate`
- `extendedEquiv`, `extendedEquiv_seq`

## Source correspondence

- `paper.tex` (`arXiv:2607.22915`):
  - Section 2 (`paper.tex:287-302`): `exDigraphSeq`, `exDigraph`, `exDigraphSeq_iso_exDigraph`,
    `exDigraphSeq_iso_of_indep`.
  - `Lemma: extendedEquiv` (`paper.tex:456-527`): `extendedEquiv`, `extendedEquiv_seq`.
  - Section 3.1 (`paper.tex:662-675`): `exDigraph_card_le`, `exDigraph_isSubgraphDegenerate`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2607_22915

/-! ### 1. Canonical Extended Digraph `exDigraph D d` -/

section CanonicalExtendedDigraph

variable {V : Type*}

/-- Predicate identifying vertices whose total degree lies in `[3, 3 * d - 1]`, which are
eliminated and replaced by subdividing degree-`2` vertices in `ex_d(D)`. -/
def IsLowElimVertex [Fintype V] (D : Digraph V) (d : ℕ) (v : V) : Prop :=
  3 ≤ digraphTotalDegree D v ∧ digraphTotalDegree D v ≤ 3 * d - 1

/-- Definitional unfolding of `IsLowElimVertex`. -/
lemma isLowElimVertex_def [Fintype V] (D : Digraph V) (d : ℕ) (v : V) :
    IsLowElimVertex D d v =
      (3 ≤ digraphTotalDegree D v ∧ digraphTotalDegree D v ≤ 3 * d - 1) := rfl

/-- Original vertices retained in the canonical extended digraph `exDigraph D d`. -/
abbrev ExKeep [Fintype V] (D : Digraph V) (d : ℕ) : Type _ :=
  {v : V // ¬ IsLowElimVertex D d v}

/-- Subdividing degree-`2` vertices `(u, v, w)` replacing an eliminated vertex `u` for each
in-neighbor `v` and out-neighbor `w` of `u`. -/
abbrev ExSubdiv [Fintype V] (D : Digraph V) (d : ℕ) : Type _ :=
  {p : V × V × V // IsLowElimVertex D d p.1 ∧ D.Adj p.2.1 p.1 ∧ D.Adj p.1 p.2.2}

/-- Vertex type of the canonical extended digraph `exDigraph D d`. -/
abbrev ExVertex [Fintype V] (D : Digraph V) (d : ℕ) : Type _ :=
  ExKeep D d ⊕ ExSubdiv D d

/-- Noncomputable `Fintype` instance on `ExKeep D d` derived from `[Fintype V]`. -/
noncomputable instance instFintypeExKeep [Fintype V] (D : Digraph V) (d : ℕ) :
    Fintype (ExKeep D d) :=
  Fintype.ofFinite _

/-- Noncomputable `Fintype` instance on `ExSubdiv D d` derived from `[Fintype V]`. -/
noncomputable instance instFintypeExSubdiv [Fintype V] (D : Digraph V) (d : ℕ) :
    Fintype (ExSubdiv D d) :=
  Fintype.ofFinite _

/-- Decidability instance for `IsLowElimVertex D d`. -/
noncomputable instance instDecidablePredIsLowElimVertex [Fintype V] (D : Digraph V) (d : ℕ) :
    DecidablePred (IsLowElimVertex D d) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Canonical order-independent extended digraph `exDigraph D d` (`paper.tex:287-302`). -/
def exDigraph [Fintype V] (D : Digraph V) (d : ℕ) : Digraph (ExVertex D d) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => D.Adj a.1 b.1
    | Sum.inl v, Sum.inr p => v.1 = p.1.2.1
    | Sum.inr p, Sum.inl w => w.1 = p.1.2.2
    | Sum.inr _, Sum.inr _ => False

@[simp]
lemma exDigraph_adj_inl_inl [Fintype V] (D : Digraph V) (d : ℕ)
    (a b : ExKeep D d) :
    (exDigraph D d).Adj (Sum.inl a) (Sum.inl b) ↔ D.Adj a.1 b.1 := Iff.rfl

@[simp]
lemma exDigraph_adj_inl_inr [Fintype V] (D : Digraph V) (d : ℕ)
    (v : ExKeep D d) (p : ExSubdiv D d) :
    (exDigraph D d).Adj (Sum.inl v) (Sum.inr p) ↔ v.1 = p.1.2.1 := Iff.rfl

@[simp]
lemma exDigraph_adj_inr_inl [Fintype V] (D : Digraph V) (d : ℕ)
    (p : ExSubdiv D d) (w : ExKeep D d) :
    (exDigraph D d).Adj (Sum.inr p) (Sum.inl w) ↔ w.1 = p.1.2.2 := Iff.rfl

@[simp]
lemma exDigraph_adj_inr_inr [Fintype V] (D : Digraph V) (d : ℕ)
    (p q : ExSubdiv D d) :
    ¬ (exDigraph D d).Adj (Sum.inr p) (Sum.inr q) := not_false

/-- `exDigraph D d` is oriented whenever `D` is oriented. -/
theorem exDigraph_isOriented [Fintype V] {D : Digraph V} (hDor : D.IsOriented) (d : ℕ) :
    (exDigraph D d).IsOriented := by
  intro x y hxy hyx
  cases x with
  | inl a =>
    cases y with
    | inl b => exact hDor.not_adj_symm hxy hyx
    | inr p =>
      dsimp [exDigraph] at hxy hyx
      have h1 : D.Adj a.1 p.1.1 := hxy ▸ p.2.2.1
      have h2 : D.Adj p.1.1 a.1 := hyx ▸ p.2.2.2
      exact hDor.not_adj_symm h1 h2
  | inr p =>
    cases y with
    | inl b =>
      dsimp [exDigraph] at hxy hyx
      have h1 : D.Adj p.1.1 b.1 := hxy ▸ p.2.2.2
      have h2 : D.Adj b.1 p.1.1 := hyx ▸ p.2.2.1
      exact hDor.not_adj_symm h1 h2
    | inr _ => exact hxy

/-- `exDigraph D d` is an orientation of its underlying simple graph. -/
theorem exDigraph_isOrientationOf [Fintype V] {D : Digraph V} (hDor : D.IsOriented) (d : ℕ) :
    (exDigraph D d).IsOrientationOf (exDigraph D d).toSimpleGraphInclusive := by
  rw [Digraph.isOrientationOf_iff]
  exact ⟨exDigraph_isOriented hDor d, rfl⟩

/-- When no neighbor of an eliminated vertex is eliminated, every subdividing vertex `Sum.inr p`
has out-degree `1` in `exDigraph D d`. -/
theorem exDigraph_outDegree_inr [Fintype V] {D : Digraph V} {d : ℕ}
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) → ¬ IsLowElimVertex D d v)
    (p : ExSubdiv D d) :
    (exDigraph D d).outDegree (Sum.inr p) = 1 := by
  classical
  have hw_keep : ¬ IsLowElimVertex D d p.1.2.2 := hsep p.1.1 p.1.2.2 p.2.1 (Or.inl p.2.2.2)
  let w₀ : ExKeep D d := ⟨p.1.2.2, hw_keep⟩
  rw [Digraph.outDegree_eq_card_filter]
  have heq : (Finset.univ.filter fun y : ExVertex D d ↦ (exDigraph D d).Adj (Sum.inr p) y) =
      {Sum.inl w₀} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    cases y with
    | inl b =>
      dsimp [exDigraph]
      exact ⟨fun h ↦ congrArg Sum.inl (Subtype.ext h), fun h ↦ congrArg Subtype.val (Sum.inl.inj h)⟩
    | inr _ => simp [exDigraph]
  rw [heq, Finset.card_singleton]

/-- When no neighbor of an eliminated vertex is eliminated, every subdividing vertex `Sum.inr p`
has in-degree `1` in `exDigraph D d`. -/
theorem exDigraph_inDegree_inr [Fintype V] {D : Digraph V} {d : ℕ}
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) → ¬ IsLowElimVertex D d v)
    (p : ExSubdiv D d) :
    (exDigraph D d).inDegree (Sum.inr p) = 1 := by
  classical
  have hv_keep : ¬ IsLowElimVertex D d p.1.2.1 := hsep p.1.1 p.1.2.1 p.2.1 (Or.inr p.2.2.1)
  let v₀ : ExKeep D d := ⟨p.1.2.1, hv_keep⟩
  rw [Digraph.inDegree_eq_card_filter]
  have heq : (Finset.univ.filter fun x : ExVertex D d ↦ (exDigraph D d).Adj x (Sum.inr p)) =
      {Sum.inl v₀} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    cases x with
    | inl a =>
      dsimp [exDigraph]
      exact ⟨fun h ↦ congrArg Sum.inl (Subtype.ext h), fun h ↦ congrArg Subtype.val (Sum.inl.inj h)⟩
    | inr _ => simp [exDigraph]
  rw [heq, Finset.card_singleton]

/-- Every subdividing vertex `Sum.inr p` has total degree `2` in `exDigraph D d`. -/
theorem exDigraph_totalDegree_inr [Fintype V] {D : Digraph V} {d : ℕ}
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) → ¬ IsLowElimVertex D d v)
    (p : ExSubdiv D d) :
    digraphTotalDegree (exDigraph D d) (Sum.inr p) = 2 := by
  rw [digraphTotalDegree_def, exDigraph_outDegree_inr hsep p, exDigraph_inDegree_inr hsep p]

/-- Lower bound on `digraphTotalDegree (exDigraph D d) (Sum.inl a)` when eliminated vertices have
both an in-neighbor and an out-neighbor in `D`. -/
theorem exDigraph_totalDegree_inl_ge [Fintype V] {D : Digraph V} (hDor : D.IsOriented) {d : ℕ}
    (hno_oneway : ∀ u, IsLowElimVertex D d u → 1 ≤ D.outDegree u ∧ 1 ≤ D.inDegree u)
    (a : ExKeep D d) :
    digraphTotalDegree D a.1 ≤ digraphTotalDegree (exDigraph D d) (Sum.inl a) := by
  classical
  have hout_le : D.outDegree a.1 ≤ (exDigraph D d).outDegree (Sum.inl a) := by
    rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    have hex_w : ∀ u : V, IsLowElimVertex D d u → ∃ w : V, D.Adj u w := by
      intro u hu
      have hpos : 0 < D.outDegree u := by have := (hno_oneway u hu).1; omega
      rw [Digraph.outDegree_eq_card_filter, Finset.card_pos] at hpos
      obtain ⟨w, hw⟩ := hpos
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
    let f : V → ExVertex D d := fun u ↦
      if hu : IsLowElimVertex D d u then
        if hau : D.Adj a.1 u then
          Sum.inr ⟨(u, a.1, (hex_w u hu).choose), hu, hau, (hex_w u hu).choose_spec⟩
        else
          Sum.inl a
      else
        Sum.inl ⟨u, hu⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro u hu
      have hau : D.Adj a.1 u := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]
      by_cases hlu : IsLowElimVertex D d u
      · simp only [hlu, hau, ↓reduceDIte]; rfl
      · simp only [hlu, ↓reduceDIte]; exact hau
    · intro u₁ hu₁ u₂ hu₂ heq
      have hau₁ : D.Adj a.1 u₁ := (Finset.mem_filter.mp hu₁).2
      have hau₂ : D.Adj a.1 u₂ := (Finset.mem_filter.mp hu₂).2
      by_cases hlu₁ : IsLowElimVertex D d u₁ <;> by_cases hlu₂ : IsLowElimVertex D d u₂
      · simp only [f, hlu₁, hau₁, hlu₂, hau₂, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq,
          Prod.mk.injEq] at heq
        exact heq.1
      · simp [f, hlu₁, hau₁, hlu₂] at heq
      · simp [f, hlu₁, hau₂, hlu₂] at heq
      · simp only [f, hlu₁, hlu₂, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at heq
        exact heq
  have hin_le : D.inDegree a.1 ≤ (exDigraph D d).inDegree (Sum.inl a) := by
    rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
    have hex_v : ∀ u : V, IsLowElimVertex D d u → ∃ v : V, D.Adj v u := by
      intro u hu
      have hpos : 0 < D.inDegree u := by have := (hno_oneway u hu).2; omega
      rw [Digraph.inDegree_eq_card_filter, Finset.card_pos] at hpos
      obtain ⟨v, hv⟩ := hpos
      exact ⟨v, (Finset.mem_filter.mp hv).2⟩
    let f : V → ExVertex D d := fun u ↦
      if hu : IsLowElimVertex D d u then
        if hua : D.Adj u a.1 then
          Sum.inr ⟨(u, (hex_v u hu).choose, a.1), hu, (hex_v u hu).choose_spec, hua⟩
        else
          Sum.inl a
      else
        Sum.inl ⟨u, hu⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro u hu
      have hua : D.Adj u a.1 := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]
      by_cases hlu : IsLowElimVertex D d u
      · simp only [hlu, hua, ↓reduceDIte]; rfl
      · simp only [hlu, ↓reduceDIte]; exact hua
    · intro u₁ hu₁ u₂ hu₂ heq
      have hua₁ : D.Adj u₁ a.1 := (Finset.mem_filter.mp hu₁).2
      have hua₂ : D.Adj u₂ a.1 := (Finset.mem_filter.mp hu₂).2
      by_cases hlu₁ : IsLowElimVertex D d u₁ <;> by_cases hlu₂ : IsLowElimVertex D d u₂
      · simp only [f, hlu₁, hua₁, hlu₂, hua₂, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq,
          Prod.mk.injEq] at heq
        exact heq.1
      · simp [f, hlu₁, hua₁, hlu₂] at heq
      · simp [f, hlu₁, hua₂, hlu₂] at heq
      · simp only [f, hlu₁, hlu₂, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at heq
        exact heq
  have _ := hDor
  rw [digraphTotalDegree_def, digraphTotalDegree_def]
  omega

/-- If a retained vertex `a : ExKeep D d` has no neighbor `u` with `IsLowElimVertex D d u`, then
its total degree in `exDigraph D d` equals its total degree in `D`. -/
theorem exDigraph_totalDegree_inl_eq_of_no_low_nb [Fintype V] {D : Digraph V} {d : ℕ}
    (a : ExKeep D d)
    (hno_low : ∀ u, (D.Adj a.1 u ∨ D.Adj u a.1) → ¬ IsLowElimVertex D d u) :
    digraphTotalDegree (exDigraph D d) (Sum.inl a) = digraphTotalDegree D a.1 := by
  classical
  have hout_eq : (exDigraph D d).outDegree (Sum.inl a) = D.outDegree a.1 := by
    rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun y _ ↦ match y with | Sum.inl b => b.1 | Sum.inr _ => a.1)
      ?_ ?_ ?_
    · intro y hy
      have hadj := (Finset.mem_filter.mp hy).2
      cases y with
      | inl b => exact Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, hadj⟩
      | inr p =>
        dsimp [exDigraph] at hadj
        exact False.elim (hno_low p.1.1 (Or.inl (hadj ▸ p.2.2.1)) p.2.1)
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      cases y₁ with
      | inl b₁ =>
        cases y₂ with
        | inl b₂ => exact congrArg Sum.inl (Subtype.ext heq)
        | inr p₂ =>
          dsimp [exDigraph] at h2
          exact False.elim (hno_low p₂.1.1 (Or.inl (h2 ▸ p₂.2.2.1)) p₂.2.1)
      | inr p₁ =>
        dsimp [exDigraph] at h1
        exact False.elim (hno_low p₁.1.1 (Or.inl (h1 ▸ p₁.2.2.1)) p₁.2.1)
    · intro u hu
      have hau : D.Adj a.1 u := (Finset.mem_filter.mp hu).2
      refine ⟨Sum.inl ⟨u, hno_low u (Or.inl hau)⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau⟩
  have hin_eq : (exDigraph D d).inDegree (Sum.inl a) = D.inDegree a.1 := by
    rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
    refine Finset.card_bij (fun x _ ↦ match x with | Sum.inl b => b.1 | Sum.inr _ => a.1)
      ?_ ?_ ?_
    · intro x hx
      have hadj := (Finset.mem_filter.mp hx).2
      cases x with
      | inl b => exact Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, hadj⟩
      | inr p =>
        dsimp [exDigraph] at hadj
        exact False.elim (hno_low p.1.1 (Or.inr (hadj ▸ p.2.2.2)) p.2.1)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      cases x₁ with
      | inl b₁ =>
        cases x₂ with
        | inl b₂ => exact congrArg Sum.inl (Subtype.ext heq)
        | inr p₂ =>
          dsimp [exDigraph] at h2
          exact False.elim (hno_low p₂.1.1 (Or.inr (h2 ▸ p₂.2.2.2)) p₂.2.1)
      | inr p₁ =>
        dsimp [exDigraph] at h1
        exact False.elim (hno_low p₁.1.1 (Or.inr (h1 ▸ p₁.2.2.2)) p₁.2.1)
    · intro u hu
      have hua : D.Adj u a.1 := (Finset.mem_filter.mp hu).2
      refine ⟨Sum.inl ⟨u, hno_low u (Or.inr hua)⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua⟩
  rw [digraphTotalDegree_def, digraphTotalDegree_def, hout_eq, hin_eq]

end CanonicalExtendedDigraph

/-! ### 2. Iterative Elimination Sequence and Ordering Invariance (`paper.tex:287-302`) -/

section EliminationSequence

variable {V : Type*}

/-- State of the iterative vertex-elimination process defining `ex_d(G, σ)` (`paper.tex:287-296`):
`keep` is the set of remaining original vertices and `subdiv` is the set of added degree-`2`
subdividing triples `(u, v, w)`. -/
structure ExSeqState (V : Type*) where
  /-- Remaining original vertices. -/
  keep : Finset V
  /-- Added subdividing triples `(u, v, w)` corresponding to `2`-dipaths `v → x → w`. -/
  subdiv : Finset (V × V × V)

/-- Active digraph on `V ⊕ (V × V × V)` determined by an `ExSeqState`. -/
def exSeqDigraph (D : Digraph V) (s : ExSeqState V) : Digraph (V ⊕ (V × V × V)) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => a ∈ s.keep ∧ b ∈ s.keep ∧ D.Adj a b
    | Sum.inl v, Sum.inr p => v ∈ s.keep ∧ p ∈ s.subdiv ∧ v = p.2.1
    | Sum.inr p, Sum.inl w => p ∈ s.subdiv ∧ w ∈ s.keep ∧ w = p.2.2
    | Sum.inr _, Sum.inr _ => False

/-- Active total degree of an original vertex `u` in state `s`. -/
noncomputable def exSeqActiveDeg (D : Digraph V) (s : ExSeqState V) (u : V) : ℕ := by
  classical
  exact #(s.keep.filter fun w ↦ D.Adj u w) +
    #(s.subdiv.filter fun p ↦ p.2.1 = u) +
    #(s.keep.filter fun v ↦ D.Adj v u) +
    #(s.subdiv.filter fun p ↦ p.2.2 = u)

/-- One elimination step along vertex ordering `ord : Fin n ≃ V` (`paper.tex:289-292`): if some
remaining original vertex `u ∈ s.keep` has active degree in `[3, 3 * d - 1]`, delete the `ord`-first
such vertex `u` and insert `(u, v, w)` for all remaining `v ∈ N⁻(u)` and `w ∈ N⁺(u)`. -/
noncomputable def exDigraphStep [Fintype V] (D : Digraph V) (d : ℕ)
    (ord : Fin (Fintype.card V) ≃ V) (s : ExSeqState V) : ExSeqState V := by
  classical
  let pred : Fin (Fintype.card V) → Prop := fun i ↦
    ord i ∈ s.keep ∧ 3 ≤ exSeqActiveDeg D s (ord i) ∧ exSeqActiveDeg D s (ord i) ≤ 3 * d - 1
  if hex : ∃ i, pred i then
    let i₀ := Fin.find pred hex
    let u := ord i₀
    let keep' := s.keep.erase u
    let inNb := keep'.filter fun v ↦ D.Adj v u
    let outNb := keep'.filter fun w ↦ D.Adj u w
    let added := (inNb ×ˢ outNb).image fun vw ↦ (u, vw.1, vw.2)
    exact { keep := keep', subdiv := s.subdiv ∪ added }
  else
    exact s

/-- State obtained after `k` elimination steps from `(Finset.univ, ∅)`. -/
noncomputable def exDigraphSeqState [Fintype V] (D : Digraph V) (d : ℕ)
    (ord : Fin (Fintype.card V) ≃ V) (k : ℕ) : ExSeqState V :=
  (exDigraphStep D d ord)^[k] ⟨Finset.univ, ∅⟩

/-- Active vertex type of the final state `exDigraphSeqState D d ord (Fintype.card V)`. -/
abbrev ExSeqFinalVertex [Fintype V] (D : Digraph V) (d : ℕ)
    (ord : Fin (Fintype.card V) ≃ V) : Type _ :=
  {x : V ⊕ (V × V × V) //
    match x with
    | Sum.inl v => v ∈ (exDigraphSeqState D d ord (Fintype.card V)).keep
    | Sum.inr p => p ∈ (exDigraphSeqState D d ord (Fintype.card V)).subdiv}

/-- The iteratively constructed extended digraph `ex_d(D, ord)` (`paper.tex:287-296`). -/
noncomputable def exDigraphSeq [Fintype V] (D : Digraph V) (d : ℕ)
    (ord : Fin (Fintype.card V) ≃ V) : Digraph (ExSeqFinalVertex D d ord) where
  Adj x y := (exSeqDigraph D (exDigraphSeqState D d ord (Fintype.card V))).Adj x.1 y.1

private def IsValidSeqState [Fintype V] (D : Digraph V) (d : ℕ) (s : ExSeqState V) : Prop :=
  (∀ v, ¬ IsLowElimVertex D d v → v ∈ s.keep) ∧
  (∀ p, p ∈ s.subdiv ↔ IsLowElimVertex D d p.1 ∧ p.1 ∉ s.keep ∧ D.Adj p.2.1 p.1 ∧ D.Adj p.1 p.2.2)

private lemma exSeqActiveDeg_eq_of_isLowElim [Fintype V] {D : Digraph V} (hDor : D.IsOriented)
    {d : ℕ} {s : ExSeqState V} (hs : IsValidSeqState D d s)
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) → 3 * d ≤ digraphTotalDegree D v)
    {u : V} (hu_low : IsLowElimVertex D d u) :
    exSeqActiveDeg D s u = digraphTotalDegree D u := by
  classical
  have hkeep_out : s.keep.filter (fun w ↦ D.Adj u w) = Finset.univ.filter (fun w ↦ D.Adj u w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro huw
    apply hs.1
    have hdeg := hsep u w hu_low (Or.inl huw)
    simp only [IsLowElimVertex]
    omega
  have hkeep_in : s.keep.filter (fun v ↦ D.Adj v u) = Finset.univ.filter (fun v ↦ D.Adj v u) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hvu
    apply hs.1
    have hdeg := hsep u v hu_low (Or.inr hvu)
    simp only [IsLowElimVertex]
    omega
  have hsub_out : s.subdiv.filter (fun p ↦ p.2.1 = u) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hp hpeq
    obtain ⟨hp1, _, h21, _⟩ := (hs.2 p).mp hp
    have hdeg := hsep p.1 u hp1 (Or.inr (hpeq ▸ h21))
    simp only [IsLowElimVertex] at hu_low
    omega
  have hsub_in : s.subdiv.filter (fun p ↦ p.2.2 = u) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hp hpeq
    obtain ⟨hp1, _, _, h12⟩ := (hs.2 p).mp hp
    have hdeg := hsep p.1 u hp1 (Or.inl (hpeq ▸ h12))
    simp only [IsLowElimVertex] at hu_low
    omega
  have _ := hDor
  simp only [exSeqActiveDeg, hkeep_out, hkeep_in, hsub_out, hsub_in, Finset.card_empty, add_zero,
    digraphTotalDegree_def, Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]

private lemma exSeqActiveDeg_le_two_of_le_two [Fintype V] {D : Digraph V} {d : ℕ}
    {s : ExSeqState V} (hs : IsValidSeqState D d s)
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) → 3 * d ≤ digraphTotalDegree D v)
    {u : V} (hu_le : digraphTotalDegree D u ≤ 2) :
    exSeqActiveDeg D s u ≤ 2 := by
  classical
  have hsub_out : s.subdiv.filter (fun p ↦ p.2.1 = u) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hp hpeq
    obtain ⟨hp1, _, h21, _⟩ := (hs.2 p).mp hp
    have hdeg := hsep p.1 u hp1 (Or.inr (hpeq ▸ h21))
    have hd1 : 1 ≤ d := by have := hp1.1; have := hp1.2; omega
    omega
  have hsub_in : s.subdiv.filter (fun p ↦ p.2.2 = u) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hp hpeq
    obtain ⟨hp1, _, _, h12⟩ := (hs.2 p).mp hp
    have hdeg := hsep p.1 u hp1 (Or.inl (hpeq ▸ h12))
    have hd1 : 1 ≤ d := by have := hp1.1; have := hp1.2; omega
    omega
  have h1 : #(s.keep.filter fun w ↦ D.Adj u w) ≤ D.outDegree u := by
    rw [Digraph.outDegree_eq_card_filter]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have h2 : #(s.keep.filter fun v ↦ D.Adj v u) ≤ D.inDegree u := by
    rw [Digraph.inDegree_eq_card_filter]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  simp only [exSeqActiveDeg, hsub_out, hsub_in, Finset.card_empty, add_zero]
  rw [digraphTotalDegree_def] at hu_le
  omega

private lemma three_mul_le_exSeqActiveDeg_of_three_mul_le [Fintype V] {D : Digraph V}
    (hDor : D.IsOriented) {d : ℕ} {s : ExSeqState V} (hs : IsValidSeqState D d s)
    (hno_oneway : ∀ u, IsLowElimVertex D d u → 1 ≤ D.outDegree u ∧ 1 ≤ D.inDegree u)
    {u : V} (hu_ge : 3 * d ≤ digraphTotalDegree D u) :
    3 * d ≤ exSeqActiveDeg D s u := by
  classical
  have hex_w : ∀ z : V, IsLowElimVertex D d z → ∃ w : V, D.Adj z w := by
    intro z hz
    have hpos : 0 < D.outDegree z := by have := (hno_oneway z hz).1; omega
    rw [Digraph.outDegree_eq_card_filter, Finset.card_pos] at hpos
    obtain ⟨w, hw⟩ := hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  have hout_le : D.outDegree u ≤
      #(s.keep.filter fun w ↦ D.Adj u w) + #(s.subdiv.filter fun p ↦ p.2.1 = u) := by
    rw [Digraph.outDegree_eq_card_filter]
    let f : V → V ⊕ (V × V × V) := fun z ↦
      if hz : z ∈ s.keep then Sum.inl z
      else if hlow : IsLowElimVertex D d z then
        if huz : D.Adj u z then
          Sum.inr (z, u, (hex_w z hlow).choose)
        else Sum.inl z
      else Sum.inl z
    have hcard_le : #(Finset.univ.filter fun w ↦ D.Adj u w) ≤
        #((s.keep.filter fun w ↦ D.Adj u w).map Function.Embedding.inl ∪
          (s.subdiv.filter fun p ↦ p.2.1 = u).map Function.Embedding.inr) := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro z hz
        have huz : D.Adj u z := (Finset.mem_filter.mp hz).2
        by_cases hzk : z ∈ s.keep
        · apply Finset.mem_union_left
          exact Finset.mem_map.mpr ⟨z, Finset.mem_filter.mpr ⟨hzk, huz⟩, by simp [f, hzk]⟩
        · have hlow : IsLowElimVertex D d z := by
            by_contra hnlow; exact hzk (hs.1 z hnlow)
          apply Finset.mem_union_right
          refine Finset.mem_map.mpr ⟨(z, u, (hex_w z hlow).choose), Finset.mem_filter.mpr ⟨?_, rfl⟩,
            by simp [f, hzk, hlow, huz]⟩
          exact (hs.2 _).mpr ⟨hlow, hzk, huz, (hex_w z hlow).choose_spec⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        have huz₁ : D.Adj u z₁ := (Finset.mem_filter.mp hz₁).2
        have huz₂ : D.Adj u z₂ := (Finset.mem_filter.mp hz₂).2
        by_cases hk₁ : z₁ ∈ s.keep <;> by_cases hk₂ : z₂ ∈ s.keep
        · simp only [f, hk₁, hk₂, ↓reduceDIte, Sum.inl.injEq] at heq; exact heq
        · have hlow₂ : IsLowElimVertex D d z₂ := by by_contra h; exact hk₂ (hs.1 z₂ h)
          simp [f, hk₁, hk₂, hlow₂, huz₂] at heq
        · have hlow₁ : IsLowElimVertex D d z₁ := by by_contra h; exact hk₁ (hs.1 z₁ h)
          simp [f, hk₁, hk₂, hlow₁, huz₁] at heq
        · have hlow₁ : IsLowElimVertex D d z₁ := by by_contra h; exact hk₁ (hs.1 z₁ h)
          have hlow₂ : IsLowElimVertex D d z₂ := by by_contra h; exact hk₂ (hs.1 z₂ h)
          simp only [f, hk₁, hk₂, hlow₁, hlow₂, huz₁, huz₂, ↓reduceDIte, Sum.inr.injEq,
            Prod.mk.injEq] at heq
          exact heq.1
    have hunion := Finset.card_union_le
      ((s.keep.filter fun w ↦ D.Adj u w).map Function.Embedding.inl)
      ((s.subdiv.filter fun p ↦ p.2.1 = u).map Function.Embedding.inr)
    simp only [Finset.card_map] at hunion
    exact hcard_le.trans hunion
  have hex_v : ∀ z : V, IsLowElimVertex D d z → ∃ v : V, D.Adj v z := by
    intro z hz
    have hpos : 0 < D.inDegree z := by have := (hno_oneway z hz).2; omega
    rw [Digraph.inDegree_eq_card_filter, Finset.card_pos] at hpos
    obtain ⟨v, hv⟩ := hpos
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  have hin_le : D.inDegree u ≤
      #(s.keep.filter fun v ↦ D.Adj v u) + #(s.subdiv.filter fun p ↦ p.2.2 = u) := by
    rw [Digraph.inDegree_eq_card_filter]
    let f : V → V ⊕ (V × V × V) := fun z ↦
      if hz : z ∈ s.keep then Sum.inl z
      else if hlow : IsLowElimVertex D d z then
        if hzu : D.Adj z u then
          Sum.inr (z, (hex_v z hlow).choose, u)
        else Sum.inl z
      else Sum.inl z
    have hcard_le : #(Finset.univ.filter fun v ↦ D.Adj v u) ≤
        #((s.keep.filter fun v ↦ D.Adj v u).map Function.Embedding.inl ∪
          (s.subdiv.filter fun p ↦ p.2.2 = u).map Function.Embedding.inr) := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro z hz
        have hzu : D.Adj z u := (Finset.mem_filter.mp hz).2
        by_cases hzk : z ∈ s.keep
        · apply Finset.mem_union_left
          exact Finset.mem_map.mpr ⟨z, Finset.mem_filter.mpr ⟨hzk, hzu⟩, by simp [f, hzk]⟩
        · have hlow : IsLowElimVertex D d z := by
            by_contra hnlow; exact hzk (hs.1 z hnlow)
          apply Finset.mem_union_right
          refine Finset.mem_map.mpr ⟨(z, (hex_v z hlow).choose, u), Finset.mem_filter.mpr ⟨?_, rfl⟩,
            by simp [f, hzk, hlow, hzu]⟩
          exact (hs.2 _).mpr ⟨hlow, hzk, (hex_v z hlow).choose_spec, hzu⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        have hzu₁ : D.Adj z₁ u := (Finset.mem_filter.mp hz₁).2
        have hzu₂ : D.Adj z₂ u := (Finset.mem_filter.mp hz₂).2
        by_cases hk₁ : z₁ ∈ s.keep <;> by_cases hk₂ : z₂ ∈ s.keep
        · simp only [f, hk₁, hk₂, ↓reduceDIte, Sum.inl.injEq] at heq; exact heq
        · have hlow₂ : IsLowElimVertex D d z₂ := by by_contra h; exact hk₂ (hs.1 z₂ h)
          simp [f, hk₁, hk₂, hlow₂, hzu₂] at heq
        · have hlow₁ : IsLowElimVertex D d z₁ := by by_contra h; exact hk₁ (hs.1 z₁ h)
          simp [f, hk₁, hk₂, hlow₁, hzu₁] at heq
        · have hlow₁ : IsLowElimVertex D d z₁ := by by_contra h; exact hk₁ (hs.1 z₁ h)
          have hlow₂ : IsLowElimVertex D d z₂ := by by_contra h; exact hk₂ (hs.1 z₂ h)
          simp only [f, hk₁, hk₂, hlow₁, hlow₂, hzu₁, hzu₂, ↓reduceDIte, Sum.inr.injEq,
            Prod.mk.injEq] at heq
          exact heq.1
    have hunion := Finset.card_union_le
      ((s.keep.filter fun v ↦ D.Adj v u).map Function.Embedding.inl)
      ((s.subdiv.filter fun p ↦ p.2.2 = u).map Function.Embedding.inr)
    simp only [Finset.card_map] at hunion
    exact hcard_le.trans hunion
  have _ := hDor
  dsimp only [exSeqActiveDeg]
  rw [digraphTotalDegree_def] at hu_ge
  omega

private lemma exDigraphStep_preserves [Fintype V] {D : Digraph V} (hDor : D.IsOriented) {d : ℕ}
    (ord : Fin (Fintype.card V) ≃ V)
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) → 3 * d ≤ digraphTotalDegree D v)
    (hno_oneway : ∀ u, IsLowElimVertex D d u → 1 ≤ D.outDegree u ∧ 1 ≤ D.inDegree u)
    {s : ExSeqState V} (hs : IsValidSeqState D d s) :
    IsValidSeqState D d (exDigraphStep D d ord s) ∧
      ((∃ u ∈ s.keep, IsLowElimVertex D d u) →
        #(s.keep.filter (IsLowElimVertex D d)) =
          #((exDigraphStep D d ord s).keep.filter (IsLowElimVertex D d)) + 1) := by
  classical
  have hpred_iff : ∀ i : Fin (Fintype.card V),
      (ord i ∈ s.keep ∧ 3 ≤ exSeqActiveDeg D s (ord i) ∧ exSeqActiveDeg D s (ord i) ≤ 3 * d - 1) ↔
        (ord i ∈ s.keep ∧ IsLowElimVertex D d (ord i)) := by
    intro i
    refine and_congr_right fun _ ↦ ⟨fun hdeg ↦ ?_, fun hlow ↦ ?_⟩
    · have hd1 : 1 ≤ d := by
        by_cases hd0 : d = 0
        · subst hd0; omega
        · omega
      by_contra hnlow
      simp only [IsLowElimVertex, not_and_or, not_le] at hnlow
      rcases hnlow with hlt3 | hgt
      · have hle2 := exSeqActiveDeg_le_two_of_le_two hs hsep (Nat.le_of_lt_succ hlt3)
        omega
      · have hge :=
          three_mul_le_exSeqActiveDeg_of_three_mul_le hDor hs hno_oneway (u := ord i) (by omega)
        omega
    · rw [exSeqActiveDeg_eq_of_isLowElim hDor hs hsep hlow]
      exact hlow
  dsimp only [exDigraphStep]
  split_ifs with hex
  · set i₀ := Fin.find (fun i ↦ ord i ∈ s.keep ∧ 3 ≤ exSeqActiveDeg D s (ord i) ∧
      exSeqActiveDeg D s (ord i) ≤ 3 * d - 1) hex
    set u := ord i₀
    have hi₀ : u ∈ s.keep ∧ IsLowElimVertex D d u := (hpred_iff i₀).mp (Fin.find_spec hex)
    have hvalid' : IsValidSeqState D d { keep := s.keep.erase u, subdiv := s.subdiv ∪
        ((s.keep.erase u).filter (fun v ↦ D.Adj v u) ×ˢ
          (s.keep.erase u).filter (fun w ↦ D.Adj u w)).image fun vw ↦ (u, vw.1, vw.2) } := by
      refine ⟨fun v hv ↦ ?_, fun p ↦ ?_⟩
      · have hvu : v ≠ u := fun h ↦ hv (h ▸ hi₀.2)
        exact Finset.mem_erase.mpr ⟨hvu, hs.1 v hv⟩
      · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
          Finset.mem_erase]
        constructor
        · rintro (hp | ⟨⟨v, w⟩, ⟨⟨⟨_, hvk⟩, hvu⟩, ⟨_, hwk⟩, huw⟩, rfl⟩)
          · obtain ⟨hp1, hp2, hp3, hp4⟩ := (hs.2 p).mp hp
            exact ⟨hp1, fun ⟨_, hpk⟩ ↦ hp2 hpk, hp3, hp4⟩
          · exact ⟨hi₀.2, fun ⟨hne, _⟩ ↦ hne rfl, hvu, huw⟩
        · rintro ⟨hp1, hp2, hp3, hp4⟩
          by_cases hpu : p.1 = u
          · right
            have hvu_ne : p.2.1 ≠ u := fun h ↦ by
              apply hDor.isLoopless.not_adj_self u
              have h1 : D.Adj p.2.1 u := hpu ▸ hp3
              exact h ▸ h1
            have hwu_ne : p.2.2 ≠ u := fun h ↦ by
              apply hDor.isLoopless.not_adj_self u
              have h1 : D.Adj u p.2.2 := hpu ▸ hp4
              exact h ▸ h1
            have hvk : p.2.1 ∈ s.keep := hs.1 p.2.1 (by
              have hdeg := hsep p.1 p.2.1 hp1 (Or.inr hp3)
              simp only [IsLowElimVertex]; omega)
            have hwk : p.2.2 ∈ s.keep := hs.1 p.2.2 (by
              have hdeg := hsep p.1 p.2.2 hp1 (Or.inl hp4)
              simp only [IsLowElimVertex]; omega)
            refine ⟨(p.2.1, p.2.2), ⟨⟨⟨hvu_ne, hvk⟩, hpu ▸ hp3⟩, ⟨⟨hwu_ne, hwk⟩, hpu ▸ hp4⟩⟩, ?_⟩
            exact Prod.ext hpu.symm (Prod.ext rfl rfl)
          · left
            have hp2' : p.1 ∉ s.keep := fun h ↦ hp2 ⟨hpu, h⟩
            exact (hs.2 p).mpr ⟨hp1, hp2', hp3, hp4⟩
    refine ⟨hvalid', fun _ ↦ ?_⟩
    have hfilt : (s.keep.erase u).filter (IsLowElimVertex D d) =
        (s.keep.filter (IsLowElimVertex D d)).erase u := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr hi₀)]
    have hpos : 0 < #(s.keep.filter (IsLowElimVertex D d)) :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr hi₀⟩
    omega
  · refine ⟨hs, fun ⟨u, huk, hulow⟩ ↦ False.elim (hex ⟨ord.symm u, (hpred_iff _).mpr ?_⟩)⟩
    simpa using ⟨huk, hulow⟩

/-- **Ordering invariance (`paper.tex:299-300`)**: when no neighbor of an eliminated vertex has
degree `≤ 3 * d - 1` and no eliminated vertex is a source or sink, `exDigraphSeq D d ord` is
isomorphic to the canonical order-independent digraph `exDigraph D d`. -/
theorem exDigraphSeq_iso_exDigraph [Fintype V] {D : Digraph V} (hDor : D.IsOriented) {d : ℕ}
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) → 3 * d ≤ digraphTotalDegree D v)
    (hno_oneway : ∀ u, IsLowElimVertex D d u → 1 ≤ D.outDegree u ∧ 1 ≤ D.inDegree u)
    (ord : Fin (Fintype.card V) ≃ V) :
    Nonempty ((exDigraphSeq D d ord).Iso (exDigraph D d)) := by
  classical
  have hinv : ∀ k : ℕ, IsValidSeqState D d (exDigraphSeqState D d ord k) ∧
      #((exDigraphSeqState D d ord k).keep.filter (IsLowElimVertex D d)) + k ≤
        Fintype.card V ∨
      IsValidSeqState D d (exDigraphSeqState D d ord k) ∧
        ∀ u ∈ (exDigraphSeqState D d ord k).keep, ¬ IsLowElimVertex D d u := by
    intro k
    induction k with
    | zero =>
      left
      refine ⟨⟨fun _ _ ↦ Finset.mem_univ _, fun p ↦ ?_⟩, ?_⟩
      · simp only [exDigraphSeqState, Function.iterate_zero, id_eq, Finset.notMem_empty,
          false_iff, not_and]
        intro _ hnot
        exact False.elim (hnot (Finset.mem_univ _))
      · simp only [exDigraphSeqState, Function.iterate_zero, id_eq, add_zero]
        exact Finset.card_filter_le _ _
    | succ k ih =>
      have hk_valid : IsValidSeqState D d (exDigraphSeqState D d ord k) := by
        rcases ih with ⟨hv, _⟩ | ⟨hv, _⟩ <;> exact hv
      obtain ⟨hk1_valid, hdec⟩ := exDigraphStep_preserves hDor ord hsep hno_oneway hk_valid
      by_cases hex : ∃ u ∈ (exDigraphSeqState D d ord k).keep, IsLowElimVertex D d u
      · left
        have hstep := hdec hex
        rw [exDigraphSeqState, Function.iterate_succ_apply']
        change IsValidSeqState D d (exDigraphStep D d ord (exDigraphSeqState D d ord k)) ∧
          #((exDigraphStep D d ord (exDigraphSeqState D d ord k)).keep.filter
            (IsLowElimVertex D d)) + (k + 1) ≤ Fintype.card V
        refine ⟨hk1_valid, ?_⟩
        rcases ih with ⟨_, hle⟩ | ⟨_, hnone⟩
        · omega
        · obtain ⟨u, huk, hulow⟩ := hex
          exact False.elim (hnone u huk hulow)
      · right
        push Not at hex
        have hfix : exDigraphStep D d ord (exDigraphSeqState D d ord k) =
            exDigraphSeqState D d ord k := by
          dsimp only [exDigraphStep]
          split_ifs with hpred
          · obtain ⟨i, hi_keep, hi_deg1, hi_deg2⟩ := hpred
            have hd1 : 1 ≤ d := by
              by_cases hd0 : d = 0
              · subst hd0; omega
              · omega
            have hnot_low := hex (ord i) hi_keep
            simp only [IsLowElimVertex, not_and_or, not_le] at hnot_low
            rcases hnot_low with hlt3 | hgt
            · have := exSeqActiveDeg_le_two_of_le_two hk_valid hsep (Nat.le_of_lt_succ hlt3)
              omega
            · have hge := three_mul_le_exSeqActiveDeg_of_three_mul_le
                hDor hk_valid hno_oneway (u := ord i) (by omega)
              omega
          · rfl
        rw [exDigraphSeqState, Function.iterate_succ_apply']
        change IsValidSeqState D d (exDigraphStep D d ord (exDigraphSeqState D d ord k)) ∧
          ∀ u ∈ (exDigraphStep D d ord (exDigraphSeqState D d ord k)).keep,
            ¬ IsLowElimVertex D d u
        rw [hfix]
        exact ⟨hk_valid, hex⟩
  set sF := exDigraphSeqState D d ord (Fintype.card V)
  have hsF_valid : IsValidSeqState D d sF := by
    rcases hinv (Fintype.card V) with ⟨hv, _⟩ | ⟨hv, _⟩ <;> exact hv
  have hsF_none : ∀ u ∈ sF.keep, ¬ IsLowElimVertex D d u := by
    rcases hinv (Fintype.card V) with ⟨_, hle⟩ | ⟨_, hnone⟩
    · intro u huk hulow
      have hpos : 0 < #(sF.keep.filter (IsLowElimVertex D d)) :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huk, hulow⟩⟩
      have hle' : #(sF.keep.filter (IsLowElimVertex D d)) + Fintype.card V ≤ Fintype.card V := hle
      omega
    · exact hnone
  have hkeep_iff : ∀ v : V, v ∈ sF.keep ↔ ¬ IsLowElimVertex D d v := fun v ↦
    ⟨hsF_none v, hsF_valid.1 v⟩
  have hsub_iff : ∀ p : V × V × V, p ∈ sF.subdiv ↔
      IsLowElimVertex D d p.1 ∧ D.Adj p.2.1 p.1 ∧ D.Adj p.1 p.2.2 := by
    intro p
    rw [hsF_valid.2 p, hkeep_iff]
    tauto
  let e : ExSeqFinalVertex D d ord ≃ ExVertex D d :=
    { toFun := fun x ↦ match x with
        | ⟨Sum.inl v, hv⟩ => Sum.inl ⟨v, (hkeep_iff v).mp hv⟩
        | ⟨Sum.inr p, hp⟩ => Sum.inr ⟨p, (hsub_iff p).mp hp⟩
      invFun := fun y ↦ match y with
        | Sum.inl a => ⟨Sum.inl a.1, (hkeep_iff a.1).mpr a.2⟩
        | Sum.inr p => ⟨Sum.inr p.1, (hsub_iff p.1).mpr p.2⟩
      left_inv := fun x ↦ match x with
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr _, _⟩ => rfl
      right_inv := fun y ↦ match y with
        | Sum.inl ⟨_, _⟩ => rfl
        | Sum.inr ⟨_, _⟩ => rfl }
  refine ⟨RelIso.mk e ?_⟩
  intro x y
  rcases x with ⟨x_val, ha⟩
  rcases y with ⟨y_val, hb⟩
  cases x_val with
  | inl a =>
    cases y_val with
    | inl b => simp [e, exDigraphSeq, exSeqDigraph, exDigraph, ha, hb]
    | inr q => simp [e, exDigraphSeq, exSeqDigraph, exDigraph, ha, hb]
  | inr p =>
    cases y_val with
    | inl b => simp [e, exDigraphSeq, exSeqDigraph, exDigraph, ha, hb]
    | inr q => simp [e, exDigraphSeq, exSeqDigraph, exDigraph]

/-- Any two vertex orderings `σ` and `τ` produce isomorphic extended digraphs
`exDigraphSeq D d σ ≃ exDigraphSeq D d τ` (`paper.tex:299-300`). -/
theorem exDigraphSeq_iso_of_indep [Fintype V] {D : Digraph V} (hDor : D.IsOriented) {d : ℕ}
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) → 3 * d ≤ digraphTotalDegree D v)
    (hno_oneway : ∀ u, IsLowElimVertex D d u → 1 ≤ D.outDegree u ∧ 1 ≤ D.inDegree u)
    (σ τ : Fin (Fintype.card V) ≃ V) :
    Nonempty ((exDigraphSeq D d σ).Iso (exDigraphSeq D d τ)) := by
  obtain ⟨φ₁⟩ := exDigraphSeq_iso_exDigraph hDor hsep hno_oneway σ
  obtain ⟨φ₂⟩ := exDigraphSeq_iso_exDigraph hDor hsep hno_oneway τ
  exact ⟨φ₁.trans φ₂.symm⟩

end EliminationSequence

/-! ### 3. Vertex Bound and Degeneracy of `exDigraph D d` (`paper.tex:662-675`) -/

section BoundsAndDegeneracy

variable {V : Type*}

/-- **Vertex count bound (`paper.tex:662-672`)**:
`|V(exDigraph D d)| ≤ (1 + 9 * d ^ 2 / 4) * |V|`. -/
theorem exDigraph_card_le [Fintype V] {D : Digraph V} (hDor : D.IsOriented) (d : ℕ) :
    (Fintype.card (ExVertex D d) : ℝ) ≤ (1 + 9 * (d : ℝ) ^ 2 / 4) * (Fintype.card V : ℝ) := by
  classical
  have _ := hDor
  have hkeep_le : Fintype.card (ExKeep D d) ≤ Fintype.card V :=
    Fintype.card_subtype_le _
  let fib (u : V) : Finset (V × V) :=
    (Finset.univ.filter fun v ↦ D.Adj v u) ×ˢ (Finset.univ.filter fun w ↦ D.Adj u w)
  have hfib_card : ∀ u : V, #(fib u) = D.inDegree u * D.outDegree u := by
    intro u
    rw [Finset.card_product, Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  have hsubdiv_le : Fintype.card (ExSubdiv D d) ≤
      ∑ u ∈ Finset.univ.filter (IsLowElimVertex D d), #(fib u) := by
    have hcard_eq : Fintype.card (ExSubdiv D d) =
        #((Finset.univ.filter (IsLowElimVertex D d)).sigma fib) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun p ↦ ⟨⟨p.1.1, (p.1.2.1, p.1.2.2)⟩, ?_⟩,
        fun q ↦ ⟨(q.1.1, q.1.2.1, q.1.2.2), ?_⟩, fun p ↦ Subtype.ext rfl, fun q ↦ Subtype.ext rfl⟩
      · rw [Finset.mem_sigma, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, p.2.1⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2.2⟩
      · have hq := Finset.mem_sigma.mp q.2
        have hlow := (Finset.mem_filter.mp hq.1).2
        have hprod := Finset.mem_product.mp hq.2
        exact ⟨hlow, (Finset.mem_filter.mp hprod.1).2, (Finset.mem_filter.mp hprod.2).2⟩
    rw [hcard_eq, Finset.card_sigma]
  have hfour_subdiv : 4 * Fintype.card (ExSubdiv D d) ≤ 9 * d ^ 2 * Fintype.card V := by
    calc 4 * Fintype.card (ExSubdiv D d)
        ≤ ∑ u ∈ Finset.univ.filter (IsLowElimVertex D d), 4 * #(fib u) := by
          rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 4 hsubdiv_le
      _ ≤ ∑ _ ∈ Finset.univ.filter (IsLowElimVertex D d), 9 * d ^ 2 := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hlow : IsLowElimVertex D d u := (Finset.mem_filter.mp hu).2
          rw [hfib_card u]
          have hamgm : 4 * (D.inDegree u * D.outDegree u) ≤ (digraphTotalDegree D u) ^ 2 := by
            rw [digraphTotalDegree_def]
            have hint :
                (4 : ℤ) * ((D.inDegree u : ℤ) * (D.outDegree u : ℤ)) ≤
                  ((D.outDegree u : ℤ) + (D.inDegree u : ℤ)) ^ 2 := by
              nlinarith [sq_nonneg ((D.outDegree u : ℤ) - (D.inDegree u : ℤ))]
            exact_mod_cast hint
          have hdeg_le : digraphTotalDegree D u ≤ 3 * d :=
            hlow.2.trans (Nat.sub_le (3 * d) 1)
          calc 4 * (D.inDegree u * D.outDegree u)
              ≤ (digraphTotalDegree D u) ^ 2 := hamgm
            _ ≤ (3 * d) ^ 2 := Nat.pow_le_pow_left hdeg_le 2
            _ = 9 * d ^ 2 := by ring
      _ = #(Finset.univ.filter (IsLowElimVertex D d)) * (9 * d ^ 2) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ Fintype.card V * (9 * d ^ 2) :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = 9 * d ^ 2 * Fintype.card V := by ring
  have htot_nat : 4 * Fintype.card (ExVertex D d) ≤ (4 + 9 * d ^ 2) * Fintype.card V := by
    rw [Fintype.card_sum]
    calc 4 * (Fintype.card (ExKeep D d) + Fintype.card (ExSubdiv D d))
        = 4 * Fintype.card (ExKeep D d) + 4 * Fintype.card (ExSubdiv D d) := by ring
      _ ≤ 4 * Fintype.card V + 9 * d ^ 2 * Fintype.card V := by omega
      _ = (4 + 9 * d ^ 2) * Fintype.card V := by ring
  have htot_real : (4 : ℝ) * (Fintype.card (ExVertex D d) : ℝ) ≤
      (4 + 9 * (d : ℝ) ^ 2) * (Fintype.card V : ℝ) := by
    exact_mod_cast htot_nat
  linarith

/-- **Degeneracy preservation (`paper.tex:673`)**: if `1 ≤ d` and `D` is an orientation of a
`d`-degenerate simple graph `G`, then the underlying simple graph of `exDigraph D d` is
`d`-degenerate. -/
theorem exDigraph_isSubgraphDegenerate [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    (hDG : D.IsOrientationOf G) {d : ℕ} (hd : 1 ≤ d) (hdeg : G.IsSubgraphDegenerate d) :
    (exDigraph D d).toSimpleGraphInclusive.IsSubgraphDegenerate d := by
  classical
  rw [SimpleGraph.isSubgraphDegenerate_iff_forall_induce]
  intro S hS
  by_cases hex_inr : ∃ p : ExSubdiv D d, Sum.inr p ∈ S
  · obtain ⟨p, hpS⟩ := hex_inr
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      have hlow := p.2.1
      simp only [IsLowElimVertex, hd1] at hlow
      omega
    refine ⟨⟨Sum.inr p, hpS⟩, ?_⟩
    have hdeg_le2 : ((exDigraph D d).toSimpleGraphInclusive.induce (S : Set (ExVertex D d))).degree
        ⟨Sum.inr p, hpS⟩ ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Fintype.card_coe]
      let f : (((exDigraph D d).toSimpleGraphInclusive.induce
          (S : Set (ExVertex D d))).neighborFinset ⟨Sum.inr p, hpS⟩) → Bool := fun y ↦
        match y.1.1 with
        | Sum.inl b => decide (b.1 = p.1.2.1)
        | Sum.inr _ => false
      have hinj : Function.Injective f := by
        intro y₁ y₂ heq
        have hadj₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp y₁.2
        have hadj₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp y₂.2
        simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
          Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq] at hadj₁ hadj₂
        cases hy₁ : y₁.1.1 with
        | inr q₁ =>
          rw [hy₁] at hadj₁
          simp [exDigraph] at hadj₁
        | inl b₁ =>
          cases hy₂ : y₂.1.1 with
          | inr q₂ =>
            rw [hy₂] at hadj₂
            simp [exDigraph] at hadj₂
          | inl b₂ =>
            rw [hy₁] at hadj₁; rw [hy₂] at hadj₂
            simp only [exDigraph] at hadj₁ hadj₂
            simp only [f, hy₁, hy₂] at heq
            have hb_eq : b₁.1 = b₂.1 := by
              by_cases hb1 : b₁.1 = p.1.2.1
              · have htrue : decide (b₁.1 = p.1.2.1) = true := decide_eq_true hb1
                rw [htrue] at heq
                exact hb1.trans (of_decide_eq_true heq.symm).symm
              · have hfalse : decide (b₁.1 = p.1.2.1) = false := decide_eq_false hb1
                rw [hfalse] at heq
                have hb2 : b₂.1 ≠ p.1.2.1 := of_decide_eq_false heq.symm
                exact (hadj₁.2.resolve_right hb1).trans (hadj₂.2.resolve_right hb2).symm
            apply Subtype.ext; apply Subtype.ext
            rw [hy₁, hy₂]
            exact congrArg Sum.inl (Subtype.ext hb_eq)
      exact (Fintype.card_le_of_injective f hinj).trans (by simp)
    exact hdeg_le2.trans hd2
  · push Not at hex_inr
    have hmap_v : ∀ x : (S : Set (ExVertex D d)), ∃ a : ExKeep D d, x.1 = Sum.inl a := by
      intro x
      cases hx : x.1 with
      | inl a => exact ⟨a, rfl⟩
      | inr p => exact False.elim (hex_inr p (hx ▸ x.2))
    let emb : ((exDigraph D d).toSimpleGraphInclusive.induce (S : Set (ExVertex D d))) ↪g G :=
      { toFun := fun x ↦ (hmap_v x).choose.1
        inj' := fun x₁ x₂ heq ↦ by
          apply Subtype.ext
          rw [(hmap_v x₁).choose_spec, (hmap_v x₂).choose_spec]
          exact congrArg Sum.inl (Subtype.ext heq)
        map_rel_iff' := by
          intro x₁ x₂
          change G.Adj (hmap_v x₁).choose.1 (hmap_v x₂).choose.1 ↔
            ((exDigraph D d).toSimpleGraphInclusive.induce (S : Set (ExVertex D d))).Adj x₁ x₂
          simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
            Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq]
          have hs1 := (hmap_v x₁).choose_spec
          have hs2 := (hmap_v x₂).choose_spec
          generalize (hmap_v x₁).choose = a₁ at hs1 ⊢
          generalize (hmap_v x₂).choose = a₂ at hs2 ⊢
          rw [hs1, hs2]
          dsimp [exDigraph]
          have hxy := congrFun (congrFun (SimpleGraph.ext_iff.mp hDG.toSimpleGraphInclusive_eq)
            a₁.1) a₂.1
          simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq] at hxy
          rw [← hxy]
          simp only [Sum.inl.injEq, Subtype.val_injective.ne_iff] }
    have hdegS := hdeg.of_embedding emb
    rw [SimpleGraph.isSubgraphDegenerate_iff_forall_induce] at hdegS
    have huniv : (Finset.univ : Finset (S : Set (ExVertex D d))).Nonempty := by
      obtain ⟨x, hx⟩ := hS
      exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
    obtain ⟨v, hvdeg⟩ := hdegS Finset.univ huniv
    have hdeg_eq :
        ((exDigraph D d).toSimpleGraphInclusive.induce (S : Set (ExVertex D d))).degree v.1 =
          (((exDigraph D d).toSimpleGraphInclusive.induce (S : Set (ExVertex D d))).induce
            ((Finset.univ : Finset (S : Set (ExVertex D d))) :
              Set (S : Set (ExVertex D d)))).degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun x _ ↦ ⟨x, Finset.mem_univ x⟩) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h) (fun y hy ↦ ⟨y.1, ?_, by ext; rfl⟩)
      · simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
          Function.Embedding.coe_subtype] at hx ⊢
        exact hx
      · simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
          Function.Embedding.coe_subtype] at hy ⊢
        exact hy
    exact ⟨v.1, hdeg_eq.le.trans hvdeg⟩

end BoundsAndDegeneracy

/-! ### 4. Homomorphism Equivalence (`Lemma: extendedEquiv`, `paper.tex:456-527`) -/

section ExtendedEquivalence

variable {V W : Type*}

/-- **Lemma (`Lemma: extendedEquiv`, `paper.tex:456-527`)**: let `2 ≤ d`, let `T` be an oriented
`(3 * d - 1, 1)`-comprehensive digraph, and let `D` be an oriented digraph whose vertices of
degree `≤ 3 * d - 1` form an independent set and include no sources or sinks. Then `D` admits a
homomorphism to `T` if and only if `exDigraph D d` admits a homomorphism to `T`. -/
theorem extendedEquiv [Fintype V] [Finite W] {d : ℕ} (hd : 2 ≤ d) {D : Digraph V}
    (hDor : D.IsOriented) {T : Digraph W} (hTor : T.IsOriented)
    (hT : IsComprehensive T (3 * d - 1) 1)
    (hindep : ∀ u v : V, digraphTotalDegree D u ≤ 3 * d - 1 →
      digraphTotalDegree D v ≤ 3 * d - 1 → ¬ D.Adj u v) :
    Nonempty (D.Hom T) ↔ Nonempty ((exDigraph D d).Hom T) := by
  classical
  cases nonempty_fintype W
  have hT2 : IsComprehensive T 2 1 := by
    have hk : 2 ≤ 3 * d - 1 := by omega
    have hit := comp_step_iterate hTor (by decide : 1 ≤ 2) hk hT
    exact hit.mono (Nat.le_mul_of_pos_right 1 (Nat.two_pow_pos _))
  constructor
  · rintro ⟨φ⟩
    have hex_sub : ∀ p : ExSubdiv D d, ∃ q : W,
        T.Adj (φ p.1.2.1) q ∧ T.Adj q (φ p.1.2.2) := by
      intro p
      let S : Finset V := {p.1.2.1, p.1.2.2}
      have hsep : ∀ u₁ u₂ : S, D.Adj u₁.1 p.1.1 → D.Adj p.1.1 u₂.1 → φ u₁.1 ≠ φ u₂.1 := by
        intro u₁ u₂ hu₁ hu₂ heq
        have ht1 : T.Adj (φ u₁.1) (φ p.1.1) := φ.map_rel hu₁
        have ht2 : T.Adj (φ p.1.1) (φ u₂.1) := φ.map_rel hu₂
        rw [heq] at ht1
        exact hTor.not_adj_symm ht1 ht2
      have hdeg_le : ∀ [DecidablePred fun u ↦ D.Adj u p.1.1 ∨ D.Adj p.1.1 u],
          #(S.filter fun u ↦ D.Adj u p.1.1 ∨ D.Adj p.1.1 u) ≤ 2 := by
        intro _
        exact (Finset.card_filter_le _ _).trans Finset.card_le_two
      obtain ⟨q, hq_out, hq_in⟩ := extend_hom_of_comprehensive hTor (by decide : 1 ≤ 2) hT2
        S p.1.1 (fun u : S ↦ φ u.1) hsep hdeg_le
      refine ⟨q, ?_, ?_⟩
      · exact hq_in ⟨p.1.2.1, Finset.mem_insert_self _ _⟩ p.2.2.1
      · exact hq_out ⟨p.1.2.2, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))⟩
          p.2.2.2
    refine ⟨⟨fun x ↦ match x with
      | Sum.inl a => φ a.1
      | Sum.inr p => (hex_sub p).choose, ?_⟩⟩
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b => exact φ.map_rel hxy
      | inr p =>
        dsimp [exDigraph] at hxy
        dsimp only
        rw [hxy]
        exact (hex_sub p).choose_spec.1
    | inr p =>
      cases y with
      | inl b =>
        dsimp [exDigraph] at hxy
        dsimp only
        rw [hxy]
        exact (hex_sub p).choose_spec.2
      | inr _ => exact False.elim hxy
  · rintro ⟨ψ⟩
    let Skeep : Finset V := Finset.univ.filter fun v ↦ ¬ IsLowElimVertex D d v
    have hsep_low : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) → v ∈ Skeep := by
      intro u v hu hadj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ v, fun hv ↦ ?_⟩
      rcases hadj with huv | hvu
      · exact hindep u v hu.2 hv.2 huv
      · exact hindep v u hv.2 hu.2 hvu
    have hex_u : ∀ u : V, ∀ hu : IsLowElimVertex D d u, ∃ q : W,
        (∀ w (huw : D.Adj u w),
          T.Adj q (ψ (Sum.inl ⟨w, (Finset.mem_filter.mp (hsep_low u w hu (Or.inl huw))).2⟩))) ∧
        (∀ v (hvu : D.Adj v u),
          T.Adj (ψ (Sum.inl ⟨v, (Finset.mem_filter.mp (hsep_low u v hu (Or.inr hvu))).2⟩)) q) := by
      intro u hu
      let φS : Skeep → W := fun x ↦ ψ (Sum.inl ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
      have hsep_u : ∀ v w : Skeep, D.Adj v.1 u → D.Adj u w.1 → φS v ≠ φS w := by
        intro v w hvu huw heq
        let p : ExSubdiv D d := ⟨(u, v.1, w.1), hu, hvu, huw⟩
        have h1 : (exDigraph D d).Adj (Sum.inl ⟨v.1, (Finset.mem_filter.mp v.2).2⟩) (Sum.inr p) :=
          rfl
        have h2 : (exDigraph D d).Adj (Sum.inr p) (Sum.inl ⟨w.1, (Finset.mem_filter.mp w.2).2⟩) :=
          rfl
        have ht1 : T.Adj (φS v) (ψ (Sum.inr p)) := ψ.map_rel h1
        have ht2 : T.Adj (ψ (Sum.inr p)) (φS w) := ψ.map_rel h2
        rw [heq] at ht1
        exact hTor.not_adj_symm ht1 ht2
      have hdeg_le : ∀ [DecidablePred fun z ↦ D.Adj z u ∨ D.Adj u z],
          #(Skeep.filter fun z ↦ D.Adj z u ∨ D.Adj u z) ≤ 3 * d - 1 := by
        intro _
        let G : SimpleGraph V := D.toSimpleGraphInclusive
        have hDG : D.IsOrientationOf G := by
          rw [Digraph.isOrientationOf_iff]; exact ⟨hDor, rfl⟩
        have hsub : Skeep.filter (fun z ↦ D.Adj z u ∨ D.Adj u z) ⊆ G.neighborFinset u := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases (Finset.mem_filter.mp hz).2 with hzu | huz
          · exact (hDG.adj_of_adj hzu).symm
          · exact hDG.adj_of_adj huz
        have hcard_nb : #(G.neighborFinset u) = digraphTotalDegree D u := by
          rw [G.card_neighborFinset_eq_degree, ← digraphTotalDegree_eq_degree hDG u]
        exact (Finset.card_le_card hsub).trans (hcard_nb ▸ hu.2)
      obtain ⟨q, hq_out, hq_in⟩ := extend_hom_of_comprehensive hTor (by omega : 1 ≤ 3 * d - 1)
        hT Skeep u φS hsep_u hdeg_le
      refine ⟨q, fun w huw ↦ ?_, fun v hvu ↦ ?_⟩
      · exact hq_out ⟨w, hsep_low u w hu (Or.inl huw)⟩ huw
      · exact hq_in ⟨v, hsep_low u v hu (Or.inr hvu)⟩ hvu
    refine ⟨⟨fun v ↦ if hv : IsLowElimVertex D d v then (hex_u v hv).choose
      else ψ (Sum.inl ⟨v, hv⟩), ?_⟩⟩
    intro x y hxy
    by_cases hx : IsLowElimVertex D d x <;> by_cases hy : IsLowElimVertex D d y
    · exact False.elim (hindep x y hx.2 hy.2 hxy)
    · simp only [hx, hy, ↓reduceDIte]
      exact (hex_u x hx).choose_spec.1 y hxy
    · simp only [hx, hy, ↓reduceDIte]
      exact (hex_u y hy).choose_spec.2 x hxy
    · simp only [hx, hy, ↓reduceDIte]
      exact ψ.map_rel (a := Sum.inl ⟨x, hx⟩) (b := Sum.inl ⟨y, hy⟩) hxy

/-- **Iterative form of `Lemma: extendedEquiv` (`paper.tex:456-463`)**: `D` admits a homomorphism
to `T` if and only if `exDigraphSeq D d ord` admits a homomorphism to `T`. -/
theorem extendedEquiv_seq [Fintype V] [Finite W] {d : ℕ} (hd : 2 ≤ d) {D : Digraph V}
    (hDor : D.IsOriented) {T : Digraph W} (hTor : T.IsOriented)
    (hT : IsComprehensive T (3 * d - 1) 1)
    (hindep : ∀ u v : V, digraphTotalDegree D u ≤ 3 * d - 1 →
      digraphTotalDegree D v ≤ 3 * d - 1 → ¬ D.Adj u v)
    (hno_oneway : ∀ v : V, digraphTotalDegree D v ≤ 3 * d - 1 →
      1 ≤ D.outDegree v ∧ 1 ≤ D.inDegree v)
    (ord : Fin (Fintype.card V) ≃ V) :
    Nonempty (D.Hom T) ↔ Nonempty ((exDigraphSeq D d ord).Hom T) := by
  have hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) →
      3 * d ≤ digraphTotalDegree D v := by
    intro u v hu hadj
    by_contra hlt
    have hv_le : digraphTotalDegree D v ≤ 3 * d - 1 := by omega
    rcases hadj with huv | hvu
    · exact hindep u v hu.2 hv_le huv
    · exact hindep v u hv_le hu.2 hvu
  obtain ⟨φ⟩ := exDigraphSeq_iso_exDigraph hDor hsep
    (fun u hu ↦ hno_oneway u hu.2) ord
  rw [extendedEquiv hd hDor hTor hT hindep]
  exact ⟨fun ⟨ψ⟩ ↦ ⟨⟨fun x ↦ ψ (φ x), fun huv ↦ ψ.map_rel (φ.map_rel_iff.mpr huv)⟩⟩,
    fun ⟨ψ⟩ ↦ ⟨⟨fun y ↦ ψ (φ.symm y), fun huv ↦ ψ.map_rel (φ.symm.map_rel_iff.mpr huv)⟩⟩⟩

end ExtendedEquivalence

end Papers.arxiv_2607_22915
