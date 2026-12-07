module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Discrete Torus Graphs

This module defines the $d$-dimensional discrete torus graph $T_{d, L} = C_L^{\square d}$ on the
product vertex set `Fin d → Fin L` and establishes its fundamental structural properties under
standard Lean axioms:

1. **Definition and adjacency**: `SimpleGraph.torusGraph d L`, with unfolding and unique-coordinate
   characterizations, decidable adjacency, local finiteness, and vertex count
   `Fintype.card (Fin d → Fin L) = L ^ d`.
2. **Product decompositions**: canonical graph isomorphisms
   `SimpleGraph.torusGraphOneIsoCycleGraph` ($T_{1, L} \simeq C_L$) and
   `SimpleGraph.torusGraphSuccIsoBoxProd` ($T_{d + 1, L} \simeq T_{d, L} \square C_L$).
3. **Regularity and connectedness**: exact vertex degree $2d$ and $2d$-regularity for $L \ge 3$,
   preconnectedness for all $d, L$, and connectedness for all $L \ge 1$.
4. **Vertex-transitivity**: explicit translation automorphisms
   `SimpleGraph.torusGraphTranslationIso` yielding `SimpleGraph.isVertexTransitive_torusGraph`,
   together with a concrete witness on $T_{2, 4}$.

## Main declarations
* `SimpleGraph.torusGraph`, `SimpleGraph.torusGraph_def`, `SimpleGraph.torusGraph_adj`,
  `SimpleGraph.torusGraph_adj_iff_existsUnique`, `SimpleGraph.card_torusGraph_vertex`.
* `SimpleGraph.torusGraphOneIsoCycleGraph`, `SimpleGraph.torusGraphSuccIsoBoxProd`.
* `SimpleGraph.degree_torusGraph`, `SimpleGraph.isRegularOfDegree_torusGraph`.
* `SimpleGraph.preconnected_torusGraph`, `SimpleGraph.connected_torusGraph`.
* `SimpleGraph.torusGraphTranslationIso`, `SimpleGraph.isVertexTransitive_torusGraph`.
* `SimpleGraph.torusGraph_two_four_witness`.
-/

public section

namespace SimpleGraph

/-! ### 1. Definition, Adjacency API, and Vertex Count -/

/-- The $d$-dimensional discrete torus graph on `Fin d → Fin L`, where two vertices are adjacent
iff they are adjacent in `SimpleGraph.cycleGraph L` in one coordinate and agree in all other
coordinates. -/
def torusGraph (d L : ℕ) : SimpleGraph (Fin d → Fin L) where
  Adj x y :=
    ∃ i : Fin d, (cycleGraph L).Adj (x i) (y i) ∧ ∀ j : Fin d, j ≠ i → x j = y j
  symm := ⟨fun _ _ ⟨i, hi, hne⟩ ↦ ⟨i, hi.symm, fun j hj ↦ (hne j hj).symm⟩⟩
  loopless := ⟨fun x ⟨i, hi, _⟩ ↦ (cycleGraph L).loopless.irrefl (x i) hi⟩

/-- Definitional unfolding of the adjacency relation of `SimpleGraph.torusGraph`. -/
theorem torusGraph_def (d L : ℕ) :
    (torusGraph d L).Adj =
      fun x y ↦ ∃ i : Fin d, (cycleGraph L).Adj (x i) (y i) ∧ ∀ j : Fin d, j ≠ i → x j = y j := by
  rfl

/-- Adjacency characterization of `SimpleGraph.torusGraph`. -/
@[simp, grind =]
theorem torusGraph_adj {d L : ℕ} {x y : Fin d → Fin L} :
    (torusGraph d L).Adj x y ↔
      ∃ i : Fin d, (cycleGraph L).Adj (x i) (y i) ∧ ∀ j : Fin d, j ≠ i → x j = y j := by
  rfl

/-- Adjacency in `SimpleGraph.torusGraph` is equivalent to the existence of a unique coordinate
at which the vertices are adjacent in `SimpleGraph.cycleGraph L` while agreeing elsewhere. -/
theorem torusGraph_adj_iff_existsUnique {d L : ℕ} {x y : Fin d → Fin L} :
    (torusGraph d L).Adj x y ↔
      ∃! i : Fin d, (cycleGraph L).Adj (x i) (y i) ∧ ∀ j : Fin d, j ≠ i → x j = y j := by
  rw [torusGraph_adj]
  refine ⟨fun ⟨i, hi, hne⟩ ↦ ⟨i, ⟨hi, hne⟩, fun k ⟨hk, _⟩ ↦ ?_⟩, fun ⟨i, hi, _⟩ ↦ ⟨i, hi⟩⟩
  by_contra hki
  exact hk.ne (hne k hki)

/-- Decidable adjacency on `SimpleGraph.torusGraph`. -/
instance instDecidableRelTorusGraphAdj (d L : ℕ) : DecidableRel (torusGraph d L).Adj :=
  fun x y ↦ decidable_of_iff
    (∃ i : Fin d, (cycleGraph L).Adj (x i) (y i) ∧ ∀ j : Fin d, j ≠ i → x j = y j)
    torusGraph_adj.symm

/-- Local finiteness of `SimpleGraph.torusGraph`. -/
instance instLocallyFiniteTorusGraph (d L : ℕ) : (torusGraph d L).LocallyFinite :=
  fun _ ↦ inferInstance

/-- The $0$-dimensional discrete torus graph has no edges. -/
@[simp]
theorem torusGraph_zero_eq_bot (L : ℕ) : torusGraph 0 L = ⊥ :=
  Subsingleton.elim _ _

/-- The vertex set of the $d$-dimensional torus graph of side length $L$ has cardinality $L^d$. -/
theorem card_torusGraph_vertex (d L : ℕ) : Fintype.card (Fin d → Fin L) = L ^ d := by
  simp

/-! ### 2. Isomorphisms and Cartesian Box-Product Decomposition -/

/-- The $1$-dimensional torus graph `torusGraph 1 L` is isomorphic to `cycleGraph L`. -/
def torusGraphOneIsoCycleGraph (L : ℕ) : torusGraph 1 L ≃g cycleGraph L where
  toFun x := x 0
  invFun a _ := a
  left_inv x := by
    funext i
    rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rw [torusGraph_adj]
    refine ⟨fun h ↦ ⟨0, h, fun j hj ↦ (hj (Subsingleton.elim j 0)).elim⟩, ?_⟩
    rintro ⟨i, hi, _⟩
    rwa [Subsingleton.elim i 0] at hi

/-- Definitional formula for the forward map of `SimpleGraph.torusGraphOneIsoCycleGraph`. -/
theorem torusGraphOneIsoCycleGraph_def (L : ℕ) :
    (torusGraphOneIsoCycleGraph L : (Fin 1 → Fin L) → Fin L) = fun x ↦ x 0 := by
  rfl

/-- Evaluation of `SimpleGraph.torusGraphOneIsoCycleGraph` on a vertex. -/
@[simp]
theorem torusGraphOneIsoCycleGraph_apply (L : ℕ) (x : Fin 1 → Fin L) :
    torusGraphOneIsoCycleGraph L x = x 0 := by
  rfl

/-- Evaluation of the inverse of `SimpleGraph.torusGraphOneIsoCycleGraph` on a vertex. -/
@[simp]
theorem torusGraphOneIsoCycleGraph_symm_apply (L : ℕ) (a : Fin L) :
    (torusGraphOneIsoCycleGraph L).symm a = fun _ ↦ a := by
  rfl

private lemma torusGraphSucc_map_rel_iff {d L : ℕ} (x y : Fin (d + 1) → Fin L) :
    (torusGraph d L □ cycleGraph L).Adj (Fin.init x, x (Fin.last d))
        (Fin.init y, y (Fin.last d)) ↔
      (torusGraph (d + 1) L).Adj x y := by
  rw [boxProd_adj, torusGraph_adj, torusGraph_adj]
  constructor
  · rintro (⟨⟨i, hi, hne⟩, hlast⟩ | ⟨hlast, hinit⟩)
    · refine ⟨i.castSucc, hi, fun j hj ↦ ?_⟩
      refine Fin.lastCases (fun _ ↦ hlast) (fun k hk ↦ ?_) j hj
      exact hne k (fun h ↦ hk (congrArg Fin.castSucc h))
    · refine ⟨Fin.last d, hlast, fun j hj ↦ ?_⟩
      refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun k _ ↦ ?_) j hj
      exact congrFun hinit k
  · rintro ⟨i, hi, hne⟩
    refine Fin.lastCases (fun hi' hne' ↦ Or.inr ⟨hi', ?_⟩)
      (fun k hk hne' ↦ Or.inl ⟨⟨k, hk, fun j hj ↦ ?_⟩, ?_⟩) i hi hne
    · funext k
      exact hne' k.castSucc (Fin.castSucc_ne_last k)
    · exact hne' j.castSucc (fun h ↦ hj (Fin.castSucc_inj.mp h))
    · exact hne' (Fin.last d) (Fin.castSucc_ne_last k).symm

/-- The $(d + 1)$-dimensional discrete torus graph decomposes as the Cartesian box product
`torusGraph d L □ cycleGraph L`. -/
def torusGraphSuccIsoBoxProd (d L : ℕ) :
    torusGraph (d + 1) L ≃g torusGraph d L □ cycleGraph L where
  toFun x := (Fin.init x, x (Fin.last d))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := Prod.ext (by simp) (by simp)
  map_rel_iff' {x y} := torusGraphSucc_map_rel_iff x y

/-- Definitional formula for the forward map of `SimpleGraph.torusGraphSuccIsoBoxProd`. -/
theorem torusGraphSuccIsoBoxProd_def (d L : ℕ) :
    (torusGraphSuccIsoBoxProd d L : (Fin (d + 1) → Fin L) → (Fin d → Fin L) × Fin L) =
      fun x ↦ (Fin.init x, x (Fin.last d)) := by
  rfl

/-- Evaluation of `SimpleGraph.torusGraphSuccIsoBoxProd` on a vertex. -/
@[simp]
theorem torusGraphSuccIsoBoxProd_apply (d L : ℕ) (x : Fin (d + 1) → Fin L) :
    torusGraphSuccIsoBoxProd d L x = (Fin.init x, x (Fin.last d)) := by
  rfl

/-- Evaluation of the inverse of `SimpleGraph.torusGraphSuccIsoBoxProd` on a vertex pair. -/
@[simp]
theorem torusGraphSuccIsoBoxProd_symm_apply (d L : ℕ) (p : (Fin d → Fin L) × Fin L) :
    (torusGraphSuccIsoBoxProd d L).symm p = Fin.snoc p.1 p.2 := by
  rfl

/-! ### 3. Degree Formula, Regularity, and Connectedness -/

private lemma degree_cycleGraph_of_three_le {L : ℕ} (hL : 3 ≤ L) (v : Fin L) :
    (cycleGraph L).degree v = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  exact cycleGraph_degree_three_le

/-- Every vertex of the $d$-dimensional torus graph of side length $L \ge 3$ has degree $2d$. -/
theorem degree_torusGraph {d L : ℕ} (hL : 3 ≤ L) (x : Fin d → Fin L) :
    (torusGraph d L).degree x = 2 * d := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hdeg := (torusGraphSuccIsoBoxProd d L).degree_eq x
    rw [← hdeg, torusGraphSuccIsoBoxProd_apply, degree_boxProd, ih (Fin.init x),
      degree_cycleGraph_of_three_le hL]
    omega

/-- For $L \ge 3$, the $d$-dimensional discrete torus graph is $2d$-regular. -/
theorem isRegularOfDegree_torusGraph {d L : ℕ} (hL : 3 ≤ L) :
    (torusGraph d L).IsRegularOfDegree (2 * d) :=
  fun x ↦ degree_torusGraph hL x

/-- The $d$-dimensional discrete torus graph is preconnected for all $d, L \in \mathbb{N}$. -/
theorem preconnected_torusGraph (d L : ℕ) : (torusGraph d L).Preconnected := by
  induction d with
  | zero =>
    intro x y
    rw [Subsingleton.elim x y]
  | succ d ih =>
    have hbox : (torusGraph d L □ cycleGraph L).Preconnected :=
      ih.boxProd preconnected_cycleGraph
    intro x y
    obtain ⟨w⟩ := hbox (torusGraphSuccIsoBoxProd d L x) (torusGraphSuccIsoBoxProd d L y)
    exact ⟨(w.map (torusGraphSuccIsoBoxProd d L).symm.toHom).copy (by simp) (by simp)⟩

/-- For $L \ge 1$, the $d$-dimensional discrete torus graph is connected. -/
theorem connected_torusGraph {d L : ℕ} (hL : 1 ≤ L) : (torusGraph d L).Connected := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  exact ⟨preconnected_torusGraph d L⟩

/-! ### 4. Translation Automorphisms and Vertex-Transitivity -/

private lemma fin_add_sub_cancel {L : ℕ} (a c : Fin L) : (a + c) - c = a := by
  match L with
  | 0 => exact a.elim0
  | n + 1 => exact add_sub_cancel_right a c

private lemma fin_sub_add_cancel {L : ℕ} (a c : Fin L) : (a - c) + c = a := by
  match L with
  | 0 => exact a.elim0
  | n + 1 => exact sub_add_cancel a c

private lemma cycleGraph_adj_add_iff {L : ℕ} (a b c : Fin L) :
    (cycleGraph L).Adj (a + c) (b + c) ↔ (cycleGraph L).Adj a b := by
  match L with
  | 0 => exact a.elim0
  | 1 => simp [cycleGraph_one_adj]
  | n + 2 =>
    simp only [cycleGraph_adj, add_sub_add_right_eq_sub]

/-- Coordinatewise translation by `c` is an automorphism of `SimpleGraph.torusGraph d L`. -/
def torusGraphTranslationIso (d L : ℕ) (c : Fin d → Fin L) :
    torusGraph d L ≃g torusGraph d L where
  toFun x i := x i + c i
  invFun x i := x i - c i
  left_inv x := by
    funext i
    exact fin_add_sub_cancel (x i) (c i)
  right_inv x := by
    funext i
    exact fin_sub_add_cancel (x i) (c i)
  map_rel_iff' {x y} := by
    simp only [torusGraph_adj]
    refine exists_congr fun i ↦ and_congr (cycleGraph_adj_add_iff (x i) (y i) (c i)) ?_
    refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
    refine ⟨fun h ↦ ?_, fun h ↦ congrArg (· + c j) h⟩
    change x j + c j = y j + c j at h
    have h' := congrArg (· - c j) h
    simpa only [fin_add_sub_cancel] using h'

/-- Definitional formula for the forward map of `SimpleGraph.torusGraphTranslationIso`. -/
theorem torusGraphTranslationIso_def (d L : ℕ) (c : Fin d → Fin L) :
    (torusGraphTranslationIso d L c : (Fin d → Fin L) → (Fin d → Fin L)) =
      fun x i ↦ x i + c i := by
  rfl

/-- Evaluation of `SimpleGraph.torusGraphTranslationIso` on a vertex. -/
@[simp]
theorem torusGraphTranslationIso_apply (d L : ℕ) (c x : Fin d → Fin L) (i : Fin d) :
    torusGraphTranslationIso d L c x i = x i + c i := by
  rfl

/-- Evaluation of the inverse of `SimpleGraph.torusGraphTranslationIso` on a vertex. -/
@[simp]
theorem torusGraphTranslationIso_symm_apply (d L : ℕ) (c x : Fin d → Fin L) (i : Fin d) :
    (torusGraphTranslationIso d L c).symm x i = x i - c i := by
  rfl

/-- The discrete torus graph is vertex-transitive: for any two vertices `x` and `y`, there is a
graph automorphism mapping `x` to `y`. -/
theorem isVertexTransitive_torusGraph (d L : ℕ) (x y : Fin d → Fin L) :
    ∃ φ : torusGraph d L ≃g torusGraph d L, φ x = y := by
  refine ⟨torusGraphTranslationIso d L (fun i ↦ y i - x i), ?_⟩
  funext i
  rw [torusGraphTranslationIso_apply]
  match L with
  | 0 => exact (x i).elim0
  | n + 1 => exact add_sub_cancel (x i) (y i)

/-! ### 5. Concrete Witness -/

/-- The $2$-dimensional torus graph of side length $4$ is a $4$-regular connected graph on
$16$ vertices. -/
theorem torusGraph_two_four_witness :
    Fintype.card (Fin 2 → Fin 4) = 16 ∧
      (torusGraph 2 4).IsRegularOfDegree 4 ∧
      (torusGraph 2 4).Connected :=
  ⟨by rw [card_torusGraph_vertex]; decide, isRegularOfDegree_torusGraph (by decide),
    connected_torusGraph (by decide)⟩

end SimpleGraph
