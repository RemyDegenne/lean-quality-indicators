module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Statistics.Causal.DSeparation

/-!
# Recursive Structural Causal Models and Pearl Causal Hierarchy Valuations

This module formalizes universe-polymorphic recursive structural causal models
(`ProbabilityTheory.RecursiveSCM`), induced causal diagrams, canonical solutions by
well-founded recursion, surgical $\mathrm{do}$-intervention submodels, potential outcomes, Pearl's
consistency theorem, finite-exogenous associational, interventional, and counterfactual valuations
of the Pearl Causal Hierarchy, and concrete two-variable Boolean models witnessing confounding
separation and cross-world counterfactual non-factorization, proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.RecursiveSCM`: recursive structural causal model over an endogenous
  index type `ι`, value family `Val : ι → Type*`, and exogenous background space `U`.
- `ProbabilityTheory.RecursiveSCM.causalDiagram`,
  `ProbabilityTheory.RecursiveSCM.isAcyclic_causalDiagram`,
  `ProbabilityTheory.RecursiveSCM.sol`,
  `ProbabilityTheory.RecursiveSCM.sol_eq`,
  `ProbabilityTheory.RecursiveSCM.sol_unique`: induced directed acyclic causal diagram
  and unique structural fixed-point solution.
- `ProbabilityTheory.RecursiveSCM.intervene`,
  `ProbabilityTheory.RecursiveSCM.intervene_parents`,
  `ProbabilityTheory.RecursiveSCM.causalDiagram_intervene_eq_deleteInEdges`,
  `ProbabilityTheory.RecursiveSCM.potentialOutcome`,
  `ProbabilityTheory.RecursiveSCM.potentialOutcome_eq_sol_of_eq`: surgical
  $\mathrm{do}$-intervention submodels, incoming-edge deletion identity, potential outcomes, and
  Pearl's consistency theorem.
- `ProbabilityTheory.scmAssociationalValuation`,
  `ProbabilityTheory.scmInterventionalValuation`,
  `ProbabilityTheory.scmCounterfactualValuation`: associational, interventional, and multi-world
  counterfactual valuations over a finite exogenous space, together with submodel/hierarchy
  reductions and `[0, 1]` probability bounds under `ProbabilityTheory.IsProbDist`.
- `ProbabilityTheory.exists_scm_interventional_ne_associational`,
  `ProbabilityTheory.exists_scm_counterfactual_ne_product`: concrete two-variable Boolean models
  separating interventional from associational valuations and joint counterfactual valuations from
  products of interventional marginals.
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Recursive structural causal models and canonical solutions -/

/-- A recursive **Structural Causal Model (SCM)** over an endogenous variable index type `ι`,
endogenous value domains `Val : ι → Type*`, and exogenous background space `U`: each endogenous
variable $i \in \iota$ has a direct-parent set `parents i : Set ι`, the parent dependency relation
$(j, i) \mapsto j \in \mathrm{Pa}_i$ is well-founded, and the structural mechanism `mech i` maps
parent realizations and an exogenous instantiation $u \in U$ to `Val i`. -/
structure RecursiveSCM (ι : Type*) (Val : ι → Type*) (U : Type*) where
  /-- The set of direct endogenous parents $\mathrm{Pa}_i \subseteq \iota$ of variable $i$. -/
  parents : ι → Set ι
  /-- Well-foundedness of the parent dependency relation $j \in \mathrm{Pa}_i$. -/
  hwf : WellFounded (fun j i ↦ j ∈ parents i)
  /-- The structural mechanism
  $f_i : (\prod_{j \in \mathrm{Pa}_i} \mathrm{Val}_j) \to U \to \mathrm{Val}_i$. -/
  mech : ∀ i : ι, (∀ j ∈ parents i, Val j) → U → Val i

namespace RecursiveSCM

variable {ι : Type*} {Val : ι → Type*} {U : Type*}

/-- In any recursive `RecursiveSCM`, no variable is a parent of itself
($i \notin \mathrm{Pa}_i$). -/
theorem notMem_parents_self (M : RecursiveSCM ι Val U) (i : ι) :
    i ∉ M.parents i :=
  fun h ↦ (WellFounded.irrefl M.hwf).irrefl i h

/-- The **causal diagram** induced by a recursive `RecursiveSCM`, with a directed edge
$j \to i$ whenever $j \in \mathrm{Pa}_i$. -/
def causalDiagram (M : RecursiveSCM ι Val U) : Digraph ι where
  Adj j i := j ∈ M.parents i

/-- Unfolding equation for `RecursiveSCM.causalDiagram`. -/
theorem causalDiagram_def (M : RecursiveSCM ι Val U) :
    M.causalDiagram = ⟨fun j i ↦ j ∈ M.parents i⟩ := by rfl

/-- Adjacency in `M.causalDiagram` holds if and only if $j \in M.\mathrm{parents}\;i$. -/
@[simp, grind =]
theorem causalDiagram_adj (M : RecursiveSCM ι Val U) (j i : ι) :
    M.causalDiagram.Adj j i ↔ j ∈ M.parents i := by rfl

/-- The causal diagram `M.causalDiagram` of any recursive `RecursiveSCM` is directed
acyclic (`Digraph.IsAcyclic`). -/
theorem isAcyclic_causalDiagram (M : RecursiveSCM ι Val U) :
    M.causalDiagram.IsAcyclic :=
  Digraph.isAcyclic_iff.mpr fun v hv ↦ (WellFounded.irrefl M.hwf.transGen).irrefl v hv

/-- The canonical endogenous solution $V^M(u) : \prod_{i : \iota} \mathrm{Val}_i$ of a recursive
`RecursiveSCM` at exogenous instantiation $u \in U$, defined by well-founded recursion
along `M.hwf`. -/
def sol (M : RecursiveSCM ι Val U) (u : U) : ∀ i : ι, Val i :=
  M.hwf.fix (fun i rec ↦ M.mech i rec u)

/-- Unfolding equation for `RecursiveSCM.sol`. -/
theorem sol_def (M : RecursiveSCM ι Val U) (u : U) :
    M.sol u = M.hwf.fix (fun i rec ↦ M.mech i rec u) := by rfl

/-- For every endogenous variable $i \in \iota$ and exogenous value $u \in U$, the canonical
solution `M.sol u` satisfies the structural equation $v_i = f_i(\mathrm{pa}_i, u)$. -/
theorem sol_eq (M : RecursiveSCM ι Val U) (u : U) (i : ι) :
    M.sol u i = M.mech i (fun j _ ↦ M.sol u j) u :=
  M.hwf.fix_eq (fun i rec ↦ M.mech i rec u) i

/-- **Uniqueness of the recursive SCM solution**: any endogenous profile
$v : \prod_{i : \iota} \mathrm{Val}_i$ satisfying all structural equations
$v_i = f_i(\mathrm{pa}_i, u)$ coincides with `M.sol u`. -/
theorem sol_unique (M : RecursiveSCM ι Val U) (u : U) {v : ∀ i : ι, Val i}
    (hv : ∀ i, v i = M.mech i (fun j _ ↦ v j) u) :
    v = M.sol u := by
  funext i
  induction i using M.hwf.induction with
  | h i ih =>
    rw [hv i, M.sol_eq u i]
    congr 1
    funext j hj
    exact ih j hj

/-! ### 2. Surgical `do`-intervention submodels, potential outcomes, and consistency -/

/-- The **interventional submodel** $M_{X \leftarrow x}$ induced by the surgical intervention
$\mathrm{do}(X = x)$ on a subset of variables $X \subseteq \iota$ with assignment
$x : \prod_{i : \iota} \mathrm{Val}_i$, severing all incoming parent dependencies into $i \in X$
and replacing $f_i$ by the constant value $x_i$. -/
noncomputable def intervene (M : RecursiveSCM ι Val U)
    (X : Set ι) (x : ∀ i : ι, Val i) : RecursiveSCM ι Val U where
  parents i := @ite _ (i ∈ X) (Classical.propDecidable (i ∈ X)) ∅ (M.parents i)
  hwf := Subrelation.wf (fun {_ i} h ↦ by
    classical
    by_cases hi : i ∈ X <;> simp_all) M.hwf
  mech i pa u :=
    @dite _ (i ∈ X) (Classical.propDecidable (i ∈ X))
      (fun _ ↦ x i)
      (fun h ↦ M.mech i (fun j hj ↦ pa j (by simp [h, hj])) u)

/-- Unfolding equation for `RecursiveSCM.intervene`. -/
theorem intervene_def (M : RecursiveSCM ι Val U)
    (X : Set ι) (x : ∀ i : ι, Val i) :
    M.intervene X x =
      { parents := fun i ↦
          @ite _ (i ∈ X) (Classical.propDecidable (i ∈ X)) ∅ (M.parents i)
        hwf := Subrelation.wf (fun {_ i} h ↦ by
          classical
          by_cases hi : i ∈ X <;> simp_all) M.hwf
        mech := fun i pa u ↦
          @dite _ (i ∈ X) (Classical.propDecidable (i ∈ X))
            (fun _ ↦ x i)
            (fun h ↦ M.mech i (fun j hj ↦ pa j (by simp [h, hj])) u) } := by rfl

/-- Parent set of variable `i` in the interventional submodel `M.intervene X x`. -/
@[simp, grind =]
theorem intervene_parents (M : RecursiveSCM ι Val U) (X : Set ι)
    [DecidablePred (· ∈ X)] (x : ∀ i : ι, Val i) (i : ι) :
    (M.intervene X x).parents i = if i ∈ X then ∅ else M.parents i := by
  dsimp only [intervene]
  congr

/-- The causal diagram of the interventional submodel `M.intervene X x` equals the surgical
incoming-edge deletion digraph `M.causalDiagram.deleteInEdges X`. -/
theorem causalDiagram_intervene_eq_deleteInEdges (M : RecursiveSCM ι Val U)
    (X : Set ι) (x : ∀ i : ι, Val i) :
    (M.intervene X x).causalDiagram = M.causalDiagram.deleteInEdges X := by
  ext j i
  by_cases hi : i ∈ X <;> simp [causalDiagram, intervene, hi]

/-- The **potential outcome** (or counterfactual response) $V_{X \leftarrow x}^M(u)$ in an SCM `M`
under the intervention $\mathrm{do}(X = x)$ at exogenous instantiation $u \in U$, defined as the
canonical solution of the interventional submodel `M.intervene X x`. -/
noncomputable def potentialOutcome (M : RecursiveSCM ι Val U)
    (X : Set ι) (x : ∀ i : ι, Val i) (u : U) : ∀ i : ι, Val i :=
  (M.intervene X x).sol u

/-- Unfolding equation for `RecursiveSCM.potentialOutcome`. -/
theorem potentialOutcome_def (M : RecursiveSCM ι Val U)
    (X : Set ι) (x : ∀ i : ι, Val i) (u : U) :
    M.potentialOutcome X x u = (M.intervene X x).sol u := by rfl

/-- At any intervened variable $i \in X$, the potential outcome `M.potentialOutcome X x u i`
evaluates to the prescribed interventional value $x_i$. -/
@[simp, grind =]
theorem potentialOutcome_of_mem (M : RecursiveSCM ι Val U)
    {X : Set ι} (x : ∀ i : ι, Val i) (u : U) {i : ι} (hi : i ∈ X) :
    M.potentialOutcome X x u i = x i := by
  rw [potentialOutcome_def, sol_eq]
  simp [intervene, hi]

/-- At any non-intervened variable $i \notin X$, the potential outcome
`M.potentialOutcome X x u i` evaluates via the original mechanism `M.mech i` applied to the
potential outcomes of its parents. -/
theorem potentialOutcome_of_notMem (M : RecursiveSCM ι Val U)
    {X : Set ι} (x : ∀ i : ι, Val i) (u : U) {i : ι} (hi : i ∉ X) :
    M.potentialOutcome X x u i =
      M.mech i (fun j _ ↦ M.potentialOutcome X x u j) u := by
  rw [potentialOutcome_def, sol_eq]
  simp [intervene, hi]

/-- **Pearl's SCM consistency theorem**: if the factual solution `M.sol u` agrees with the
interventional assignment `x` on every variable $i \in X$, then the potential outcome
`M.potentialOutcome X x u` equals `M.sol u` across all variables. -/
theorem potentialOutcome_eq_sol_of_eq (M : RecursiveSCM ι Val U)
    {X : Set ι} {x : ∀ i : ι, Val i} {u : U} (h : ∀ i ∈ X, M.sol u i = x i) :
    M.potentialOutcome X x u = M.sol u := by
  symm
  refine (M.intervene X x).sol_unique u fun i ↦ ?_
  by_cases hi : i ∈ X
  · simp [intervene, hi, h i hi]
  · simp [intervene, hi, M.sol_eq u i]

/-- Intervening on the empty set $\emptyset$ leaves the factual solution `M.sol u` unchanged. -/
@[simp, grind =]
theorem potentialOutcome_empty (M : RecursiveSCM ι Val U)
    (x : ∀ i : ι, Val i) (u : U) :
    M.potentialOutcome ∅ x u = M.sol u :=
  M.potentialOutcome_eq_sol_of_eq fun _ hi ↦ False.elim hi

end RecursiveSCM

/-! ### 3. Pearl Causal Hierarchy valuations over finite exogenous spaces -/

section HierarchyValuations

variable {ι : Type*} {Val : ι → Type*} {U : Type*}

/-- **Associational valuation** in a recursive `RecursiveSCM` `M` under an exogenous
weight function `P : U → ℝ`: the total weight of exogenous instantiations $u \in U$ whose factual
solution `M.sol u` satisfies the observation predicate `obs`. -/
def scmAssociationalValuation (M : RecursiveSCM ι Val U) [Fintype U] (P : U → ℝ)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u ↦ obs (M.sol u)), P u

/-- Unfolding equation for `ProbabilityTheory.scmAssociationalValuation`. -/
theorem scmAssociationalValuation_def (M : RecursiveSCM ι Val U) [Fintype U]
    (P : U → ℝ) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    scmAssociationalValuation M P obs =
      ∑ u ∈ Finset.univ.filter (fun u ↦ obs (M.sol u)), P u := by rfl

/-- **Interventional valuation** in a recursive `RecursiveSCM` `M` under an exogenous
weight function `P : U → ℝ` and surgical intervention $\mathrm{do}(X = x)$: the total weight of
exogenous instantiations $u \in U$ whose potential outcome `M.potentialOutcome X x u` satisfies
`obs`. -/
noncomputable def scmInterventionalValuation (M : RecursiveSCM ι Val U) [Fintype U]
    (P : U → ℝ) (X : Set ι) (x : ∀ i, Val i)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u ↦ obs (M.potentialOutcome X x u)), P u

/-- Unfolding equation for `ProbabilityTheory.scmInterventionalValuation`. -/
theorem scmInterventionalValuation_def (M : RecursiveSCM ι Val U) [Fintype U]
    (P : U → ℝ) (X : Set ι) (x : ∀ i, Val i)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    scmInterventionalValuation M P X x obs =
      ∑ u ∈ Finset.univ.filter (fun u ↦ obs (M.potentialOutcome X x u)), P u := by rfl

/-- **Counterfactual valuation** in a recursive `RecursiveSCM` `M` under an exogenous
weight function `P : U → ℝ` across $k$ interventional worlds $(X_r, x_r)_{r \in \mathrm{Fin}\;k}$:
the total weight of exogenous instantiations $u \in U$ whose joint potential-outcome tuple
`fun r ↦ M.potentialOutcome (X r) (x r) u` satisfies `obs`. -/
noncomputable def scmCounterfactualValuation (M : RecursiveSCM ι Val U) [Fintype U]
    (P : U → ℝ) {k : ℕ} (X : Fin k → Set ι) (x : Fin k → ∀ i, Val i)
    (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u ↦ obs (fun r ↦ M.potentialOutcome (X r) (x r) u)), P u

/-- Unfolding equation for `ProbabilityTheory.scmCounterfactualValuation`. -/
theorem scmCounterfactualValuation_def (M : RecursiveSCM ι Val U) [Fintype U]
    (P : U → ℝ) {k : ℕ} (X : Fin k → Set ι) (x : Fin k → ∀ i, Val i)
    (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] :
    scmCounterfactualValuation M P X x obs =
      ∑ u ∈ Finset.univ.filter (fun u ↦ obs (fun r ↦ M.potentialOutcome (X r) (x r) u)), P u := by
  rfl

/-- The interventional valuation of `M` under $\mathrm{do}(X = x)$ coincides with the
associational valuation of the interventional submodel `M.intervene X x`. -/
theorem scmInterventionalValuation_eq_scmAssociationalValuation_intervene
    (M : RecursiveSCM ι Val U) [Fintype U] (P : U → ℝ)
    (X : Set ι) (x : ∀ i, Val i) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    scmInterventionalValuation M P X x obs =
      scmAssociationalValuation (M.intervene X x) P obs := by rfl

/-- Specializing `scmInterventionalValuation` to the empty intervention $X = \emptyset$ recovers
`scmAssociationalValuation`. -/
@[simp, grind =]
theorem scmInterventionalValuation_empty_eq_scmAssociationalValuation
    (M : RecursiveSCM ι Val U) [Fintype U] (P : U → ℝ)
    (x : ∀ i, Val i) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    scmInterventionalValuation M P ∅ x obs = scmAssociationalValuation M P obs := by
  simp only [scmInterventionalValuation_def, scmAssociationalValuation_def,
    RecursiveSCM.potentialOutcome_empty]

/-- Specializing `scmCounterfactualValuation` to a single world ($k = 1$) recovers
`scmInterventionalValuation`. -/
theorem scmCounterfactualValuation_fin_one_eq_scmInterventionalValuation
    (M : RecursiveSCM ι Val U) [Fintype U] (P : U → ℝ)
    (X : Fin 1 → Set ι) (x : Fin 1 → ∀ i, Val i)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    scmCounterfactualValuation M P X x (fun v ↦ obs (v 0)) =
      scmInterventionalValuation M P (X 0) (x 0) obs := by rfl

/-- Nonnegativity of `scmAssociationalValuation` under a nonnegative weight function `P`. -/
theorem scmAssociationalValuation_nonneg (M : RecursiveSCM ι Val U) [Fintype U]
    {P : U → ℝ} (hP : ∀ u, 0 ≤ P u) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    0 ≤ scmAssociationalValuation M P obs :=
  Finset.sum_nonneg fun u _ ↦ hP u

/-- Nonnegativity of `scmInterventionalValuation` under a nonnegative weight function `P`. -/
theorem scmInterventionalValuation_nonneg (M : RecursiveSCM ι Val U) [Fintype U]
    {P : U → ℝ} (hP : ∀ u, 0 ≤ P u) (X : Set ι) (x : ∀ i, Val i)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    0 ≤ scmInterventionalValuation M P X x obs :=
  Finset.sum_nonneg fun u _ ↦ hP u

/-- Nonnegativity of `scmCounterfactualValuation` under a nonnegative weight function `P`. -/
theorem scmCounterfactualValuation_nonneg (M : RecursiveSCM ι Val U) [Fintype U]
    {P : U → ℝ} (hP : ∀ u, 0 ≤ P u) {k : ℕ} (X : Fin k → Set ι) (x : Fin k → ∀ i, Val i)
    (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] :
    0 ≤ scmCounterfactualValuation M P X x obs :=
  Finset.sum_nonneg fun u _ ↦ hP u

/-- Under `IsProbDist P`, the associational valuation of the tautological predicate `fun _ ↦ True`
equals $1$. -/
theorem IsProbDist.scmAssociationalValuation_true (M : RecursiveSCM ι Val U) [Fintype U]
    {P : U → ℝ} (hP : IsProbDist P) :
    scmAssociationalValuation M P (fun _ ↦ True) = 1 := by
  simpa [scmAssociationalValuation_def] using hP.sum_eq_one

/-- Under `IsProbDist P`, the interventional valuation of the tautological predicate
`fun _ ↦ True` equals $1$. -/
theorem IsProbDist.scmInterventionalValuation_true (M : RecursiveSCM ι Val U)
    [Fintype U] {P : U → ℝ} (hP : IsProbDist P) (X : Set ι) (x : ∀ i, Val i) :
    scmInterventionalValuation M P X x (fun _ ↦ True) = 1 := by
  simpa [scmInterventionalValuation_def] using hP.sum_eq_one

/-- Under `IsProbDist P`, the counterfactual valuation of the tautological predicate
`fun _ ↦ True` equals $1$. -/
theorem IsProbDist.scmCounterfactualValuation_true (M : RecursiveSCM ι Val U)
    [Fintype U] {P : U → ℝ} (hP : IsProbDist P) {k : ℕ} (X : Fin k → Set ι)
    (x : Fin k → ∀ i, Val i) :
    scmCounterfactualValuation M P X x (fun _ ↦ True) = 1 := by
  simpa [scmCounterfactualValuation_def] using hP.sum_eq_one

/-- Under `IsProbDist P`, every associational valuation is at most $1$. -/
theorem IsProbDist.scmAssociationalValuation_le_one (M : RecursiveSCM ι Val U)
    [Fintype U] {P : U → ℝ} (hP : IsProbDist P)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    scmAssociationalValuation M P obs ≤ 1 := by
  rw [scmAssociationalValuation_def, ← hP.sum_eq_one]
  exact Finset.sum_le_univ_sum_of_nonneg hP.nonneg

/-- Under `IsProbDist P`, every interventional valuation is at most $1$. -/
theorem IsProbDist.scmInterventionalValuation_le_one (M : RecursiveSCM ι Val U)
    [Fintype U] {P : U → ℝ} (hP : IsProbDist P) (X : Set ι) (x : ∀ i, Val i)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    scmInterventionalValuation M P X x obs ≤ 1 := by
  rw [scmInterventionalValuation_def, ← hP.sum_eq_one]
  exact Finset.sum_le_univ_sum_of_nonneg hP.nonneg

/-- Under `IsProbDist P`, every counterfactual valuation is at most $1$. -/
theorem IsProbDist.scmCounterfactualValuation_le_one (M : RecursiveSCM ι Val U)
    [Fintype U] {P : U → ℝ} (hP : IsProbDist P) {k : ℕ} (X : Fin k → Set ι)
    (x : Fin k → ∀ i, Val i) (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] :
    scmCounterfactualValuation M P X x obs ≤ 1 := by
  rw [scmCounterfactualValuation_def, ← hP.sum_eq_one]
  exact Finset.sum_le_univ_sum_of_nonneg hP.nonneg

end HierarchyValuations

/-! ### 4. Concrete separation witnesses on two-variable Boolean models -/

section SeparationWitnesses

private def chainParentsFinTwo (i : Fin 2) : Set (Fin 2) :=
  if i = 1 then {0} else ∅

private theorem wf_chainParentsFinTwo :
    WellFounded (fun j i : Fin 2 ↦ j ∈ chainParentsFinTwo i) :=
  Subrelation.wf
    (fun {j i} h ↦ by
      dsimp only [chainParentsFinTwo] at h
      split_ifs at h with hi
      · subst hi
        rcases Set.mem_singleton_iff.mp h with rfl
        exact Nat.zero_lt_one
      · exact False.elim h)
    (InvImage.wf Fin.val wellFounded_lt)

private noncomputable def uniformBoolDist : Bool → ℝ := fun _ ↦ 1 / 2

private theorem isProbDist_uniformBoolDist : IsProbDist uniformBoolDist := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ one_half_pos.le, ?_⟩
  simp only [uniformBoolDist, Fintype.sum_bool]
  exact add_halves 1

private def confoundedSCM : RecursiveSCM (Fin 2) (fun _ ↦ Bool) Bool where
  parents := chainParentsFinTwo
  hwf := wf_chainParentsFinTwo
  mech i _ u := if i = 0 then u else !u

private def xnorSCM : RecursiveSCM (Fin 2) (fun _ ↦ Bool) Bool where
  parents := chainParentsFinTwo
  hwf := wf_chainParentsFinTwo
  mech i pa u :=
    if hi : i = 1 then
      (pa 0 (by simp [chainParentsFinTwo, hi]) == u)
    else
      false

private def xorSCM : RecursiveSCM (Fin 2) (fun _ ↦ Bool) Bool where
  parents := chainParentsFinTwo
  hwf := wf_chainParentsFinTwo
  mech i pa u :=
    if hi : i = 1 then
      (pa 0 (by simp [chainParentsFinTwo, hi]) != u)
    else
      false

private theorem xnorSCM_potentialOutcome_one (b u : Bool) :
    xnorSCM.potentialOutcome {0} (fun _ ↦ b) u 1 = (b == u) := by
  have h1 : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by simp
  have h0 : (0 : Fin 2) ∈ ({0} : Set (Fin 2)) := by simp
  rw [xnorSCM.potentialOutcome_of_notMem (fun _ ↦ b) u h1]
  change (if hi : (1 : Fin 2) = 1 then
      (xnorSCM.potentialOutcome {0} (fun _ ↦ b) u 0 == u)
    else false) = (b == u)
  simp only [↓reduceDIte, xnorSCM.potentialOutcome_of_mem (fun _ ↦ b) u h0]

private theorem xorSCM_potentialOutcome_one (b u : Bool) :
    xorSCM.potentialOutcome {0} (fun _ ↦ b) u 1 = (b != u) := by
  have h1 : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by simp
  have h0 : (0 : Fin 2) ∈ ({0} : Set (Fin 2)) := by simp
  rw [xorSCM.potentialOutcome_of_notMem (fun _ ↦ b) u h1]
  change (if hi : (1 : Fin 2) = 1 then
      (xorSCM.potentialOutcome {0} (fun _ ↦ b) u 0 != u)
    else false) = (b != u)
  simp only [↓reduceDIte, xorSCM.potentialOutcome_of_mem (fun _ ↦ b) u h0]

/-- There exists a two-variable confounded recursive `RecursiveSCM` over `Fin 2` with
`Bool` values and a uniform exogenous distribution `P : Bool → ℝ` (`IsProbDist P`) for which the
associational valuation of `v 0 = true ∧ v 1 = true` is $0$, whereas intervening with
$\mathrm{do}(V_0 = \mathrm{true})$ yields interventional valuation $1/2 \neq 0$. -/
theorem exists_scm_interventional_ne_associational :
    ∃ (M : RecursiveSCM (Fin 2) (fun _ ↦ Bool) Bool) (P : Bool → ℝ),
      IsProbDist P ∧
      scmAssociationalValuation M P (fun v ↦ v 0 = true ∧ v 1 = true) = 0 ∧
      scmInterventionalValuation M P {0} (fun _ ↦ true)
        (fun v ↦ v 0 = true ∧ v 1 = true) = 1 / 2 ∧
      scmInterventionalValuation M P {0} (fun _ ↦ true)
        (fun v ↦ v 0 = true ∧ v 1 = true) ≠
        scmAssociationalValuation M P (fun v ↦ v 0 = true ∧ v 1 = true) := by
  have hassoc :
      scmAssociationalValuation confoundedSCM uniformBoolDist
        (fun v ↦ v 0 = true ∧ v 1 = true) = 0 := by
    rw [scmAssociationalValuation_def]
    have hfilt :
        Finset.univ.filter
          (fun u : Bool ↦ confoundedSCM.sol u 0 = true ∧ confoundedSCM.sol u 1 = true) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [confoundedSCM.sol_eq u 0, confoundedSCM.sol_eq u 1]
      cases u <;> simp [confoundedSCM]
    rw [hfilt, Finset.sum_empty]
  have hint :
      scmInterventionalValuation confoundedSCM uniformBoolDist {0} (fun _ ↦ true)
        (fun v ↦ v 0 = true ∧ v 1 = true) = 1 / 2 := by
    rw [scmInterventionalValuation_def]
    have h0 : (0 : Fin 2) ∈ ({0} : Set (Fin 2)) := by simp
    have h1 : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by simp
    have hfilt :
        Finset.univ.filter
          (fun u : Bool ↦
            confoundedSCM.potentialOutcome {0} (fun _ ↦ true) u 0 = true ∧
              confoundedSCM.potentialOutcome {0} (fun _ ↦ true) u 1 = true) = {false} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [confoundedSCM.potentialOutcome_of_mem (fun _ ↦ true) u h0,
        confoundedSCM.potentialOutcome_of_notMem (fun _ ↦ true) u h1]
      cases u <;> simp [confoundedSCM]
    rw [hfilt, Finset.sum_singleton]
    rfl
  refine ⟨confoundedSCM, uniformBoolDist, isProbDist_uniformBoolDist, hassoc, hint, ?_⟩
  rw [hint, hassoc]
  exact one_half_pos.ne'

/-- There exist two-variable recursive `RecursiveSCM`s `M` ($V_1 = (V_0 = u)$) and `M'`
($V_1' = (V_0 \neq u)$) over `Fin 2` with `Bool` values and a uniform exogenous distribution
`P : Bool → ℝ` (`IsProbDist P`) whose single-intervention marginals under
$\mathrm{do}(V_0 = \mathrm{false})$ and $\mathrm{do}(V_0 = \mathrm{true})$ all equal $1/2$, while
the two-world joint counterfactual valuation of
$V_1(\mathrm{false}) = \mathrm{true} \wedge V_1(\mathrm{true}) = \mathrm{true}$ in `M` equals
$0 \neq (1/2) \cdot (1/2)$. -/
theorem exists_scm_counterfactual_ne_product :
    ∃ (M M' : RecursiveSCM (Fin 2) (fun _ ↦ Bool) Bool) (P : Bool → ℝ),
      IsProbDist P ∧
      scmInterventionalValuation M P {0} (fun _ ↦ false) (fun v ↦ v 1 = true) = 1 / 2 ∧
      scmInterventionalValuation M P {0} (fun _ ↦ true) (fun v ↦ v 1 = true) = 1 / 2 ∧
      scmInterventionalValuation M' P {0} (fun _ ↦ false) (fun v ↦ v 1 = true) = 1 / 2 ∧
      scmInterventionalValuation M' P {0} (fun _ ↦ true) (fun v ↦ v 1 = true) = 1 / 2 ∧
      scmCounterfactualValuation M P (fun _ : Fin 2 ↦ ({0} : Set (Fin 2)))
        (fun r _ ↦ r == 1) (fun w ↦ w 0 1 = true ∧ w 1 1 = true) = 0 ∧
      scmCounterfactualValuation M P (fun _ : Fin 2 ↦ ({0} : Set (Fin 2)))
        (fun r _ ↦ r == 1) (fun w ↦ w 0 1 = true ∧ w 1 1 = true) ≠
        scmInterventionalValuation M P {0} (fun _ ↦ false) (fun v ↦ v 1 = true) *
          scmInterventionalValuation M P {0} (fun _ ↦ true) (fun v ↦ v 1 = true) := by
  have hm0 :
      scmInterventionalValuation xnorSCM uniformBoolDist {0} (fun _ ↦ false)
        (fun v ↦ v 1 = true) = 1 / 2 := by
    rw [scmInterventionalValuation_def]
    have hfilt :
        Finset.univ.filter
          (fun u : Bool ↦ xnorSCM.potentialOutcome {0} (fun _ ↦ false) u 1 = true) = {false} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [xnorSCM_potentialOutcome_one]
      cases u <;> simp
    rw [hfilt, Finset.sum_singleton]
    rfl
  have hm1 :
      scmInterventionalValuation xnorSCM uniformBoolDist {0} (fun _ ↦ true)
        (fun v ↦ v 1 = true) = 1 / 2 := by
    rw [scmInterventionalValuation_def]
    have hfilt :
        Finset.univ.filter
          (fun u : Bool ↦ xnorSCM.potentialOutcome {0} (fun _ ↦ true) u 1 = true) = {true} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [xnorSCM_potentialOutcome_one]
      cases u <;> simp
    rw [hfilt, Finset.sum_singleton]
    rfl
  have hm0' :
      scmInterventionalValuation xorSCM uniformBoolDist {0} (fun _ ↦ false)
        (fun v ↦ v 1 = true) = 1 / 2 := by
    rw [scmInterventionalValuation_def]
    have hfilt :
        Finset.univ.filter
          (fun u : Bool ↦ xorSCM.potentialOutcome {0} (fun _ ↦ false) u 1 = true) = {true} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [xorSCM_potentialOutcome_one]
      cases u <;> simp
    rw [hfilt, Finset.sum_singleton]
    rfl
  have hm1' :
      scmInterventionalValuation xorSCM uniformBoolDist {0} (fun _ ↦ true)
        (fun v ↦ v 1 = true) = 1 / 2 := by
    rw [scmInterventionalValuation_def]
    have hfilt :
        Finset.univ.filter
          (fun u : Bool ↦ xorSCM.potentialOutcome {0} (fun _ ↦ true) u 1 = true) = {false} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [xorSCM_potentialOutcome_one]
      cases u <;> simp
    rw [hfilt, Finset.sum_singleton]
    rfl
  have hcf :
      scmCounterfactualValuation xnorSCM uniformBoolDist (fun _ : Fin 2 ↦ ({0} : Set (Fin 2)))
        (fun r _ ↦ r == 1) (fun w ↦ w 0 1 = true ∧ w 1 1 = true) = 0 := by
    rw [scmCounterfactualValuation_def]
    have h01 : (fun _ : Fin 2 ↦ ((0 : Fin 2) == 1)) = (fun _ ↦ false) := rfl
    have h11 : (fun _ : Fin 2 ↦ ((1 : Fin 2) == 1)) = (fun _ ↦ true) := rfl
    have hfilt :
        Finset.univ.filter
          (fun u : Bool ↦
            xnorSCM.potentialOutcome {0} (fun _ ↦ (0 : Fin 2) == 1) u 1 = true ∧
              xnorSCM.potentialOutcome {0} (fun _ ↦ (1 : Fin 2) == 1) u 1 = true) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [h01, h11, xnorSCM_potentialOutcome_one, xnorSCM_potentialOutcome_one]
      cases u <;> simp
    rw [hfilt, Finset.sum_empty]
  refine ⟨xnorSCM, xorSCM, uniformBoolDist, isProbDist_uniformBoolDist,
    hm0, hm1, hm0', hm1', hcf, ?_⟩
  rw [hcf, hm0, hm1]
  exact (mul_pos one_half_pos one_half_pos).ne

end SeparationWitnesses

end ProbabilityTheory
