module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennedy A. G. Araújo, Ernesto G. Birgin,
   Débora P. Ronconi, "Local search and trajectory metaheuristics for the flexible job shop
   scheduling problem with sequencing flexibility and position-based learning effect",
   arXiv:2403.16787 (v1), https://arxiv.org/abs/2403.16787v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16787.LocalSearch
public import Papers.arxiv_2403_16787.SimulatedAnnealing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tabu Search Metaheuristic, Aspiration Criterion, and Tabu-Exhaustion Witness

This module formalizes the Tabu Search (`TS`) trajectory metaheuristic, its bounded tabu-list queue
update, the aspiration acceptance rule, the reduced-neighborhood (`TS-RN`) and cropped-neighborhood
(`TS-CN`) configurations, and a concrete 2-operation, 2-machine tabu-exhaustion witness for the
flexible job shop scheduling problem with sequencing flexibility and position-based learning effect
from Araújo, Birgin, and Ronconi (`arXiv:2403.16787v1`), proved under standard Lean axioms:

1. **Bounded tabu-list queue update (`tabuPush`)**: removes `(v', k')` from `T` if present, appends
   it at the end of `T`, and drops the head entry whenever `|T| > tMax`, preserving `List.Nodup`
   (`nodup_tabuPush`) and `length ≤ tMax` (`length_tabuPush_le`).
2. **Aspiration equivalence and best tabu-admissible move selection (`tabuCondition_iff`,
   `Schedule.IsTabuAdmissible`, `bestTabuStep`, `bestTabuMove`)**: algebraic equivalence in
   `WithTop ℤ` between the pseudocode test and the aspiration criterion, with exact `none`
   (`bestTabuMove_eq_none_iff`) and argmin (`bestTabuMove_eq_some_spec`) specifications.
3. **Tabu Search state, iteration, and neighborhood variants (`TabuState`, `tabuInitState`,
   `tabuSearchStep`, `tabuSearchIter`, `tabuSearch`, `tsReduced`, `tsCropped`, `tsFull`)**:
   feasibility invariance, tabu-list `Nodup` and `≤ tMax` length invariance, incumbent makespan
   antitonicity, constructive-initializer dominance, and the aspiration improvement guarantee
   (`makespan_best_tabuSearchStep_le_of_lt`).
4. **Tabu-exhaustion and aspiration witnesses (`bestTabuMove_step1_eq_none_of_singleton`,
   `tabuExhaustionInstance`, `tabuExhaustionSchedule`, `reducedMoves_tabuExhaustionSchedule`,
   `croppedMoves_tabuExhaustionSchedule`, `bestTabuMove_step1_tabuExhaustion_eq_none`,
   `tabuSearchStep_improves_fig2aSchedule`)**: singleton self-move exhaustion at iteration 2 for
   every `tMax ≥ 1` on a well-formed 2-operation, 2-machine instance, and a strict-improvement
   aspiration witness on `fig1Instance`.

## Main declarations

- `Papers.arxiv_2403_16787.tabuPush`, `Papers.arxiv_2403_16787.nodup_tabuPush`,
  `Papers.arxiv_2403_16787.length_tabuPush_le`, `Papers.arxiv_2403_16787.mem_tabuPush_self`,
  `Papers.arxiv_2403_16787.tabuPush_zero`
- `Papers.arxiv_2403_16787.tabuCondition_iff`,
  `Papers.arxiv_2403_16787.Schedule.IsTabuAdmissible`,
  `Papers.arxiv_2403_16787.Schedule.isTabuAdmissible_iff`,
  `Papers.arxiv_2403_16787.bestTabuStep`, `Papers.arxiv_2403_16787.bestTabuMove`,
  `Papers.arxiv_2403_16787.bestTabuMove_eq_none_iff`,
  `Papers.arxiv_2403_16787.bestTabuMove_eq_some_spec`
- `Papers.arxiv_2403_16787.TabuState`, `Papers.arxiv_2403_16787.tabuInitState`,
  `Papers.arxiv_2403_16787.tabuSearchStep`, `Papers.arxiv_2403_16787.tabuSearchIter`,
  `Papers.arxiv_2403_16787.tabuSearch`, `Papers.arxiv_2403_16787.tsReduced`,
  `Papers.arxiv_2403_16787.tsCropped`, `Papers.arxiv_2403_16787.tsFull`,
  `Papers.arxiv_2403_16787.isFeasible_curr_tabuSearch`,
  `Papers.arxiv_2403_16787.isFeasible_best_tabuSearch`,
  `Papers.arxiv_2403_16787.nodup_tabuList_tabuSearch`,
  `Papers.arxiv_2403_16787.length_tabuList_tabuSearch_le`,
  `Papers.arxiv_2403_16787.makespan_best_tabuSearch_antitone`,
  `Papers.arxiv_2403_16787.makespan_best_tabuSearch_le_bestConstructiveInit`,
  `Papers.arxiv_2403_16787.makespan_best_tabuSearchStep_le_of_lt`
- `Papers.arxiv_2403_16787.bestTabuMove_step1_eq_none_of_singleton`,
  `Papers.arxiv_2403_16787.tabuExhaustionInstance`,
  `Papers.arxiv_2403_16787.isWellFormed_tabuExhaustionInstance`,
  `Papers.arxiv_2403_16787.tabuExhaustionSchedule`,
  `Papers.arxiv_2403_16787.isFeasible_tabuExhaustionSchedule`,
  `Papers.arxiv_2403_16787.makespan_tabuExhaustionSchedule`,
  `Papers.arxiv_2403_16787.reducedMoves_tabuExhaustionSchedule`,
  `Papers.arxiv_2403_16787.croppedMoves_tabuExhaustionSchedule`,
  `Papers.arxiv_2403_16787.bestTabuMove_step1_tabuExhaustion_eq_none`,
  `Papers.arxiv_2403_16787.tabuSearchStep_improves_fig2aSchedule`

## Source correspondence

- `arbro2024.tex` (`arXiv:2403.16787v1`):
  - Section 3.3, Algorithm 12 (`\label{algo12}`, lines 561–632): `tabuPush`, `nodup_tabuPush`,
    `length_tabuPush_le`, `mem_tabuPush_self`, `tabuPush_zero`, `tabuCondition_iff`,
    `Schedule.IsTabuAdmissible`, `bestTabuStep`, `bestTabuMove`, `bestTabuMove_eq_none_iff`,
    `bestTabuMove_eq_some_spec`, `TabuState`, `tabuInitState`, `tabuSearchStep`, `tabuSearchIter`,
    `tabuSearch`, `isFeasible_curr_tabuSearch`, `isFeasible_best_tabuSearch`,
    `nodup_tabuList_tabuSearch`, `length_tabuList_tabuSearch_le`,
    `makespan_best_tabuSearch_antitone`, `makespan_best_tabuSearch_le_bestConstructiveInit`,
    `makespan_best_tabuSearchStep_le_of_lt`, `bestTabuMove_step1_tabuExhaustion_eq_none`.
  - Section 4.2 (lines 1080 and 1089–1090): `tsReduced` (`TS-RN`), `tsCropped` (`TS-CN`), `tsFull`.

## Formalization Notes

In Algorithm 12 (`\label{algo12}`, lines 586–626 of `arXiv:2403.16787v1`), when every candidate
move `(v, k, γ)` in the inspected neighborhood satisfies `(v, k) ∈ T` and
`C^+_{max} ≥ C^\star_{max}`, the condition on lines 610–611 never holds, leaving `C'_{max} = +∞`
and `(G', f', w', Q', v', k')` unassigned at lines 619–626 (witnessed on the well-formed
2-operation, 2-machine instance `tabuExhaustionInstance` at iteration 2 under any `tMax ≥ 1`, see
`bestTabuMove_step1_tabuExhaustion_eq_none`). `tabuSearchStep` guards the `bestTabuMove = none`
branch by retaining the current feasible state.
-/

public section

namespace Papers.arxiv_2403_16787

open Digraph Relation Scheduling TauCeti

universe u v

/-! ### Bounded LRU/FIFO tabu-list queue update (`tabuPush`) -/

section TabuQueue

variable {α : Type*} [DecidableEq α]

/-- Updates an ordered tabu list `T` of maximum capacity `tMax` with element `x`: removes `x` from
`T` if present, appends `x` at the end, and drops the head element if length exceeds `tMax`. -/
def tabuPush (tMax : ℕ) (T : List α) (x : α) : List α :=
  let T₁ := T.filter (· ≠ x) ++ [x]
  if tMax < T₁.length then T₁.tail else T₁

/-- Definitional unfolding of `tabuPush`. -/
theorem tabuPush_def (tMax : ℕ) (T : List α) (x : α) :
    tabuPush tMax T x =
      let T₁ := T.filter (· ≠ x) ++ [x]
      if tMax < T₁.length then T₁.tail else T₁ := by rfl

/-- `tabuPush` preserves duplicate-freeness (`List.Nodup`). -/
theorem nodup_tabuPush {tMax : ℕ} {T : List α} (hT : T.Nodup) (x : α) :
    (tabuPush tMax T x).Nodup := by
  have hT₁ : (T.filter (· ≠ x) ++ [x]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hT.filter _, List.nodup_singleton x, fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton.mp hb] at hab
    exact (of_decide_eq_true (List.mem_filter.mp ha).2) hab
  rw [tabuPush_def]; dsimp only; split_ifs; exacts [hT₁.tail, hT₁]

/-- `tabuPush` preserves the capacity bound `length ≤ tMax`. -/
theorem length_tabuPush_le {tMax : ℕ} {T : List α} (hT : T.length ≤ tMax) (x : α) :
    (tabuPush tMax T x).length ≤ tMax := by
  have hflt : (T.filter (· ≠ x)).length ≤ T.length := List.length_filter_le _ T
  rw [tabuPush_def]; dsimp only; split_ifs with hlt
  · rw [List.length_tail]; rw [List.length_append, List.length_singleton] at hlt ⊢; omega
  · rw [List.length_append, List.length_singleton] at hlt ⊢; omega

/-- Whenever `1 ≤ tMax`, the newly inserted entry `x` belongs to `tabuPush tMax T x`. -/
theorem mem_tabuPush_self {tMax : ℕ} (ht : 1 ≤ tMax) (T : List α) (x : α) :
    x ∈ tabuPush tMax T x := by
  rw [tabuPush_def]; dsimp only; split_ifs with hlt
  · cases h : T.filter (· ≠ x) with
    | nil => rw [h, List.nil_append, List.length_singleton] at hlt; omega
    | cons _ _ => simp
  · simp

/-- Pushing onto an empty tabu list under capacity `tMax = 0` yields `[]`. -/
theorem tabuPush_zero {T : List α} (hT : T = []) (x : α) :
    tabuPush 0 T x = [] := by subst hT; rfl

/-- Pushing onto an empty tabu list under positive capacity `1 ≤ tMax` yields `[x]`. -/
theorem tabuPush_nil_of_one_le {tMax : ℕ} (ht : 1 ≤ tMax) (x : α) :
    tabuPush tMax [] x = [x] := by
  rw [tabuPush_def]; simp only [List.filter_nil, List.nil_append, List.length_singleton]
  exact ite_eq_right_iff.mpr fun _ ↦ (by omega)

end TabuQueue

/-! ### Aspiration criterion equivalence and best tabu-admissible move selector -/

private lemma makespan_congr {O : Type u} {F : Type v} [Finite O] [Nonempty O] [DecidableEq O]
    {I : FJSInstance O F} {S₁ S₂ : Schedule O F} (h : S₁ = S₂) (hprec : I.prec.IsAcyclic)
    (h₁ : (S₁.digraph I).IsAcyclic) (h₂ : (S₂.digraph I).IsAcyclic) :
    S₁.makespan I hprec h₁ = S₂.makespan I hprec h₂ := by subst h; rfl

section BestTabuMove

/-- Exact equivalence in `WithTop ℤ` between `(cCand < cCurrMin ∧ ¬ isTabu) ∨ cCand < min cCurrMin
cStar` and `cCand < cCurrMin ∧ (¬ isTabu ∨ cCand < cStar)`. -/
theorem tabuCondition_iff {cCand cCurrMin : WithTop ℤ} {cStar : ℤ} {isTabu : Prop} :
    (cCand < cCurrMin ∧ ¬ isTabu) ∨ cCand < min cCurrMin (cStar : WithTop ℤ) ↔
      cCand < cCurrMin ∧ (¬ isTabu ∨ cCand < (cStar : WithTop ℤ)) := by
  rw [lt_min_iff, ← and_or_left]

variable {O : Type u} {F : Type v} [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]

/-- Tabu admissibility of a feasible relocation move `m` from schedule `S` with respect to tabu list
`T` and incumbent makespan `cStar`: either `(m.op, m.machine) ∉ T` or `S.applyMove m` strictly
beats `cStar` (aspiration criterion). -/
def Schedule.IsTabuAdmissible (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (S : Schedule O F)
    (T : List (O × F)) (cStar : ℤ) (m : RelocationMove O F)
    (hfeas : (S.applyMove m).IsFeasible I) : Prop :=
  (m.op, m.machine) ∉ T ∨ (S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic < cStar

/-- Definitional unfolding of `Schedule.IsTabuAdmissible`. -/
theorem Schedule.isTabuAdmissible_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (S : Schedule O F) (T : List (O × F)) (cStar : ℤ) (m : RelocationMove O F)
    (hfeas : (S.applyMove m).IsFeasible I) :
    S.IsTabuAdmissible I hprec T cStar m hfeas =
      ((m.op, m.machine) ∉ T ∨
        (S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic < cStar) := by rfl

/-- Characterization of `Schedule.IsTabuAdmissible`. -/
@[simp, grind =] theorem Schedule.isTabuAdmissible_iff {I : FJSInstance O F}
    {hprec : I.prec.IsAcyclic} {S : Schedule O F} {T : List (O × F)} {cStar : ℤ}
    {m : RelocationMove O F} {hfeas : (S.applyMove m).IsFeasible I} :
    S.IsTabuAdmissible I hprec T cStar m hfeas ↔
      (m.op, m.machine) ∉ T ∨
        (S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic < cStar := by rfl

/-- Accumulator step for `bestTabuMove`: updates `(some m, c)` when `m ∈ M` yields a feasible
schedule satisfying `(c < acc.2 ∧ (m.op, m.machine) ∉ T) ∨ c < min acc.2 cStar` in `WithTop ℤ`. -/
noncomputable def bestTabuStep (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (S : Schedule O F)
    (T : List (O × F)) (cStar : ℤ) (M : Finset (RelocationMove O F))
    (acc : Option (RelocationMove O F) × WithTop ℤ) (m : RelocationMove O F) :
    Option (RelocationMove O F) × WithTop ℤ :=
  if m ∈ M then
    @dite _ ((S.applyMove m).IsFeasible I) (Classical.propDecidable _)
      (fun hfeas ↦
        let c : WithTop ℤ := ((S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic : ℤ)
        if (c < acc.2 ∧ (m.op, m.machine) ∉ T) ∨ c < min acc.2 (cStar : WithTop ℤ) then
          (some m, c)
        else acc)
      (fun _ ↦ acc)
  else acc

/-- Definitional unfolding of `bestTabuStep`. -/
theorem bestTabuStep_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (S : Schedule O F)
    (T : List (O × F)) (cStar : ℤ) (M : Finset (RelocationMove O F))
    (acc : Option (RelocationMove O F) × WithTop ℤ) (m : RelocationMove O F) :
    bestTabuStep I hprec S T cStar M acc m =
      if m ∈ M then
        @dite _ ((S.applyMove m).IsFeasible I) (Classical.propDecidable _)
          (fun hfeas ↦
            let c : WithTop ℤ := ((S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic : ℤ)
            if (c < acc.2 ∧ (m.op, m.machine) ∉ T) ∨ c < min acc.2 (cStar : WithTop ℤ) then
              (some m, c)
            else acc)
          (fun _ ↦ acc)
      else acc := by rfl

/-- Best tabu-admissible move selector scanning `order` over `M` from `(none, ⊤ : WithTop ℤ)` with
first-occurrence tie-breaking (selecting non-improving moves when admissible). -/
noncomputable def bestTabuMove (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (S : Schedule O F)
    (T : List (O × F)) (cStar : ℤ) (M : Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) : Option (RelocationMove O F) :=
  (order.foldl (bestTabuStep I hprec S T cStar M) (none, (⊤ : WithTop ℤ))).1

/-- Definitional unfolding of `bestTabuMove`. -/
theorem bestTabuMove_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (S : Schedule O F)
    (T : List (O × F)) (cStar : ℤ) (M : Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) :
    bestTabuMove I hprec S T cStar M order =
      (order.foldl (bestTabuStep I hprec S T cStar M) (none, (⊤ : WithTop ℤ))).1 := by rfl

private lemma stepCond_iff_lt_and_admissible {I : FJSInstance O F} {hprec : I.prec.IsAcyclic}
    {S : Schedule O F} {T : List (O × F)} {cStar : ℤ} {b : WithTop ℤ} {m : RelocationMove O F}
    (hfeas : (S.applyMove m).IsFeasible I) :
    let c : WithTop ℤ := ((S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic : ℤ)
    ((c < b ∧ (m.op, m.machine) ∉ T) ∨ c < min b (cStar : WithTop ℤ)) ↔
      c < b ∧ S.IsTabuAdmissible I hprec T cStar m hfeas := by
  dsimp only
  rw [tabuCondition_iff (isTabu := (m.op, m.machine) ∈ T), S.isTabuAdmissible_iff,
    WithTop.coe_lt_coe]

private lemma bestTabuFold_spec (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (S : Schedule O F)
    (T : List (O × F)) (cStar : ℤ) (M : Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) :
    let res := order.foldl (bestTabuStep I hprec S T cStar M) (none, (⊤ : WithTop ℤ))
    (res.1 = none ∧ res.2 = (⊤ : WithTop ℤ) ∧
      ∀ m ∈ order, m ∈ M → ∀ hfeas : (S.applyMove m).IsFeasible I,
        ¬ S.IsTabuAdmissible I hprec T cStar m hfeas) ∨
    ∃ (m_star : RelocationMove O F) (hfeas : (S.applyMove m_star).IsFeasible I)
        (l₁ l₂ : List (RelocationMove O F)),
      res.1 = some m_star ∧ m_star ∈ M ∧
      S.IsTabuAdmissible I hprec T cStar m_star hfeas ∧
      order = l₁ ++ m_star :: l₂ ∧
      res.2 = ((S.applyMove m_star).makespan I hprec hfeas.digraph_isAcyclic : WithTop ℤ) ∧
      (∀ m ∈ l₁, m ∈ M → ∀ hf : (S.applyMove m).IsFeasible I,
        S.IsTabuAdmissible I hprec T cStar m hf →
        (S.applyMove m_star).makespan I hprec hfeas.digraph_isAcyclic <
          (S.applyMove m).makespan I hprec hf.digraph_isAcyclic) ∧
      (∀ m ∈ l₂, m ∈ M → ∀ hf : (S.applyMove m).IsFeasible I,
        S.IsTabuAdmissible I hprec T cStar m hf →
        (S.applyMove m_star).makespan I hprec hfeas.digraph_isAcyclic ≤
          (S.applyMove m).makespan I hprec hf.digraph_isAcyclic) := by
  induction order using List.reverseRecOn with
  | nil => exact .inl ⟨rfl, rfl, fun _ hm ↦ (List.not_mem_nil hm).elim⟩
  | append_singleton pref x ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := pref.foldl (bestTabuStep I hprec S T cStar M) (none, (⊤ : WithTop ℤ))
    by_cases hupdate : ∃ (hxM : x ∈ M) (hfx : (S.applyMove x).IsFeasible I),
        (((S.applyMove x).makespan I hprec hfx.digraph_isAcyclic : ℤ) : WithTop ℤ) < acc.2 ∧
          S.IsTabuAdmissible I hprec T cStar x hfx
    · rcases hupdate with ⟨hxM, hfx, hlt, hadm⟩
      have hcond := (stepCond_iff_lt_and_admissible hfx).mpr ⟨hlt, hadm⟩
      have hstep : bestTabuStep I hprec S T cStar M acc x =
          (some x, (((S.applyMove x).makespan I hprec hfx.digraph_isAcyclic : ℤ) : WithTop ℤ)) := by
        simp only [bestTabuStep, hxM, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hfx), hcond]
      rw [hstep]
      refine .inr ⟨x, hfx, pref, [], rfl, hxM, hadm, rfl, rfl, ?_,
        fun _ hm ↦ (List.not_mem_nil hm).elim⟩
      intro m hm hmM hf hadm_m
      rcases ih with ⟨_, _, hall⟩ | ⟨m₀, hf₀, l₁, l₂, _, _, _, hsplit, hval, hl₁, hl₂⟩
      · exact (hall m hm hmM hf hadm_m).elim
      · have hlt_int : (S.applyMove x).makespan I hprec hfx.digraph_isAcyclic <
            (S.applyMove m₀).makespan I hprec hf₀.digraph_isAcyclic :=
          WithTop.coe_lt_coe.mp (hval ▸ hlt)
        rw [hsplit] at hm
        rcases List.mem_append.mp hm with hm₁ | hm₂
        · exact hlt_int.trans (hl₁ m hm₁ hmM hf hadm_m)
        · rcases List.mem_cons.mp hm₂ with rfl | hm_l₂
          · exact hlt_int
          · exact hlt_int.trans_le (hl₂ m hm_l₂ hmM hf hadm_m)
    · have hno : bestTabuStep I hprec S T cStar M acc x = acc ∧
          (x ∈ M → ∀ hfx : (S.applyMove x).IsFeasible I,
            S.IsTabuAdmissible I hprec T cStar x hfx →
            acc.2 ≤
              (((S.applyMove x).makespan I hprec hfx.digraph_isAcyclic : ℤ) : WithTop ℤ)) := by
        by_cases hxM : x ∈ M
        · by_cases hfx : (S.applyMove x).IsFeasible I
          · have hncond : ¬ (((((S.applyMove x).makespan I hprec
                  hfx.digraph_isAcyclic : ℤ) : WithTop ℤ) < acc.2 ∧ (x.op, x.machine) ∉ T) ∨
                (((S.applyMove x).makespan I hprec hfx.digraph_isAcyclic : ℤ) : WithTop ℤ) <
                  min acc.2 (cStar : WithTop ℤ)) :=
              fun hc ↦ hupdate ⟨hxM, hfx, (stepCond_iff_lt_and_admissible hfx).mp hc⟩
            refine ⟨by simp only [bestTabuStep, hxM, ↓reduceIte,
              dite_eq_left_of_eq_true (eq_true hfx), hncond], fun _ _ hadm ↦ ?_⟩
            by_contra hlt; exact hupdate ⟨hxM, hfx, not_le.mp hlt, hadm⟩
          · exact ⟨by simp only [bestTabuStep, hxM, ↓reduceIte,
              dite_eq_right_of_eq_false (eq_false hfx)], fun _ hf ↦ (hfx hf).elim⟩
        · exact ⟨by simp only [bestTabuStep, hxM, ↓reduceIte], fun hm ↦ (hxM hm).elim⟩
      rw [hno.1]
      rcases ih with ⟨hnone, hval, hall⟩ |
          ⟨m₀, hf₀, l₁, l₂, hsome, hm₀M, hadm₀, hsplit, hval, hl₁, hl₂⟩
      · refine .inl ⟨hnone, hval, fun m hm hmM hf hadm_m ↦ ?_⟩
        rcases List.mem_append.mp hm with hm_pref | hm_x
        · exact hall m hm_pref hmM hf hadm_m
        · rcases List.mem_singleton.mp hm_x with rfl
          exact (not_le_of_gt (WithTop.coe_lt_top _) (hval ▸ hno.2 hmM hf hadm_m)).elim
      · refine .inr ⟨m₀, hf₀, l₁, l₂ ++ [x], hsome, hm₀M, hadm₀, by simp [hsplit], hval, hl₁,
          fun m hm hmM hf hadm_m ↦ ?_⟩
        rcases List.mem_append.mp hm with hm_l₂ | hm_x
        · exact hl₂ m hm_l₂ hmM hf hadm_m
        · rcases List.mem_singleton.mp hm_x with rfl
          exact WithTop.coe_le_coe.mp (hval ▸ hno.2 hmM hf hadm_m)

/-- `bestTabuMove` returns `none` iff no feasible move `m ∈ M` in `order` satisfies
`Schedule.IsTabuAdmissible`. -/
theorem bestTabuMove_eq_none_iff {I : FJSInstance O F} {hprec : I.prec.IsAcyclic}
    {S : Schedule O F} {T : List (O × F)} {cStar : ℤ} {M : Finset (RelocationMove O F)}
    {order : List (RelocationMove O F)} :
    bestTabuMove I hprec S T cStar M order = none ↔
      ∀ m ∈ order, m ∈ M → ∀ hfeas : (S.applyMove m).IsFeasible I,
        ¬ S.IsTabuAdmissible I hprec T cStar m hfeas := by
  rw [bestTabuMove_def]
  rcases bestTabuFold_spec I hprec S T cStar M order with ⟨hnone, _, hall⟩ |
      ⟨m_star, hfeas, _, _, hsome, hmM, hadm, hsplit, _, _, _⟩
  · exact ⟨fun _ ↦ hall, fun _ ↦ hnone⟩
  · rw [hsome]; exact ⟨by simp, fun hall ↦ (hall m_star (by simp [hsplit]) hmM hfeas hadm).elim⟩

/-- Exact argmin and first-occurrence tie-breaking specification of `bestTabuMove` when it returns
`some m_star`. -/
theorem bestTabuMove_eq_some_spec {I : FJSInstance O F} {hprec : I.prec.IsAcyclic}
    {S : Schedule O F} {T : List (O × F)} {cStar : ℤ} {M : Finset (RelocationMove O F)}
    {order : List (RelocationMove O F)} {m_star : RelocationMove O F}
    (heq : bestTabuMove I hprec S T cStar M order = some m_star) :
    m_star ∈ M ∧
      ∃ (hfeas : (S.applyMove m_star).IsFeasible I) (l₁ l₂ : List (RelocationMove O F)),
        S.IsTabuAdmissible I hprec T cStar m_star hfeas ∧
        order = l₁ ++ m_star :: l₂ ∧
        (∀ m ∈ l₁, m ∈ M → ∀ hf : (S.applyMove m).IsFeasible I,
          S.IsTabuAdmissible I hprec T cStar m hf →
          (S.applyMove m_star).makespan I hprec hfeas.digraph_isAcyclic <
            (S.applyMove m).makespan I hprec hf.digraph_isAcyclic) ∧
        (∀ m ∈ l₂, m ∈ M → ∀ hf : (S.applyMove m).IsFeasible I,
          S.IsTabuAdmissible I hprec T cStar m hf →
          (S.applyMove m_star).makespan I hprec hfeas.digraph_isAcyclic ≤
            (S.applyMove m).makespan I hprec hf.digraph_isAcyclic) := by
  rw [bestTabuMove_def] at heq
  rcases bestTabuFold_spec I hprec S T cStar M order with ⟨hnone, _, _⟩ |
      ⟨m', hfeas, l₁, l₂, hsome, hmM, hadm, hsplit, _, hl₁, hl₂⟩
  · rw [hnone] at heq; simp at heq
  · rw [hsome, Option.some.injEq] at heq; subst heq
    exact ⟨hmM, hfeas, l₁, l₂, hadm, hsplit, hl₁, hl₂⟩

/-- Whenever `bestTabuMove` returns `some m_star`, `S.applyMove m_star` achieves makespan at most
that of every feasible tabu-admissible move `m ∈ M` in `order`. -/
theorem makespan_le_of_bestTabuMove_eq_some {I : FJSInstance O F} {hprec : I.prec.IsAcyclic}
    {S : Schedule O F} {T : List (O × F)} {cStar : ℤ} {M : Finset (RelocationMove O F)}
    {order : List (RelocationMove O F)} {m_star m : RelocationMove O F}
    (heq : bestTabuMove I hprec S T cStar M order = some m_star)
    (hfeas_star : (S.applyMove m_star).IsFeasible I)
    (hm_ord : m ∈ order) (hm_M : m ∈ M) (hm : (S.applyMove m).IsFeasible I)
    (hadm : S.IsTabuAdmissible I hprec T cStar m hm) :
    (S.applyMove m_star).makespan I hprec hfeas_star.digraph_isAcyclic ≤
      (S.applyMove m).makespan I hprec hm.digraph_isAcyclic := by
  obtain ⟨_, _, l₁, l₂, _, hsplit, hl₁, hl₂⟩ := bestTabuMove_eq_some_spec heq
  rw [hsplit] at hm_ord
  rcases List.mem_append.mp hm_ord with hm₁ | hm₂
  · exact (hl₁ m hm₁ hm_M hm hadm).le
  · rcases List.mem_cons.mp hm₂ with rfl | hm_l₂
    · exact le_rfl
    · exact hl₂ m hm_l₂ hm_M hm hadm

/-- If some feasible move `m ∈ M` in `order` strictly beats `cStar`, then `bestTabuMove` returns
`some m_star` even when `(m.op, m.machine) ∈ T`. -/
theorem exists_bestTabuMove_eq_some_of_lt {I : FJSInstance O F} {hprec : I.prec.IsAcyclic}
    {S : Schedule O F} {T : List (O × F)} {cStar : ℤ} {M : Finset (RelocationMove O F)}
    {order : List (RelocationMove O F)} {m : RelocationMove O F}
    (hm_ord : m ∈ order) (hm_M : m ∈ M) (hm : (S.applyMove m).IsFeasible I)
    (hlt : (S.applyMove m).makespan I hprec hm.digraph_isAcyclic < cStar) :
    ∃ m_star : RelocationMove O F, bestTabuMove I hprec S T cStar M order = some m_star := by
  cases h : bestTabuMove I hprec S T cStar M order with
  | none => exact (bestTabuMove_eq_none_iff.mp h m hm_ord hm_M hm (.inr hlt)).elim
  | some m_star => exact ⟨m_star, rfl⟩

end BestTabuMove

/-! ### Tabu Search state, single-step transition, and multi-iteration trajectories -/

section TabuSearchState

/-- State of Tabu Search maintaining the current working schedule `curr`, the incumbent best
schedule `best`, and the ordered tabu list `tabuList` of `(op, machine)` pairs. -/
@[ext]
structure TabuState (O : Type u) (F : Type v) where
  /-- Current working schedule `(f, Q)`. -/
  curr : Schedule O F
  /-- Incumbent best schedule `(f^\star, Q^\star)` encountered so far. -/
  best : Schedule O F
  /-- Ordered tabu list `T` of forbidden `(operation, machine)` relocation pairs. -/
  tabuList : List (O × F)

end TabuSearchState

section TabuSearchIter

variable {O : Type u} {F : Type v} [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]

/-- Single Tabu Search iteration under neighborhood map `M`, scan order `order`, and tabu-list
capacity `tMax`, retaining `st` when no feasible tabu-admissible move exists. -/
noncomputable def tabuSearchStep (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) (st : TabuState O F) : TabuState O F :=
  have := Classical.propDecidable (st.curr.IsFeasible I ∧ st.best.IsFeasible I)
  if h : st.curr.IsFeasible I ∧ st.best.IsFeasible I then
    match bestTabuMove I hprec st.curr st.tabuList
        (st.best.makespan I hprec h.2.digraph_isAcyclic) (M st.curr h.1) order with
    | some m =>
      have := Classical.propDecidable ((st.curr.applyMove m).IsFeasible I)
      if hm : (st.curr.applyMove m).IsFeasible I then
        let cand := st.curr.applyMove m
        let cCand := cand.makespan I hprec hm.digraph_isAcyclic
        let cBest := st.best.makespan I hprec h.2.digraph_isAcyclic
        { curr := cand
          best := if cCand < cBest then cand else st.best
          tabuList := tabuPush tMax st.tabuList (m.op, m.machine) }
      else st
    | none => st
  else st

/-- When `bestTabuMove` returns `none` on a feasible state `st`, `tabuSearchStep` retains `st`. -/
theorem tabuSearchStep_of_bestTabuMove_eq_none {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) {st : TabuState O F}
    (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I)
    (hnone : bestTabuMove I hprec st.curr st.tabuList
      (st.best.makespan I hprec hbest.digraph_isAcyclic) (M st.curr hcurr) order = none) :
    tabuSearchStep I hprec M order tMax st = st := by
  dsimp only [tabuSearchStep]; simp only [hcurr, hbest, and_self, ↓reduceDIte, hnone]

/-- When `bestTabuMove` returns `some m` on a feasible state `st`, `tabuSearchStep` relocates
`st.curr` by `m`, updates `st.best` if strictly improving, and pushes `(m.op, m.machine)` onto
`st.tabuList`. -/
theorem tabuSearchStep_of_bestTabuMove_eq_some {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) {st : TabuState O F}
    (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) {m : RelocationMove O F}
    (heq : bestTabuMove I hprec st.curr st.tabuList
      (st.best.makespan I hprec hbest.digraph_isAcyclic) (M st.curr hcurr) order = some m)
    (hm : (st.curr.applyMove m).IsFeasible I) :
    tabuSearchStep I hprec M order tMax st =
      { curr := st.curr.applyMove m
        best := if (st.curr.applyMove m).makespan I hprec hm.digraph_isAcyclic <
            st.best.makespan I hprec hbest.digraph_isAcyclic then
          st.curr.applyMove m
        else st.best
        tabuList := tabuPush tMax st.tabuList (m.op, m.machine) } := by
  dsimp only [tabuSearchStep]; simp only [hcurr, hbest, and_self, ↓reduceDIte, heq, hm]

/-- `tabuSearchStep` preserves feasibility of `curr`. -/
theorem isFeasible_curr_tabuSearchStep {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) {st : TabuState O F}
    (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    (tabuSearchStep I hprec M order tMax st).curr.IsFeasible I := by
  cases heq : bestTabuMove I hprec st.curr st.tabuList
      (st.best.makespan I hprec hbest.digraph_isAcyclic) (M st.curr hcurr) order with
  | none =>
    rw [tabuSearchStep_of_bestTabuMove_eq_none hprec M order tMax hcurr hbest heq]; exact hcurr
  | some m =>
    obtain ⟨_, hm, _, _, _, _, _, _⟩ := bestTabuMove_eq_some_spec heq
    rw [tabuSearchStep_of_bestTabuMove_eq_some hprec M order tMax hcurr hbest heq hm]; exact hm

/-- `tabuSearchStep` preserves feasibility of `best`. -/
theorem isFeasible_best_tabuSearchStep {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) {st : TabuState O F}
    (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    (tabuSearchStep I hprec M order tMax st).best.IsFeasible I := by
  cases heq : bestTabuMove I hprec st.curr st.tabuList
      (st.best.makespan I hprec hbest.digraph_isAcyclic) (M st.curr hcurr) order with
  | none =>
    rw [tabuSearchStep_of_bestTabuMove_eq_none hprec M order tMax hcurr hbest heq]; exact hbest
  | some m =>
    obtain ⟨_, hm, _, _, _, _, _, _⟩ := bestTabuMove_eq_some_spec heq
    rw [tabuSearchStep_of_bestTabuMove_eq_some hprec M order tMax hcurr hbest heq hm]
    dsimp only; split_ifs; exacts [hm, hbest]

/-- `tabuSearchStep` preserves duplicate-freeness of `tabuList`. -/
theorem nodup_tabuList_tabuSearchStep {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) {st : TabuState O F}
    (hnodup : st.tabuList.Nodup) :
    (tabuSearchStep I hprec M order tMax st).tabuList.Nodup := by
  dsimp only [tabuSearchStep]; split_ifs with h
  · rcases bestTabuMove I hprec st.curr st.tabuList
        (st.best.makespan I hprec h.2.digraph_isAcyclic) (M st.curr h.1) order with _ | m
    · exact hnodup
    · dsimp only; by_cases hm : (st.curr.applyMove m).IsFeasible I
      · simp only [hm, ↓reduceDIte]; exact nodup_tabuPush hnodup (m.op, m.machine)
      · simp only [hm, ↓reduceDIte]; exact hnodup
  · exact hnodup

/-- `tabuSearchStep` preserves `tabuList.length ≤ tMax`. -/
theorem length_tabuList_tabuSearchStep_le {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) {tMax : ℕ} {st : TabuState O F}
    (hlen : st.tabuList.length ≤ tMax) :
    (tabuSearchStep I hprec M order tMax st).tabuList.length ≤ tMax := by
  dsimp only [tabuSearchStep]; split_ifs with h
  · rcases bestTabuMove I hprec st.curr st.tabuList
        (st.best.makespan I hprec h.2.digraph_isAcyclic) (M st.curr h.1) order with _ | m
    · exact hlen
    · dsimp only; by_cases hm : (st.curr.applyMove m).IsFeasible I
      · simp only [hm, ↓reduceDIte]; exact length_tabuPush_le hlen (m.op, m.machine)
      · simp only [hm, ↓reduceDIte]; exact hlen
  · exact hlen

/-- `tabuSearchStep` never increases the incumbent makespan `best.makespan`. -/
theorem makespan_best_tabuSearchStep_le {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) {st : TabuState O F}
    (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    (tabuSearchStep I hprec M order tMax st).best.makespan I hprec
      (isFeasible_best_tabuSearchStep hprec M order tMax hcurr hbest).digraph_isAcyclic ≤
    st.best.makespan I hprec hbest.digraph_isAcyclic := by
  cases heq : bestTabuMove I hprec st.curr st.tabuList
      (st.best.makespan I hprec hbest.digraph_isAcyclic) (M st.curr hcurr) order with
  | none =>
    have hb := congrArg TabuState.best
      (tabuSearchStep_of_bestTabuMove_eq_none hprec M order tMax hcurr hbest heq)
    rw [makespan_congr hb hprec _ hbest.digraph_isAcyclic]
  | some m =>
    obtain ⟨_, hm, _, _, _, _, _, _⟩ := bestTabuMove_eq_some_spec heq
    have hstep := tabuSearchStep_of_bestTabuMove_eq_some hprec M order tMax hcurr hbest heq hm
    by_cases hlt : (st.curr.applyMove m).makespan I hprec hm.digraph_isAcyclic <
        st.best.makespan I hprec hbest.digraph_isAcyclic
    · have hb : (tabuSearchStep I hprec M order tMax st).best = st.curr.applyMove m := by
        rw [hstep]; dsimp only; simp only [hlt, ↓reduceIte]
      rw [makespan_congr hb hprec _ hm.digraph_isAcyclic]; exact hlt.le
    · have hb : (tabuSearchStep I hprec M order tMax st).best = st.best := by
        rw [hstep]; dsimp only; simp only [hlt, ↓reduceIte]
      rw [makespan_congr hb hprec _ hbest.digraph_isAcyclic]

/-- **Aspiration improvement guarantee**: whenever a feasible move `m ∈ M st.curr hcurr` in `order`
strictly beats `st.best.makespan`, `tabuSearchStep` achieves an incumbent makespan at most
`(st.curr.applyMove m).makespan`, even if `(m.op, m.machine) ∈ st.tabuList`. -/
theorem makespan_best_tabuSearchStep_le_of_lt {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) {st : TabuState O F}
    (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I)
    {m : RelocationMove O F} (hm_ord : m ∈ order) (hm_M : m ∈ M st.curr hcurr)
    (hm : (st.curr.applyMove m).IsFeasible I)
    (hlt : (st.curr.applyMove m).makespan I hprec hm.digraph_isAcyclic <
      st.best.makespan I hprec hbest.digraph_isAcyclic) :
    (tabuSearchStep I hprec M order tMax st).best.makespan I hprec
      (isFeasible_best_tabuSearchStep hprec M order tMax hcurr hbest).digraph_isAcyclic ≤
    (st.curr.applyMove m).makespan I hprec hm.digraph_isAcyclic := by
  obtain ⟨m_star, heq⟩ := exists_bestTabuMove_eq_some_of_lt hm_ord hm_M hm hlt
  obtain ⟨_, hm_star, _, _, _, _, _, _⟩ := bestTabuMove_eq_some_spec heq
  have hle_m := makespan_le_of_bestTabuMove_eq_some heq hm_star hm_ord hm_M hm (.inr hlt)
  have hlt_star := hle_m.trans_lt hlt
  have hb : (tabuSearchStep I hprec M order tMax st).best = st.curr.applyMove m_star := by
    rw [tabuSearchStep_of_bestTabuMove_eq_some hprec M order tMax hcurr hbest heq hm_star]
    dsimp only; simp only [hlt_star, ↓reduceIte]
  rw [makespan_congr hb hprec _ hm_star.digraph_isAcyclic]; exact hle_m

/-- **Singleton self-move tabu exhaustion**: if `M S hS = {m₀}` for a self-move `S.applyMove m₀ = S`
occurring in `order` and `1 ≤ tMax`, then starting at `st₀ = ⟨S, S, []⟩`, iteration 1 produces
`st₁ = ⟨S, S, [(m₀.op, m₀.machine)]⟩` and at iteration 2 `bestTabuMove` on `st₁` returns `none`. -/
theorem bestTabuMove_step1_eq_none_of_singleton {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S' : Schedule O F, S'.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) {tMax : ℕ} (ht : 1 ≤ tMax)
    {S : Schedule O F} (hS : S.IsFeasible I) {m₀ : RelocationMove O F}
    (hM_eq : ∀ hS' : S.IsFeasible I, M S hS' = {m₀})
    (hm_ord : m₀ ∈ order) (hself : S.applyMove m₀ = S) :
    let st₁ := tabuSearchStep I hprec M order tMax ⟨S, S, []⟩
    let hcurr₁ := isFeasible_curr_tabuSearchStep hprec M order tMax hS hS
    let hbest₁ := isFeasible_best_tabuSearchStep hprec M order tMax hS hS
    st₁.curr = S ∧ st₁.best = S ∧ st₁.tabuList = [(m₀.op, m₀.machine)] ∧
    bestTabuMove I hprec st₁.curr st₁.tabuList
      (st₁.best.makespan I hprec hbest₁.digraph_isAcyclic) (M st₁.curr hcurr₁) order = none := by
  intro st₁ hcurr₁ hbest₁
  have hm_feas : (S.applyMove m₀).IsFeasible I := hself.symm ▸ hS
  have hsel₀ : bestTabuMove I hprec S [] (S.makespan I hprec hS.digraph_isAcyclic)
      (M S hS) order = some m₀ := by
    cases h : bestTabuMove I hprec S [] (S.makespan I hprec hS.digraph_isAcyclic) (M S hS) order
        with
    | none =>
      exact (bestTabuMove_eq_none_iff.mp h m₀ hm_ord
        (by rw [hM_eq hS]; simp) hm_feas (.inl (by simp))).elim
    | some m =>
      obtain ⟨hm_in, _⟩ := bestTabuMove_eq_some_spec h
      rw [hM_eq hS, Finset.mem_singleton] at hm_in; exact congrArg some hm_in
  have hst₁ : st₁ = ⟨S, S, [(m₀.op, m₀.machine)]⟩ := by
    dsimp only [st₁]
    rw [tabuSearchStep_of_bestTabuMove_eq_some hprec M order tMax hS hS hsel₀ hm_feas]
    have hnlt : ¬ (S.applyMove m₀).makespan I hprec hm_feas.digraph_isAcyclic <
        S.makespan I hprec hS.digraph_isAcyclic := by
      rw [makespan_congr hself hprec hm_feas.digraph_isAcyclic hS.digraph_isAcyclic]
      exact lt_irrefl _
    simp only [hnlt, ↓reduceIte]
    simp only [hself, tabuPush_nil_of_one_le ht]
  have hcurr_eq : st₁.curr = S := congrArg TabuState.curr hst₁
  have hbest_eq : st₁.best = S := congrArg TabuState.best hst₁
  have htabu_eq : st₁.tabuList = [(m₀.op, m₀.machine)] := congrArg TabuState.tabuList hst₁
  refine ⟨hcurr_eq, hbest_eq, htabu_eq, bestTabuMove_eq_none_iff.mpr fun m _ hmM₁ hfeas₁ hadm ↦ ?_⟩
  have hm_eq : m = m₀ := by
    have hM₁ : ∀ hc : st₁.curr.IsFeasible I, M st₁.curr hc = {m₀} := by
      rw [hcurr_eq]; exact hM_eq
    rwa [hM₁ hcurr₁, Finset.mem_singleton] at hmM₁
  subst hm_eq
  rcases (st₁.curr.isTabuAdmissible_iff).mp hadm with hnot_tabu | hasp
  · rw [htabu_eq] at hnot_tabu; simp at hnot_tabu
  · have happ₁ : st₁.curr.applyMove m = S := by rw [hcurr_eq, hself]
    rw [makespan_congr happ₁ hprec hfeas₁.digraph_isAcyclic hS.digraph_isAcyclic,
      makespan_congr hbest_eq hprec hbest₁.digraph_isAcyclic hS.digraph_isAcyclic] at hasp
    exact lt_irrefl _ hasp

/-- Multi-iteration Tabu Search trajectory starting from an arbitrary `TabuState`. -/
noncomputable def tabuSearchIter (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) (st : TabuState O F) : ℕ → TabuState O F
  | 0 => st
  | n + 1 => tabuSearchStep I hprec M order tMax (tabuSearchIter I hprec M order tMax st n)

/-- Zero-iteration unfolding of `tabuSearchIter`. -/
@[simp] theorem tabuSearchIter_zero (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) (st : TabuState O F) :
    tabuSearchIter I hprec M order tMax st 0 = st := by rfl

/-- Successor-iteration unfolding of `tabuSearchIter`. -/
@[simp] theorem tabuSearchIter_succ (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) (st : TabuState O F) (n : ℕ) :
    tabuSearchIter I hprec M order tMax st (n + 1) =
      tabuSearchStep I hprec M order tMax (tabuSearchIter I hprec M order tMax st n) := by rfl

private theorem isFeasible_tabuSearchIter {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) {st : TabuState O F}
    (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    ∀ n : ℕ, (tabuSearchIter I hprec M order tMax st n).curr.IsFeasible I ∧
      (tabuSearchIter I hprec M order tMax st n).best.IsFeasible I
  | 0 => ⟨hcurr, hbest⟩
  | n + 1 =>
    let ih := isFeasible_tabuSearchIter hprec M order tMax hcurr hbest n
    ⟨isFeasible_curr_tabuSearchStep hprec M order tMax ih.1 ih.2,
     isFeasible_best_tabuSearchStep hprec M order tMax ih.1 ih.2⟩

/-- `tabuSearchIter` preserves feasibility of `curr` across all iterations. -/
theorem isFeasible_curr_tabuSearchIter {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) {st : TabuState O F}
    (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) (n : ℕ) :
    (tabuSearchIter I hprec M order tMax st n).curr.IsFeasible I :=
  (isFeasible_tabuSearchIter hprec M order tMax hcurr hbest n).1

/-- `tabuSearchIter` preserves feasibility of `best` across all iterations. -/
theorem isFeasible_best_tabuSearchIter {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) {st : TabuState O F}
    (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) (n : ℕ) :
    (tabuSearchIter I hprec M order tMax st n).best.IsFeasible I :=
  (isFeasible_tabuSearchIter hprec M order tMax hcurr hbest n).2

/-- `tabuSearchIter` preserves duplicate-freeness of `tabuList` across all iterations. -/
theorem nodup_tabuList_tabuSearchIter {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) {st : TabuState O F}
    (hnodup : st.tabuList.Nodup) :
    ∀ n : ℕ, (tabuSearchIter I hprec M order tMax st n).tabuList.Nodup
  | 0 => hnodup
  | n + 1 =>
    nodup_tabuList_tabuSearchStep hprec M order tMax
      (nodup_tabuList_tabuSearchIter hprec M order tMax hnodup n)

/-- `tabuSearchIter` preserves `tabuList.length ≤ tMax` across all iterations. -/
theorem length_tabuList_tabuSearchIter_le {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) {tMax : ℕ} {st : TabuState O F}
    (hlen : st.tabuList.length ≤ tMax) :
    ∀ n : ℕ, (tabuSearchIter I hprec M order tMax st n).tabuList.length ≤ tMax
  | 0 => hlen
  | n + 1 =>
    length_tabuList_tabuSearchStep_le hprec M order
      (length_tabuList_tabuSearchIter_le hprec M order hlen n)

/-- Incumbent makespan `best.makespan` along `tabuSearchIter` is antitone in `n`. -/
theorem makespan_best_tabuSearchIter_antitone {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) {st : TabuState O F}
    (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    Antitone (fun n : ℕ ↦
      (tabuSearchIter I hprec M order tMax st n).best.makespan I hprec
        (isFeasible_best_tabuSearchIter hprec M order tMax hcurr hbest n).digraph_isAcyclic) :=
  antitone_nat_of_succ_le fun n ↦
    makespan_best_tabuSearchStep_le hprec M order tMax
      (isFeasible_curr_tabuSearchIter hprec M order tMax hcurr hbest n)
      (isFeasible_best_tabuSearchIter hprec M order tMax hcurr hbest n)

end TabuSearchIter

section TabuSearchVariants

variable {O : Type u} {F : Type v} [Fintype O] [Fintype F] [Nonempty O]
  [DecidableEq O] [DecidableEq F]

/-- Initial Tabu Search state with `curr = best = bestConstructiveInit` and `tabuList = []`. -/
noncomputable def tabuInitState (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) : TabuState O F where
  curr := bestConstructiveInit I hprec helig
  best := bestConstructiveInit I hprec helig
  tabuList := []

/-- Definitional unfolding of `tabuInitState`. -/
theorem tabuInitState_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    tabuInitState I hprec helig =
      ⟨bestConstructiveInit I hprec helig, bestConstructiveInit I hprec helig, []⟩ := by rfl

/-- Current-schedule projection of `tabuInitState`. -/
@[simp] theorem curr_tabuInitState (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    (tabuInitState I hprec helig).curr = bestConstructiveInit I hprec helig := by rfl

/-- Incumbent-schedule projection of `tabuInitState`. -/
@[simp] theorem best_tabuInitState (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    (tabuInitState I hprec helig).best = bestConstructiveInit I hprec helig := by rfl

/-- Tabu-list projection of `tabuInitState`. -/
@[simp] theorem tabuList_tabuInitState (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    (tabuInitState I hprec helig).tabuList = [] := by rfl

/-- Complete Tabu Search metaheuristic (`TS`) initialized at `tabuInitState I hprec helig` and
executed for `iters` iterations. -/
noncomputable def tabuSearch (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax iters : ℕ) : TabuState O F :=
  tabuSearchIter I hprec M order tMax (tabuInitState I hprec helig) iters

/-- Definitional unfolding of `tabuSearch`. -/
theorem tabuSearch_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax iters : ℕ) :
    tabuSearch I hprec helig M order tMax iters =
      tabuSearchIter I hprec M order tMax (tabuInitState I hprec helig) iters := by rfl

/-- Reduced-neighborhood Tabu Search (`TS-RN`) scanning `Schedule.reducedMoves` in
`canonicalMoveOrder O F`. -/
noncomputable def tsReduced (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (tMax iters : ℕ) : TabuState O F :=
  tabuSearch I hprec helig (fun S hS ↦ S.reducedMoves I hprec hS)
    (canonicalMoveOrder O F) tMax iters

/-- Definitional unfolding of `tsReduced`. -/
theorem tsReduced_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (tMax iters : ℕ) :
    tsReduced I hprec helig tMax iters =
      tabuSearch I hprec helig (fun S hS ↦ S.reducedMoves I hprec hS)
        (canonicalMoveOrder O F) tMax iters := by rfl

/-- Cropped-neighborhood Tabu Search (`TS-CN`) scanning `Schedule.croppedMoves` in
`canonicalMoveOrder O F`. -/
noncomputable def tsCropped (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (tMax iters : ℕ) : TabuState O F :=
  tabuSearch I hprec helig (fun S hS ↦ S.croppedMoves I hprec hS)
    (canonicalMoveOrder O F) tMax iters

/-- Definitional unfolding of `tsCropped`. -/
theorem tsCropped_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (tMax iters : ℕ) :
    tsCropped I hprec helig tMax iters =
      tabuSearch I hprec helig (fun S hS ↦ S.croppedMoves I hprec hS)
        (canonicalMoveOrder O F) tMax iters := by rfl

/-- Full-neighborhood Tabu Search scanning `Schedule.fullMoves` in `canonicalMoveOrder O F`. -/
noncomputable def tsFull (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (tMax iters : ℕ) : TabuState O F :=
  tabuSearch I hprec helig (fun S _ ↦ S.fullMoves I) (canonicalMoveOrder O F) tMax iters

/-- Definitional unfolding of `tsFull`. -/
theorem tsFull_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (tMax iters : ℕ) :
    tsFull I hprec helig tMax iters =
      tabuSearch I hprec helig (fun S _ ↦ S.fullMoves I)
        (canonicalMoveOrder O F) tMax iters := by rfl

/-- **Current-schedule feasibility of `tabuSearch`** across all iterations `iters`. -/
theorem isFeasible_curr_tabuSearch (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax iters : ℕ) :
    (tabuSearch I hprec helig M order tMax iters).curr.IsFeasible I :=
  isFeasible_curr_tabuSearchIter hprec M order tMax
    (isFeasible_bestConstructiveInit I hprec helig)
    (isFeasible_bestConstructiveInit I hprec helig) iters

/-- **Incumbent-schedule feasibility of `tabuSearch`** across all iterations `iters`. -/
theorem isFeasible_best_tabuSearch (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax iters : ℕ) :
    (tabuSearch I hprec helig M order tMax iters).best.IsFeasible I :=
  isFeasible_best_tabuSearchIter hprec M order tMax
    (isFeasible_bestConstructiveInit I hprec helig)
    (isFeasible_bestConstructiveInit I hprec helig) iters

/-- Current-schedule feasibility of `tsReduced` across all iterations. -/
theorem isFeasible_curr_tsReduced (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (tMax iters : ℕ) :
    (tsReduced I hprec helig tMax iters).curr.IsFeasible I :=
  isFeasible_curr_tabuSearch I hprec helig _ _ tMax iters

/-- Incumbent-schedule feasibility of `tsReduced` across all iterations. -/
theorem isFeasible_best_tsReduced (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (tMax iters : ℕ) :
    (tsReduced I hprec helig tMax iters).best.IsFeasible I :=
  isFeasible_best_tabuSearch I hprec helig _ _ tMax iters

/-- Current-schedule feasibility of `tsCropped` across all iterations. -/
theorem isFeasible_curr_tsCropped (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (tMax iters : ℕ) :
    (tsCropped I hprec helig tMax iters).curr.IsFeasible I :=
  isFeasible_curr_tabuSearch I hprec helig _ _ tMax iters

/-- Incumbent-schedule feasibility of `tsCropped` across all iterations. -/
theorem isFeasible_best_tsCropped (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (tMax iters : ℕ) :
    (tsCropped I hprec helig tMax iters).best.IsFeasible I :=
  isFeasible_best_tabuSearch I hprec helig _ _ tMax iters

/-- **Tabu-list duplicate-freeness of `tabuSearch`** across all iterations `iters`. -/
theorem nodup_tabuList_tabuSearch (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax iters : ℕ) :
    (tabuSearch I hprec helig M order tMax iters).tabuList.Nodup :=
  nodup_tabuList_tabuSearchIter hprec M order tMax List.nodup_nil iters

/-- **Tabu-list capacity invariance of `tabuSearch`**: `tabuList.length ≤ tMax` across all
iterations `iters`. -/
theorem length_tabuList_tabuSearch_le (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax iters : ℕ) :
    (tabuSearch I hprec helig M order tMax iters).tabuList.length ≤ tMax :=
  length_tabuList_tabuSearchIter_le hprec M order (Nat.zero_le tMax) iters

/-- **Incumbent makespan antitonicity of `tabuSearch`** in `iters`. -/
theorem makespan_best_tabuSearch_antitone (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax : ℕ) :
    Antitone (fun iters : ℕ ↦
      (tabuSearch I hprec helig M order tMax iters).best.makespan I hprec
        (isFeasible_best_tabuSearch I hprec helig M order tMax iters).digraph_isAcyclic) :=
  makespan_best_tabuSearchIter_antitone hprec M order tMax
    (isFeasible_bestConstructiveInit I hprec helig)
    (isFeasible_bestConstructiveInit I hprec helig)

/-- **Constructive-initializer dominance of `tabuSearch`**: at every iteration `iters`,
`best.makespan ≤ min (makespan deterministicECT) (makespan deterministicEST)`. -/
theorem makespan_best_tabuSearch_le_bestConstructiveInit (I : FJSInstance O F)
    (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (tMax iters : ℕ) :
    (tabuSearch I hprec helig M order tMax iters).best.makespan I hprec
      (isFeasible_best_tabuSearch I hprec helig M order tMax iters).digraph_isAcyclic ≤
    min ((deterministicECT I hprec helig).makespan I hprec
          (isFeasible_deterministicECT I hprec helig).digraph_isAcyclic)
        ((deterministicEST I hprec helig).makespan I hprec
          (isFeasible_deterministicEST I hprec helig).digraph_isAcyclic) := by
  have hle := makespan_best_tabuSearch_antitone I hprec helig M order tMax (Nat.zero_le iters)
  dsimp only at hle
  have h0 : (tabuSearch I hprec helig M order tMax 0).best = bestConstructiveInit I hprec helig :=
    rfl
  rw [makespan_congr h0 hprec _ (isFeasible_bestConstructiveInit I hprec helig).digraph_isAcyclic,
    makespan_bestConstructiveInit_eq_min I hprec helig] at hle
  exact hle

/-- Constructive-initializer dominance of `tsReduced` across all iterations. -/
theorem makespan_best_tsReduced_le_bestConstructiveInit (I : FJSInstance O F)
    (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty) (tMax iters : ℕ) :
    (tsReduced I hprec helig tMax iters).best.makespan I hprec
      (isFeasible_best_tsReduced I hprec helig tMax iters).digraph_isAcyclic ≤
    min ((deterministicECT I hprec helig).makespan I hprec
          (isFeasible_deterministicECT I hprec helig).digraph_isAcyclic)
        ((deterministicEST I hprec helig).makespan I hprec
          (isFeasible_deterministicEST I hprec helig).digraph_isAcyclic) :=
  makespan_best_tabuSearch_le_bestConstructiveInit I hprec helig _ _ tMax iters

/-- Constructive-initializer dominance of `tsCropped` across all iterations. -/
theorem makespan_best_tsCropped_le_bestConstructiveInit (I : FJSInstance O F)
    (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty) (tMax iters : ℕ) :
    (tsCropped I hprec helig tMax iters).best.makespan I hprec
      (isFeasible_best_tsCropped I hprec helig tMax iters).digraph_isAcyclic ≤
    min ((deterministicECT I hprec helig).makespan I hprec
          (isFeasible_deterministicECT I hprec helig).digraph_isAcyclic)
        ((deterministicEST I hprec helig).makespan I hprec
          (isFeasible_deterministicEST I hprec helig).digraph_isAcyclic) :=
  makespan_best_tabuSearch_le_bestConstructiveInit I hprec helig _ _ tMax iters

end TabuSearchVariants

/-! ### Genuine-carrier tabu-exhaustion instance and positive aspiration witness -/

section TabuExhaustionAndNonVacuity

/-- 2-operation, 2-machine FJS-SF-LE instance with full machine eligibility, standard processing
times `1` (operation `0`) and `10` (operation `1`), precedence arc `0 → 1`, and learning rate `12`.
-/
def tabuExhaustionInstance : FJSInstance (Fin 2) (Fin 2) where
  eligible _ := Set.univ
  procTime i _ := if i = 0 then 1 else 10
  prec := ⟨fun i j ↦ i = 0 ∧ j = 1⟩
  learningRate := 12

/-- Definitional unfolding of `tabuExhaustionInstance`. -/
theorem tabuExhaustionInstance_def :
    tabuExhaustionInstance =
      { eligible := fun _ ↦ Set.univ
        procTime := fun i _ ↦ if i = 0 then 1 else 10
        prec := ⟨fun i j ↦ i = 0 ∧ j = 1⟩
        learningRate := 12 } := by rfl

/-- `tabuExhaustionInstance` satisfies `FJSInstance.IsWellFormed`. -/
theorem isWellFormed_tabuExhaustionInstance : tabuExhaustionInstance.IsWellFormed := by
  refine ⟨isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun i j h ↦ ?_⟩,
    by norm_num [tabuExhaustionInstance_def], fun _ ↦ ⟨0, Set.mem_univ 0⟩,
    fun i _ _ ↦ by rw [tabuExhaustionInstance_def]; dsimp only; split_ifs <;> norm_num⟩
  rcases h with ⟨rfl, rfl⟩; decide

/-- Feasible schedule on `tabuExhaustionInstance` assigning both operations to machine `0` in queue
order `[0, 1]` and leaving machine `1` empty. -/
def tabuExhaustionSchedule : Schedule (Fin 2) (Fin 2) where
  assign _ := 0
  queues k := if k = 0 then [0, 1] else []

/-- Definitional unfolding of `tabuExhaustionSchedule`. -/
theorem tabuExhaustionSchedule_def :
    tabuExhaustionSchedule =
      { assign := fun _ ↦ 0
        queues := fun k ↦ if k = 0 then [0, 1] else [] } := by rfl

private def exhRank : Bool ⊕ Fin 2 → ℕ
  | Sum.inl false => 0
  | Sum.inr 0 => 1
  | Sum.inr 1 => 2
  | Sum.inl true => 3

private lemma isSource_iff_tabuExhaustion (i : Fin 2) :
    tabuExhaustionInstance.prec.IsSource i ↔ i = 0 := by
  rw [isSource_iff, tabuExhaustionInstance_def]; fin_cases i
  · simp
  · exact ⟨fun h ↦ (h 0 ⟨rfl, rfl⟩).elim, by decide⟩

private lemma isSink_iff_tabuExhaustion (i : Fin 2) :
    tabuExhaustionInstance.prec.IsSink i ↔ i = 1 := by
  rw [isSink_iff, tabuExhaustionInstance_def]; fin_cases i
  · exact ⟨fun h ↦ (h 1 ⟨rfl, rfl⟩).elim, by decide⟩
  · simp

private lemma baseDigraph_tabuExhaustion_adj_iff (u y : Bool ⊕ Fin 2) :
    (baseDigraph tabuExhaustionInstance.prec).Adj u y ↔
      (u = sourceNode ∧ y = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ y = Sum.inr 1) ∨
        (u = Sum.inr 1 ∧ y = sinkNode) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨i, j, rfl, rfl, rfl, rfl⟩ | ⟨j, rfl, rfl, hsrc⟩ | ⟨i, rfl, rfl, hsnk⟩)
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · rw [isSource_iff_tabuExhaustion] at hsrc; subst hsrc; exact .inl ⟨rfl, rfl⟩
    · rw [isSink_iff_tabuExhaustion] at hsnk; subst hsnk; exact .inr (.inr ⟨rfl, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inr (.inl ⟨0, rfl, rfl, (isSource_iff_tabuExhaustion 0).mpr rfl⟩)
    · exact .inl ⟨0, 1, rfl, rfl, rfl, rfl⟩
    · exact .inr (.inr ⟨1, rfl, rfl, (isSink_iff_tabuExhaustion 1).mpr rfl⟩)

private lemma digraph_tabuExhaustion_adj_iff (u y : Bool ⊕ Fin 2) :
    (tabuExhaustionSchedule.digraph tabuExhaustionInstance).Adj u y ↔
      (u = sourceNode ∧ y = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ y = Sum.inr 1) ∨
        (u = Sum.inr 1 ∧ y = sinkNode) := by
  refine ⟨?_, fun h ↦ .inl ((baseDigraph_tabuExhaustion_adj_iff u y).mpr h)⟩
  rintro (hbase | ⟨k, a, b, rfl, rfl, hcon⟩)
  · exact (baseDigraph_tabuExhaustion_adj_iff u y).mp hbase
  · fin_cases k
    · simp only [Fin.zero_eta, tabuExhaustionSchedule_def, ↓reduceIte, isConsecutiveIn_cons_cons,
        not_isConsecutiveIn_singleton, or_false] at hcon
      rcases hcon with ⟨rfl, rfl⟩; exact .inr (.inl ⟨rfl, rfl⟩)
    · simp only [Fin.mk_one, tabuExhaustionSchedule_def, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        not_isConsecutiveIn_nil] at hcon

private lemma chainDigraph_isAcyclic {D : Digraph (Bool ⊕ Fin 2)}
    (hD : ∀ u y, D.Adj u y ↔ (u = sourceNode ∧ y = Sum.inr 0) ∨
      (u = Sum.inr 0 ∧ y = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ y = sinkNode)) :
    D.IsAcyclic := by
  have htr : ∀ {u y : Bool ⊕ Fin 2}, TransGen D.Adj u y → exhRank u < exhRank y := by
    intro u y ht
    induction ht with
    | single hadj =>
      rcases (hD _ _).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | @tail b c _ hadj ih =>
      have hlt : exhRank b < exhRank c := by
        rcases (hD b c).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      exact ih.trans hlt
  exact fun x hxx ↦ Nat.lt_irrefl _ (htr hxx)

private def chainExpectedVerts : Bool ⊕ Fin 2 → List (Bool ⊕ Fin 2)
  | Sum.inl false => [sourceNode]
  | Sum.inr 0 => [sourceNode, Sum.inr 0]
  | Sum.inr 1 => [sourceNode, Sum.inr 0, Sum.inr 1]
  | Sum.inl true => [sourceNode, Sum.inr 0, Sum.inr 1, sinkNode]

private def chainExpectedWeight (w : Bool ⊕ Fin 2 → ℤ) : Bool ⊕ Fin 2 → ℤ
  | Sum.inl false => w sourceNode
  | Sum.inr 0 => w sourceNode + w (Sum.inr 0)
  | Sum.inr 1 => w sourceNode + w (Sum.inr 0) + w (Sum.inr 1)
  | Sum.inl true => w sourceNode + w (Sum.inr 0) + w (Sum.inr 1) + w sinkNode

private lemma chainWalk_vertices_and_weight {D : Digraph (Bool ⊕ Fin 2)}
    (hD : ∀ u y, D.Adj u y ↔ (u = sourceNode ∧ y = Sum.inr 0) ∨
      (u = Sum.inr 0 ∧ y = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ y = sinkNode))
    (w : Bool ⊕ Fin 2 → ℤ) {z : Bool ⊕ Fin 2} (p : ArrowWalk D.AdjHom sourceNode z) :
    p.vertices = chainExpectedVerts z ∧ D.walkVertexWeight w p = chainExpectedWeight w z := by
  induction p with
  | nil => exact ⟨rfl, D.walkVertexWeight_nil w sourceNode⟩
  | @cons u y p' e ih =>
    let p₀ : ArrowWalk D.AdjHom sourceNode u := p'
    obtain ⟨hv, hw⟩ : p₀.vertices = chainExpectedVerts u ∧
        D.walkVertexWeight w p₀ = chainExpectedWeight w u := ih
    have hcons_v : (p₀.cons e).vertices = p₀.vertices ++ [y] :=
      (ArrowWalk.vertices_cons p₀ e).trans List.concat_eq_append
    have hcons_w : D.walkVertexWeight w (p₀.cons e) = D.walkVertexWeight w p₀ + w y :=
      D.walkVertexWeight_cons w p₀ e
    rcases (hD u y).mp e.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [hcons_v, hcons_w, hv, hw]; exact ⟨rfl, rfl⟩

/-- `tabuExhaustionSchedule` is feasible for `tabuExhaustionInstance`. -/
theorem isFeasible_tabuExhaustionSchedule :
    tabuExhaustionSchedule.IsFeasible tabuExhaustionInstance :=
  ⟨fun _ ↦ Set.mem_univ _,
    ⟨fun k ↦ by fin_cases k <;> decide, fun i k ↦ by fin_cases i <;> fin_cases k <;> decide⟩,
    chainDigraph_isAcyclic digraph_tabuExhaustion_adj_iff⟩

/-- `tabuExhaustionSchedule` has makespan `100` on `tabuExhaustionInstance`. -/
theorem makespan_tabuExhaustionSchedule :
    tabuExhaustionSchedule.makespan tabuExhaustionInstance
      isWellFormed_tabuExhaustionInstance.prec_isAcyclic
      isFeasible_tabuExhaustionSchedule.digraph_isAcyclic = 100 := by
  have hw0 : tabuExhaustionSchedule.vertexWeight tabuExhaustionInstance (Sum.inr 0) = 100 := by
    rw [Schedule.vertexWeight_inr, Schedule.opWeight_def]
    have hq : queuePos (tabuExhaustionSchedule.queues (tabuExhaustionSchedule.assign 0)) 0 = 1 :=
      by decide
    rw [hq, tabuExhaustionInstance_def, learningTime_one]; norm_num
  have hw1 : tabuExhaustionSchedule.vertexWeight tabuExhaustionInstance (Sum.inr 1) = 0 := by
    rw [Schedule.vertexWeight_inr, Schedule.opWeight_def]
    have hq : queuePos (tabuExhaustionSchedule.queues (tabuExhaustionSchedule.assign 1)) 1 = 2 :=
      by decide
    have hrpow : (2 : ℝ) ^ (12 : ℝ) = 4096 := by norm_num
    rw [hq, tabuExhaustionInstance_def, learningTime_def, Nat.cast_ofNat, hrpow, Int.floor_eq_iff]
    norm_num
  obtain ⟨p, hp⟩ := tabuExhaustionSchedule.exists_isCriticalPath
    isWellFormed_tabuExhaustionInstance.prec_isAcyclic
    isFeasible_tabuExhaustionSchedule.digraph_isAcyclic
  have hwt := (tabuExhaustionSchedule.isCriticalPath_iff_walkVertexWeight_eq_makespan
    isWellFormed_tabuExhaustionInstance.prec_isAcyclic
    isFeasible_tabuExhaustionSchedule.digraph_isAcyclic p).mp hp
  rw [(chainWalk_vertices_and_weight digraph_tabuExhaustion_adj_iff _ p).2] at hwt
  change tabuExhaustionSchedule.vertexWeight tabuExhaustionInstance sourceNode +
      tabuExhaustionSchedule.vertexWeight tabuExhaustionInstance (Sum.inr 0) +
      tabuExhaustionSchedule.vertexWeight tabuExhaustionInstance (Sum.inr 1) +
      tabuExhaustionSchedule.vertexWeight tabuExhaustionInstance sinkNode = _ at hwt
  rw [Schedule.vertexWeight_sourceNode, Schedule.vertexWeight_sinkNode, hw0, hw1] at hwt
  omega

private lemma reducedDigraph_tabuExhaustion_adj_iff (v : Fin 2) (u y : Bool ⊕ Fin 2) :
    (tabuExhaustionSchedule.reducedDigraph tabuExhaustionInstance v).Adj u y ↔
      (u = sourceNode ∧ y = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ y = Sum.inr 1) ∨
        (u = Sum.inr 1 ∧ y = sinkNode) := by
  rw [Schedule.reducedDigraph_def]
  refine ⟨?_, fun h ↦ .inl ((baseDigraph_tabuExhaustion_adj_iff u y).mpr h)⟩
  rintro (hbase | ⟨k, a, b, rfl, rfl, hcon⟩)
  · exact (baseDigraph_tabuExhaustion_adj_iff u y).mp hbase
  · have hq : tabuExhaustionSchedule.removeQueues v k = [] ∨
        ∃ x : Fin 2, tabuExhaustionSchedule.removeQueues v k = [x] := by
      fin_cases v <;> fin_cases k
      · exact .inr ⟨1, by decide⟩
      · exact .inl (by decide)
      · exact .inr ⟨0, by decide⟩
      · exact .inl (by decide)
    rcases hq with heq | ⟨x, heq⟩
    · rw [heq] at hcon; exact (not_isConsecutiveIn_nil a b hcon).elim
    · rw [heq] at hcon; exact (not_isConsecutiveIn_singleton a b x hcon).elim

private lemma makespan_le_reducedCriticalLength_tabuExhaustion (v : Fin 2) :
    let hprec := isWellFormed_tabuExhaustionInstance.prec_isAcyclic
    let hS := isFeasible_tabuExhaustionSchedule
    tabuExhaustionSchedule.makespan tabuExhaustionInstance hprec hS.digraph_isAcyclic ≤
      tabuExhaustionSchedule.reducedCriticalLength tabuExhaustionInstance v hprec
        (tabuExhaustionSchedule.isAcyclic_reducedDigraph hS.queueConsistent
          hS.digraph_isAcyclic v) := by
  intro hprec hS
  rw [makespan_tabuExhaustionSchedule]
  have hsum : 100 ≤
      tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance v sourceNode +
      tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance v (Sum.inr 0) +
      tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance v (Sum.inr 1) +
      tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance v sinkNode := by
    rw [Schedule.reducedWeight_sourceNode, Schedule.reducedWeight_sinkNode]
    fin_cases v
    · simp only [Fin.zero_eta]
      have hw0 : tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance 0 (Sum.inr 0) = 0 := by
        rw [Schedule.reducedWeight_def]; simp
      have hw1 : tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance 0 (Sum.inr 1) =
          1000 := by
        rw [Schedule.reducedWeight_inr_of_ne _ _ (by decide)]
        have hq : queuePos (tabuExhaustionSchedule.removeQueues 0
            (tabuExhaustionSchedule.assign 1)) 1 = 1 := by decide
        rw [hq, tabuExhaustionInstance_def, learningTime_one]; norm_num
      rw [hw0, hw1]; omega
    · simp only [Fin.mk_one]
      have hw0 : tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance 1 (Sum.inr 0) =
          100 := by
        rw [Schedule.reducedWeight_inr_of_ne _ _ (by decide)]
        have hq : queuePos (tabuExhaustionSchedule.removeQueues 1
            (tabuExhaustionSchedule.assign 0)) 0 = 1 := by decide
        rw [hq, tabuExhaustionInstance_def, learningTime_one]; norm_num
      have hw1 : tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance 1 (Sum.inr 1) = 0 := by
        rw [Schedule.reducedWeight_def]; simp
      rw [hw0, hw1]; omega
  set hacyc := tabuExhaustionSchedule.isAcyclic_reducedDigraph hS.queueConsistent
    hS.digraph_isAcyclic v
  set p := tabuExhaustionSchedule.canonicalReducedWalk tabuExhaustionInstance hprec hS v
  have hp_le := tabuExhaustionSchedule.walkVertexWeight_le_reducedCriticalLength hprec hacyc p
  have hwt := (chainWalk_vertices_and_weight (reducedDigraph_tabuExhaustion_adj_iff v)
    (tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance v) p).2
  change _ = tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance v sourceNode +
      tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance v (Sum.inr 0) +
      tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance v (Sum.inr 1) +
      tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance v sinkNode at hwt
  omega

private lemma lowerGamma_tabuExhaustion_zero_zero :
    tabuExhaustionSchedule.lowerGamma tabuExhaustionInstance 0 0 = 0 := by
  have hnot : (1 : Fin 2) ∉ tabuExhaustionSchedule.reachesOp tabuExhaustionInstance 0 := by
    rw [Schedule.mem_reachesOp_iff]
    intro hr
    have hmono : ∀ {u y : Bool ⊕ Fin 2},
        ReflTransGen (tabuExhaustionSchedule.reducedDigraph tabuExhaustionInstance 0).Adj u y →
        exhRank u ≤ exhRank y := by
      intro u y ht
      induction ht with
      | refl => exact le_rfl
      | @tail b c _ hadj ih =>
        have hbc : exhRank b ≤ exhRank c := by
          rcases (reducedDigraph_tabuExhaustion_adj_iff 0 b c).mp hadj with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        exact ih.trans hbc
    have hbad := hmono hr
    change 2 ≤ 1 at hbad
    omega
  rw [Schedule.lowerGamma_def]
  have hq : tabuExhaustionSchedule.removeQueues 0 0 = [1] := by decide
  rw [hq]; simp [hnot]

private lemma lowerGamma_tabuExhaustion_one_zero :
    tabuExhaustionSchedule.lowerGamma tabuExhaustionInstance 1 0 = 1 := by
  have hmem : (0 : Fin 2) ∈ tabuExhaustionSchedule.reachesOp tabuExhaustionInstance 1 :=
    Schedule.mem_reachesOp_iff.mpr (ReflTransGen.single
      ((reducedDigraph_tabuExhaustion_adj_iff 1 _ _).mpr (.inr (.inl ⟨rfl, rfl⟩))))
  rw [Schedule.lowerGamma_def]
  have hq : tabuExhaustionSchedule.removeQueues 1 0 = [0] := by decide
  rw [hq]; simp [hmem]

/-- On `tabuExhaustionInstance`, the canonical reduced neighborhood `Schedule.reducedMoves` of
`tabuExhaustionSchedule` consists solely of the self-move `⟨0, 0, 1⟩`. -/
theorem reducedMoves_tabuExhaustionSchedule :
    tabuExhaustionSchedule.reducedMoves tabuExhaustionInstance
      isWellFormed_tabuExhaustionInstance.prec_isAcyclic isFeasible_tabuExhaustionSchedule =
    {⟨0, 0, 1⟩} := by
  set hprec := isWellFormed_tabuExhaustionInstance.prec_isAcyclic
  set hS := isFeasible_tabuExhaustionSchedule
  set P_minus := tabuExhaustionSchedule.canonicalReducedWalk tabuExhaustionInstance hprec hS
  rw [Schedule.reducedMoves_def]
  ext ⟨v, k, γ⟩
  rw [Schedule.mem_reducedMovesWith, Finset.mem_singleton, RelocationMove.ext_iff]
  dsimp only
  have hverts : (P_minus v).vertices = [sourceNode, Sum.inr 0, Sum.inr 1, sinkNode] :=
    (chainWalk_vertices_and_weight (reducedDigraph_tabuExhaustion_adj_iff v)
      (tabuExhaustionSchedule.reducedWeight tabuExhaustionInstance v) (P_minus v)).1
  have hup_eq : tabuExhaustionSchedule.reducedUpperBound tabuExhaustionInstance hprec hS
      P_minus v k =
      min (tabuExhaustionSchedule.upperGamma tabuExhaustionInstance v k)
        (tabuExhaustionSchedule.lastCriticalPos v
          [sourceNode, Sum.inr 0, Sum.inr 1, sinkNode] k) := by
    rw [Schedule.reducedUpperBound_def,
      ite_eq_left_iff.mpr fun h ↦ (h (makespan_le_reducedCriticalLength_tabuExhaustion v)).elim,
      hverts]
  rw [hup_eq]
  have helig : k ∈ tabuExhaustionInstance.eligible v := Set.mem_univ k
  simp only [helig, true_and]
  fin_cases v <;> fin_cases k <;> dsimp only
  · simp only [Fin.zero_eta, true_and]
    have hlcp : tabuExhaustionSchedule.lastCriticalPos 0
        [sourceNode, Sum.inr 0, Sum.inr 1, sinkNode] 0 = 1 := by decide
    have hmin : min (tabuExhaustionSchedule.upperGamma tabuExhaustionInstance 0 0) 1 = 1 :=
      Nat.min_eq_right (tabuExhaustionSchedule.one_le_upperGamma tabuExhaustionInstance 0 0)
    rw [lowerGamma_tabuExhaustion_zero_zero, hlcp, hmin]
    omega
  · simp only [Fin.zero_eta, Fin.mk_one]
    have hlcp : tabuExhaustionSchedule.lastCriticalPos 0
        [sourceNode, Sum.inr 0, Sum.inr 1, sinkNode] 1 = 0 := by decide
    rw [hlcp, Nat.min_zero]
    exact ⟨fun ⟨h1, h2⟩ ↦ by omega, fun ⟨_, hk, _⟩ ↦ by cases hk⟩
  · simp only [Fin.mk_one, Fin.zero_eta]
    have hlcp : tabuExhaustionSchedule.lastCriticalPos 1
        [sourceNode, Sum.inr 0, Sum.inr 1, sinkNode] 0 = 1 := by decide
    have hmin : min (tabuExhaustionSchedule.upperGamma tabuExhaustionInstance 1 0) 1 ≤ 1 :=
      Nat.min_le_right _ _
    rw [lowerGamma_tabuExhaustion_one_zero, hlcp]
    exact ⟨fun ⟨h1, h2⟩ ↦ by omega, fun ⟨hv, _, _⟩ ↦ by cases hv⟩
  · simp only [Fin.mk_one]
    have hlcp : tabuExhaustionSchedule.lastCriticalPos 1
        [sourceNode, Sum.inr 0, Sum.inr 1, sinkNode] 1 = 0 := by decide
    rw [hlcp, Nat.min_zero]
    exact ⟨fun ⟨h1, h2⟩ ↦ by omega, fun ⟨hv, _, _⟩ ↦ by cases hv⟩

/-- On `tabuExhaustionInstance`, the canonical cropped neighborhood `Schedule.croppedMoves` of
`tabuExhaustionSchedule` also equals `{⟨0, 0, 1⟩}`. -/
theorem croppedMoves_tabuExhaustionSchedule :
    tabuExhaustionSchedule.croppedMoves tabuExhaustionInstance
      isWellFormed_tabuExhaustionInstance.prec_isAcyclic isFeasible_tabuExhaustionSchedule =
    {⟨0, 0, 1⟩} := by
  set hprec := isWellFormed_tabuExhaustionInstance.prec_isAcyclic
  set hS := isFeasible_tabuExhaustionSchedule
  rw [Schedule.croppedMoves_def]
  ext m
  rw [Schedule.mem_croppedMovesWith, ← Schedule.reducedMoves_def,
    reducedMoves_tabuExhaustionSchedule, Finset.mem_singleton]
  have hP := (chainWalk_vertices_and_weight digraph_tabuExhaustion_adj_iff
    (tabuExhaustionSchedule.vertexWeight tabuExhaustionInstance)
    (tabuExhaustionSchedule.canonicalCriticalPath tabuExhaustionInstance hprec hS)).1
  exact ⟨fun h ↦ h.1, fun hm ↦ ⟨hm, by subst hm; rw [hP]; decide⟩⟩

/-- **Tabu-exhaustion witness on `tabuExhaustionInstance`**: for every positive tabu-list capacity
`1 ≤ tMax`, starting at `st₀ = ⟨tabuExhaustionSchedule, tabuExhaustionSchedule, []⟩` under
`Schedule.reducedMoves` and `canonicalMoveOrder (Fin 2) (Fin 2)`, iteration 1 produces
`st₁ = ⟨tabuExhaustionSchedule, tabuExhaustionSchedule, [(0, 0)]⟩` and at iteration 2
`bestTabuMove` on `st₁` returns `none`. -/
theorem bestTabuMove_step1_tabuExhaustion_eq_none {tMax : ℕ} (ht : 1 ≤ tMax) :
    let hprec := isWellFormed_tabuExhaustionInstance.prec_isAcyclic
    let M := fun (S : Schedule (Fin 2) (Fin 2)) (hS : S.IsFeasible tabuExhaustionInstance) ↦
      S.reducedMoves tabuExhaustionInstance hprec hS
    let order := canonicalMoveOrder (Fin 2) (Fin 2)
    let st₀ : TabuState (Fin 2) (Fin 2) := ⟨tabuExhaustionSchedule, tabuExhaustionSchedule, []⟩
    let st₁ := tabuSearchStep tabuExhaustionInstance hprec M order tMax st₀
    let hcurr₁ := isFeasible_curr_tabuSearchStep hprec M order tMax
      isFeasible_tabuExhaustionSchedule isFeasible_tabuExhaustionSchedule
    let hbest₁ := isFeasible_best_tabuSearchStep hprec M order tMax
      isFeasible_tabuExhaustionSchedule isFeasible_tabuExhaustionSchedule
    st₁.curr = tabuExhaustionSchedule ∧
    st₁.best = tabuExhaustionSchedule ∧
    st₁.tabuList = [(0, 0)] ∧
    bestTabuMove tabuExhaustionInstance hprec st₁.curr st₁.tabuList
      (st₁.best.makespan tabuExhaustionInstance hprec hbest₁.digraph_isAcyclic)
      (M st₁.curr hcurr₁) order = none := by
  intro hprec M order st₀ st₁ hcurr₁ hbest₁
  refine bestTabuMove_step1_eq_none_of_singleton hprec M order ht
    isFeasible_tabuExhaustionSchedule (m₀ := ⟨0, 0, 1⟩) (fun hS' ↦ ?_)
    (by rw [mem_canonicalMoveOrder]; decide) ?_
  · rw [Subsingleton.elim hS' isFeasible_tabuExhaustionSchedule]
    exact reducedMoves_tabuExhaustionSchedule
  · ext x : 2 <;> (fin_cases x <;> decide)

/-- **Positive strict-improvement and aspiration witness on `fig1Instance` and `fig2aSchedule`**:
for every tabu list `T` (including when `(1, 1) ∈ T`, exercising the aspiration branch) and every
capacity `tMax`, starting at `st = ⟨fig2aSchedule, fig2aSchedule, T⟩` over `Schedule.reducedMoves`
and `canonicalMoveOrder (Fin 5) (Fin 2)`, `bestTabuMove` returns `some m_star` and `tabuSearchStep`
strictly reduces the incumbent makespan from `658` to at most `528`. -/
theorem tabuSearchStep_improves_fig2aSchedule (T : List (Fin 5 × Fin 2)) (tMax : ℕ) :
    let hprec := isWellFormed_fig1Instance.prec_isAcyclic
    let M := fun (S : Schedule (Fin 5) (Fin 2)) (hS : S.IsFeasible fig1Instance) ↦
      S.reducedMoves fig1Instance hprec hS
    let order := canonicalMoveOrder (Fin 5) (Fin 2)
    let st : TabuState (Fin 5) (Fin 2) := ⟨fig2aSchedule, fig2aSchedule, T⟩
    let hS := isFeasible_fig2aSchedule
    (∃ m_star : RelocationMove (Fin 5) (Fin 2),
      bestTabuMove fig1Instance hprec st.curr st.tabuList
        (st.best.makespan fig1Instance hprec hS.digraph_isAcyclic) (M st.curr hS) order =
        some m_star) ∧
    (tabuSearchStep fig1Instance hprec M order tMax st).best.makespan fig1Instance hprec
      (isFeasible_best_tabuSearchStep hprec M order tMax hS hS).digraph_isAcyclic ≤ 528 ∧
    (tabuSearchStep fig1Instance hprec M order tMax st).best.makespan fig1Instance hprec
      (isFeasible_best_tabuSearchStep hprec M order tMax hS hS).digraph_isAcyclic <
    st.best.makespan fig1Instance hprec hS.digraph_isAcyclic := by
  intro hprec M order st hS
  let m : RelocationMove (Fin 5) (Fin 2) := ⟨1, 1, 2⟩
  obtain ⟨heq_b, _, hm_redWith, _⟩ := croppedMovesWith_misses_improving_move_fig2a
  have hm_feas : (fig2aSchedule.applyMove m).IsFeasible fig1Instance :=
    heq_b.symm ▸ isFeasible_fig2bSchedule
  have hm_mk : (fig2aSchedule.applyMove m).makespan fig1Instance hprec hm_feas.digraph_isAcyclic =
      528 := by
    rw [makespan_congr heq_b hprec hm_feas.digraph_isAcyclic
      isFeasible_fig2bSchedule.digraph_isAcyclic, makespan_fig2bSchedule]
  have hlt : (fig2aSchedule.applyMove m).makespan fig1Instance hprec hm_feas.digraph_isAcyclic <
      fig2aSchedule.makespan fig1Instance hprec hS.digraph_isAcyclic := by
    rw [hm_mk, makespan_fig2aSchedule]; decide
  have hm_M : m ∈ M st.curr hS := by
    change m ∈ fig2aSchedule.reducedMoves fig1Instance hprec hS
    rw [Schedule.reducedMoves_def]
    exact hm_redWith _ (fig2aSchedule.isCriticalWalk_canonicalReducedWalk fig1Instance hprec hS)
  have hm_ord : m ∈ order := by rw [mem_canonicalMoveOrder]; decide
  have hle := makespan_best_tabuSearchStep_le_of_lt hprec M order tMax hS hS hm_ord hm_M hm_feas hlt
  refine ⟨exists_bestTabuMove_eq_some_of_lt hm_ord hm_M hm_feas hlt, ?_, hle.trans_lt hlt⟩
  rw [hm_mk] at hle; exact hle

end TabuExhaustionAndNonVacuity

end Papers.arxiv_2403_16787
