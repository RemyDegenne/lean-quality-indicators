module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Heng, Yi Sun, Jianhua Guo, "An
   efficient recursive decomposition algorithm for undirected graphs", arXiv:2602.19189 (v1),
   https://arxiv.org/abs/2602.19189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Computability.Complexity.AsymptoticCostBound
public import Papers.arxiv_2602_19189.Algorithms
public import Papers.arxiv_2602_19189.ComputableRDASubroutines

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_19189.AtomBounds
import Papers.arxiv_2602_19189.Complexity

/-!
# Computable Recursive Decomposition Algorithm (Algorithm 2) & `CostIsBigO` Bounds

This module formalizes an executable, `TimeM ℕ`-instrumented RAM implementation `rdaExec` of
Algorithm 2 (the Recursive Decomposition Algorithm, RDA) from Section 3 (lines 316–343) of
Pei Heng, Yi Sun, and Jianhua Guo, *An efficient recursive decomposition algorithm for undirected
graphs* (`arXiv:2602.19189v1`), parameterized over a monophonic-hull subroutine `cmsa` (with default
concrete instantiation `rdaExecHull := rdaExec (@cmsaHull)`).

Using `Cslib.CostIsBigO` along `Filter.atTop` on `ℕ × ℕ` (`(n, m)`), we establish:
1. `rdaExec_atoms_eq_rdaAtoms` / `rdaExecHull_atoms_eq_rdaAtoms`: exact equivalence with
   `rdaAtoms G.toSimpleGraph α` (Theorem 3.3).
2. `prop_rda_complexity_computable`: under `CMSACostHypothesis cmsa`, `(rdaExec cmsa G α).time`
   satisfies `Cslib.CostIsBigO Filter.atTop (fun p ↦ (p.1 : ℝ) * (p.2 : ℝ))` on all connected
   MCS-ordered graphs (`ConnectedMCSGraphInput`), with zero `2 ≤ n` guard.
3. `prop_rda_complexity_worst_case_computable`: unconditionally for `rdaExecHull` (no
   `CMSACostHypothesis` and no `2 ≤ n` guard), prime connected graphs execute in one iteration and
   satisfy `Cslib.CostIsBigO Filter.atTop (fun p ↦ (p.1 : ℝ) * (p.2 : ℝ))`.
4. `rdaExecHull_time_le` and `rdaExecHull_costIsBigO_poly`: unconditional `O(n^2 (n + m))`
   concrete polynomial time bound for `rdaExecHull` on arbitrary graphs.

## Main declarations

- `Papers.arxiv_2602_19189.rdaExecAux`, `Papers.arxiv_2602_19189.rdaExec`,
  `Papers.arxiv_2602_19189.rdaExecHull`
- `Papers.arxiv_2602_19189.rdaExec_atoms_eq_rdaAtoms`,
  `Papers.arxiv_2602_19189.rdaExecHull_atoms_eq_rdaAtoms`
- `Papers.arxiv_2602_19189.AdjGraphInput`,
  `Papers.arxiv_2602_19189.ConnectedMCSGraphInput`,
  `Papers.arxiv_2602_19189.PrimeConnectedMCSGraphInput`
- `Papers.arxiv_2602_19189.prop_rda_complexity_computable`,
  `Papers.arxiv_2602_19189.prop_rda_complexity_worst_case_computable`,
  `Papers.arxiv_2602_19189.rdaExecHull_time_le`,
  `Papers.arxiv_2602_19189.rdaExecHull_costIsBigO_poly`

## Source correspondence

- `main.tex`, Section 3 (lines 316–343): Algorithm 2 (RDA) and Proposition 3.4.
-/

public section

namespace Papers.arxiv_2602_19189

open Asymptotics
open Cslib
open Cslib.Algorithms.Lean
open Filter
open SimpleGraph
/-! ### 3. Executable Timed RDA (`rdaExec` & `rdaExecHull`) and Exactness -/

section ComputableRDADefs

/-- Inner fuel-bounded loop of the computable Recursive Decomposition Algorithm (Algorithm 2). -/
@[nolint defsWithUnderscore]
def rdaExecAux {n : ℕ}
    (cmsa : {m : ℕ} → AdjGraph m → List (Fin m) → List (Fin m) → TimeM ℕ (List (Fin m)))
    (G : AdjGraph n) (α : Fin n → ℕ) :
    ℕ → List (Fin n) → List (List (Fin n)) → TimeM ℕ (List (List (Fin n)))
  | 0, _, acc => tTick acc
  | _, [], acc => tTick acc
  | fuel' + 1, u₀ :: us, acc => do
    let U := u₀ :: us
    let v ← tMcsMinVert α U (List.cons_ne_nil u₀ us)
    let seed ← tClosedNbrsInU G U v
    let H ← cmsa G U seed
    let next ← tRdaNextVerts G U H
    let keep ← tCheckNotSubsetAny H acc
    let acc' ← if keep then tTick (H :: acc) else tTick acc
    rdaExecAux cmsa G α fuel' next acc'

/-- Executable `TimeM ℕ`-instrumented Recursive Decomposition Algorithm (Algorithm 2) on
`G : AdjGraph n`, parameterized by monophonic-hull subroutine `cmsa`. -/
@[nolint defsWithUnderscore]
def rdaExec {n : ℕ}
    (cmsa : {m : ℕ} → AdjGraph m → List (Fin m) → List (Fin m) → TimeM ℕ (List (Fin m)))
    (G : AdjGraph n) (α : Fin n → ℕ) : TimeM ℕ (List (List (Fin n))) := do
  let U0 ← tFinList n
  rdaExecAux cmsa G α n U0 []

lemma rdaExec_def {n : ℕ}
    (cmsa : {m : ℕ} → AdjGraph m → List (Fin m) → List (Fin m) → TimeM ℕ (List (Fin m)))
    (G : AdjGraph n) (α : Fin n → ℕ) :
    rdaExec cmsa G α = (do let U0 ← tFinList n; rdaExecAux cmsa G α n U0 []) := by rfl

/-- Concrete unconditional instantiation of `rdaExec` using `cmsaHull`. -/
@[nolint defsWithUnderscore]
def rdaExecHull {n : ℕ} (G : AdjGraph n) (α : Fin n → ℕ) : TimeM ℕ (List (List (Fin n))) :=
  rdaExec (@cmsaHull) G α

lemma rdaExecHull_def {n : ℕ} (G : AdjGraph n) (α : Fin n → ℕ) :
    rdaExecHull G α = rdaExec (@cmsaHull) G α := by rfl

private lemma rda_ind_set {V : Type*} {G : SimpleGraph V} [Finite V] (α : V → ℕ)
    (P : Set V → Prop)
    (h0 : ∀ U : Set V, ¬ U.Nonempty → P U)
    (hstep : ∀ (U : Set V) (hU : U.Nonempty),
      P (rdaNextVerts G U (rdaStepHull G U (mcsMinVert α U hU))) → P U)
    (U : Set V) : P U := by
  have hmain : ∀ k : ℕ, ∀ U : Set V, U.ncard ≤ k → P U := by
    intro k
    induction k with
    | zero =>
      intro U hk
      apply h0
      intro hne
      have hpos : 0 < U.ncard := (Set.ncard_pos (Set.toFinite U)).mpr hne
      omega
    | succ k ih =>
      intro U hk
      by_cases hU : U.Nonempty
      · refine hstep U hU (ih _ ?_)
        have hlt := ncard_rdaNextVerts_rdaStepHull_lt (G := G) (mcsMinVert α U hU)
        omega
      · exact h0 U hU
  exact hmain U.ncard U le_rfl

private lemma mem_rdaTraceAux_congr {V : Type*} {G : SimpleGraph V} [Finite V]
    (α : V → ℕ) (U : Set V) :
    ∀ (acc₁ acc₂ : List (Set V)),
      (∀ W : Set V, W ∈ acc₁ ↔ W ∈ acc₂) →
      ∀ A : Set V, A ∈ rdaTraceAux G α U acc₁ ↔ A ∈ rdaTraceAux G α U acc₂ := by
  refine rda_ind_set (G := G) α
    (fun U ↦ ∀ acc₁ acc₂ : List (Set V),
      (∀ W, W ∈ acc₁ ↔ W ∈ acc₂) → ∀ A, A ∈ rdaTraceAux G α U acc₁ ↔ A ∈ rdaTraceAux G α U acc₂)
    (fun U hU acc₁ acc₂ heq A ↦ by
      rw [rdaTraceAux_of_not_nonempty α hU acc₁, rdaTraceAux_of_not_nonempty α hU acc₂]
      exact heq A)
    (fun U hU ih acc₁ acc₂ heq A ↦ by
      classical
      rw [rdaTraceAux_of_nonempty α hU acc₁, rdaTraceAux_of_nonempty α hU acc₂]
      apply ih
      intro W
      have hcond : (∀ X ∈ acc₁, ¬ (rdaStepHull G U (mcsMinVert α U hU) ⊆ X)) ↔
          (∀ X ∈ acc₂, ¬ (rdaStepHull G U (mcsMinVert α U hU) ⊆ X)) := by
        constructor
        · intro h X hX; exact h X ((heq X).mpr hX)
        · intro h X hX; exact h X ((heq X).mp hX)
      split_ifs
      · simp only [List.mem_append, List.mem_singleton, heq W]
      · rename_i h1 h2; exact False.elim (h2 (hcond.mp h1))
      · rename_i h1 h2; exact False.elim (h1 (hcond.mpr h2))
      · exact heq W) U

private lemma subset_rdaTraceAux {V : Type*} {G : SimpleGraph V} [Finite V]
    (α : V → ℕ) (U : Set V) :
    ∀ acc : List (Set V), ∀ W ∈ acc, W ∈ rdaTraceAux G α U acc := by
  refine rda_ind_set (G := G) α
    (fun U ↦ ∀ acc : List (Set V), ∀ W ∈ acc, W ∈ rdaTraceAux G α U acc)
    (fun U hU acc W hW ↦ by rw [rdaTraceAux_of_not_nonempty α hU acc]; exact hW)
    (fun U hU ih acc W hW ↦ by
      classical
      rw [rdaTraceAux_of_nonempty α hU acc]
      apply ih
      split_ifs
      · exact List.mem_append.mpr (Or.inl hW)
      · exact hW) U

private lemma nodup_subset_card {n : ℕ} (l₁ l₂ : List (Fin n)) (hl₁ : l₁.Nodup)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  have : l₁.toFinset ⊆ l₂.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  calc l₁.length = l₁.toFinset.card := (List.toFinset_card_of_nodup hl₁).symm
    _ ≤ l₂.toFinset.card := Finset.card_le_card this
    _ ≤ l₂.length := List.toFinset_card_le l₂

private lemma rdaStep_core {n : ℕ}
    {cmsa : {m : ℕ} → AdjGraph m → List (Fin m) → List (Fin m) → TimeM ℕ (List (Fin m))}
    (hcmsa : IsCMSACorrect cmsa) (G : AdjGraph n) {α : Fin n → ℕ}
    (hinj : Function.Injective α) {U : List (Fin n)} (hU_ne : U ≠ []) (_hU_nd : U.Nodup) :
    let v := (tMcsMinVert α U hU_ne).ret
    let seed := (tClosedNbrsInU G U v).ret
    let H := (cmsa G U seed).ret
    let next := (tRdaNextVerts G U H).ret
    let Uset : Set (Fin n) := {z : Fin n | z ∈ U}
    ∃ hUne : Uset.Nonempty,
      v = (mcsMinVert α Uset hUne).1 ∧
      H.Nodup ∧
      {z : Fin n | z ∈ H} = rdaStepHull G.toSimpleGraph Uset (mcsMinVert α Uset hUne) ∧
      next.Nodup ∧
      {z : Fin n | z ∈ next} =
        rdaNextVerts G.toSimpleGraph Uset
          (rdaStepHull G.toSimpleGraph Uset (mcsMinVert α Uset hUne)) ∧
      next.length + 1 ≤ U.length := by
  dsimp only
  set v := (tMcsMinVert α U hU_ne).ret
  set seed := (tClosedNbrsInU G U v).ret
  set H := (cmsa G U seed).ret
  set next := (tRdaNextVerts G U H).ret
  set Uset : Set (Fin n) := {z : Fin n | z ∈ U}
  obtain ⟨hvU, hvmin⟩ := tMcsMinVert_spec α U hU_ne
  have hUne : Uset.Nonempty := ⟨v, hvU⟩
  have hv_eq : v = (mcsMinVert α Uset hUne).1 := by
    apply hinj
    exact le_antisymm (hvmin _ (mcsMinVert α Uset hUne).2) (mcsMinVert_le α hUne hvU)
  obtain ⟨hseed_nd, hseed_sub, hseed_set⟩ := tClosedNbrsInU_spec G U v
  have hcmsa' : ∀ {m : ℕ} (G' : AdjGraph m) (U' seed' : List (Fin m)),
      (cmsa G' U' seed').ret.Nodup ∧
        {z : Fin m | z ∈ (cmsa G' U' seed').ret} =
          Subtype.val '' (G'.toSimpleGraph.induce {z : Fin m | z ∈ U'}).monophonicHull
            (Subtype.val ⁻¹' ({z : Fin m | z ∈ U'} ∩ {z : Fin m | z ∈ seed'})) := hcmsa
  obtain ⟨hH_nd, hH_set⟩ := hcmsa' G U seed
  have hH_hull : {z : Fin n | z ∈ H} =
      rdaStepHull G.toSimpleGraph Uset (mcsMinVert α Uset hUne) := by
    rw [hH_set, rdaStepHull_def]
    congr 2
    ext ⟨x, hxU⟩
    rw [Set.mem_preimage, Set.mem_inter_iff, SimpleGraph.mem_closedNeighborSet,
      SimpleGraph.induce_adj]
    have hmem : x ∈ {z : Fin n | z ∈ seed} ↔
        x ∈ G.toSimpleGraph.closedNeighborSet v ∩ Uset := by
      rw [← hseed_set]
    constructor
    · rintro ⟨_, hxseed⟩
      rcases (hmem.mp hxseed).1 with rfl | hadj
      · exact Or.inl (Subtype.ext hv_eq)
      · exact Or.inr (by rw [← hv_eq]; exact hadj)
    · intro hx
      refine ⟨hxU, hmem.mpr ⟨?_, hxU⟩⟩
      rcases hx with hxv | hadj
      · exact Or.inl (by rw [hv_eq]; exact congrArg Subtype.val hxv)
      · exact Or.inr (by rw [hv_eq]; exact hadj)
  obtain ⟨hnext_nd, hnext_set⟩ := tRdaNextVerts_spec G U H
  have hnext_eq : {z : Fin n | z ∈ next} =
      rdaNextVerts G.toSimpleGraph Uset
        (rdaStepHull G.toSimpleGraph Uset (mcsMinVert α Uset hUne)) := by
    rw [hnext_set, hH_hull]
  have hv_not_next : v ∉ next := by
    intro hvn
    have h1 : v ∈ {z : Fin n | z ∈ next} := hvn
    rw [hnext_eq, hv_eq] at h1
    exact not_mem_rdaNextVerts_rdaStepHull G.toSimpleGraph Uset (mcsMinVert α Uset hUne) h1
  have hnext_sub_U : ∀ z ∈ next, z ∈ U := by
    intro z hz
    have h1 : z ∈ {w : Fin n | w ∈ next} := hz
    rw [hnext_eq] at h1
    exact rdaNextVerts_subset G.toSimpleGraph Uset _ h1
  have hsub_cons : ∀ z ∈ v :: next, z ∈ U := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzn
    · exact hvU
    · exact hnext_sub_U z hzn
  have hlen : (v :: next).length ≤ U.length :=
    nodup_subset_card (v :: next) U (List.nodup_cons.mpr ⟨hv_not_next, hnext_nd⟩) hsub_cons
  exact ⟨hUne, hv_eq, hH_nd, hH_hull, hnext_nd, hnext_eq, by simpa using hlen⟩

private lemma rdaExecAux_spec {n : ℕ}
    {cmsa : {m : ℕ} → AdjGraph m → List (Fin m) → List (Fin m) → TimeM ℕ (List (Fin m))}
    (hcmsa : IsCMSACorrect cmsa) (G : AdjGraph n) {α : Fin n → ℕ}
    (hinj : Function.Injective α) :
    ∀ (fuel : ℕ) (U : List (Fin n)) (acc : List (List (Fin n))),
      U.Nodup → U.length ≤ fuel →
      (∀ W ∈ acc, W.Nodup) →
      (rdaExecAux cmsa G α fuel U acc).ret.length ≤ acc.length + U.length ∧
      (∀ W ∈ (rdaExecAux cmsa G α fuel U acc).ret, W.Nodup) ∧
      (∀ A : Set (Fin n),
        (∃ W ∈ (rdaExecAux cmsa G α fuel U acc).ret, A = {z : Fin n | z ∈ W}) ↔
          A ∈ rdaTraceAux G.toSimpleGraph α {z : Fin n | z ∈ U}
            (acc.map fun W ↦ {z : Fin n | z ∈ W})) := by
  intro fuel
  induction fuel with
  | zero =>
    intro U acc hU_nd hU_le hacc_nd
    have hU_nil : U = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hU_le)
    subst hU_nil
    have hnot : ¬ ({z : Fin n | z ∈ ([] : List (Fin n))} : Set (Fin n)).Nonempty := by
      simp
    simp only [rdaExecAux, tTick_ret, List.length_nil, add_zero, le_rfl, true_and]
    refine ⟨hacc_nd, fun A ↦ ?_⟩
    rw [rdaTraceAux_of_not_nonempty α hnot]
    simp only [List.mem_map]
    constructor
    · rintro ⟨W, hW, rfl⟩; exact ⟨W, hW, rfl⟩
    · rintro ⟨W, hW, rfl⟩; exact ⟨W, hW, rfl⟩
  | succ fuel' ih =>
    intro U acc hU_nd hU_le hacc_nd
    cases U with
    | nil =>
      have hnot : ¬ ({z : Fin n | z ∈ ([] : List (Fin n))} : Set (Fin n)).Nonempty := by
        simp
      simp only [rdaExecAux, tTick_ret, List.length_nil, add_zero, le_rfl, true_and]
      refine ⟨hacc_nd, fun A ↦ ?_⟩
      rw [rdaTraceAux_of_not_nonempty α hnot]
      simp only [List.mem_map]
      constructor
      · rintro ⟨W, hW, rfl⟩; exact ⟨W, hW, rfl⟩
      · rintro ⟨W, hW, rfl⟩; exact ⟨W, hW, rfl⟩
    | cons u₀ us =>
      set U := u₀ :: us
      have hU_ne : U ≠ [] := List.cons_ne_nil u₀ us
      obtain ⟨hUne, hv_eq, hH_nd, hH_hull, hnext_nd, hnext_eq, hnext_len⟩ :=
        rdaStep_core hcmsa G hinj hU_ne hU_nd
      set v := (tMcsMinVert α U hU_ne).ret
      set seed := (tClosedNbrsInU G U v).ret
      set H := (cmsa G U seed).ret
      set next := (tRdaNextVerts G U H).ret
      set keep := (tCheckNotSubsetAny H acc).ret
      set acc' : List (List (Fin n)) := if keep then H :: acc else acc
      have hnext_fuel : next.length ≤ fuel' := by
        simp only [U, List.length_cons] at hU_le hnext_len
        omega
      have hacc'_nd : ∀ W ∈ acc', W.Nodup := by
        intro W hW
        dsimp only [acc'] at hW
        split_ifs at hW
        · rcases List.mem_cons.mp hW with rfl | hW'
          · exact hH_nd
          · exact hacc_nd W hW'
        · exact hacc_nd W hW
      have haux_eq :
          (rdaExecAux cmsa G α (fuel' + 1) (u₀ :: us) acc).ret =
            (rdaExecAux cmsa G α fuel' next acc').ret := by
        conv_lhs => rw [rdaExecAux]
        simp only [TimeM.ret_bind]
        change (if keep then
            tTick (H :: acc) >>= fun acc'' ↦ rdaExecAux cmsa G α fuel' next acc''
          else tTick acc >>= fun acc'' ↦ rdaExecAux cmsa G α fuel' next acc'').ret = _
        split_ifs with hk <;> simp only [acc', hk, ↓reduceIte, Bool.false_eq_true, TimeM.ret_bind,
          tTick_ret]
      rw [haux_eq]
      obtain ⟨hlen_ih, hnd_ih, hset_ih⟩ := ih next acc' hnext_nd hnext_fuel hacc'_nd
      have hlen_acc' : acc'.length ≤ acc.length + 1 := by
        dsimp only [acc']; split_ifs <;> simp
      refine ⟨by omega, hnd_ih, fun A ↦ ?_⟩
      rw [hset_ih A]
      have hU_eq_set : ({z : Fin n | z ∈ u₀ :: us} : Set (Fin n)) = {z : Fin n | z ∈ U} := rfl
      rw [hU_eq_set]
      classical
      rw [rdaTraceAux_of_nonempty α hUne]
      rw [← hnext_eq]
      apply mem_rdaTraceAux_congr α {z : Fin n | z ∈ next}
      intro W
      have hkeep_iff : keep = true ↔
          ∀ X ∈ acc.map (fun L ↦ {z : Fin n | z ∈ L}),
            ¬ (rdaStepHull G.toSimpleGraph {z : Fin n | z ∈ U} (mcsMinVert α _ hUne) ⊆ X) := by
        rw [show keep = (tCheckNotSubsetAny H acc).ret from rfl]
        rw [tCheckNotSubsetAny_spec H acc hH_nd hacc_nd, ← hH_hull]
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        rfl
      split_ifs with hif
      · have hk : keep = true := hkeep_iff.mpr hif
        simp only [acc', hk, ↓reduceIte, List.map_cons, List.mem_cons, List.mem_append,
          List.not_mem_nil, ← hH_hull]
        tauto
      · have hk : ¬ keep = true := fun h ↦ hif (hkeep_iff.mp h)
        simp only [acc', hk, Bool.false_eq_true, ↓reduceIte]

/-- Exactness of `rdaExec` (Theorem 3.3): whenever `IsCMSACorrect cmsa` and `α` is injective
(in particular for any MCS ordering), the sets in `(rdaExec cmsa G α).ret` are duplicate-free
lists and coincide with `rdaAtoms G.toSimpleGraph α`. -/
theorem rdaExec_atoms_eq_rdaAtoms {n : ℕ}
    {cmsa : {m : ℕ} → AdjGraph m → List (Fin m) → List (Fin m) → TimeM ℕ (List (Fin m))}
    (hcmsa : IsCMSACorrect cmsa) (G : AdjGraph n) {α : Fin n → ℕ}
    (hinj : Function.Injective α) :
    (∀ W ∈ (rdaExec cmsa G α).ret, W.Nodup) ∧
      {A : Set (Fin n) | ∃ W ∈ (rdaExec cmsa G α).ret, A = {z : Fin n | z ∈ W}} =
        rdaAtoms G.toSimpleGraph α := by
  have hret : (rdaExec cmsa G α).ret = (rdaExecAux cmsa G α n (List.finRange n) []).ret := by
    simp [rdaExec]
  have hspec := rdaExecAux_spec hcmsa G hinj n (List.finRange n) [] (List.nodup_finRange n)
    (by simp) (by simp)
  rw [hret]
  refine ⟨hspec.2.1, Set.ext fun A ↦ ?_⟩
  rw [Set.mem_ofPred_eq, hspec.2.2 A, rdaAtoms_def]
  have hU : {z : Fin n | z ∈ List.finRange n} = Set.univ := by ext z; simp
  rw [hU, List.map_nil]
  rfl

/-- Unconditional exactness of `rdaExecHull` for any injective node ordering (including any
MCS ordering). -/
theorem rdaExecHull_atoms_eq_rdaAtoms {n : ℕ} (G : AdjGraph n) {α : Fin n → ℕ}
    (hinj : Function.Injective α) :
    (∀ W ∈ (rdaExecHull G α).ret, W.Nodup) ∧
      {A : Set (Fin n) | ∃ W ∈ (rdaExecHull G α).ret, A = {z : Fin n | z ∈ W}} =
        rdaAtoms G.toSimpleGraph α :=
  rdaExec_atoms_eq_rdaAtoms isCMSACorrect_cmsaHull G hinj

end ComputableRDADefs

/-! ### 4. Input Carriers and `TimeM ℕ` / `Cslib.CostIsBigO` Complexity Proofs -/

section ComplexityProofs

/-- General finite adjacency-list graph with arbitrary vertex labeling `α`. -/
public structure AdjGraphInput where
  /-- Number of vertices `n`. -/
  numVerts : ℕ
  /-- Adjacency-list representation of `G`. -/
  graph : AdjGraph numVerts
  /-- Vertex ordering `α`. -/
  alpha : Fin numVerts → ℕ

attribute [nolint defsWithUnderscore]
  AdjGraphInput.numVerts AdjGraphInput.graph AdjGraphInput.alpha

/-- Connected finite adjacency-list graph equipped with an MCS ordering (Algorithm 2 inputs). -/
public structure ConnectedMCSGraphInput where
  /-- Number of vertices `n`. -/
  numVerts : ℕ
  /-- Adjacency-list representation of `G`. -/
  graph : AdjGraph numVerts
  /-- MCS vertex ordering `α`. -/
  alpha : Fin numVerts → ℕ
  /-- Standing connectedness hypothesis (`main.tex`, line 177). -/
  connected : graph.toSimpleGraph.Connected
  /-- MCS ordering hypothesis (`main.tex`, line 320). -/
  isMCS : IsMCSOrdering graph.toSimpleGraph alpha

attribute [nolint defsWithUnderscore]
  ConnectedMCSGraphInput.numVerts ConnectedMCSGraphInput.graph ConnectedMCSGraphInput.alpha

/-- Prime connected finite adjacency-list graph equipped with an MCS ordering (worst case of
Proposition 3.4). -/
public structure PrimeConnectedMCSGraphInput extends ConnectedMCSGraphInput where
  /-- Single-atom prime condition (`IsPrimeSubgraph G Set.univ`). -/
  isPrime : IsPrimeSubgraph graph.toSimpleGraph Set.univ

private lemma costIsBigO_max_one_mul (C : ℕ) {α : Type*} {size : α → ℕ × ℕ} {cost : α → ℕ}
    (h : ∀ x, cost x ≤ C * (max 1 (size x).1 * max 1 (size x).2)) :
    CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ)) size cost := by
  let F : ℕ × ℕ → ℕ := fun p ↦ C * (max 1 p.1 * max 1 p.2)
  refine CostIsBigO.of_le_nat (F := F) ?_ ?_ h
  · intro p q hpq
    dsimp only [F]
    exact Nat.mul_le_mul_left C (Nat.mul_le_mul (max_le_max le_rfl hpq.1) (max_le_max le_rfl hpq.2))
  · refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
    refine Filter.eventually_atTop.mpr ⟨(1, 1), fun p hp ↦ ?_⟩
    have hp1 : 1 ≤ p.1 := hp.1
    have hp2 : 1 ≤ p.2 := hp.2
    have hmax1 : max 1 p.1 = p.1 := max_eq_right hp1
    have hmax2 : max 1 p.2 = p.2 := max_eq_right hp2
    have heq : (F p : ℝ) = (C : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) := by
      dsimp only [F]
      rw [hmax1, hmax2]
      push_cast
      ring
    rw [heq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

private lemma le_mul_max_one_of_connected {n : ℕ} (G : AdjGraph n)
    (hconn : G.toSimpleGraph.Connected) :
    n ≤ 2 * max 1 G.numEdges ∧ n * n ≤ 2 * max 1 n * max 1 G.numEdges ∧
      n + 1 ≤ 2 * max 1 n := by
  have hne : Nonempty (Fin n) := hconn.nonempty
  have hnpos : 1 ≤ n := by
    obtain ⟨i⟩ := hne
    exact Nat.succ_le_of_lt (Fin.pos i)
  have hmax_n : max 1 n = n := max_eq_right hnpos
  by_cases hn2 : 2 ≤ n
  · have hm : n ≤ 2 * G.numEdges := by
      have hcard := card_le_two_mul_edgeSet_ncard_of_connected hconn (by simpa using hn2)
      rw [← G.numEdges_eq_edgeSet_ncard] at hcard
      simpa using hcard
    have hm1 : 1 ≤ G.numEdges := by omega
    have hmax_m : max 1 G.numEdges = G.numEdges := max_eq_right hm1
    rw [hmax_n, hmax_m]
    refine ⟨by omega, ?_, by omega⟩
    calc n * n ≤ n * (2 * G.numEdges) := Nat.mul_le_mul_left n hm
      _ = 2 * n * G.numEdges := by ring
  · have hn1 : n = 1 := by omega
    subst hn1
    have hm_ge : 1 ≤ max 1 G.numEdges := le_max_left 1 G.numEdges
    simp only [max_self, mul_one, Nat.reduceAdd, le_refl, and_true]
    omega

private lemma nodup_map_set_of_pairwise {n : ℕ} (acc : List (List (Fin n)))
    (hacc_pw : acc.Pairwise fun W₁ W₂ ↦ ({z : Fin n | z ∈ W₁} : Set (Fin n)) ≠ {z | z ∈ W₂}) :
    (acc.map fun W ↦ ({z : Fin n | z ∈ W} : Set (Fin n))).Nodup := by
  induction acc with
  | nil => simp
  | cons W Ws ih =>
    simp only [List.pairwise_cons] at hacc_pw
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hacc_pw.2⟩
    rintro ⟨X, hX, heq⟩
    exact hacc_pw.1 X hX heq.symm

private lemma sum_acc_length_le_of_isAtom {n : ℕ} (G : AdjGraph n)
    (acc : List (List (Fin n))) (hacc_nd : ∀ W ∈ acc, W.Nodup)
    (hacc_pw : acc.Pairwise fun W₁ W₂ ↦ ({z : Fin n | z ∈ W₁} : Set (Fin n)) ≠ {z | z ∈ W₂})
    (hacc_atom : ∀ W ∈ acc, IsAtom G.toSimpleGraph {z : Fin n | z ∈ W}) :
    acc.length ≤ n ∧ (acc.map List.length).sum ≤ n + G.numEdges := by
  let atomSets : Finset (Set (Fin n)) :=
    (Set.toFinite {A : Set (Fin n) | IsAtom G.toSimpleGraph A}).toFinset
  let S : Finset (Set (Fin n)) := (acc.map fun W ↦ ({z : Fin n | z ∈ W} : Set (Fin n))).toFinset
  have hnodup_map := nodup_map_set_of_pairwise acc hacc_pw
  have hS_sub : S ⊆ atomSets := by
    intro A hA
    simp only [S, List.mem_toFinset, List.mem_map] at hA
    obtain ⟨W, hW, rfl⟩ := hA
    exact (Set.Finite.mem_toFinset _).mpr (hacc_atom W hW)
  have hS_card : S.card = acc.length := by
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map]
  have hlen_le : acc.length ≤ n := by
    calc acc.length = S.card := hS_card.symm
      _ ≤ atomSets.card := Finset.card_le_card hS_sub
      _ = {A : Set (Fin n) | IsAtom G.toSimpleGraph A}.ncard := by
          rw [← Set.ncard_coe_finset]
          congr 1
          simp [atomSets]
      _ ≤ Fintype.card (Fin n) := card_atoms_le
      _ = n := Fintype.card_fin n
  have hsum_eq : (acc.map List.length).sum = ∑ A ∈ S, A.ncard := by
    clear hS_sub hS_card hlen_le hacc_atom hnodup_map
    induction acc with
    | nil => simp [S]
    | cons W Ws ih =>
      simp only [List.pairwise_cons] at hacc_pw
      have hW_nd : W.Nodup := hacc_nd W List.mem_cons_self
      have hWs_nd : ∀ X ∈ Ws, X.Nodup := fun X hX ↦ hacc_nd X (List.mem_cons_of_mem _ hX)
      have hnot_in : ({z : Fin n | z ∈ W} : Set (Fin n)) ∉
          (Ws.map fun X ↦ ({z : Fin n | z ∈ X} : Set (Fin n))).toFinset := by
        simp only [List.mem_toFinset, List.mem_map]
        rintro ⟨X, hX, heq⟩
        exact hacc_pw.1 X hX heq.symm
      have hW_ncard : ({z : Fin n | z ∈ W} : Set (Fin n)).ncard = W.length := by
        rw [← List.toFinset_card_of_nodup hW_nd, ← Set.ncard_coe_finset]
        congr 1
        ext z
        simp
      have hS_ins : S = insert ({z : Fin n | z ∈ W} : Set (Fin n))
          (Ws.map fun X ↦ ({z : Fin n | z ∈ X} : Set (Fin n))).toFinset := by
        simp [S]
      rw [List.map_cons, List.sum_cons, ih hWs_nd hacc_pw.2, hS_ins,
        Finset.sum_insert hnot_in, hW_ncard]
  have hsum_le : (acc.map List.length).sum ≤ n + G.numEdges := by
    rw [hsum_eq]
    calc ∑ A ∈ S, A.ncard ≤ ∑ A ∈ atomSets, A.ncard :=
          Finset.sum_le_sum_of_subset hS_sub
      _ ≤ Fintype.card (Fin n) + G.toSimpleGraph.edgeSet.ncard := sum_atom_ncard_le
      _ = n + G.numEdges := by rw [Fintype.card_fin, G.numEdges_eq_edgeSet_ncard]
  exact ⟨hlen_le, hsum_le⟩

private lemma hnext_set_of {n : ℕ} {G : AdjGraph n} {U H : List (Fin n)} :
    (tRdaNextVerts G U H).ret.toFinset.card =
      (rdaNextVerts G.toSimpleGraph {z : Fin n | z ∈ U} {z : Fin n | z ∈ H}).ncard := by
  have hspec := (tRdaNextVerts_spec G U H).2
  rw [← hspec, ← Set.ncard_coe_finset]
  congr 1
  ext z
  simp

private lemma rdaExecAux_time_le_cmsa {n : ℕ}
    {cmsa : {m : ℕ} → AdjGraph m → List (Fin m) → List (Fin m) → TimeM ℕ (List (Fin m))}
    (hcmsa : IsCMSACorrect cmsa) {C : ℕ}
    (hcost : ∀ {m : ℕ} (G' : AdjGraph m) (U seed : List (Fin m)),
      U.Nodup → seed.Nodup → (∀ z ∈ seed, z ∈ U) →
      (cmsa G' U seed).time ≤
        C * ((U.length - (rdaNextVerts G'.toSimpleGraph {z | z ∈ U}
          {z | z ∈ (cmsa G' U seed).ret}).ncard + 1) * max 1 G'.numEdges + m + 1))
    (G : AdjGraph n) {α : Fin n → ℕ} (hα : IsMCSOrdering G.toSimpleGraph α) :
    ∀ (fuel : ℕ) (U : List (Fin n)) (acc : List (List (Fin n))),
      U.Nodup → U.length ≤ fuel →
      (∀ W ∈ acc, W.Nodup) →
      (acc.Pairwise fun W₁ W₂ ↦ ({z : Fin n | z ∈ W₁} : Set (Fin n)) ≠ {z | z ∈ W₂}) →
      (∀ A : Set (Fin n),
        A ∈ rdaTraceAux G.toSimpleGraph α {z : Fin n | z ∈ U}
          (acc.map fun W ↦ {z : Fin n | z ∈ W}) ↔ A ∈ rdaAtoms G.toSimpleGraph α) →
      (rdaExecAux cmsa G α fuel U acc).time ≤
        U.length * (27 * n + 19 * G.numEdges + 20) +
          C * (2 * U.length * max 1 G.numEdges + U.length * (n + 1)) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro U acc _ hU_le _ _ _
    simp [rdaExecAux]
  | succ fuel' ih =>
    intro U acc hU_nd hU_le hacc_nd hacc_pw htrace
    cases U with
    | nil => simp [rdaExecAux]
    | cons u₀ us =>
      set U := u₀ :: us
      have hU_ne : U ≠ [] := List.cons_ne_nil u₀ us
      obtain ⟨hUne, hv_eq, hH_nd, hH_hull, hnext_nd, hnext_eq, hnext_len⟩ :=
        rdaStep_core hcmsa G hα.isNodeOrdering.injective hU_ne hU_nd
      set v := (tMcsMinVert α U hU_ne).ret
      set seed := (tClosedNbrsInU G U v).ret
      set H := (cmsa G U seed).ret
      set next := (tRdaNextVerts G U H).ret
      set keep := (tCheckNotSubsetAny H acc).ret
      set acc' : List (List (Fin n)) := if keep then H :: acc else acc
      obtain ⟨hseed_nd, hseed_sub, _⟩ := tClosedNbrsInU_spec G U v
      have hacc_atom : ∀ W ∈ acc, IsAtom G.toSimpleGraph {z : Fin n | z ∈ W} := by
        intro W hW
        have h1 : ({z : Fin n | z ∈ W} : Set (Fin n)) ∈ acc.map fun L ↦ {z : Fin n | z ∈ L} :=
          List.mem_map.mpr ⟨W, hW, rfl⟩
        have h2 := subset_rdaTraceAux (G := G.toSimpleGraph) α {z : Fin n | z ∈ U} _ _ h1
        exact (thm_rda_atoms hα _).mp ((htrace _).mp h2)
      obtain ⟨hacc_len, hacc_sum⟩ := sum_acc_length_le_of_isAtom G acc hacc_nd hacc_pw hacc_atom
      have hU_len : U.length ≤ n := by simpa using hU_nd.length_le_card
      have hH_len : H.length ≤ n := by simpa using hH_nd.length_le_card
      have ht_min : (tMcsMinVert α U hU_ne).time ≤ 2 * n + 1 :=
        le_trans (tMcsMinVert_time_le α U hU_ne) (by omega)
      have ht_nbr : (tClosedNbrsInU G U v).time ≤ 4 * n + 8 * G.numEdges + 7 :=
        tClosedNbrsInU_time_le G U v hU_nd
      have hnext_ncard :
          (rdaNextVerts G.toSimpleGraph {z : Fin n | z ∈ U} {z : Fin n | z ∈ H}).ncard =
            next.length := by
        rw [← hnext_set_of (n := n) (G := G) (U := U) (H := H)]
        exact List.toFinset_card_of_nodup hnext_nd
      have ht_cmsa : (cmsa G U seed).time ≤
          C * ((U.length - next.length + 1) * max 1 G.numEdges + n + 1) := by
        rw [← hnext_ncard]
        exact hcost G U seed hU_nd hseed_nd hseed_sub
      have ht_next : (tRdaNextVerts G U H).time ≤ 12 * n + 8 * G.numEdges + 7 :=
        tRdaNextVerts_time_le G U H hU_nd hH_nd
      have ht_chk : (tCheckNotSubsetAny H acc).time ≤ 9 * n + 3 * G.numEdges + 3 :=
        le_trans (tCheckNotSubsetAny_time_le H acc) (by omega)
      have hnext_fuel : next.length ≤ fuel' := by
        simp only [U, List.length_cons] at hU_le hnext_len
        omega
      have hacc'_nd : ∀ W ∈ acc', W.Nodup := by
        intro W hW
        dsimp only [acc'] at hW
        split_ifs at hW
        · rcases List.mem_cons.mp hW with rfl | hW'
          · exact hH_nd
          · exact hacc_nd W hW'
        · exact hacc_nd W hW
      have hacc'_pw :
          acc'.Pairwise fun W₁ W₂ ↦ ({z : Fin n | z ∈ W₁} : Set (Fin n)) ≠ {z | z ∈ W₂} := by
        dsimp only [acc']
        split_ifs with hk
        · refine List.pairwise_cons.mpr ⟨?_, hacc_pw⟩
          intro W hW heq
          have hnot := (tCheckNotSubsetAny_spec H acc hH_nd hacc_nd).mp hk W hW
          apply hnot
          intro z hz
          have : z ∈ ({z : Fin n | z ∈ H} : Set (Fin n)) := hz
          rw [heq] at this
          exact this
        · exact hacc_pw
      have htrace' : ∀ A : Set (Fin n),
          A ∈ rdaTraceAux G.toSimpleGraph α {z : Fin n | z ∈ next}
            (acc'.map fun W ↦ {z : Fin n | z ∈ W}) ↔ A ∈ rdaAtoms G.toSimpleGraph α := by
        intro A
        rw [← htrace A]
        have hU_eq_set : ({z : Fin n | z ∈ u₀ :: us} : Set (Fin n)) = {z : Fin n | z ∈ U} := rfl
        rw [hU_eq_set]
        classical
        rw [rdaTraceAux_of_nonempty α hUne]
        rw [← hnext_eq]
        apply Iff.symm
        apply mem_rdaTraceAux_congr α {z : Fin n | z ∈ next}
        intro W
        have hkeep_iff : keep = true ↔
            ∀ X ∈ acc.map (fun L ↦ {z : Fin n | z ∈ L}),
              ¬ (rdaStepHull G.toSimpleGraph {z : Fin n | z ∈ U} (mcsMinVert α _ hUne) ⊆ X) := by
          rw [show keep = (tCheckNotSubsetAny H acc).ret from rfl]
          rw [tCheckNotSubsetAny_spec H acc hH_nd hacc_nd, ← hH_hull]
          simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          rfl
        split_ifs with hif
        · have hk : keep = true := hkeep_iff.mpr hif
          simp only [acc', hk, ↓reduceIte, List.map_cons, List.mem_cons, List.mem_append,
            List.not_mem_nil, ← hH_hull]
          tauto
        · have hk : ¬ keep = true := fun h ↦ hif (hkeep_iff.mp h)
          simp only [acc', hk, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih next acc' hnext_nd hnext_fuel hacc'_nd hacc'_pw htrace'
      have htime_eq : (rdaExecAux cmsa G α (fuel' + 1) (u₀ :: us) acc).time =
          (tMcsMinVert α U hU_ne).time + (tClosedNbrsInU G U v).time +
            (cmsa G U seed).time + (tRdaNextVerts G U H).time +
            (tCheckNotSubsetAny H acc).time + 1 +
            (rdaExecAux cmsa G α fuel' next acc').time := by
        conv_lhs => rw [rdaExecAux]
        simp only [TimeM.time_bind]
        change (tMcsMinVert α U hU_ne).time + ((tClosedNbrsInU G U v).time +
          ((cmsa G U seed).time + ((tRdaNextVerts G U H).time +
          ((tCheckNotSubsetAny H acc).time +
          (if keep then
              tTick (H :: acc) >>= fun acc'' ↦ rdaExecAux cmsa G α fuel' next acc''
            else tTick acc >>= fun acc'' ↦ rdaExecAux cmsa G α fuel' next acc'').time)))) = _
        split_ifs with hk
        · simp only [acc', hk, ↓reduceIte, TimeM.time_bind, tTick_time, tTick_ret]; omega
        · simp only [acc', hk, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
            tTick_time, tTick_ret]
          omega
      rw [htime_eq]
      have hstep_ov : (27 * n + 19 * G.numEdges + 20) +
          next.length * (27 * n + 19 * G.numEdges + 20) ≤
          U.length * (27 * n + 19 * G.numEdges + 20) := by
        have hmul := Nat.mul_le_mul_right (27 * n + 19 * G.numEdges + 20) hnext_len
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm] at hmul
        exact hmul
      have hcmsa_step :
          C * ((U.length - next.length + 1) * max 1 G.numEdges + n + 1) +
            C * (2 * next.length * max 1 G.numEdges + next.length * (n + 1)) ≤
          C * (2 * U.length * max 1 G.numEdges + U.length * (n + 1)) := by
        rw [← Nat.mul_add]
        apply Nat.mul_le_mul_left
        have hadd1 : U.length - next.length + 1 + 2 * next.length ≤ 2 * U.length := by omega
        have hmul1 : (U.length - next.length + 1 + 2 * next.length) * max 1 G.numEdges ≤
            2 * U.length * max 1 G.numEdges := by
          have := Nat.mul_le_mul_right (max 1 G.numEdges) hadd1
          simpa [Nat.mul_assoc] using this
        have hmul2 : (n + 1) + next.length * (n + 1) ≤ U.length * (n + 1) := by
          have := Nat.mul_le_mul_right (n + 1) hnext_len
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm] at this
          exact this
        have hdistr :
            (U.length - next.length + 1) * max 1 G.numEdges + 2 * next.length * max 1 G.numEdges =
              (U.length - next.length + 1 + 2 * next.length) * max 1 G.numEdges := by ring
        omega
      omega

/-- Explicit `TimeM ℕ` RAM-operation bound for `rdaExec` on a connected MCS-ordered graph when
`cmsa` satisfies `IsCMSACorrect` and `CMSACostHypothesis`. -/
theorem rdaExec_time_le_connected {n : ℕ}
    {cmsa : {m : ℕ} → AdjGraph m → List (Fin m) → List (Fin m) → TimeM ℕ (List (Fin m))}
    (hcmsa : IsCMSACorrect cmsa) {C : ℕ}
    (hcost : ∀ {m : ℕ} (G' : AdjGraph m) (U seed : List (Fin m)),
      U.Nodup → seed.Nodup → (∀ z ∈ seed, z ∈ U) →
      (cmsa G' U seed).time ≤
        C * ((U.length - (rdaNextVerts G'.toSimpleGraph {z | z ∈ U}
          {z | z ∈ (cmsa G' U seed).ret}).ncard + 1) * max 1 G'.numEdges + m + 1))
    (G : AdjGraph n) (hconn : G.toSimpleGraph.Connected)
    {α : Fin n → ℕ} (hα : IsMCSOrdering G.toSimpleGraph α) :
    (rdaExec cmsa G α).time ≤ (96 + 6 * C) * (max 1 n * max 1 G.numEdges) := by
  have htrace0 : ∀ A : Set (Fin n),
      A ∈ rdaTraceAux G.toSimpleGraph α {z : Fin n | z ∈ List.finRange n}
        (([] : List (List (Fin n))).map fun W ↦ {z : Fin n | z ∈ W}) ↔
        A ∈ rdaAtoms G.toSimpleGraph α := by
    intro A
    have hU : {z : Fin n | z ∈ List.finRange n} = Set.univ := by ext z; simp
    rw [hU, List.map_nil, rdaAtoms_def]
    rfl
  have haux := rdaExecAux_time_le_cmsa hcmsa hcost G hα n (List.finRange n) []
    (List.nodup_finRange n) (by simp) (by simp) (by simp) htrace0
  have hlen0 : (List.finRange n).length = n := List.length_finRange
  rw [hlen0] at haux
  have htime : (rdaExec cmsa G α).time =
      (n + 1) + (rdaExecAux cmsa G α n (List.finRange n) []).time := by
    simp [rdaExec]
  obtain ⟨hn_m, hn2_nm, hn1⟩ := le_mul_max_one_of_connected G hconn
  have hm_ge : 1 ≤ max 1 G.numEdges := le_max_left 1 G.numEdges
  have hn_ge : 1 ≤ max 1 n := le_max_left 1 n
  have hn_le_max : n ≤ max 1 n := le_max_right 1 n
  have hm_le_max : G.numEdges ≤ max 1 G.numEdges := le_max_right 1 G.numEdges
  have hnm : n * G.numEdges ≤ max 1 n * max 1 G.numEdges :=
    Nat.mul_le_mul hn_le_max hm_le_max
  have hn_nm : n ≤ max 1 n * max 1 G.numEdges := by
    calc n ≤ max 1 n := hn_le_max
      _ = max 1 n * 1 := (mul_one _).symm
      _ ≤ max 1 n * max 1 G.numEdges := Nat.mul_le_mul_left _ hm_ge
  have hn2_nm' : n * n ≤ 2 * (max 1 n * max 1 G.numEdges) := by
    simpa [Nat.mul_assoc] using hn2_nm
  have h1_nm : 1 ≤ max 1 n * max 1 G.numEdges := Nat.mul_pos hn_ge hm_ge
  have h2nm : 2 * n * max 1 G.numEdges ≤ 2 * (max 1 n * max 1 G.numEdges) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hn_le_max)
  have hnn1 : n * (n + 1) ≤ 4 * (max 1 n * max 1 G.numEdges) := by
    have hmul := Nat.mul_le_mul hn_le_max hn1
    have : n * (n + 1) = n * n + n := by ring
    omega
  have hcmsa_comb : C * (2 * n * max 1 G.numEdges + n * (n + 1)) ≤
      6 * C * (max 1 n * max 1 G.numEdges) := by
    calc C * (2 * n * max 1 G.numEdges + n * (n + 1))
        ≤ C * (2 * (max 1 n * max 1 G.numEdges) + 4 * (max 1 n * max 1 G.numEdges)) := by
          apply Nat.mul_le_mul_left
          omega
      _ = 6 * C * (max 1 n * max 1 G.numEdges) := by ring
  have hmul_sum : n * (27 * n + 19 * G.numEdges + 20) =
      27 * (n * n) + 19 * (n * G.numEdges) + 20 * n := by ring
  have h96_eq : (96 + 6 * C) * (max 1 n * max 1 G.numEdges) =
      96 * (max 1 n * max 1 G.numEdges) + 6 * C * (max 1 n * max 1 G.numEdges) := by ring
  omega

/-- **Proposition 3.4 (computable `CostIsBigO` $O(nm)$ bound)**: Under `IsCMSACorrect cmsa` and
`CMSACostHypothesis cmsa`, the RAM operation count of `rdaExec cmsa G α` on all connected,
MCS-ordered graphs (`ConnectedMCSGraphInput`) satisfies `Cslib.CostIsBigO Filter.atTop
(fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ))` with no `2 ≤ n` guard. -/
theorem prop_rda_complexity_computable
    {cmsa : {m : ℕ} → AdjGraph m → List (Fin m) → List (Fin m) → TimeM ℕ (List (Fin m))}
    (hcmsa : IsCMSACorrect cmsa) (hcost : CMSACostHypothesis cmsa) :
    CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ))
      (fun x : ConnectedMCSGraphInput ↦ (x.numVerts, x.graph.numEdges))
      (fun x : ConnectedMCSGraphInput ↦ (rdaExec cmsa x.graph x.alpha).time) := by
  have hcost' : ∃ C : ℕ, ∀ {m : ℕ} (G' : AdjGraph m) (U seed : List (Fin m)),
      U.Nodup → seed.Nodup → (∀ z ∈ seed, z ∈ U) →
      (cmsa G' U seed).time ≤
        C * ((U.length - (rdaNextVerts G'.toSimpleGraph {z | z ∈ U}
          {z | z ∈ (cmsa G' U seed).ret}).ncard + 1) * max 1 G'.numEdges + m + 1) := hcost
  obtain ⟨C, hC⟩ := hcost'
  refine costIsBigO_max_one_mul (96 + 6 * C) fun x ↦ ?_
  exact rdaExec_time_le_connected hcmsa (fun G' U seed hU hs hsub ↦ hC G' U seed hU hs hsub)
    x.graph x.connected x.isMCS

/-- Exact `TimeM ℕ` bound for the single-atom prime worst case of `rdaExecHull`: runs in one
iteration and uses at most `302 * (max 1 n * max 1 G.numEdges)` RAM operations on any connected
prime graph (unconditionally, with no `CMSACostHypothesis` and no `2 ≤ n` guard). -/
theorem rdaExecHull_time_le_prime {n : ℕ} (G : AdjGraph n)
    (hconn : G.toSimpleGraph.Connected) {α : Fin n → ℕ}
    (hα : IsMCSOrdering G.toSimpleGraph α) (hprime : IsPrimeSubgraph G.toSimpleGraph Set.univ) :
    (rdaExecHull G α).time ≤ 302 * (max 1 n * max 1 G.numEdges) := by
  have hnpos : 1 ≤ n := by
    obtain ⟨v, -⟩ := hprime.nonempty
    exact Nat.succ_le_of_lt (Fin.pos v)
  have hU0_ne : List.finRange n ≠ [] := by
    intro h
    have : (List.finRange n).length = 0 := by rw [h]; rfl
    simp at this
    omega
  set U0 := List.finRange n
  have hU0_nd : U0.Nodup := List.nodup_finRange n
  obtain ⟨hUne, hv_eq, hH_nd, hH_hull, hnext_nd, hnext_eq, _⟩ :=
    rdaStep_core isCMSACorrect_cmsaHull G hα.isNodeOrdering.injective hU0_ne hU0_nd
  set v := (tMcsMinVert α U0 hU0_ne).ret
  set seed := (tClosedNbrsInU G U0 v).ret
  set H := (cmsaHull G U0 seed).ret
  set next := (tRdaNextVerts G U0 H).ret
  have hU0_set : {z : Fin n | z ∈ U0} = Set.univ := by ext z; simp [U0]
  have hstep_univ :
      rdaStepHull G.toSimpleGraph {z : Fin n | z ∈ U0} (mcsMinVert α {z : Fin n | z ∈ U0} hUne) =
        Set.univ := by
    have h1 : ∀ (S : Set (Fin n)) (hS : S.Nonempty), S = Set.univ →
        rdaStepHull G.toSimpleGraph S (mcsMinVert α S hS) = Set.univ := by
      rintro S hS rfl
      exact rdaStepHull_univ_eq_univ_of_isPrimeSubgraph_univ hα hprime
    exact h1 _ hUne hU0_set
  have hH_univ : {z : Fin n | z ∈ H} = Set.univ := by
    rw [hH_hull, hstep_univ]
  have hnext_empty : {z : Fin n | z ∈ next} = ∅ := by
    rw [hnext_eq, hstep_univ]
    revert hU0_set
    intro hU0_set'
    rw [hU0_set']
    ext z
    simp [rdaNextVerts_def]
  have hnext_nil : next = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro z hz
    have : z ∈ ({z : Fin n | z ∈ next} : Set (Fin n)) := hz
    rw [hnext_empty] at this
    exact this
  have haux_nil : ∀ (fuel' : ℕ) (acc' : List (List (Fin n))),
      (rdaExecAux (@cmsaHull) G α fuel' [] acc').time = 1 := by
    intro fuel' acc'
    cases fuel' <;> simp [rdaExecAux]
  have ht_min : (tMcsMinVert α U0 hU0_ne).time ≤ 2 * n + 1 :=
    le_trans (tMcsMinVert_time_le α U0 hU0_ne) (by simp [U0])
  have ht_nbr : (tClosedNbrsInU G U0 v).time ≤ 4 * n + 8 * G.numEdges + 7 :=
    tClosedNbrsInU_time_le G U0 v hU0_nd
  obtain ⟨hseed_nd, _, _⟩ := tClosedNbrsInU_spec G U0 v
  have hseed_len : seed.length ≤ n := by simpa using hseed_nd.length_le_card
  have ht_cmsa : (cmsaHull G U0 seed).time ≤
      63 * n * n + 36 * n * G.numEdges + 70 * n + 11 := by
    have hcm := cmsaHull_time_le G U0 seed
    have hU0_len : U0.length = n := List.length_finRange
    omega
  have ht_next : (tRdaNextVerts G U0 H).time ≤ 12 * n + 8 * G.numEdges + 7 :=
    tRdaNextVerts_time_le G U0 H hU0_nd hH_nd
  have ht_chk : (tCheckNotSubsetAny H []).time ≤ 3 * n + 3 := by
    have hc := tCheckNotSubsetAny_time_le H []
    have hH_len : H.length ≤ n := by simpa using hH_nd.length_le_card
    simp only [List.map_nil, List.sum_nil, List.length_nil, mul_zero, add_zero] at hc
    omega
  have htot : (rdaExecHull G α).time =
      (n + 1) + ((tMcsMinVert α U0 hU0_ne).time + (tClosedNbrsInU G U0 v).time +
        (cmsaHull G U0 seed).time + (tRdaNextVerts G U0 H).time +
        (tCheckNotSubsetAny H []).time + 1 + 1) := by
    have hstep_univ_time : ∀ {m : ℕ} (hm : 1 ≤ m) (U' : List (Fin m)) (hU' : U' ≠ [])
        (G' : AdjGraph m) (α' : Fin m → ℕ),
        (tRdaNextVerts G' U' (cmsaHull G' U'
          (tClosedNbrsInU G' U' (tMcsMinVert α' U' hU').ret).ret).ret).ret = [] →
        (rdaExecAux (@cmsaHull) G' α' m U' []).time =
          (tMcsMinVert α' U' hU').time +
            (tClosedNbrsInU G' U' (tMcsMinVert α' U' hU').ret).time +
            (cmsaHull G' U' (tClosedNbrsInU G' U' (tMcsMinVert α' U' hU').ret).ret).time +
            (tRdaNextVerts G' U' (cmsaHull G' U'
              (tClosedNbrsInU G' U' (tMcsMinVert α' U' hU').ret).ret).ret).time +
            (tCheckNotSubsetAny (cmsaHull G' U'
              (tClosedNbrsInU G' U' (tMcsMinVert α' U' hU').ret).ret).ret []).time + 1 + 1 := by
      intro m hm U' hU' G' α' hnext'
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      cases U' with
      | nil => exact False.elim (hU' rfl)
      | cons u₀ us =>
        have hnil : ∀ acc', (rdaExecAux (@cmsaHull) G' α' k [] acc').time = 1 :=
          fun acc' ↦ by cases k <;> simp [rdaExecAux]
        simp only [rdaExecAux, TimeM.time_bind]
        rw [hnext']
        split_ifs <;> simp only [TimeM.time_bind, tTick_time, tTick_ret, hnil] <;> omega
    simp only [rdaExecHull, rdaExec, tFinList_ret, tFinList_time, TimeM.time_bind]
    rw [hstep_univ_time hnpos U0 hU0_ne G α hnext_nil]
  obtain ⟨hn_m, hn2_nm, _⟩ := le_mul_max_one_of_connected G hconn
  have hm_ge : 1 ≤ max 1 G.numEdges := le_max_left 1 G.numEdges
  have hn_ge : 1 ≤ max 1 n := le_max_left 1 n
  have hn_le_max : n ≤ max 1 n := le_max_right 1 n
  have hm_le_max : G.numEdges ≤ max 1 G.numEdges := le_max_right 1 G.numEdges
  have hnm : n * G.numEdges ≤ max 1 n * max 1 G.numEdges :=
    Nat.mul_le_mul hn_le_max hm_le_max
  have hn_nm : n ≤ max 1 n * max 1 G.numEdges := by
    calc n ≤ max 1 n := hn_le_max
      _ = max 1 n * 1 := (mul_one _).symm
      _ ≤ max 1 n * max 1 G.numEdges := Nat.mul_le_mul_left _ hm_ge
  have hm_nm : G.numEdges ≤ max 1 n * max 1 G.numEdges := by
    calc G.numEdges ≤ max 1 G.numEdges := hm_le_max
      _ ≤ max 1 n * max 1 G.numEdges := by
          have := Nat.mul_le_mul_right (max 1 G.numEdges) hn_ge
          omega
  have hn2_nm' : n * n ≤ 2 * (max 1 n * max 1 G.numEdges) := by
    simpa [Nat.mul_assoc] using hn2_nm
  have h1_nm : 1 ≤ max 1 n * max 1 G.numEdges := Nat.mul_pos hn_ge hm_ge
  have h63_eq : 63 * n * n = 63 * (n * n) := by ring
  have h36_eq : 36 * n * G.numEdges = 36 * (n * G.numEdges) := by ring
  omega

/-- **Proposition 3.4 (unconditional single-atom prime worst-case `CostIsBigO` $O(nm)$ bound)**:
On connected prime graphs (`PrimeConnectedMCSGraphInput`), `rdaExecHull` unconditionally runs in
$O(nm)$ RAM operations along `Filter.atTop` (`Cslib.CostIsBigO`), requiring no external cost
hypothesis and no `2 ≤ n` guard. -/
theorem prop_rda_complexity_worst_case_computable :
    CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ))
      (fun x : PrimeConnectedMCSGraphInput ↦ (x.numVerts, x.graph.numEdges))
      (fun x : PrimeConnectedMCSGraphInput ↦ (rdaExecHull x.graph x.alpha).time) :=
  costIsBigO_max_one_mul 302 fun x ↦
    rdaExecHull_time_le_prime x.graph x.connected x.isMCS x.isPrime

private lemma list_sum_length_le_mul_of_le {n : ℕ} (ls : List (List (Fin n)))
    (hle : ∀ W ∈ ls, W.length ≤ n) :
    (ls.map List.length).sum ≤ ls.length * n := by
  induction ls with
  | nil => simp
  | cons W Ws ih =>
    have h1 := hle W List.mem_cons_self
    have h2 := ih fun X hX ↦ hle X (List.mem_cons_of_mem _ hX)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

private lemma rdaExecAuxHull_time_le {n : ℕ} (G : AdjGraph n) (α : Fin n → ℕ) :
    ∀ (fuel : ℕ) (U : List (Fin n)) (acc : List (List (Fin n))),
      U.Nodup → U.length ≤ fuel →
      acc.length + U.length ≤ n →
      (∀ W ∈ acc, W.Nodup) →
      (rdaExecAux (@cmsaHull) G α fuel U acc).time ≤
        U.length * (66 * n * n + 36 * n * G.numEdges + 94 * n + 16 * G.numEdges + 30) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro U acc _ hU_le _ _; simp [rdaExecAux]
  | succ fuel' ih =>
    intro U acc hU_nd hU_le hsum_le hacc_nd
    cases U with
    | nil => simp [rdaExecAux]
    | cons u₀ us =>
      set U := u₀ :: us
      have hU_ne : U ≠ [] := List.cons_ne_nil u₀ us
      set v := (tMcsMinVert α U hU_ne).ret
      set seed := (tClosedNbrsInU G U v).ret
      set H := (cmsaHull G U seed).ret
      set next := (tRdaNextVerts G U H).ret
      set keep := (tCheckNotSubsetAny H acc).ret
      set acc' : List (List (Fin n)) := if keep then H :: acc else acc
      obtain ⟨hvU, _⟩ := tMcsMinVert_spec α U hU_ne
      obtain ⟨hseed_nd, _, hseed_set⟩ := tClosedNbrsInU_spec G U v
      obtain ⟨hH_nd, hH_set⟩ := cmsaHull_correct G U seed
      obtain ⟨hnext_nd, hnext_set⟩ := tRdaNextVerts_spec G U H
      have hH_hull : {z : Fin n | z ∈ H} =
          rdaStepHull G.toSimpleGraph {z : Fin n | z ∈ U} ⟨v, hvU⟩ := by
        rw [hH_set, rdaStepHull_def]
        congr 2
        ext ⟨x, hxU⟩
        rw [Set.mem_preimage, Set.mem_inter_iff, SimpleGraph.mem_closedNeighborSet,
          SimpleGraph.induce_adj]
        have hmem : x ∈ {z : Fin n | z ∈ seed} ↔
            x ∈ G.toSimpleGraph.closedNeighborSet v ∩ {z : Fin n | z ∈ U} := by
          rw [← hseed_set]
        constructor
        · rintro ⟨_, hxseed⟩
          rcases (hmem.mp hxseed).1 with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr hadj
        · intro hx
          refine ⟨hxU, hmem.mpr ⟨?_, hxU⟩⟩
          rcases hx with hxv | hadj
          · exact Or.inl (congrArg Subtype.val hxv)
          · exact Or.inr hadj
      have hv_not_next : v ∉ next := by
        intro hvn
        have h1 : v ∈ {z : Fin n | z ∈ next} := hvn
        rw [hnext_set, hH_hull] at h1
        exact not_mem_rdaNextVerts_rdaStepHull G.toSimpleGraph {z : Fin n | z ∈ U} ⟨v, hvU⟩ h1
      have hnext_sub : ∀ z ∈ next, z ∈ U := by
        intro z hz
        have h1 : z ∈ {w : Fin n | w ∈ next} := hz
        rw [hnext_set] at h1
        exact rdaNextVerts_subset G.toSimpleGraph {z : Fin n | z ∈ U} _ h1
      have hnext_len : next.length + 1 ≤ U.length :=
        nodup_subset_card (v :: next) U (List.nodup_cons.mpr ⟨hv_not_next, hnext_nd⟩)
          fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hzn <;> [exact hvU; exact hnext_sub z hzn]
      have hnext_fuel : next.length ≤ fuel' := by omega
      have hacc'_len : acc'.length + next.length ≤ n := by
        dsimp only [acc']
        split_ifs
        · simp only [List.length_cons]; omega
        · omega
      have hacc'_nd : ∀ W ∈ acc', W.Nodup := by
        intro W hW; dsimp only [acc'] at hW; split_ifs at hW
        · rcases List.mem_cons.mp hW with rfl | hW'
          · exact hH_nd
          · exact hacc_nd W hW'
        · exact hacc_nd W hW
      have hU_len : U.length ≤ n := by simpa using hU_nd.length_le_card
      have hseed_len : seed.length ≤ n := by simpa using hseed_nd.length_le_card
      have hH_len : H.length ≤ n := by simpa using hH_nd.length_le_card
      have hacc_len : acc.length ≤ n := by omega
      have hacc_sum : (acc.map List.length).sum ≤ acc.length * n :=
        list_sum_length_le_mul_of_le acc fun W hW ↦ by
          simpa using (hacc_nd W hW).length_le_card
      have hacc_sum_nn : 3 * (acc.map List.length).sum ≤ 3 * n * n := by
        calc 3 * (acc.map List.length).sum ≤ 3 * (acc.length * n) :=
              Nat.mul_le_mul_left 3 hacc_sum
          _ ≤ 3 * (n * n) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right n hacc_len)
          _ = 3 * n * n := by ring
      have ht_min : (tMcsMinVert α U hU_ne).time ≤ 2 * n + 1 :=
        le_trans (tMcsMinVert_time_le α U hU_ne) (by omega)
      have ht_nbr : (tClosedNbrsInU G U v).time ≤ 4 * n + 8 * G.numEdges + 7 :=
        tClosedNbrsInU_time_le G U v hU_nd
      have ht_cmsa : (cmsaHull G U seed).time ≤
          63 * n * n + 36 * n * G.numEdges + 70 * n + 11 := by
        have hcm := cmsaHull_time_le G U seed
        omega
      have ht_next : (tRdaNextVerts G U H).time ≤ 12 * n + 8 * G.numEdges + 7 :=
        tRdaNextVerts_time_le G U H hU_nd hH_nd
      have ht_chk : (tCheckNotSubsetAny H acc).time ≤ 3 * n * n + 6 * n + 3 := by
        have hc := tCheckNotSubsetAny_time_le H acc
        omega
      have hrec := ih next acc' hnext_nd hnext_fuel hacc'_len hacc'_nd
      have htime_eq : (rdaExecAux (@cmsaHull) G α (fuel' + 1) (u₀ :: us) acc).time =
          (tMcsMinVert α U hU_ne).time + (tClosedNbrsInU G U v).time +
            (cmsaHull G U seed).time + (tRdaNextVerts G U H).time +
            (tCheckNotSubsetAny H acc).time + 1 +
            (rdaExecAux (@cmsaHull) G α fuel' next acc').time := by
        conv_lhs => rw [rdaExecAux]
        simp only [TimeM.time_bind]
        change (tMcsMinVert α U hU_ne).time + ((tClosedNbrsInU G U v).time +
          ((cmsaHull G U seed).time + ((tRdaNextVerts G U H).time +
          ((tCheckNotSubsetAny H acc).time +
          (if keep then
              tTick (H :: acc) >>= fun acc'' ↦ rdaExecAux (@cmsaHull) G α fuel' next acc''
            else tTick acc >>= fun acc'' ↦ rdaExecAux (@cmsaHull) G α fuel' next acc'').time)))) =
          _
        split_ifs with hk
        · simp only [acc', hk, ↓reduceIte, TimeM.time_bind, tTick_time, tTick_ret]; omega
        · simp only [acc', hk, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
            tTick_time, tTick_ret]
          omega
      rw [htime_eq]
      have hstep_mul := Nat.mul_le_mul_right
        (66 * n * n + 36 * n * G.numEdges + 94 * n + 16 * G.numEdges + 30) hnext_len
      rw [Nat.add_mul, Nat.one_mul] at hstep_mul
      have h66_eq : 63 * n * n + 3 * n * n = 66 * n * n := by ring
      omega

/-- Unconditional worst-case polynomial RAM-operation bound `O(n^3 + n^2 m)` for `rdaExecHull`
on any finite adjacency-list graph and arbitrary vertex ordering `α`. -/
theorem rdaExecHull_time_le {n : ℕ} (G : AdjGraph n) (α : Fin n → ℕ) :
    (rdaExecHull G α).time ≤
      66 * n * n * n + 36 * n * n * G.numEdges + 94 * n * n + 16 * n * G.numEdges + 31 * n + 2 := by
  have haux := rdaExecAuxHull_time_le G α n (List.finRange n) []
    (List.nodup_finRange n) (by simp) (by simp) (by simp)
  have hlen : (List.finRange n).length = n := List.length_finRange
  rw [hlen] at haux
  have htime : (rdaExecHull G α).time =
      (n + 1) + (rdaExecAux (@cmsaHull) G α n (List.finRange n) []).time := by
    simp [rdaExecHull, rdaExec]
  have hexp : n * (66 * n * n + 36 * n * G.numEdges + 94 * n + 16 * G.numEdges + 30) =
      66 * n * n * n + 36 * n * n * G.numEdges + 94 * n * n + 16 * n * G.numEdges + 30 * n := by
    ring
  omega

/-- Unconditional `Cslib.CostIsBigO` polynomial bound `O(n^2 (n + m))` for `rdaExecHull` across
all finite adjacency-list graphs (`AdjGraphInput`). -/
theorem rdaExecHull_costIsBigO_poly :
    CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ 2) * ((p.1 : ℝ) + (p.2 : ℝ)))
      (fun x : AdjGraphInput ↦ (x.numVerts, x.graph.numEdges))
      (fun x : AdjGraphInput ↦ (rdaExecHull x.graph x.alpha).time) := by
  let F : ℕ × ℕ → ℕ := fun p ↦ 245 * (max 1 p.1 ^ 2 * (max 1 p.1 + max 1 p.2))
  refine CostIsBigO.of_le_nat (F := F) ?_ ?_ ?_
  · intro p q hpq
    dsimp only [F]
    have h1 : max 1 p.1 ≤ max 1 q.1 := max_le_max le_rfl hpq.1
    have h2 : max 1 p.2 ≤ max 1 q.2 := max_le_max le_rfl hpq.2
    have hsq : max 1 p.1 ^ 2 ≤ max 1 q.1 ^ 2 := Nat.pow_le_pow_left h1 2
    exact Nat.mul_le_mul_left 245 (Nat.mul_le_mul hsq (Nat.add_le_add h1 h2))
  · refine Asymptotics.IsBigO.of_bound (245 : ℝ) ?_
    refine Filter.eventually_atTop.mpr ⟨(1, 1), fun p hp ↦ ?_⟩
    have hmax1 : max 1 p.1 = p.1 := max_eq_right hp.1
    have hmax2 : max 1 p.2 = p.2 := max_eq_right hp.2
    have heq : (F p : ℝ) = 245 * (((p.1 : ℝ) ^ 2) * ((p.1 : ℝ) + (p.2 : ℝ))) := by
      dsimp only [F]
      rw [hmax1, hmax2]
      push_cast
      ring
    rw [heq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  · intro x
    dsimp only [F]
    set n := x.numVerts
    set m := x.graph.numEdges
    set P := max 1 n ^ 2 * (max 1 n + max 1 m)
    have htime : (rdaExecHull x.graph x.alpha).time ≤
        66 * n * n * n + 36 * n * n * m + 94 * n * n + 16 * n * m + 31 * n + 2 :=
      rdaExecHull_time_le x.graph x.alpha
    have hn_ge : 1 ≤ max 1 n := le_max_left 1 n
    have hm_ge : 1 ≤ max 1 m := le_max_left 1 m
    have hn_le : n ≤ max 1 n := le_max_right 1 n
    have hm_le : m ≤ max 1 m := le_max_right 1 m
    have h3 : n * n * n ≤ P := by
      have : n * n * n = n ^ 2 * n := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hn_le 2) (le_trans hn_le (Nat.le_add_right _ _))
    have h2m : n * n * m ≤ P := by
      have : n * n * m = n ^ 2 * m := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hn_le 2) (le_trans hm_le (Nat.le_add_left _ _))
    have h2 : n * n ≤ P := by
      have h1 : 1 ≤ max 1 n + max 1 m := le_trans hn_ge (Nat.le_add_right _ _)
      calc n * n = n ^ 2 * 1 := by ring
        _ ≤ P := Nat.mul_le_mul (Nat.pow_le_pow_left hn_le 2) h1
    have hnm : n * m ≤ P := by
      have hsq : n ≤ max 1 n ^ 2 := by
        calc n ≤ max 1 n := hn_le
          _ = max 1 n * 1 := (mul_one _).symm
          _ ≤ max 1 n * max 1 n := Nat.mul_le_mul_left _ hn_ge
          _ = max 1 n ^ 2 := by ring
      exact Nat.mul_le_mul hsq (le_trans hm_le (Nat.le_add_left _ _))
    have hn1 : n ≤ P := by
      have hsq : n ≤ max 1 n ^ 2 := by
        calc n ≤ max 1 n := hn_le
          _ = max 1 n * 1 := (mul_one _).symm
          _ ≤ max 1 n * max 1 n := Nat.mul_le_mul_left _ hn_ge
          _ = max 1 n ^ 2 := by ring
      exact le_trans (by simpa using Nat.mul_le_mul_left n (le_trans hn_ge (Nat.le_add_right _ _)))
        (Nat.mul_le_mul_right _ hsq)
    have h1 : 1 ≤ P :=
      Nat.mul_pos (Nat.pow_pos hn_ge)
        (lt_of_lt_of_le (by decide) (le_trans hn_ge (Nat.le_add_right _ _)))
    have ha : 66 * n * n * n ≤ 66 * P := by
      calc 66 * n * n * n = 66 * (n * n * n) := by ring
        _ ≤ 66 * P := Nat.mul_le_mul_left 66 h3
    have hb : 36 * n * n * m ≤ 36 * P := by
      calc 36 * n * n * m = 36 * (n * n * m) := by ring
        _ ≤ 36 * P := Nat.mul_le_mul_left 36 h2m
    have hc : 94 * n * n ≤ 94 * P := by
      calc 94 * n * n = 94 * (n * n) := by ring
        _ ≤ 94 * P := Nat.mul_le_mul_left 94 h2
    have hd : 16 * n * m ≤ 16 * P := by
      calc 16 * n * m = 16 * (n * m) := by ring
        _ ≤ 16 * P := Nat.mul_le_mul_left 16 hnm
    omega

end ComplexityProofs

end Papers.arxiv_2602_19189

