module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.CounterAutomata
public import Papers.arxiv_2207_09707.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Reduction Game `G_{Γ, t}` and Proposition 2 (Section 3.2)

Formalizes the 2-player, 2-resource reduction game `G_{Γ, t}` from 2-counter automaton reachability
to careful cooperative rational synthesis with reachability objectives (`main.tex:758-1014`,
Figures 2 and 3), proving **Proposition 2** (`reachable_iff_hasCarefulSolution`): for every
2-counter automaton `Γ` and target location `t`, `Γ.Reachable t` holds if and only if careful
cooperative rational synthesis has a solution in `G_{Γ, t}`.

## Main definitions

* `Papers.arxiv_2207_09707.RedState`, `reductionArena`, `reductionCost`, `reductionPlayerObj`,
  `reductionGlobalObj`: the 2-player, 2-resource arena `G_{Γ, t}` of Figures 2 and 3.

## Main results

* `Papers.arxiv_2207_09707.reductionArena_isSerial`: `G_{Γ, t}` is serial whenever every
  non-target location of `Γ` has an outgoing transition.
* `Papers.arxiv_2207_09707.reachable_iff_hasCarefulSolution`: **Proposition 2**
  (`main.tex:949-953`).

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

/-! ### The reduction game `G_{Γ, t}` (Section 3.2, Figures 2 and 3) -/

/-- State space `S_{Γ, t}` of the reduction game `G_{Γ, t}` (`main.tex:769-775, 900`):
locations `l ∈ L`, transition check states `τ_>` and `τ_<` for each `τ ∈ Γ.trans`, target zero-test
state `t_?`, and sink winning states `win₁`, `win₂`, `win₂'`. -/
inductive RedState {L : Type*} (Γ : CounterAutomaton L 2) where
  | loc (l : L)
  | transGt (tr : Γ.trans)
  | transLt (tr : Γ.trans)
  | targetTest
  | win1
  | win2
  | win2'

/-- Edge relation `E_{Γ, t}` of `G_{Γ, t}` matching Figures 2 (`fig:ff`, `fig:fi`, `fig:if`,
`fig:ii`) and 3 (`fig:gadget-target`) verbatim (`main.tex:779-937`). -/
def reductionEdges {L : Type*} (Γ : CounterAutomaton L 2) (t : L) :
    RedState Γ → RedState Γ → Prop
  | .loc l, .transGt tr => tr.1.src = l
  | .loc l, .targetTest => l = t
  | .transGt tr, .transLt tr' => tr' = tr
  | .transGt tr, .win2 => (tr.1.guard 0).up.isSome
  | .transGt tr, .win2' => (tr.1.guard 1).up.isSome
  | .transLt tr, .loc l' => tr.1.dst = l'
  | .targetTest, .win1 => True
  | .targetTest, .win2 => True
  | .targetTest, .win2' => True
  | .win1, .win1 => True
  | .win2, .win2 => True
  | .win2', .win2' => True
  | _, _ => False

/-- The 2-player turn-based arena `G_{Γ, t}` (`0` = Player 1, `1` = Player 2) with identity
labeling `label s = {s}` (`main.tex:762-940`). -/
def reductionArena {L : Type*} (Γ : CounterAutomaton L 2) (t : L) :
    Arena (RedState Γ) (Fin 2) (RedState Γ) where
  owner
    | .loc _ => 0
    | .transGt _ => 1
    | .transLt _ => 1
    | .targetTest => 1
    | .win1 => 0
    | .win2 => 1
    | .win2' => 1
  init := .loc Γ.init
  edges := reductionEdges Γ t
  label s := {s}

/-- Two-resource cost function `cost_{Γ, t}` of Figures 2 and 3 (`main.tex:802-934`). -/
def reductionCost {L : Type*} (Γ : CounterAutomaton L 2) :
    RedState Γ → RedState Γ → Fin 2 → ℤ
  | .transGt tr, .transLt _, r => -((tr.1.guard r).lo : ℤ)
  | .transGt tr, .win2, 0 =>
      match (tr.1.guard 0).up with
      | some u => -((u : ℤ) + 1)
      | none => 0
  | .transGt tr, .win2', 1 =>
      match (tr.1.guard 1).up with
      | some u => -((u : ℤ) + 1)
      | none => 0
  | .transLt tr, .loc _, r => ((tr.1.guard r).lo : ℤ) + tr.1.weight r
  | .targetTest, .win2, 0 => -1
  | .targetTest, .win2', 1 => -1
  | _, _, _ => 0

/-- Player reachability LTL objectives in `G_{Γ, t}` (`main.tex:945, 952`): Player 1 aims for
`◇win₁`, Player 2 aims for `◇(win₂ ∨ win₂')`. -/
def reductionPlayerLTL {L : Type*} (Γ : CounterAutomaton L 2) :
    Fin 2 → LTLFormula (RedState Γ)
  | 0 => LTLFormula.eventually (.atom .win1)
  | 1 => LTLFormula.eventually (LTLFormula.or (.atom .win2) (.atom .win2'))

/-- Player objectives `Obj₁, Obj₂` of `G_{Γ, t}`. -/
def reductionPlayerObj {L : Type*} (Γ : CounterAutomaton L 2) (t : L) (i : Fin 2) :
    Arena.Objective (RedState Γ) :=
  (reductionPlayerLTL Γ i).objective (reductionArena Γ t)

/-- Global system objective `Obj = Obj₁` (`◇win₁`) of `G_{Γ, t}` (`main.tex:762`). -/
def reductionGlobalObj {L : Type*} (Γ : CounterAutomaton L 2) (t : L) :
    Arena.Objective (RedState Γ) :=
  reductionPlayerObj Γ t 0

theorem reductionArena_init {L : Type*} (Γ : CounterAutomaton L 2) (t : L) :
    (reductionArena Γ t).init = .loc Γ.init := by rfl

theorem reductionArena_owner_eq {L : Type*} (Γ : CounterAutomaton L 2) (t : L) (s : RedState Γ) :
    (reductionArena Γ t).owner s =
      match s with
      | .loc _ => 0
      | .transGt _ => 1
      | .transLt _ => 1
      | .targetTest => 1
      | .win1 => 0
      | .win2 => 1
      | .win2' => 1 := by rfl

theorem reductionArena_edges_iff {L : Type*} (Γ : CounterAutomaton L 2) (t : L)
    (s s' : RedState Γ) :
    (reductionArena Γ t).edges s s' ↔
      match s, s' with
      | .loc l, .transGt tr => tr.1.src = l
      | .loc l, .targetTest => l = t
      | .transGt tr, .transLt tr' => tr' = tr
      | .transGt tr, .win2 => (tr.1.guard 0).up.isSome
      | .transGt tr, .win2' => (tr.1.guard 1).up.isSome
      | .transLt tr, .loc l' => tr.1.dst = l'
      | .targetTest, .win1 => True
      | .targetTest, .win2 => True
      | .targetTest, .win2' => True
      | .win1, .win1 => True
      | .win2, .win2 => True
      | .win2', .win2' => True
      | _, _ => False :=
  Iff.rfl

theorem reductionCost_eq {L : Type*} (Γ : CounterAutomaton L 2)
    (s s' : RedState Γ) (r : Fin 2) :
    reductionCost Γ s s' r =
      match s, s', r with
      | .transGt tr, .transLt _, r => -((tr.1.guard r).lo : ℤ)
      | .transGt tr, .win2, 0 =>
          match (tr.1.guard 0).up with
          | some u => -((u : ℤ) + 1)
          | none => 0
      | .transGt tr, .win2', 1 =>
          match (tr.1.guard 1).up with
          | some u => -((u : ℤ) + 1)
          | none => 0
      | .transLt tr, .loc _, r => ((tr.1.guard r).lo : ℤ) + tr.1.weight r
      | .targetTest, .win2, 0 => -1
      | .targetTest, .win2', 1 => -1
      | _, _, _ => 0 := by rfl

theorem reductionGlobalObj_eq {L : Type*} (Γ : CounterAutomaton L 2) (t : L) :
    reductionGlobalObj Γ t = reductionPlayerObj Γ t 0 := by rfl

/-- If every non-target location of `Γ` has at least one outgoing transition, then `G_{Γ, t}` is
serial. -/
theorem reductionArena_isSerial {L : Type*} (Γ : CounterAutomaton L 2) (t : L)
    (hnonTarget : ∀ l : L, l ≠ t → ∃ tr ∈ Γ.trans, tr.src = l) :
    (reductionArena Γ t).IsSerial := by
  classical
  rw [Arena.isSerial_iff]
  intro s
  cases s with
  | loc l =>
    by_cases hlt : l = t
    · exact ⟨.targetTest, hlt⟩
    · obtain ⟨tr, htr, hsrc⟩ := hnonTarget l hlt
      exact ⟨.transGt ⟨tr, htr⟩, hsrc⟩
  | transGt tr => exact ⟨.transLt tr, rfl⟩
  | transLt tr => exact ⟨.loc tr.1.dst, rfl⟩
  | targetTest => exact ⟨.win1, trivial⟩
  | win1 => exact ⟨.win1, trivial⟩
  | win2 => exact ⟨.win2, trivial⟩
  | win2' => exact ⟨.win2', trivial⟩

/-! ### Proof of Proposition 2 (`main.tex:949-1014`) -/

section Prop2Proof

variable {L : Type*} (Γ : CounterAutomaton L 2) (t : L)

theorem mem_reductionPlayerObj_zero_iff (π : ℕ → RedState Γ) :
    π ∈ reductionPlayerObj Γ t 0 ↔ ∃ k, π k = .win1 := by
  dsimp only [reductionPlayerObj, reductionPlayerLTL]
  rw [LTLFormula.mem_objective_iff, LTLFormula.eval_eventually]
  simp [reductionArena, eq_comm]

theorem mem_reductionPlayerObj_one_iff (π : ℕ → RedState Γ) :
    π ∈ reductionPlayerObj Γ t 1 ↔ ∃ k, π k = .win2 ∨ π k = .win2' := by
  dsimp only [reductionPlayerObj, reductionPlayerLTL]
  rw [LTLFormula.mem_objective_iff, LTLFormula.eval_eventually]
  simp [reductionArena, LTLFormula.eval_or, eq_comm]

private theorem red_stay_sink {π : ℕ → RedState Γ} (hπ : π ∈ (reductionArena Γ t).Plays)
    (s : RedState Γ) (hs : ∀ s', (reductionArena Γ t).edges s s' → s' = s)
    {k : ℕ} (hk : π k = s) : ∀ n, π (k + n) = s := by
  intro n
  induction n with
  | zero => simpa using hk
  | succ n ih =>
    have he := (reductionArena Γ t).mem_Plays_edge hπ (k + n)
    rw [ih] at he
    exact hs _ he

private theorem red_stay_win1 {π : ℕ → RedState Γ} (hπ : π ∈ (reductionArena Γ t).Plays)
    {k : ℕ} (hk : π k = .win1) : ∀ n, π (k + n) = .win1 :=
  red_stay_sink Γ t hπ .win1
    (fun s' he => by cases s' <;> simp [reductionArena, reductionEdges] at he; rfl) hk

private theorem red_stay_win2 {π : ℕ → RedState Γ} (hπ : π ∈ (reductionArena Γ t).Plays)
    {k : ℕ} (hk : π k = .win2) : ∀ n, π (k + n) = .win2 :=
  red_stay_sink Γ t hπ .win2
    (fun s' he => by cases s' <;> simp [reductionArena, reductionEdges] at he; rfl) hk

private theorem red_stay_win2' {π : ℕ → RedState Γ} (hπ : π ∈ (reductionArena Γ t).Plays)
    {k : ℕ} (hk : π k = .win2') : ∀ n, π (k + n) = .win2' :=
  red_stay_sink Γ t hπ .win2'
    (fun s' he => by cases s' <;> simp [reductionArena, reductionEdges] at he; rfl) hk

private theorem red_not_win2_of_win1 {π : ℕ → RedState Γ} (hπ : π ∈ (reductionArena Γ t).Plays)
    (hwin1 : ∃ k, π k = .win1) : π ∉ reductionPlayerObj Γ t 1 := by
  rw [mem_reductionPlayerObj_one_iff]
  rintro ⟨j, hj | hj⟩
  · rcases hwin1 with ⟨k, hk⟩
    rcases le_total k j with hkj | hjk
    · have := red_stay_win1 Γ t hπ hk (j - k)
      rw [Nat.add_sub_of_le hkj, hj] at this
      cases this
    · have := red_stay_win2 Γ t hπ hj (k - j)
      rw [Nat.add_sub_of_le hjk, hk] at this
      cases this
  · rcases hwin1 with ⟨k, hk⟩
    rcases le_total k j with hkj | hjk
    · have := red_stay_win1 Γ t hπ hk (j - k)
      rw [Nat.add_sub_of_le hkj, hj] at this
      cases this
    · have := red_stay_win2' Γ t hπ hj (k - j)
      rw [Nat.add_sub_of_le hjk, hk] at this
      cases this

/-- Helper: every history `h ∈ G.Hist` has at least one valid outgoing edge from `G.histLast h`. -/
private theorem exists_edge_of_mem_Hist {S P AP : Type*} {G : Arena S P AP}
    {h : List S} (hh : h ∈ G.Hist) : ∃ s', G.edges (G.histLast hh) s' := by
  obtain ⟨π, hπ, k, rfl⟩ := G.mem_Hist_iff.mp hh
  refine ⟨π (k + 1), ?_⟩
  rw [G.histLast_prefixOf hπ k]
  exact G.mem_Plays_edge hπ k

/-- Construct a strategy following a play `π` on all histories matching prefixes of `π`, and
picking an arbitrary valid outgoing edge elsewhere. -/
private noncomputable def followPlayStrat {S P AP : Type*} (G : Arena S P AP)
    (i : P) (π : ℕ → S) (hπ : π ∈ G.Plays) : G.Strategy i := by
  classical
  exact
    { move := fun h hh =>
        if hpre : ∃ k, h = Arena.prefixOf π k then π (Classical.choose hpre + 1)
        else Classical.choose (exists_edge_of_mem_Hist (G.mem_Hist_of_mem_HistOf hh))
      valid := fun h hh => by
        split_ifs with hpre
        · have hk := Classical.choose_spec hpre
          have hlast_eq : ∀ h' (hh' : h' ∈ G.Hist),
              h' = Arena.prefixOf π (Classical.choose hpre) →
              G.histLast hh' = π (Classical.choose hpre) := by
            rintro _ hh' rfl
            exact G.histLast_prefixOf hπ (Classical.choose hpre)
          rw [hlast_eq h (G.mem_Hist_of_mem_HistOf hh) hk]
          exact G.mem_Plays_edge hπ (Classical.choose hpre)
        · exact Classical.choose_spec (exists_edge_of_mem_Hist (G.mem_Hist_of_mem_HistOf hh)) }

private theorem followPlayStrat_prefixOf {S P AP : Type*} (G : Arena S P AP)
    (i : P) (π : ℕ → S) (hπ : π ∈ G.Plays) (k : ℕ)
    (hk : Arena.prefixOf π k ∈ G.HistOf i) :
    (followPlayStrat G i π hπ).move (Arena.prefixOf π k) hk = π (k + 1) := by
  classical
  dsimp only [followPlayStrat]
  have hpre : ∃ m, Arena.prefixOf π k = Arena.prefixOf π m := ⟨k, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hpre)]
  have hlen : Classical.choose hpre = k := by
    have := congrArg List.length (Classical.choose_spec hpre)
    simp at this
    exact this.symm
  rw [hlen]

/-- Helper for Right-to-Left: if `π` is a play in `G_{Γ, t}` with Player 2 losing, and at step `m`
state `π m` is owned by Player 2 with an edge to `sink` (`win2` or `win2'`) of cost `c` such that
`playMultiCost π m + c ≥ 0`, then Player 2 has a profitable careful deviation from any profile `σ`
whose outcome is `π`. -/
private theorem red_player2_deviate_to_sink
    {σ : (reductionArena Γ t).Profile} {π : ℕ → RedState Γ}
    (hπ_out : (reductionArena Γ t).IsOutcome σ π)
    (hπ_en : π ∈ (reductionArena Γ t).multiEnergyObjective (reductionCost Γ))
    (m : ℕ) (sink : RedState Γ)
    (hsink : sink = .win2 ∨ sink = .win2')
    (hown : (reductionArena Γ t).owner (π m) = 1)
    (hedge : (reductionArena Γ t).edges (π m) sink)
    (hge : ∀ r : Fin 2, 0 ≤ Arena.playMultiCost (reductionCost Γ) π m r +
      reductionCost Γ (π m) sink r) :
    ∃ (σ' : (reductionArena Γ t).Strategy 1) (π' : ℕ → RedState Γ),
      (reductionArena Γ t).IsOutcome ((reductionArena Γ t).updateProfile σ 1 σ') π' ∧
      π' ∈ reductionPlayerObj Γ t 1 ∧
      π' ∈ (reductionArena Γ t).multiEnergyObjective (reductionCost Γ) := by
  classical
  have hπ_play : π ∈ (reductionArena Γ t).Plays := hπ_out.mem_Plays
  have hsink_loop : (reductionArena Γ t).edges sink sink := by
    rcases hsink with rfl | rfl <;> trivial
  have hsink_cost : ∀ r : Fin 2, reductionCost Γ sink sink r = 0 := by
    intro r; rcases hsink with rfl | rfl <;> rfl
  let σ' : (reductionArena Γ t).Strategy 1 :=
    { move := fun h hh =>
        if h = Arena.prefixOf π m then sink
        else (σ 1).move h hh
      valid := fun h hh => by
        split_ifs with heq
        · have hlast : (reductionArena Γ t).histLast
              ((reductionArena Γ t).mem_Hist_of_mem_HistOf hh) = π m := by
            rw [(reductionArena Γ t).histLast_eq_getLast]
            simp [heq, Arena.getLast_prefixOf]
          rw [hlast]
          exact hedge
        · exact (σ 1).valid h hh }
  let π' : ℕ → RedState Γ := fun n => if n ≤ m then π n else sink
  have hπ'_play : π' ∈ (reductionArena Γ t).Plays := by
    rw [(reductionArena Γ t).mem_Plays_iff]
    refine ⟨by simp [π', (reductionArena Γ t).mem_Plays_init hπ_play], fun n => ?_⟩
    by_cases hn : n < m
    · have h1 : n ≤ m := Nat.le_of_lt hn
      have h2 : n + 1 ≤ m := hn
      simpa [π', h1, h2] using (reductionArena Γ t).mem_Plays_edge hπ_play n
    · by_cases hnm : n = m
      · subst hnm
        have hnot : ¬ n + 1 ≤ n := by omega
        simpa [π', hnot] using hedge
      · have h1 : ¬ n ≤ m := by omega
        have h2 : ¬ n + 1 ≤ m := by omega
        simpa [π', h1, h2] using hsink_loop
  have hπ'_out : (reductionArena Γ t).IsOutcome ((reductionArena Γ t).updateProfile σ 1 σ') π' := by
    rw [(reductionArena Γ t).isOutcome_iff_compatible]
    refine ⟨hπ'_play, fun j => ((reductionArena Γ t).compatible_iff _ _).mpr
      ⟨hπ'_play, fun n hn => ?_⟩⟩
    by_cases hnm : n < m
    · have hpref : Arena.prefixOf π' n = Arena.prefixOf π n :=
        Arena.prefixOf_eq_iff.mpr fun r hr => by simp [π', show r ≤ m by omega]
      have hn_le : n + 1 ≤ m := hnm
      have hne_pref : Arena.prefixOf π' n ≠ Arena.prefixOf π m := by
        intro h
        have := congrArg List.length h
        simp at this
        omega
      have hmove_eq : ∀ (f : (reductionArena Γ t).Strategy j)
          (h₁ h₂ : List (RedState Γ)) (_ : h₁ = h₂)
          (p₁ : h₁ ∈ (reductionArena Γ t).HistOf j) (p₂ : h₂ ∈ (reductionArena Γ t).HistOf j),
          f.move h₁ p₁ = f.move h₂ p₂ := by rintro _ _ _ rfl _ _; rfl
      have hnπ : Arena.prefixOf π n ∈ (reductionArena Γ t).HistOf j := by rw [← hpref]; exact hn
      by_cases hj1 : j = 1
      · subst hj1
        rw [(reductionArena Γ t).updateProfile_same]
        simp only [σ', hne_pref, ↓reduceIte]
        rw [hmove_eq (σ 1) _ _ hpref hn hnπ, (hπ_out.compatible 1).step n hnπ]
        simp [π', hn_le]
      · rw [(reductionArena Γ t).updateProfile_ne _ hj1]
        rw [hmove_eq (σ j) _ _ hpref hn hnπ, (hπ_out.compatible j).step n hnπ]
        simp [π', hn_le]
    · by_cases hneq : n = m
      · subst hneq
        have hj1 : j = 1 := by
          have ho := (reductionArena Γ t).owner_histLast_of_mem_HistOf hn
          rw [(reductionArena Γ t).histLast_prefixOf hπ'_play n] at ho
          simp only [π', le_refl, ↓reduceIte] at ho
          exact ho.symm.trans hown
        subst hj1
        rw [(reductionArena Γ t).updateProfile_same]
        have hpref : Arena.prefixOf π' n = Arena.prefixOf π n :=
          Arena.prefixOf_eq_iff.mpr fun r hr => by simp [π', hr]
        have hnot : ¬ n + 1 ≤ n := by omega
        simp [σ', hpref, π', hnot]
      · have hgt : ¬ n ≤ m := by omega
        have hgt1 : ¬ n + 1 ≤ m := by omega
        have hv := ((reductionArena Γ t).updateProfile σ 1 σ' j).valid (Arena.prefixOf π' n) hn
        rw [(reductionArena Γ t).histLast_prefixOf hπ'_play n] at hv
        simp only [π', hgt, hgt1, ↓reduceIte] at hv ⊢
        rcases hsink with rfl | rfl
        · cases hmv : ((reductionArena Γ t).updateProfile σ 1 σ' j).move
              (Arena.prefixOf π' n) hn <;>
            rw [hmv] at hv <;> simp [reductionArena, reductionEdges] at hv
        · cases hmv : ((reductionArena Γ t).updateProfile σ 1 σ' j).move
              (Arena.prefixOf π' n) hn <;>
            rw [hmv] at hv <;> simp [reductionArena, reductionEdges] at hv
  have hπ'_obj : π' ∈ reductionPlayerObj Γ t 1 := by
    rw [mem_reductionPlayerObj_one_iff]
    refine ⟨m + 1, ?_⟩
    have hnot : ¬ m + 1 ≤ m := by omega
    simpa [π', hnot] using hsink
  have hπ'_en : π' ∈ (reductionArena Γ t).multiEnergyObjective (reductionCost Γ) := by
    rw [(reductionArena Γ t).mem_multiEnergyObjective_iff]
    refine ⟨hπ'_play, fun n r => ?_⟩
    have hcost_le : ∀ j ≤ m, Arena.playMultiCost (reductionCost Γ) π' j r =
        Arena.playMultiCost (reductionCost Γ) π j r := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Arena.playMultiCost_succ, Arena.playMultiCost_succ, ih (by omega)]
        simp [π', show j ≤ m by omega, hj]
    by_cases hn : n ≤ m
    · rw [hcost_le n hn]
      exact ((reductionArena Γ t).mem_multiEnergyObjective_iff _ _).mp hπ_en |>.2 n r
    · have hconst : ∀ q, Arena.playMultiCost (reductionCost Γ) π' (m + 1 + q) r =
          Arena.playMultiCost (reductionCost Γ) π m r + reductionCost Γ (π m) sink r := by
        intro q
        induction q with
        | zero =>
          simp only [Nat.add_zero, Arena.playMultiCost_succ, hcost_le m le_rfl]
          have hnot : ¬ m + 1 ≤ m := by omega
          simp [π', hnot]
        | succ q ih =>
          rw [show m + 1 + (q + 1) = (m + 1 + q) + 1 by omega, Arena.playMultiCost_succ, ih]
          have h1 : ¬ m + 1 + q ≤ m := by omega
          have h2 : ¬ m + 1 + q + 1 ≤ m := by omega
          simp [π', h1, h2, hsink_cost]
      rw [show n = m + 1 + (n - (m + 1)) by omega, hconst]
      exact hge r
  exact ⟨σ', π', hπ'_out, hπ'_obj, hπ'_en⟩

/-- **Proposition 2** (`main.tex:949-953`): For any 2-counter automaton `Γ` and location `t`,
reachability `(Γ, t)` holds if and only if careful cooperative rational synthesis has a solution in
the 2-player, 2-resource game `G_{Γ, t}`. -/
theorem reachable_iff_hasCarefulSolution :
    Γ.Reachable t ↔
      (reductionArena Γ t).HasCarefulSolution (reductionCost Γ)
        (reductionPlayerObj Γ t) (reductionGlobalObj Γ t) := by
  classical
  constructor
  · -- Left to right (`main.tex:956-989`)
    rw [CounterAutomaton.reachable_iff, (reductionArena Γ t).hasCarefulSolution_iff]
    rintro ⟨k, μ₁, μ₂, hrun, htk, hzk⟩
    obtain ⟨hrun_init, hrun_zero, hrun_step⟩ := Γ.isFiniteRun_iff.mp hrun
    have htr_ex : ∀ j : Fin k, ∃ tr : Γ.trans,
        tr.1.src = μ₁ j.castSucc ∧ tr.1.dst = μ₁ j.succ ∧
        (∀ r, (tr.1.guard r).satisfies (μ₂ j.castSucc r)) ∧
        (∀ r, μ₂ j.succ r = μ₂ j.castSucc r + tr.1.weight r) := by
      intro j
      obtain ⟨tr, htr, hrest⟩ := hrun_step j
      exact ⟨⟨tr, htr⟩, hrest⟩
    let τ : Fin k → Γ.trans := fun j => Classical.choose (htr_ex j)
    have hτ : ∀ j : Fin k,
        (τ j).1.src = μ₁ j.castSucc ∧ (τ j).1.dst = μ₁ j.succ ∧
        (∀ r, ((τ j).1.guard r).satisfies (μ₂ j.castSucc r)) ∧
        (∀ r, μ₂ j.succ r = μ₂ j.castSucc r + (τ j).1.weight r) :=
      fun j => Classical.choose_spec (htr_ex j)
    let π : ℕ → RedState Γ := fun n =>
      if h : n < 3 * k then
        match n % 3 with
        | 0 => .loc (μ₁ ⟨n / 3, by omega⟩)
        | 1 => .transGt (τ ⟨n / 3, by omega⟩)
        | _ => .transLt (τ ⟨n / 3, by omega⟩)
      else if n = 3 * k then .loc t
      else if n = 3 * k + 1 then .targetTest
      else .win1
    have hπ_3j : ∀ j (hj : j ≤ k), π (3 * j) = .loc (μ₁ ⟨j, Nat.lt_succ_of_le hj⟩) := by
      intro j hj
      by_cases hlt : j < k
      · have h1 : 3 * j < 3 * k := by omega
        have hmod : (3 * j) % 3 = 0 := by omega
        have hdiv : (3 * j) / 3 = j := by omega
        simp [π, h1, hmod, hdiv]
      · have hjk : j = k := by omega
        subst hjk
        simp [π, htk]
    have hπ_3j1 : ∀ j (hj : j < k), π (3 * j + 1) = .transGt (τ ⟨j, hj⟩) := by
      intro j hj
      have h1 : 3 * j + 1 < 3 * k := by omega
      have hmod : (3 * j + 1) % 3 = 1 := by omega
      have hdiv : (3 * j + 1) / 3 = j := by omega
      simp [π, h1, hmod, hdiv]
    have hπ_3j2 : ∀ j (hj : j < k), π (3 * j + 2) = .transLt (τ ⟨j, hj⟩) := by
      intro j hj
      have h1 : 3 * j + 2 < 3 * k := by omega
      have hmod : (3 * j + 2) % 3 = 2 := by omega
      have hdiv : (3 * j + 2) / 3 = j := by omega
      simp [π, h1, hmod, hdiv]
    have hπ_t : π (3 * k) = .loc t := by
      simp [π]
    have hπ_test : π (3 * k + 1) = .targetTest := by
      have h1 : ¬ 3 * k + 1 < 3 * k := by omega
      simp [π, h1]
    have hπ_win : ∀ n, 3 * k + 2 ≤ n → π n = .win1 := by
      intro n hn
      have h1 : ¬ n < 3 * k := by omega
      have h2 : n ≠ 3 * k := by omega
      have h3 : n ≠ 3 * k + 1 := by omega
      simp [π, h1, h2, h3]
    have hπ_play : π ∈ (reductionArena Γ t).Plays := by
      rw [(reductionArena Γ t).mem_Plays_iff]
      refine ⟨by simpa [reductionArena, hrun_init] using hπ_3j 0 (Nat.zero_le k), fun n => ?_⟩
      by_cases hn : n < 3 * k
      · let j := n / 3
        have hj : j < k := by omega
        have hrem : n = 3 * j ∨ n = 3 * j + 1 ∨ n = 3 * j + 2 := by omega
        rcases hrem with h0 | h1 | h2
        · rw [h0, hπ_3j j (Nat.le_of_lt hj), hπ_3j1 j hj]
          exact (hτ ⟨j, hj⟩).1
        · rw [h1, hπ_3j1 j hj, show 3 * j + 1 + 1 = 3 * j + 2 by omega, hπ_3j2 j hj]
          rfl
        · rw [h2, hπ_3j2 j hj, show 3 * j + 2 + 1 = 3 * (j + 1) by omega, hπ_3j (j + 1) hj]
          exact (hτ ⟨j, hj⟩).2.1
      · by_cases h0 : n = 3 * k
        · rw [h0, hπ_t, hπ_test]; rfl
        · by_cases h1 : n = 3 * k + 1
          · rw [h1, hπ_test, hπ_win (3 * k + 1 + 1) (by omega)]; trivial
          · rw [hπ_win n (by omega), hπ_win (n + 1) (by omega)]; trivial
    -- Track exact multi-resource costs along π
    have hcost_3j : ∀ j (hj : j ≤ k) (r : Fin 2),
        Arena.playMultiCost (reductionCost Γ) π (3 * j) r = μ₂ ⟨j, Nat.lt_succ_of_le hj⟩ r := by
      intro j
      induction j with
      | zero =>
        intro hj r
        simp [hrun_zero]
      | succ j ih =>
        intro hj r
        have hlt : j < k := hj
        have h0 := ih (Nat.le_of_lt hlt) r
        have hc1 : Arena.playMultiCost (reductionCost Γ) π (3 * j + 1) r =
            μ₂ ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩ r := by
          rw [Arena.playMultiCost_succ, h0, hπ_3j j (Nat.le_of_lt hlt), hπ_3j1 j hlt]
          simp [reductionCost]
        have hc2 : Arena.playMultiCost (reductionCost Γ) π (3 * j + 2) r =
            μ₂ ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩ r - (((τ ⟨j, hlt⟩).1.guard r).lo : ℤ) := by
          rw [show 3 * j + 2 = (3 * j + 1) + 1 by omega, Arena.playMultiCost_succ, hc1,
            hπ_3j1 j hlt, hπ_3j2 j hlt]
          simp [reductionCost, sub_eq_add_neg]
        rw [show 3 * (j + 1) = (3 * j + 2) + 1 by omega, Arena.playMultiCost_succ, hc2,
          hπ_3j2 j hlt, show 3 * j + 2 + 1 = 3 * (j + 1) by omega, hπ_3j (j + 1) hj]
        simp only [reductionCost]
        have hw := (hτ ⟨j, hlt⟩).2.2.2 r
        change μ₂ ⟨j + 1, Nat.lt_succ_of_le hj⟩ r =
          μ₂ ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩ r + (τ ⟨j, hlt⟩).1.weight r at hw
        omega
    have hcost_ge : ∀ n, 3 * k ≤ n → ∀ r : Fin 2,
        Arena.playMultiCost (reductionCost Γ) π n r = 0 := by
      intro n hn r
      have haux : ∀ d, Arena.playMultiCost (reductionCost Γ) π (3 * k + d) r = 0 := by
        intro d
        induction d with
        | zero =>
          simpa [hzk] using hcost_3j k le_rfl r
        | succ d ih =>
          rw [show 3 * k + (d + 1) = (3 * k + d) + 1 by omega, Arena.playMultiCost_succ, ih]
          cases d with
          | zero => simp [hπ_t, hπ_test, reductionCost]
          | succ d' =>
            cases d' with
            | zero => simp [hπ_test, hπ_win (3 * k + 2) le_rfl, reductionCost]
            | succ d'' =>
              simp [hπ_win (3 * k + (d'' + 2)) (by omega),
                hπ_win (3 * k + (d'' + 2) + 1) (by omega), reductionCost]
      simpa [Nat.add_sub_of_le hn] using haux (n - 3 * k)
    have hπ_en : π ∈ (reductionArena Γ t).multiEnergyObjective (reductionCost Γ) := by
      rw [(reductionArena Γ t).mem_multiEnergyObjective_iff]
      refine ⟨hπ_play, fun n r => ?_⟩
      by_cases hn : n < 3 * k
      · let j := n / 3
        have hj : j < k := by omega
        have hrem : n = 3 * j ∨ n = 3 * j + 1 ∨ n = 3 * j + 2 := by omega
        rcases hrem with h0 | h1 | h2
        · rw [h0, hcost_3j j (Nat.le_of_lt hj) r]
          exact CounterAutomaton.IsFiniteRun.nonneg_of_end_zero Γ hrun hzk ⟨j, by omega⟩ r
        · rw [h1, Arena.playMultiCost_succ, hcost_3j j (Nat.le_of_lt hj) r,
            hπ_3j j (Nat.le_of_lt hj), hπ_3j1 j hj]
          simp only [reductionCost, add_zero]
          exact CounterAutomaton.IsFiniteRun.nonneg_of_end_zero Γ hrun hzk ⟨j, by omega⟩ r
        · rw [h2, show 3 * j + 2 = (3 * j + 1) + 1 by omega, Arena.playMultiCost_succ,
            Arena.playMultiCost_succ, hcost_3j j (Nat.le_of_lt hj) r,
            hπ_3j j (Nat.le_of_lt hj), hπ_3j1 j hj, hπ_3j2 j hj]
          simp only [reductionCost, add_zero]
          have hlo := ((CounterGuard.satisfies_iff _ _).mp ((hτ ⟨j, hj⟩).2.2.1 r)).1
          change (((τ ⟨j, hj⟩).1.guard r).lo : ℤ) ≤
            μ₂ ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hj)⟩ r at hlo
          omega
      · rw [hcost_ge n (by omega) r]
    have hπ_win1 : π ∈ reductionGlobalObj Γ t := by
      rw [reductionGlobalObj, mem_reductionPlayerObj_zero_iff]
      exact ⟨3 * k + 2, hπ_win (3 * k + 2) le_rfl⟩
    let σ : (reductionArena Γ t).Profile :=
      fun i => followPlayStrat (reductionArena Γ t) i π hπ_play
    have hπ_out : (reductionArena Γ t).IsOutcome σ π := by
      rw [(reductionArena Γ t).isOutcome_iff_compatible]
      refine ⟨hπ_play, fun i => ((reductionArena Γ t).compatible_iff _ _).mpr
        ⟨hπ_play, fun n hn => followPlayStrat_prefixOf (reductionArena Γ t) i π hπ_play n hn⟩⟩
    refine ⟨σ, ((reductionArena Γ t).isCarefulSolution_iff _ _ _ _).mpr
      ⟨π, hπ_out, hπ_en, hπ_win1, fun i σ' π' hπ'_out hπ'_obj hπ'_en => ?_⟩⟩
    fin_cases i
    · exact hπ_win1
    · exfalso
      have hπ'_play : π' ∈ (reductionArena Γ t).Plays := hπ'_out.mem_Plays
      have hdiff_ex : ∃ n, π' n ≠ π n := by
        by_contra hsame
        push Not at hsame
        have hpeq : π' = π := funext hsame
        rw [hpeq] at hπ'_obj
        exact red_not_win2_of_win1 Γ t hπ_play ⟨3 * k + 2, hπ_win (3 * k + 2) le_rfl⟩ hπ'_obj
      let n0 := Nat.find hdiff_ex
      have hn0_ne : π' n0 ≠ π n0 := Nat.find_spec hdiff_ex
      have hn0_pos : 0 < n0 := by
        by_contra h0
        have hn00 : n0 = 0 := by omega
        apply hn0_ne
        rw [hn00, (reductionArena Γ t).mem_Plays_init hπ'_play,
          (reductionArena Γ t).mem_Plays_init hπ_play]
      let m := n0 - 1
      have hm_succ : m + 1 = n0 := by omega
      have hagree : ∀ j ≤ m, π' j = π j := fun j hj => by
        by_contra hne
        exact Nat.find_min hdiff_ex (by omega) hne
      have hpref : Arena.prefixOf π' m = Arena.prefixOf π m :=
        Arena.prefixOf_eq_iff.mpr hagree
      have hcost_eq : ∀ r : Fin 2, Arena.playMultiCost (reductionCost Γ) π' m r =
          Arena.playMultiCost (reductionCost Γ) π m r := by
        intro r
        have haux : ∀ j ≤ m, Arena.playMultiCost (reductionCost Γ) π' j r =
            Arena.playMultiCost (reductionCost Γ) π j r := by
          intro j hj
          induction j with
          | zero => simp
          | succ j ih =>
            rw [Arena.playMultiCost_succ, Arena.playMultiCost_succ, ih (by omega),
              hagree j (by omega), hagree (j + 1) hj]
        exact haux m le_rfl
      -- Player 0 did not deviate, so π m must be owned by Player 1
      have hown1 : (reductionArena Γ t).owner (π m) = 1 := by
        by_contra hne1
        have hown0 : (reductionArena Γ t).owner (π m) = 0 := by
          match h : (reductionArena Γ t).owner (π m) with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => exact (hne1 h).elim
        have hm0 : Arena.prefixOf π' m ∈ (reductionArena Γ t).HistOf 0 :=
          (reductionArena Γ t).prefixOf_mem_HistOf hπ'_play (by rw [hagree m le_rfl]; exact hown0)
        have hm0π : Arena.prefixOf π m ∈ (reductionArena Γ t).HistOf 0 := by
          rw [← hpref]; exact hm0
        have hstep := (hπ'_out.compatible 0).step m hm0
        rw [(reductionArena Γ t).updateProfile_ne _ (by decide)] at hstep
        have hmove_eq : ∀ (h₁ h₂ : List (RedState Γ)) (_ : h₁ = h₂)
            (p₁ : h₁ ∈ (reductionArena Γ t).HistOf 0) (p₂ : h₂ ∈ (reductionArena Γ t).HistOf 0),
            (σ 0).move h₁ p₁ = (σ 0).move h₂ p₂ := by rintro _ _ rfl _ _; rfl
        rw [hmove_eq _ _ hpref hm0 hm0π, followPlayStrat_prefixOf] at hstep
        rw [hm_succ] at hstep
        exact hn0_ne hstep.symm
      have hedge' := (reductionArena Γ t).mem_Plays_edge hπ'_play m
      rw [hagree m le_rfl, hm_succ] at hedge'
      have hnn := ((reductionArena Γ t).mem_multiEnergyObjective_iff _ _).mp hπ'_en |>.2 n0
      -- Analyze where m lies along π
      by_cases hm : m < 3 * k
      · let j := m / 3
        have hj : j < k := by omega
        have hrem : m = 3 * j ∨ m = 3 * j + 1 ∨ m = 3 * j + 2 := by omega
        rcases hrem with h0 | h1 | h2
        · rw [h0, hπ_3j j (Nat.le_of_lt hj)] at hown1
          simp [reductionArena] at hown1
        · -- m = 3*j + 1, state transGt (τ j)
          rw [h1, hπ_3j1 j hj] at hedge'
          have hcm : ∀ r : Fin 2, Arena.playMultiCost (reductionCost Γ) π' m r =
              μ₂ ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hj)⟩ r := by
            intro r
            rw [hcost_eq r, h1, Arena.playMultiCost_succ, hcost_3j j (Nat.le_of_lt hj) r,
              hπ_3j j (Nat.le_of_lt hj), hπ_3j1 j hj]
            simp [reductionCost]
          cases hnext : π' n0 with
          | transLt tr' =>
            rw [hnext] at hedge'
            have htr' : tr' = τ ⟨j, hj⟩ := hedge'
            apply hn0_ne
            rw [hnext, htr', ← hm_succ, h1, show 3 * j + 1 + 1 = 3 * j + 2 by omega, hπ_3j2 j hj]
          | win2 =>
            rw [hnext] at hedge'
            rcases Option.isSome_iff_exists.mp hedge' with ⟨u, hu⟩
            have hle_u := ((CounterGuard.satisfies_iff _ _).mp ((hτ ⟨j, hj⟩).2.2.1 0)).2 u hu
            change μ₂ ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hj)⟩ 0 ≤ (u : ℤ) at hle_u
            have hnn0 := hnn 0
            rw [← hm_succ, Arena.playMultiCost_succ, hm_succ, hnext, hcm 0, hagree m le_rfl, h1,
              hπ_3j1 j hj] at hnn0
            simp only [reductionCost, hu] at hnn0
            omega
          | win2' =>
            rw [hnext] at hedge'
            rcases Option.isSome_iff_exists.mp hedge' with ⟨u, hu⟩
            have hle_u := ((CounterGuard.satisfies_iff _ _).mp ((hτ ⟨j, hj⟩).2.2.1 1)).2 u hu
            change μ₂ ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hj)⟩ 1 ≤ (u : ℤ) at hle_u
            have hnn1 := hnn 1
            rw [← hm_succ, Arena.playMultiCost_succ, hm_succ, hnext, hcm 1, hagree m le_rfl, h1,
              hπ_3j1 j hj] at hnn1
            simp only [reductionCost, hu] at hnn1
            omega
          | loc _ | transGt _ | targetTest | win1 =>
            rw [hnext] at hedge'; simp [reductionArena, reductionEdges] at hedge'
        · -- m = 3*j + 2, state transLt (τ j) has unique outgoing edge
          rw [h2, hπ_3j2 j hj] at hedge'
          cases hnext : π' n0 with
          | loc l' =>
            rw [hnext] at hedge'
            have hl' : (τ ⟨j, hj⟩).1.dst = l' := hedge'
            apply hn0_ne
            rw [hnext, ← hl', (hτ ⟨j, hj⟩).2.1, ← hm_succ, h2,
              show 3 * j + 2 + 1 = 3 * (j + 1) by omega, hπ_3j (j + 1) hj]
            rfl
          | transGt _ | transLt _ | targetTest | win1 | win2 | win2' =>
            rw [hnext] at hedge'; simp [reductionArena, reductionEdges] at hedge'
      · by_cases h0 : m = 3 * k
        · rw [h0, hπ_t] at hown1; simp [reductionArena] at hown1
        · by_cases h1 : m = 3 * k + 1
          · -- m = 3*k + 1, state targetTest with cost (0, 0)
            rw [h1, hπ_test] at hedge'
            cases hnext : π' n0 with
            | win1 =>
              apply hn0_ne
              rw [hnext, hπ_win n0 (by omega)]
            | win2 =>
              have hnn0 := hnn 0
              rw [← hm_succ, Arena.playMultiCost_succ, hm_succ, hnext, hcost_eq 0,
                hcost_ge m (by omega) 0, hagree m le_rfl, h1, hπ_test] at hnn0
              simp [reductionCost] at hnn0
            | win2' =>
              have hnn1 := hnn 1
              rw [← hm_succ, Arena.playMultiCost_succ, hm_succ, hnext, hcost_eq 1,
                hcost_ge m (by omega) 1, hagree m le_rfl, h1, hπ_test] at hnn1
              simp [reductionCost] at hnn1
            | loc _ | transGt _ | transLt _ | targetTest =>
              rw [hnext] at hedge'; simp [reductionArena, reductionEdges] at hedge'
          · rw [hπ_win m (by omega)] at hown1; simp [reductionArena] at hown1
  · -- Right to left (`main.tex:991-1013`)
    rw [(reductionArena Γ t).hasCarefulSolution_iff, CounterAutomaton.reachable_iff]
    rintro ⟨σ, hsol⟩
    rw [(reductionArena Γ t).isCarefulSolution_iff] at hsol
    rcases hsol with ⟨π, hπ_out, hπ_en, hπ_glob, hne⟩
    have hπ_play : π ∈ (reductionArena Γ t).Plays := hπ_out.mem_Plays
    have hwin1 : ∃ n, π n = .win1 := (mem_reductionPlayerObj_zero_iff Γ t π).mp hπ_glob
    have hnot_win2 : π ∉ reductionPlayerObj Γ t 1 := red_not_win2_of_win1 Γ t hπ_play hwin1
    -- Every step of π before reaching targetTest cycles through loc -> transGt -> transLt -> loc
    have hno_sink : ∀ n, π n ≠ .win2 ∧ π n ≠ .win2' := by
      intro n
      constructor <;> intro h
      · exact hnot_win2 ((mem_reductionPlayerObj_one_iff Γ t π).mpr ⟨n, Or.inl h⟩)
      · exact hnot_win2 ((mem_reductionPlayerObj_one_iff Γ t π).mpr ⟨n, Or.inr h⟩)
    -- Find first index where π visits targetTest
    have hex_test : ∃ n, π n = .targetTest := by
      let n1 := Nat.find hwin1
      have hn1 : π n1 = .win1 := Nat.find_spec hwin1
      have hn1_pos : 0 < n1 := by
        by_contra h0
        have h00 : n1 = 0 := by omega
        have hinit := (reductionArena Γ t).mem_Plays_init hπ_play
        rw [h00, hinit] at hn1
        cases hn1
      have hprev_ne : π (n1 - 1) ≠ .win1 := Nat.find_min hwin1 (by omega)
      have he := (reductionArena Γ t).mem_Plays_edge hπ_play (n1 - 1)
      rw [show n1 - 1 + 1 = n1 by omega, hn1] at he
      cases hp : π (n1 - 1) <;> rw [hp] at he <;> simp [reductionArena, reductionEdges] at he
      · exact ⟨n1 - 1, hp⟩
      · exact (hprev_ne hp).elim
    let nTest := Nat.find hex_test
    have hnTest : π nTest = .targetTest := Nat.find_spec hex_test
    have hnTest_min : ∀ j < nTest, π j ≠ .targetTest := fun j hj => Nat.find_min hex_test hj
    -- Structural induction up to nTest: indices < nTest follow the 3-step cycle
    have hcycle : ∀ j, 3 * j ≤ nTest →
        (∃ l : L, π (3 * j) = .loc l) ∧
        (3 * j + 1 < nTest → ∃ tr : Γ.trans,
          π (3 * j) = .loc tr.1.src ∧
          π (3 * j + 1) = .transGt tr ∧
          π (3 * j + 2) = .transLt tr ∧
          π (3 * (j + 1)) = .loc tr.1.dst) := by
      intro j
      induction j with
      | zero =>
        intro _
        have h0 : π 0 = .loc Γ.init := (reductionArena Γ t).mem_Plays_init hπ_play
        refine ⟨⟨Γ.init, h0⟩, fun hlt => ?_⟩
        have he0 := (reductionArena Γ t).mem_Plays_edge hπ_play 0
        rw [h0] at he0
        cases h1 : π 1 with
        | transGt tr =>
          rw [h1] at he0
          have hsrc : tr.1.src = Γ.init := he0
          have he1 := (reductionArena Γ t).mem_Plays_edge hπ_play 1
          rw [h1] at he1
          cases h2 : π 2 with
          | transLt tr' =>
            rw [h2] at he1
            have htr' : tr' = tr := he1
            rw [htr'] at h2
            have he2 := (reductionArena Γ t).mem_Plays_edge hπ_play 2
            rw [h2] at he2
            cases h3 : π 3 with
            | loc l' =>
              rw [h3] at he2
              have hdst : tr.1.dst = l' := he2
              exact ⟨tr, by rw [h0, hsrc], rfl, by rw [htr'], by rw [hdst]⟩
            | transGt _ | transLt _ | targetTest | win1 | win2 | win2' =>
              rw [h3] at he2; simp [reductionArena, reductionEdges] at he2
          | win2 => exact ((hno_sink 2).1 h2).elim
          | win2' => exact ((hno_sink 2).2 h2).elim
          | loc _ | transGt _ | targetTest | win1 =>
            rw [h2] at he1; simp [reductionArena, reductionEdges] at he1
        | targetTest => exact (hnTest_min 1 hlt h1).elim
        | loc _ | transLt _ | win1 | win2 | win2' =>
          rw [h1] at he0; simp [reductionArena, reductionEdges] at he0
      | succ j ih =>
        intro hj
        have hlt_prev : 3 * j + 1 < nTest := by omega
        obtain ⟨tr0, _, _, _, hloc⟩ := (ih (by omega)).2 hlt_prev
        refine ⟨⟨tr0.1.dst, hloc⟩, fun hlt => ?_⟩
        have he0 := (reductionArena Γ t).mem_Plays_edge hπ_play (3 * (j + 1))
        rw [hloc] at he0
        cases h1 : π (3 * (j + 1) + 1) with
        | transGt tr =>
          rw [h1] at he0
          have hsrc : tr.1.src = tr0.1.dst := he0
          have he1 := (reductionArena Γ t).mem_Plays_edge hπ_play (3 * (j + 1) + 1)
          rw [h1] at he1
          cases h2 : π (3 * (j + 1) + 2) with
          | transLt tr' =>
            rw [h2] at he1
            have htr' : tr' = tr := he1
            rw [htr'] at h2
            have he2 := (reductionArena Γ t).mem_Plays_edge hπ_play (3 * (j + 1) + 2)
            rw [h2] at he2
            cases h3 : π (3 * (j + 1 + 1)) with
            | loc l' =>
              rw [show 3 * (j + 1) + 2 + 1 = 3 * (j + 1 + 1) by omega, h3] at he2
              have hdst : tr.1.dst = l' := he2
              exact ⟨tr, by rw [hloc, hsrc], rfl, by rw [htr'], by rw [hdst]⟩
            | transGt _ | transLt _ | targetTest | win1 | win2 | win2' =>
              rw [show 3 * (j + 1) + 2 + 1 = 3 * (j + 1 + 1) by omega, h3] at he2
              simp [reductionArena, reductionEdges] at he2
          | win2 => exact ((hno_sink _).1 h2).elim
          | win2' => exact ((hno_sink _).2 h2).elim
          | loc _ | transGt _ | targetTest | win1 =>
            rw [h2] at he1; simp [reductionArena, reductionEdges] at he1
        | targetTest => exact (hnTest_min (3 * (j + 1) + 1) hlt h1).elim
        | loc _ | transLt _ | win1 | win2 | win2' =>
          rw [h1] at he0; simp [reductionArena, reductionEdges] at he0
    -- Deduce nTest = 3 * k + 1 with π (3 * k) = .loc t
    let k := nTest / 3
    have hnTest_mod : nTest = 3 * k + 1 := by
      have hrem : nTest = 3 * k ∨ nTest = 3 * k + 1 ∨ nTest = 3 * k + 2 := by omega
      rcases hrem with h0 | h1 | h2
      · obtain ⟨l, hl⟩ := (hcycle k (by omega)).1
        rw [← h0, hnTest] at hl
        cases hl
      · exact h1
      · have hlt : 3 * k + 1 < nTest := by omega
        obtain ⟨tr, _, _, h2eq, _⟩ := (hcycle k (by omega)).2 hlt
        rw [← h2, hnTest] at h2eq
        cases h2eq
    have hπ_3k_t : π (3 * k) = .loc t := by
      obtain ⟨l, hl⟩ := (hcycle k (by omega)).1
      have he := (reductionArena Γ t).mem_Plays_edge hπ_play (3 * k)
      rw [hl, ← hnTest_mod, hnTest] at he
      have hlt : l = t := he
      rw [hl, hlt]
    -- At nTest (targetTest), both resources must be 0, else Player 2 deviates profitably!
    have hcost_nTest_zero : ∀ r : Fin 2, Arena.playMultiCost (reductionCost Γ) π (3 * k) r = 0 := by
      have hnn := ((reductionArena Γ t).mem_multiEnergyObjective_iff _ _).mp hπ_en |>.2
      have hcost_eq : ∀ r : Fin 2, Arena.playMultiCost (reductionCost Γ) π nTest r =
          Arena.playMultiCost (reductionCost Γ) π (3 * k) r := by
        intro r
        rw [hnTest_mod, Arena.playMultiCost_succ, hπ_3k_t, ← hnTest_mod, hnTest]
        simp [reductionCost]
      intro r
      have hge0 : 0 ≤ Arena.playMultiCost (reductionCost Γ) π (3 * k) r := hnn (3 * k) r
      by_contra hne0
      have hpos : 1 ≤ Arena.playMultiCost (reductionCost Γ) π (3 * k) r := by omega
      fin_cases r
      · change 1 ≤ Arena.playMultiCost (reductionCost Γ) π (3 * k) 0 at hpos
        obtain ⟨σ', π', h1, h2, h3⟩ := red_player2_deviate_to_sink Γ t hπ_out hπ_en nTest .win2
          (Or.inl rfl) (by rw [hnTest]; rfl) (by rw [hnTest]; trivial) (fun r' => by
            rw [hcost_eq r', hnTest]
            fin_cases r'
            · simp only [Fin.zero_eta, Fin.isValue, reductionCost]; omega
            · have := hnn (3 * k) 1; simp only [Fin.mk_one, Fin.isValue, reductionCost]; omega)
        exact hnot_win2 (hne 1 σ' π' h1 h2 h3)
      · change 1 ≤ Arena.playMultiCost (reductionCost Γ) π (3 * k) 1 at hpos
        obtain ⟨σ', π', h1, h2, h3⟩ := red_player2_deviate_to_sink Γ t hπ_out hπ_en nTest .win2'
          (Or.inr rfl) (by rw [hnTest]; rfl) (by rw [hnTest]; trivial) (fun r' => by
            rw [hcost_eq r', hnTest]
            fin_cases r'
            · have := hnn (3 * k) 0; simp only [Fin.zero_eta, Fin.isValue, reductionCost]; omega
            · simp only [Fin.mk_one, Fin.isValue, reductionCost]; omega)
        exact hnot_win2 (hne 1 σ' π' h1 h2 h3)
    -- Extract the finite run (k, μ₁, μ₂) of Γ
    have hloc_ex : ∀ j : Fin (k + 1), ∃ l : L, π (3 * j.val) = .loc l :=
      fun j => (hcycle j.val (by omega)).1
    let μ₁ : Fin (k + 1) → L := fun j => Classical.choose (hloc_ex j)
    have hμ₁ : ∀ j : Fin (k + 1), π (3 * j.val) = .loc (μ₁ j) :=
      fun j => Classical.choose_spec (hloc_ex j)
    let μ₂ : Fin (k + 1) → Fin 2 → ℤ := fun j =>
      Arena.playMultiCost (reductionCost Γ) π (3 * j.val)
    refine ⟨k, μ₁, μ₂, Γ.isFiniteRun_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · have h0 : π 0 = .loc (μ₁ 0) := by simpa using hμ₁ 0
      rw [(reductionArena Γ t).mem_Plays_init hπ_play] at h0
      exact RedState.loc.inj h0.symm
    · funext r; simp [μ₂]
    · intro j
      have hlt : 3 * j.val + 1 < nTest := by omega
      obtain ⟨tr, hsrc, h1, h2, hdst⟩ := (hcycle j.val (by omega)).2 hlt
      have hnn := ((reductionArena Γ t).mem_multiEnergyObjective_iff _ _).mp hπ_en |>.2
      refine ⟨tr.1, tr.2, ?_, ?_, ?_, ?_⟩
      · have h := hμ₁ j.castSucc
        change π (3 * j.val) = .loc (μ₁ j.castSucc) at h
        rw [hsrc] at h
        exact RedState.loc.inj h
      · have h := hμ₁ j.succ
        change π (3 * (j.val + 1)) = .loc (μ₁ j.succ) at h
        rw [hdst] at h
        exact RedState.loc.inj h
      · intro r
        rw [CounterGuard.satisfies_iff]
        refine ⟨?_, fun u hu => ?_⟩
        · -- Lower guard: from nonnegativity at 3*j + 2
          have hnn2 := hnn (3 * j.val + 2) r
          rw [show 3 * j.val + 2 = (3 * j.val + 1) + 1 by omega, Arena.playMultiCost_succ,
            Arena.playMultiCost_succ, hsrc, h1, h2] at hnn2
          simp only [reductionCost, add_zero] at hnn2
          change (tr.1.guard r).lo ≤ Arena.playMultiCost (reductionCost Γ) π (3 * j.val) r
          omega
        · -- Upper guard: else Player 2 deviates profitably at 3*j + 1 (transGt tr)
          by_contra hgt
          have hge_u1 : (u : ℤ) + 1 ≤ μ₂ j.castSucc r := by omega
          have hcost1 : ∀ r' : Fin 2,
              Arena.playMultiCost (reductionCost Γ) π (3 * j.val + 1) r' = μ₂ j.castSucc r' := by
            intro r'
            rw [Arena.playMultiCost_succ, hsrc, h1]
            simp [μ₂, reductionCost]
          fin_cases r
          · change (u : ℤ) + 1 ≤ μ₂ j.castSucc 0 at hge_u1
            change (tr.1.guard 0).up = some u at hu
            obtain ⟨σ', π', ha, hb, hc⟩ := red_player2_deviate_to_sink Γ t hπ_out hπ_en
                (3 * j.val + 1) .win2 (Or.inl rfl) (by rw [h1]; rfl)
                (by rw [h1]; simp [reductionArena, reductionEdges, hu]) (fun r' => by
                  rw [hcost1 r', h1]
                  fin_cases r'
                  · simp only [Fin.zero_eta, Fin.isValue, reductionCost, hu]; omega
                  · have := hnn (3 * j.val) 1
                    simp only [Fin.mk_one, Fin.isValue, μ₂, Fin.val_castSucc, reductionCost]; omega)
            exact hnot_win2 (hne 1 σ' π' ha hb hc)
          · change (u : ℤ) + 1 ≤ μ₂ j.castSucc 1 at hge_u1
            change (tr.1.guard 1).up = some u at hu
            obtain ⟨σ', π', ha, hb, hc⟩ := red_player2_deviate_to_sink Γ t hπ_out hπ_en
                (3 * j.val + 1) .win2' (Or.inr rfl) (by rw [h1]; rfl)
                (by rw [h1]; simp [reductionArena, reductionEdges, hu]) (fun r' => by
                  rw [hcost1 r', h1]
                  fin_cases r'
                  · have := hnn (3 * j.val) 0
                    simp only [Fin.zero_eta, Fin.isValue, μ₂, Fin.val_castSucc, reductionCost]
                    omega
                  · simp only [Fin.mk_one, Fin.isValue, reductionCost, hu]; omega)
            exact hnot_win2 (hne 1 σ' π' ha hb hc)
      · intro r
        change Arena.playMultiCost (reductionCost Γ) π (3 * (j.val + 1)) r =
          Arena.playMultiCost (reductionCost Γ) π (3 * j.val) r + tr.1.weight r
        rw [show 3 * (j.val + 1) = (3 * j.val + 2) + 1 by omega, Arena.playMultiCost_succ,
          show 3 * j.val + 2 = (3 * j.val + 1) + 1 by omega, Arena.playMultiCost_succ,
          Arena.playMultiCost_succ, hsrc, h1, h2,
          show 3 * j.val + 1 + 1 + 1 = 3 * (j.val + 1) by omega, hdst]
        simp only [reductionCost]
        omega
    · have hk := hμ₁ ⟨k, Nat.lt_succ_self k⟩
      rw [hπ_3k_t] at hk
      exact RedState.loc.inj hk.symm
    · funext r
      exact hcost_nTest_zero r

end Prop2Proof


end Papers.arxiv_2207_09707
