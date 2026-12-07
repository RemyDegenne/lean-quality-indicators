module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13498.Defs
import Mathlib.Tactic.Linarith
import Papers.arxiv_2310_13498.TwoDimParityDeterminacy

/-!
# Simulation Games as Bipartite 2-D Parity Games (§2.7, §3, §5)

Formalizes the bipartite 2-D parity game representation of the parity-automaton simulation game
`Sim(A, B)` (§2.7 of Keya Prakash, *"Checking History-Determinism is NP-hard for Parity Automata"*,
`arXiv:2310.13498`), including rejecting-sink completion for incomplete automata and exact
equivalence `(simToTwoDimParityGame A B).EveWins ↔ Simulates A B`.

## Main definitions

* `Papers.arxiv_2310_13498.optStateToNat`, `Papers.arxiv_2310_13498.natToOptState`: bijection
  between sink-completed automaton states `Option (Fin n)` and `[0, n]`.
* `Papers.arxiv_2310_13498.simToTwoDimParityGame`: explicit bipartite 2-D parity game encoding
  `Sim(A, B)` with `(B.numStates + 1) * (A.numStates + 1) * (A.alphabetSize + 1)` vertices.

## Main results

* `Papers.arxiv_2310_13498.simToTwoDimParityGame_wellFormed`: well-formedness of
  `simToTwoDimParityGame A B`.
* `Papers.arxiv_2310_13498.simToTwoDimParityGame_buchi_prio1`: when `B` is Büchi with
  `1 ≤ B.minPrio`, every edge of `simToTwoDimParityGame A B` has `prio1 ∈ {1, 2}`.
* `Papers.arxiv_2310_13498.simToTwoDimParityGame_eveWins_iff`:
  `(simToTwoDimParityGame A B).EveWins ↔ Simulates A B`.
-/

public section

namespace Papers.arxiv_2310_13498

open Filter Cslib

/-! ### Vertex Encoding for `Sim(A, B)` -/

/-- Encode an optional automaton state (`none` = rejecting sink) as a vertex coordinate in
`[0, n]`. -/
@[expose] def optStateToNat (n : ℕ) : Option ℕ → ℕ
  | some k => k
  | none => n

/-- `optStateToNat` maps `some k` to `k`. -/
@[simp] theorem optStateToNat_some (n k : ℕ) : optStateToNat n (some k) = k := rfl

/-- `optStateToNat` maps `none` (the rejecting sink) to `n`. -/
@[simp] theorem optStateToNat_none (n : ℕ) : optStateToNat n none = n := rfl

/-- Decode a vertex coordinate in `[0, n]` back to an optional automaton state. -/
@[expose] def natToOptState (n k : ℕ) : Option ℕ :=
  if k < n then some k else none

/-- Decoding an in-range coordinate `k < n` returns `some k`. -/
theorem natToOptState_of_lt {n k : ℕ} (hk : k < n) : natToOptState n k = some k := by
  simp [natToOptState, hk]

/-- Decoding an out-of-range coordinate `¬ k < n` returns `none` (the rejecting sink). -/
theorem natToOptState_of_not_lt {n k : ℕ} (hk : ¬ k < n) : natToOptState n k = none := by
  simp [natToOptState, hk]

/-- Decoding `n` returns `none`. -/
@[simp] theorem natToOptState_self (n : ℕ) : natToOptState n n = none := by
  simp [natToOptState]

private theorem natToOptState_optStateToNat {n : ℕ} {q : Option ℕ}
    (hq : ∀ k, q = some k → k < n) : natToOptState n (optStateToNat n q) = q := by
  cases q with
  | none => simp [optStateToNat, natToOptState]
  | some k => simp [optStateToNat, natToOptState, hq k rfl]

private theorem optStateToNat_le {n : ℕ} {q : Option ℕ} (hq : ∀ k, q = some k → k < n) :
    optStateToNat n q ≤ n := by
  cases q with
  | none => exact le_rfl
  | some k => exact Nat.le_of_lt (hq k rfl)

private theorem adamV_inj {N₂ p₁ q₁ p₂ q₂ : ℕ} (hq₁ : q₁ < N₂) (hq₂ : q₂ < N₂)
    (heq : p₁ * N₂ + q₁ = p₂ * N₂ + q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  have h1 : (p₁ * N₂ + q₁) / N₂ = p₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq₁, Nat.zero_add]
  have h2 : (p₂ * N₂ + q₂) / N₂ = p₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq₂, Nat.zero_add]
  have hp : p₁ = p₂ := by rw [← h1, heq, h2]
  exact ⟨hp, by subst hp; omega⟩

private theorem eveV_inj {N₁ N₂ α p₁ q₁ a₁ p₂ q₂ a₂ : ℕ}
    (hq₁ : q₁ < N₂) (hq₂ : q₂ < N₂) (ha₁ : a₁ < α) (ha₂ : a₂ < α)
    (heq : N₁ * N₂ + (p₁ * N₂ + q₁) * α + a₁ = N₁ * N₂ + (p₂ * N₂ + q₂) * α + a₂) :
    p₁ = p₂ ∧ q₁ = q₂ ∧ a₁ = a₂ := by
  have heq' : (p₁ * N₂ + q₁) * α + a₁ = (p₂ * N₂ + q₂) * α + a₂ := by omega
  have h1 := adamV_inj ha₁ ha₂ heq'
  have h2 := adamV_inj hq₁ hq₂ h1.1
  exact ⟨h2.1, h2.2, h1.2⟩

private theorem adamV_lt {N₁ N₂ p q : ℕ} (hp : p < N₁) (hq : q < N₂) :
    p * N₂ + q < N₁ * N₂ := by
  have h1 : (p + 1) * N₂ ≤ N₁ * N₂ := Nat.mul_le_mul_right N₂ hp
  nlinarith

private theorem eveV_lt {N₁ N₂ α p q a : ℕ} (hp : p < N₁) (hq : q < N₂) (ha : a < α) :
    N₁ * N₂ + (p * N₂ + q) * α + a < N₁ * N₂ + N₁ * N₂ * α := by
  have h1 : p * N₂ + q < N₁ * N₂ := adamV_lt hp hq
  have h2 : (p * N₂ + q + 1) * α ≤ N₁ * N₂ * α := Nat.mul_le_mul_right α h1
  nlinarith

/-! ### Bipartite 2-D Parity Game for `Sim(A, B)` (§2.7) -/

/-- Bipartite 2-D parity game encoding the simulation game `Sim(A, B)` (§2.7), where Adam moves in
`B` (`prio1`) and Eve responds in `A` (`prio2`). Rejecting sink states are represented by indices
`B.numStates` and `A.numStates`. -/
@[expose] def simToTwoDimParityGame (A B : ParityAutomaton) : TwoDimParityGame :=
  let N₁ := B.numStates + 1
  let N₂ := A.numStates + 1
  let α := A.alphabetSize
  let N_A := N₁ * N₂
  let pad1 := if decide (B.minPrio = 0) then 0 else 1
  let adamEdges : List TwoDimEdge :=
    (List.range N₁).flatMap fun p ↦
      (List.range N₂).flatMap fun q ↦
        (List.range α).flatMap fun a ↦
          let ts := B.trans.filter fun t ↦ decide (t.src = p) && decide (t.sym = a)
          if ts.isEmpty then
            [{ src := p * N₂ + q, dst := N_A + (B.numStates * N₂ + q) * α + a,
               prio1 := 1, prio2 := 0 }]
          else
            ts.map fun t ↦
              { src := p * N₂ + q, dst := N_A + (t.dst * N₂ + q) * α + a,
                prio1 := t.prio, prio2 := 0 }
  let eveEdges : List TwoDimEdge :=
    (List.range N₁).flatMap fun p' ↦
      (List.range N₂).flatMap fun q ↦
        (List.range α).flatMap fun a ↦
          let ts := A.trans.filter fun t ↦ decide (t.src = q) && decide (t.sym = a)
          if ts.isEmpty then
            [{ src := N_A + (p' * N₂ + q) * α + a, dst := p' * N₂ + A.numStates,
               prio1 := pad1, prio2 := 1 }]
          else
            ts.map fun t ↦
              { src := N_A + (p' * N₂ + q) * α + a, dst := p' * N₂ + t.dst,
                prio1 := pad1, prio2 := t.prio }
  { owner := List.replicate N_A false ++ List.replicate (N_A * α) true
    init := B.init * N₂ + A.init
    edges := adamEdges ++ eveEdges
    maxPrio1 := if decide (B.maxPrio = 0) then 1 else B.maxPrio
    maxPrio2 := if decide (A.maxPrio = 0) then 1 else A.maxPrio }

/-- Ownership vector of `simToTwoDimParityGame A B`. -/
theorem simToTwoDimParityGame_owner (A B : ParityAutomaton) :
    (simToTwoDimParityGame A B).owner =
      List.replicate ((B.numStates + 1) * (A.numStates + 1)) false ++
        List.replicate ((B.numStates + 1) * (A.numStates + 1) * A.alphabetSize) true := rfl

/-- Initial vertex of `simToTwoDimParityGame A B`. -/
theorem simToTwoDimParityGame_init (A B : ParityAutomaton) :
    (simToTwoDimParityGame A B).init = B.init * (A.numStates + 1) + A.init := rfl

/-- Edge list of `simToTwoDimParityGame A B`. -/
theorem simToTwoDimParityGame_edges (A B : ParityAutomaton) :
    (simToTwoDimParityGame A B).edges =
      ((List.range (B.numStates + 1)).flatMap fun p ↦
        (List.range (A.numStates + 1)).flatMap fun q ↦
          (List.range A.alphabetSize).flatMap fun a ↦
            let ts := B.trans.filter fun t ↦ decide (t.src = p) && decide (t.sym = a)
            if ts.isEmpty then
              [{ src := p * (A.numStates + 1) + q,
                 dst := (B.numStates + 1) * (A.numStates + 1) +
                   (B.numStates * (A.numStates + 1) + q) * A.alphabetSize + a,
                 prio1 := 1, prio2 := 0 }]
            else
              ts.map fun t ↦
                { src := p * (A.numStates + 1) + q,
                  dst := (B.numStates + 1) * (A.numStates + 1) +
                    (t.dst * (A.numStates + 1) + q) * A.alphabetSize + a,
                  prio1 := t.prio, prio2 := 0 }) ++
      ((List.range (B.numStates + 1)).flatMap fun p' ↦
        (List.range (A.numStates + 1)).flatMap fun q ↦
          (List.range A.alphabetSize).flatMap fun a ↦
            let ts := A.trans.filter fun t ↦ decide (t.src = q) && decide (t.sym = a)
            if ts.isEmpty then
              [{ src := (B.numStates + 1) * (A.numStates + 1) +
                   (p' * (A.numStates + 1) + q) * A.alphabetSize + a,
                 dst := p' * (A.numStates + 1) + A.numStates,
                 prio1 := if decide (B.minPrio = 0) then 0 else 1, prio2 := 1 }]
            else
              ts.map fun t ↦
                { src := (B.numStates + 1) * (A.numStates + 1) +
                    (p' * (A.numStates + 1) + q) * A.alphabetSize + a,
                  dst := p' * (A.numStates + 1) + t.dst,
                  prio1 := if decide (B.minPrio = 0) then 0 else 1, prio2 := t.prio }) := rfl

/-- Raw `maxPrio1` formula of `simToTwoDimParityGame A B`. -/
theorem simToTwoDimParityGame_maxPrio1_eq (A B : ParityAutomaton) :
    (simToTwoDimParityGame A B).maxPrio1 =
      if decide (B.maxPrio = 0) then 1 else B.maxPrio := rfl

/-- Raw `maxPrio2` formula of `simToTwoDimParityGame A B`. -/
theorem simToTwoDimParityGame_maxPrio2_eq (A B : ParityAutomaton) :
    (simToTwoDimParityGame A B).maxPrio2 =
      if decide (A.maxPrio = 0) then 1 else A.maxPrio := rfl

/-- Exact vertex count of `simToTwoDimParityGame A B`. -/
theorem simToTwoDimParityGame_numVertices (A B : ParityAutomaton) :
    (simToTwoDimParityGame A B).numVertices =
      (B.numStates + 1) * (A.numStates + 1) * (A.alphabetSize + 1) := by
  simp only [TwoDimParityGame.numVertices_eq, simToTwoDimParityGame, List.length_append,
    List.length_replicate]
  ring

/-- `maxPrio1` of `simToTwoDimParityGame A B` equals `max B.maxPrio 1`. -/
theorem simToTwoDimParityGame_maxPrio1 (A B : ParityAutomaton) :
    (simToTwoDimParityGame A B).maxPrio1 = max B.maxPrio 1 := by
  unfold simToTwoDimParityGame
  dsimp only
  by_cases h : B.maxPrio = 0
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- `maxPrio2` of `simToTwoDimParityGame A B` equals `max A.maxPrio 1`. -/
theorem simToTwoDimParityGame_maxPrio2 (A B : ParityAutomaton) :
    (simToTwoDimParityGame A B).maxPrio2 = max A.maxPrio 1 := by
  unfold simToTwoDimParityGame
  dsimp only
  by_cases h : A.maxPrio = 0
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem owner_getD_sim (A B : ParityAutomaton) {v : ℕ}
    (hv : v < (simToTwoDimParityGame A B).owner.length) (d : Bool) :
    (simToTwoDimParityGame A B).owner.getD v d =
      decide ((B.numStates + 1) * (A.numStates + 1) ≤ v) := by
  set N_A := (B.numStates + 1) * (A.numStates + 1)
  set N_E := N_A * A.alphabetSize
  change (List.replicate N_A false ++ List.replicate N_E true).getD v d = decide (N_A ≤ v)
  have hlen : (List.replicate N_A false ++ List.replicate N_E true).length = N_A + N_E := by
    simp
  have hv' : v < N_A + N_E := by simpa [simToTwoDimParityGame, N_A, N_E] using hv
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  by_cases hlt : v < N_A
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
    simp [show ¬ (N_A ≤ v) by omega]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    simp [show N_A ≤ v by omega]

private theorem mem_adamEdges_iff (A B : ParityAutomaton) (hB : B.WellFormed) (e : TwoDimEdge) :
    let N₁ := B.numStates + 1
    let N₂ := A.numStates + 1
    let α := A.alphabetSize
    let N_A := N₁ * N₂
    e ∈ ((List.range N₁).flatMap fun p ↦
          (List.range N₂).flatMap fun q ↦
            (List.range α).flatMap fun a ↦
              let ts := B.trans.filter fun t ↦ decide (t.src = p) && decide (t.sym = a)
              if ts.isEmpty then
                [{ src := p * N₂ + q, dst := N_A + (B.numStates * N₂ + q) * α + a,
                   prio1 := 1, prio2 := 0 }]
              else
                ts.map fun t ↦
                  { src := p * N₂ + q, dst := N_A + (t.dst * N₂ + q) * α + a,
                    prio1 := t.prio, prio2 := 0 }) ↔
      ∃ p < N₁, ∃ q < N₂, ∃ a < α, ∃ sB : B.Step,
        sB.ValidFrom (natToOptState B.numStates p) a ∧
        e = { src := p * N₂ + q,
              dst := N_A + (optStateToNat B.numStates sB.dst * N₂ + q) * α + a,
              prio1 := sB.prio, prio2 := 0 } := by
  intro N₁ N₂ α N_A
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨p, hp, q, hq, a, ha, he⟩
    set ts := B.trans.filter fun t ↦ decide (t.src = p) && decide (t.sym = a)
    by_cases hemp : ts.isEmpty = true
    · simp only [hemp, ↓reduceIte, List.mem_singleton] at he
      refine ⟨p, hp, q, hq, a, ha, .sink, ?_, he⟩
      unfold natToOptState
      by_cases hplt : p < B.numStates
      · simp only [hplt, ↓reduceIte, ParityAutomaton.Step.validFrom_some_sink_iff]
        intro t ht ⟨hsrc, hsym⟩
        have hmem : t ∈ ts := List.mem_filter.mpr ⟨ht, by simp [hsrc, hsym]⟩
        rw [List.isEmpty_iff] at hemp
        simp [hemp] at hmem
      · simp [hplt]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.mem_map] at he
      obtain ⟨t, ht_ts, rfl⟩ := he
      obtain ⟨ht_mem, ht_pred⟩ := List.mem_filter.mp ht_ts
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_pred
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht_mem
      have hplt : p < B.numStates := ht_pred.1 ▸ (hB.2.2.2.2.1 _ ht_mem).1
      refine ⟨p, hp, q, hq, a, ha, .trans ⟨i, hi⟩, ?_, rfl⟩
      simp only [natToOptState, hplt, ↓reduceIte, ParityAutomaton.Step.validFrom_trans_iff]
      exact ⟨congrArg some ht_pred.1.symm, ht_pred.2⟩
  · rintro ⟨p, hp, q, hq, a, ha, sB, hval, rfl⟩
    refine ⟨p, hp, q, hq, a, ha, ?_⟩
    set ts := B.trans.filter fun t ↦ decide (t.src = p) && decide (t.sym = a)
    cases sB with
    | sink =>
      have hemp : ts.isEmpty = true := by
        rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
        intro t ht
        obtain ⟨ht_mem, ht_pred⟩ := List.mem_filter.mp ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_pred
        have hplt : p < B.numStates := ht_pred.1 ▸ (hB.2.2.2.2.1 _ ht_mem).1
        simp only [natToOptState, hplt, ↓reduceIte,
          ParityAutomaton.Step.validFrom_some_sink_iff] at hval
        exact hval t ht_mem ht_pred
      simp only [hemp, ↓reduceIte, List.mem_singleton]
      rfl
    | trans i =>
      have hplt : p < B.numStates := by
        unfold natToOptState at hval
        by_cases h : p < B.numStates
        · exact h
        · simp [h] at hval
      simp only [natToOptState, hplt, ↓reduceIte, ParityAutomaton.Step.validFrom_trans_iff] at hval
      have hsrc : (B.trans[i]).src = p := (Option.some.inj hval.1).symm
      have hsym : (B.trans[i]).sym = a := hval.2
      have hmem_ts : B.trans[i] ∈ ts :=
        List.mem_filter.mpr ⟨List.getElem_mem i.2, by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hsrc, hsym⟩⟩
      have hne : ts.isEmpty = false := by
        cases h : ts.isEmpty with
        | false => rfl
        | true => rw [List.isEmpty_iff] at h; simp [h] at hmem_ts
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_map]
      exact ⟨B.trans[i], hmem_ts, rfl⟩

private theorem mem_eveEdges_iff (A B : ParityAutomaton) (hA : A.WellFormed) (e : TwoDimEdge) :
    let N₁ := B.numStates + 1
    let N₂ := A.numStates + 1
    let α := A.alphabetSize
    let N_A := N₁ * N₂
    let pad1 := if decide (B.minPrio = 0) then 0 else 1
    e ∈ ((List.range N₁).flatMap fun p' ↦
          (List.range N₂).flatMap fun q ↦
            (List.range α).flatMap fun a ↦
              let ts := A.trans.filter fun t ↦ decide (t.src = q) && decide (t.sym = a)
              if ts.isEmpty then
                [{ src := N_A + (p' * N₂ + q) * α + a, dst := p' * N₂ + A.numStates,
                   prio1 := pad1, prio2 := 1 }]
              else
                ts.map fun t ↦
                  { src := N_A + (p' * N₂ + q) * α + a, dst := p' * N₂ + t.dst,
                    prio1 := pad1, prio2 := t.prio }) ↔
      ∃ p' < N₁, ∃ q < N₂, ∃ a < α, ∃ sA : A.Step,
        sA.ValidFrom (natToOptState A.numStates q) a ∧
        e = { src := N_A + (p' * N₂ + q) * α + a,
              dst := p' * N₂ + optStateToNat A.numStates sA.dst,
              prio1 := pad1, prio2 := sA.prio } := by
  intro N₁ N₂ α N_A pad1
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨p', hp', q, hq, a, ha, he⟩
    set ts := A.trans.filter fun t ↦ decide (t.src = q) && decide (t.sym = a)
    by_cases hemp : ts.isEmpty = true
    · simp only [hemp, ↓reduceIte, List.mem_singleton] at he
      refine ⟨p', hp', q, hq, a, ha, .sink, ?_, he⟩
      unfold natToOptState
      by_cases hqlt : q < A.numStates
      · simp only [hqlt, ↓reduceIte, ParityAutomaton.Step.validFrom_some_sink_iff]
        intro t ht ⟨hsrc, hsym⟩
        have hmem : t ∈ ts := List.mem_filter.mpr ⟨ht, by simp [hsrc, hsym]⟩
        rw [List.isEmpty_iff] at hemp
        simp [hemp] at hmem
      · simp [hqlt]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.mem_map] at he
      obtain ⟨t, ht_ts, rfl⟩ := he
      obtain ⟨ht_mem, ht_pred⟩ := List.mem_filter.mp ht_ts
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_pred
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht_mem
      have hqlt : q < A.numStates := ht_pred.1 ▸ (hA.2.2.2.2.1 _ ht_mem).1
      refine ⟨p', hp', q, hq, a, ha, .trans ⟨i, hi⟩, ?_, rfl⟩
      simp only [natToOptState, hqlt, ↓reduceIte, ParityAutomaton.Step.validFrom_trans_iff]
      exact ⟨congrArg some ht_pred.1.symm, ht_pred.2⟩
  · rintro ⟨p', hp', q, hq, a, ha, sA, hval, rfl⟩
    refine ⟨p', hp', q, hq, a, ha, ?_⟩
    set ts := A.trans.filter fun t ↦ decide (t.src = q) && decide (t.sym = a)
    cases sA with
    | sink =>
      have hemp : ts.isEmpty = true := by
        rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
        intro t ht
        obtain ⟨ht_mem, ht_pred⟩ := List.mem_filter.mp ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_pred
        have hqlt : q < A.numStates := ht_pred.1 ▸ (hA.2.2.2.2.1 _ ht_mem).1
        simp only [natToOptState, hqlt, ↓reduceIte,
          ParityAutomaton.Step.validFrom_some_sink_iff] at hval
        exact hval t ht_mem ht_pred
      simp only [hemp, ↓reduceIte, List.mem_singleton]
      rfl
    | trans i =>
      have hqlt : q < A.numStates := by
        unfold natToOptState at hval
        by_cases h : q < A.numStates
        · exact h
        · simp [h] at hval
      simp only [natToOptState, hqlt, ↓reduceIte, ParityAutomaton.Step.validFrom_trans_iff] at hval
      have hsrc : (A.trans[i]).src = q := (Option.some.inj hval.1).symm
      have hsym : (A.trans[i]).sym = a := hval.2
      have hmem_ts : A.trans[i] ∈ ts :=
        List.mem_filter.mpr ⟨List.getElem_mem i.2, by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hsrc, hsym⟩⟩
      have hne : ts.isEmpty = false := by
        cases h : ts.isEmpty with
        | false => rfl
        | true => rw [List.isEmpty_iff] at h; simp [h] at hmem_ts
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_map]
      exact ⟨A.trans[i], hmem_ts, rfl⟩

/-- `simToTwoDimParityGame A B` is well-formed whenever `A` and `B` are well-formed parity
automata. -/
theorem simToTwoDimParityGame_wellFormed {A B : ParityAutomaton}
    (hA : A.WellFormed) (hB : B.WellFormed) :
    (simToTwoDimParityGame A B).WellFormed := by
  set N₁ := B.numStates + 1
  set N₂ := A.numStates + 1
  set α := A.alphabetSize
  set N_A := N₁ * N₂
  have hlen : (simToTwoDimParityGame A B).owner.length = N_A + N_A * α := by
    simp [simToTwoDimParityGame, N_A, N₁, N₂, α]
  have hinit_lt : B.init * N₂ + A.init < N_A := adamV_lt (by have := hB.2.2.1; omega)
    (by have := hA.2.2.1; omega)
  have hinit_lt_len : B.init * N₂ + A.init < (simToTwoDimParityGame A B).owner.length := by
    rw [hlen]; omega
  refine ⟨hinit_lt_len, ?_, ?_, ?_⟩
  · change (simToTwoDimParityGame A B).owner.getD (B.init * N₂ + A.init) true = false
    rw [owner_getD_sim A B hinit_lt_len true]
    change decide (N_A ≤ B.init * N₂ + A.init) = false
    simp [show ¬ (N_A ≤ B.init * N₂ + A.init) by omega]
  · intro e he
    rcases List.mem_append.mp he with hAd | hEv
    · obtain ⟨p, hp, q, hq, a, ha, sB, _, rfl⟩ := (mem_adamEdges_iff A B hB e).mp hAd
      have hdstB : optStateToNat B.numStates sB.dst < N₁ := by
        cases sB with
        | sink => simp [N₁]
        | trans i =>
          have hlt := (hB.2.2.2.2.1 (B.trans[i]) (List.getElem_mem i.2)).2.2.1
          simp only [ParityAutomaton.Step.dst_trans, optStateToNat_some, N₁]; omega
      have hsrc_lt : p * N₂ + q < N_A := adamV_lt hp hq
      have hsrc_len : p * N₂ + q < (simToTwoDimParityGame A B).owner.length := by
        rw [hlen]; omega
      have hdst_len : N_A + (optStateToNat B.numStates sB.dst * N₂ + q) * α + a <
          (simToTwoDimParityGame A B).owner.length := by
        rw [hlen]; exact eveV_lt hdstB hq ha
      refine ⟨hsrc_len, hdst_len, ?_, ?_, ?_⟩
      · dsimp only
        rw [owner_getD_sim A B hsrc_len false, owner_getD_sim A B hdst_len false]
        change decide (N_A ≤ p * N₂ + q) ≠
          decide (N_A ≤ N_A + (optStateToNat B.numStates sB.dst * N₂ + q) * α + a)
        simp [show ¬ (N_A ≤ p * N₂ + q) by omega,
          show N_A ≤ N_A + (optStateToNat B.numStates sB.dst * N₂ + q) * α + a by omega]
      · dsimp only
        rw [simToTwoDimParityGame_maxPrio1]
        cases sB with
        | sink => simp
        | trans i =>
          have := (hB.2.2.2.2.1 (B.trans[i]) (List.getElem_mem i.2)).2.2.2.2
          exact le_max_of_le_left this
      · dsimp only; exact Nat.zero_le _
    · obtain ⟨p', hp', q, hq, a, ha, sA, _, rfl⟩ := (mem_eveEdges_iff A B hA e).mp hEv
      have hdstA : optStateToNat A.numStates sA.dst < N₂ := by
        cases sA with
        | sink => simp [N₂]
        | trans i =>
          have hlt := (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
          simp only [ParityAutomaton.Step.dst_trans, optStateToNat_some, N₂]; omega
      have hsrc_len : N_A + (p' * N₂ + q) * α + a < (simToTwoDimParityGame A B).owner.length := by
        rw [hlen]; exact eveV_lt hp' hq ha
      have hdst_lt : p' * N₂ + optStateToNat A.numStates sA.dst < N_A := adamV_lt hp' hdstA
      have hdst_len : p' * N₂ + optStateToNat A.numStates sA.dst <
          (simToTwoDimParityGame A B).owner.length := by
        rw [hlen]; omega
      refine ⟨hsrc_len, hdst_len, ?_, ?_, ?_⟩
      · dsimp only
        rw [owner_getD_sim A B hsrc_len false, owner_getD_sim A B hdst_len false]
        change decide (N_A ≤ N_A + (p' * N₂ + q) * α + a) ≠
          decide (N_A ≤ p' * N₂ + optStateToNat A.numStates sA.dst)
        simp only [show ¬ (N_A ≤ p' * N₂ + optStateToNat A.numStates sA.dst) by omega,
          decide_false, ne_eq, decide_eq_false_iff_not, not_not]
        omega
      · dsimp only
        rw [simToTwoDimParityGame_maxPrio1]
        by_cases h0 : B.minPrio = 0
        · simp [h0]
        · simp [h0]
      · dsimp only
        rw [simToTwoDimParityGame_maxPrio2]
        cases sA with
        | sink => simp
        | trans i =>
          have := (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.2.2
          exact le_max_of_le_left this
  · intro v hv
    rw [hlen] at hv
    by_cases hlt : v < N_A
    · let p := v / N₂
      let q := v % N₂
      have hp : p < N₁ := Nat.div_lt_of_lt_mul (by change v < N₁ * N₂ at hlt; linarith)
      have hq : q < N₂ := Nat.mod_lt v (by omega)
      have hv_eq : p * N₂ + q = v := by
        dsimp only [p, q]; rw [Nat.mul_comm]; exact Nat.div_add_mod v N₂
      obtain ⟨sB, hsB⟩ := ParityAutomaton.Step.exists_validFrom B (natToOptState B.numStates p) 0
      refine ⟨_, List.mem_append_left _ ((mem_adamEdges_iff A B hB _).mpr
        ⟨p, hp, q, hq, 0, hA.2.1, sB, hsB, rfl⟩), hv_eq⟩
    · let u := v - N_A
      have hu : u < N_A * α := by omega
      let a := u % α
      let pq := u / α
      have ha : a < α := Nat.mod_lt u hA.2.1
      have hpq : pq < N_A := Nat.div_lt_of_lt_mul (by linarith)
      let p' := pq / N₂
      let q := pq % N₂
      have hp' : p' < N₁ := Nat.div_lt_of_lt_mul (by change pq < N₁ * N₂ at hpq; linarith)
      have hq : q < N₂ := Nat.mod_lt pq (by omega)
      have hv_eq : N_A + (p' * N₂ + q) * α + a = v := by
        have h1 : p' * N₂ + q = pq := by
          dsimp only [p', q]; rw [Nat.mul_comm]; exact Nat.div_add_mod pq N₂
        have h2 : pq * α + a = u := by
          dsimp only [pq, a]; rw [Nat.mul_comm]; exact Nat.div_add_mod u α
        rw [h1, Nat.add_assoc, h2]; omega
      obtain ⟨sA, hsA⟩ := ParityAutomaton.Step.exists_validFrom A (natToOptState A.numStates q) a
      refine ⟨_, List.mem_append_right _ ((mem_eveEdges_iff A B hA _).mpr
        ⟨p', hp', q, hq, a, ha, sA, hsA, rfl⟩), hv_eq⟩

/-- When `B` is a well-formed Büchi automaton with `1 ≤ B.minPrio`, every edge of
`simToTwoDimParityGame A B` has `prio1 ∈ {1, 2}`. -/
theorem simToTwoDimParityGame_buchi_prio1 {A B : ParityAutomaton}
    (hA : A.WellFormed) (hB : B.WellFormed) (hBuchi : B.IsBuchi) (hmin : 1 ≤ B.minPrio) :
    ∀ e ∈ (simToTwoDimParityGame A B).edges, e.prio1 = 1 ∨ e.prio1 = 2 := by
  intro e he
  rcases List.mem_append.mp he with hAd | hEv
  · obtain ⟨_, _, _, _, _, _, sB, _, rfl⟩ := (mem_adamEdges_iff A B hB e).mp hAd
    cases sB with
    | sink => exact Or.inl rfl
    | trans i => exact hBuchi (B.trans[i]) (List.getElem_mem i.2)
  · obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := (mem_eveEdges_iff A B hA e).mp hEv
    dsimp only
    simp [show B.minPrio ≠ 0 by omega]

/-! ### Exact Step-to-Edge Equivalence for `Sim(A, B)` -/

private theorem step_trans_unique {A : ParityAutomaton} (hA : A.WellFormed)
    {i j : Fin A.trans.length}
    (hs : (A.trans[i]).src = (A.trans[j]).src)
    (ha : (A.trans[i]).sym = (A.trans[j]).sym)
    (hd : (A.trans[i]).dst = (A.trans[j]).dst) : i = j := by
  have hnodup := hA.2.2.2.2.2
  have hlen : (A.trans.map fun t ↦ (t.src, t.sym, t.dst)).length = A.trans.length :=
    List.length_map _
  have heq : (A.trans.map fun t ↦ (t.src, t.sym, t.dst))[i.1]'(by rw [hlen]; exact i.2) =
      (A.trans.map fun t ↦ (t.src, t.sym, t.dst))[j.1]'(by rw [hlen]; exact j.2) := by
    simp only [List.getElem_map, Prod.mk.injEq]
    exact ⟨hs, ha, hd⟩
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)

private theorem step_unique_of_validFrom_dst {A : ParityAutomaton} (hA : A.WellFormed)
    {q : Option ℕ} {a : ℕ} {s₁ s₂ : A.Step}
    (h1 : s₁.ValidFrom q a) (h2 : s₂.ValidFrom q a)
    (hd : optStateToNat A.numStates s₁.dst = optStateToNat A.numStates s₂.dst) :
    s₁ = s₂ := by
  cases s₁ with
  | sink =>
    cases s₂ with
    | sink => rfl
    | trans j =>
      exfalso
      have hlt := (hA.2.2.2.2.1 (A.trans[j]) (List.getElem_mem j.2)).2.2.1
      simp only [ParityAutomaton.Step.dst_sink, ParityAutomaton.Step.dst_trans,
        optStateToNat_none, optStateToNat_some] at hd
      omega
  | trans i =>
    cases s₂ with
    | sink =>
      exfalso
      have hlt := (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
      simp only [ParityAutomaton.Step.dst_sink, ParityAutomaton.Step.dst_trans,
        optStateToNat_none, optStateToNat_some] at hd
      omega
    | trans j =>
      simp only [ParityAutomaton.Step.dst_trans, optStateToNat_some] at hd
      have hsrc : (A.trans[i]).src = (A.trans[j]).src :=
        Option.some.inj (h1.1.symm.trans h2.1)
      have hsym : (A.trans[i]).sym = (A.trans[j]).sym := h1.2.trans h2.2.symm
      exact congrArg ParityAutomaton.Step.trans (step_trans_unique hA hsrc hsym hd)

private theorem pad1_le_step_prio {B : ParityAutomaton} (hB : B.WellFormed) (sB : B.Step) :
    (if decide (B.minPrio = 0) then 0 else 1) ≤ sB.prio := by
  by_cases h0 : B.minPrio = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases sB with
    | sink => exact le_rfl
    | trans i =>
      have hle := (hB.2.2.2.2.1 (B.trans[i]) (List.getElem_mem i.2)).2.2.2.1
      change 1 ≤ (B.trans[i]).prio
      omega

private theorem satisfiesParity_interleave {p q : ℕ → ℕ} {d c₀ : ℕ}
    (hp : ∀ n, p n ≤ d) (hc₀ : ∀ n, c₀ ≤ p n) (hc₀d : c₀ ≤ d)
    (hmatch : (∀ n, q (2 * n) = p n ∧ q (2 * n + 1) = c₀) ∨
      (∀ n, q (2 * n) = c₀ ∧ q (2 * n + 1) = p n)) :
    SatisfiesParity q ↔ SatisfiesParity p := by
  have hq : ∀ k, q k ≤ d := fun k ↦ by
    rcases hmatch with h | h
    · by_cases hev : k % 2 = 0
      · rw [show k = 2 * (k / 2) by omega, (h (k / 2)).1]; exact hp _
      · rw [show k = 2 * (k / 2) + 1 by omega, (h (k / 2)).2]; exact hc₀d
    · by_cases hev : k % 2 = 0
      · rw [show k = 2 * (k / 2) by omega, (h (k / 2)).1]; exact hc₀d
      · rw [show k = 2 * (k / 2) + 1 by omega, (h (k / 2)).2]; exact hp _
  refine satisfiesParity_of_infOcc_pad hp hq hc₀ ?_ ?_
  · intro m hmf
    rw [frequently_atTop] at hmf ⊢
    intro K
    obtain ⟨n, hn, hpn⟩ := hmf K
    rcases hmatch with h | h
    · exact ⟨2 * n, by omega, by rw [(h n).1]; exact hpn⟩
    · exact ⟨2 * n + 1, by omega, by rw [(h n).2]; exact hpn⟩
  · intro m hmf
    by_cases hm : m = c₀
    · exact Or.inr hm
    · left
      rw [frequently_atTop] at hmf ⊢
      intro K
      obtain ⟨k, hk, hqk⟩ := hmf (2 * K + 1)
      rcases hmatch with h | h
      · by_cases hev : k % 2 = 0
        · refine ⟨k / 2, by omega, ?_⟩
          have h1 := (h (k / 2)).1
          rw [show 2 * (k / 2) = k by omega] at h1
          omega
        · exfalso
          have h1 := (h (k / 2)).2
          rw [show 2 * (k / 2) + 1 = k by omega] at h1
          omega
      · by_cases hev : k % 2 = 0
        · exfalso
          have h1 := (h (k / 2)).1
          rw [show 2 * (k / 2) = k by omega] at h1
          omega
        · refine ⟨k / 2, by omega, ?_⟩
          have h1 := (h (k / 2)).2
          rw [show 2 * (k / 2) + 1 = k by omega] at h1
          omega

private theorem getElem_fin_congr_sim {α : Type*} {l : List α} {i j : Fin l.length} (h : i = j) :
    l[i] = l[j] := by subst h; rfl

private theorem simGame_eveWins_mp {A B : ParityAutomaton} {G : TwoDimParityGame}
    (hA : A.WellFormed) (hB : B.WellFormed) (hα : A.alphabetSize = B.alphabetSize)
    (hwf : G.WellFormed)
    (hlen : G.owner.length = (B.numStates + 1) * (A.numStates + 1) +
      (B.numStates + 1) * (A.numStates + 1) * A.alphabetSize)
    (hinit : G.init = B.init * (A.numStates + 1) + A.init)
    (hown : ∀ v < G.owner.length, ∀ d,
      G.owner.getD v d = decide ((B.numStates + 1) * (A.numStates + 1) ≤ v))
    (hmem_eve : ∀ e ∈ G.edges, (B.numStates + 1) * (A.numStates + 1) ≤ e.src →
      ∃ p' < B.numStates + 1, ∃ q < A.numStates + 1, ∃ a < A.alphabetSize, ∃ sA : A.Step,
        sA.ValidFrom (natToOptState A.numStates q) a ∧
        e = { src := (B.numStates + 1) * (A.numStates + 1) +
                (p' * (A.numStates + 1) + q) * A.alphabetSize + a,
              dst := p' * (A.numStates + 1) + optStateToNat A.numStates sA.dst,
              prio1 := if decide (B.minPrio = 0) then 0 else 1, prio2 := sA.prio })
    (hex_adam_idx : ∀ p < B.numStates + 1, ∀ q < A.numStates + 1, ∀ a < A.alphabetSize,
      ∀ sB : B.Step, sB.ValidFrom (natToOptState B.numStates p) a →
      ∃ idx : Fin G.edges.length,
        G.edges[idx] = { src := p * (A.numStates + 1) + q,
                         dst := (B.numStates + 1) * (A.numStates + 1) +
                           (optStateToNat B.numStates sB.dst * (A.numStates + 1) + q) *
                             A.alphabetSize + a,
                         prio1 := sB.prio, prio2 := 0 })
    (heve : G.EveWins) : Simulates A B := by
  classical
  set N₁ := B.numStates + 1
  set N₂ := A.numStates + 1
  set α := A.alphabetSize
  set N_A := N₁ * N₂
  set pad1 := if decide (B.minPrio = 0) then 0 else 1
  have hdstB_lt : ∀ sB : B.Step, optStateToNat B.numStates sB.dst < N₁ := fun sB ↦ by
    cases sB with
    | sink => simp [N₁]
    | trans i =>
      have hlt := (hB.2.2.2.2.1 (B.trans[i]) (List.getElem_mem i.2)).2.2.1
      simp only [ParityAutomaton.Step.dst_trans, optStateToNat_some, N₁]; omega
  have hstepB_bdd : ∀ sB : B.Step, sB.prio ≤ max B.maxPrio 1 := fun sB ↦ by
    cases sB with
    | sink => simp
    | trans i => exact le_max_of_le_left (hB.2.2.2.2.1 (B.trans[i]) (List.getElem_mem i.2)).2.2.2.2
  have hstepA_bdd : ∀ sA : A.Step, sA.prio ≤ max A.maxPrio 1 := fun sA ↦ by
    cases sA with
    | sink => simp
    | trans i => exact le_max_of_le_left (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.2.2
  have hpad1_le_max : pad1 ≤ max B.maxPrio 1 := by
    dsimp only [pad1]; split_ifs <;> omega
  obtain ⟨σG, hσGv, hσGw⟩ := (G.eveWins_iff_exists_positional hwf).mp heve
  have hex_step : ∀ (p' q a : ℕ), p' < N₁ → q < N₂ → a < α →
      ∃ sA : A.Step, sA.ValidFrom (natToOptState A.numStates q) a ∧
        G.edges[σG (N_A + (p' * N₂ + q) * α + a)] =
          { src := N_A + (p' * N₂ + q) * α + a,
            dst := p' * N₂ + optStateToNat A.numStates sA.dst,
            prio1 := pad1, prio2 := sA.prio } := by
    intro p' q a hp' hq ha
    set v := N_A + (p' * N₂ + q) * α + a
    have hv_lt : v < G.owner.length := by rw [hlen]; exact eveV_lt hp' hq ha
    have hvo : G.owner.getD v false = true := by
      rw [hown v hv_lt false, decide_eq_true_eq]; omega
    have hsrc : (G.edges[σG v]).src = v := hσGv v hv_lt hvo
    obtain ⟨p'', hp'', q'', hq'', a'', ha'', sA, hval, heq⟩ :=
      hmem_eve (G.edges[σG v]) (List.getElem_mem (σG v).2) (by omega)
    have hsrc' : N_A + (p'' * N₂ + q'') * α + a'' = N_A + (p' * N₂ + q) * α + a := by
      rw [heq] at hsrc; exact hsrc
    obtain ⟨rfl, rfl, rfl⟩ := eveV_inj hq'' hq ha'' ha hsrc'
    exact ⟨sA, hval, heq⟩
  let σ : SimStrategy A B := fun hist a sB ↦
    let p' := optStateToNat B.numStates sB.dst
    let q := optStateToNat A.numStates (A.stepsState (hist.map fun r ↦ r.2.2))
    if h : p' < N₁ ∧ q < N₂ ∧ a.1 < α then
      (hex_step p' q a.1 h.1 h.2.1 h.2.2).choose
    else .sink
  refine ⟨hα, σ, ?_, ?_⟩
  · intro hist a sB _
    set p' := optStateToNat B.numStates sB.dst
    set qOpt := A.stepsState (hist.map fun r ↦ r.2.2)
    set q := optStateToNat A.numStates qOpt
    have hp' : p' < N₁ := hdstB_lt sB
    have hqOpt_bdd : ∀ k, qOpt = some k → k < A.numStates := by
      intro k hk
      cases hlast : (hist.map fun r ↦ r.2.2).getLast? with
      | none =>
        rw [show qOpt = some A.init from ParityAutomaton.stepsState_of_getLast?_eq_none hlast] at hk
        exact (Option.some.inj hk) ▸ hA.2.2.1
      | some s =>
        rw [show qOpt = s.dst from ParityAutomaton.stepsState_of_getLast?_eq_some hlast] at hk
        cases s with
        | sink => simp at hk
        | trans i =>
          exact (Option.some.inj hk) ▸ (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
    have hq : q < N₂ := Nat.lt_succ_of_le (optStateToNat_le hqOpt_bdd)
    have ha : a.1 < α := by have := a.2; omega
    have hcond : p' < N₁ ∧ q < N₂ ∧ a.1 < α := ⟨hp', hq, ha⟩
    have hval : (hex_step p' q a.1 hp' hq ha).choose.ValidFrom qOpt a.1 :=
      (natToOptState_optStateToNat hqOpt_bdd) ▸ (hex_step p' q a.1 hp' hq ha).choose_spec.1
    simpa only [σ, p', q, qOpt, dite_eq_left hcond] using hval
  · intro w ρB ρA hplay hfol hparB
    let stateB : ℕ → Option ℕ := fun n ↦ match n with | 0 => some B.init | k + 1 => (ρB k).dst
    let stateA : ℕ → Option ℕ := fun n ↦ match n with | 0 => some A.init | k + 1 => (ρA k).dst
    have hstateB_bdd : ∀ n k, stateB n = some k → k < B.numStates := fun n k hk ↦ by
      cases n with
      | zero => exact (Option.some.inj hk) ▸ hB.2.2.1
      | succ n =>
        cases h : ρB n with
        | sink => simp [stateB, h] at hk
        | trans i =>
          simp only [stateB, h, ParityAutomaton.Step.dst_trans, Option.some.injEq] at hk
          exact hk ▸ (hB.2.2.2.2.1 (B.trans[i]) (List.getElem_mem i.2)).2.2.1
    have hstateA_bdd : ∀ n k, stateA n = some k → k < A.numStates := fun n k hk ↦ by
      cases n with
      | zero => exact (Option.some.inj hk) ▸ hA.2.2.1
      | succ n =>
        cases h : ρA n with
        | sink => simp [stateA, h] at hk
        | trans i =>
          simp only [stateA, h, ParityAutomaton.Step.dst_trans, Option.some.injEq] at hk
          exact hk ▸ (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
    have hstepsA : ∀ n,
        A.stepsState ((List.ofFn fun i : Fin n ↦ (w i.1, ρB i.1, ρA i.1)).map fun r ↦ r.2.2) =
          stateA n := fun n ↦ by
      cases n with
      | zero => rfl
      | succ n =>
        rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
          ParityAutomaton.stepsState_append_singleton]
        rfl
    have hvalB : ∀ n, (ρB n).ValidFrom (natToOptState B.numStates
        (optStateToNat B.numStates (stateB n))) (w n).1 := fun n ↦ by
      rw [natToOptState_optStateToNat (hstateB_bdd n)]
      cases n with
      | zero => exact hplay.1.1
      | succ n => exact hplay.1.2 n
    let pOf : ℕ → ℕ := fun n ↦ optStateToNat B.numStates (stateB n)
    let qOf : ℕ → ℕ := fun n ↦ optStateToNat A.numStates (stateA n)
    have hpOf_lt : ∀ n, pOf n < N₁ := fun n ↦
      Nat.lt_succ_of_le (optStateToNat_le (hstateB_bdd n))
    have hqOf_lt : ∀ n, qOf n < N₂ := fun n ↦
      Nat.lt_succ_of_le (optStateToNat_le (hstateA_bdd n))
    have hw_lt : ∀ n, (w n).1 < α := fun n ↦ by have := (w n).2; omega
    let ρ : ℕ → Fin G.edges.length := fun k ↦
      if k % 2 = 0 then
        let n := k / 2
        (hex_adam_idx (pOf n) (hpOf_lt n) (qOf n) (hqOf_lt n) (w n).1 (hw_lt n)
          (ρB n) (hvalB n)).choose
      else
        let n := k / 2
        σG (N_A + (pOf (n + 1) * N₂ + qOf n) * α + (w n).1)
    have hρ_ev : ∀ n, G.edges[ρ (2 * n)] =
        { src := pOf n * N₂ + qOf n,
          dst := N_A + (pOf (n + 1) * N₂ + qOf n) * α + (w n).1,
          prio1 := (ρB n).prio, prio2 := 0 } := fun n ↦ by
      have hspec := (hex_adam_idx (pOf n) (hpOf_lt n) (qOf n) (hqOf_lt n) (w n).1
        (hw_lt n) (ρB n) (hvalB n)).choose_spec
      have hdef : ρ (2 * n) = (hex_adam_idx (pOf n) (hpOf_lt n) (qOf n) (hqOf_lt n) (w n).1
          (hw_lt n) (ρB n) (hvalB n)).choose := by
        simp [ρ]
      rw [getElem_fin_congr_sim hdef, hspec]
    have hρ_odd_eq : ∀ n, ρ (2 * n + 1) =
        σG (N_A + (pOf (n + 1) * N₂ + qOf n) * α + (w n).1) := fun n ↦ by
      have h2 : (2 * n + 1) / 2 = n := by omega
      simp [ρ, h2]
    have hρ_odd : ∀ n, G.edges[ρ (2 * n + 1)] =
        { src := N_A + (pOf (n + 1) * N₂ + qOf n) * α + (w n).1,
          dst := pOf (n + 1) * N₂ + qOf (n + 1),
          prio1 := pad1, prio2 := (ρA n).prio } := fun n ↦ by
      have hcond : pOf (n + 1) < N₁ ∧ qOf n < N₂ ∧ (w n).1 < α :=
        ⟨hpOf_lt (n + 1), hqOf_lt n, hw_lt n⟩
      have hρAn : ρA n = (hex_step (pOf (n + 1)) (qOf n) (w n).1
          (hpOf_lt (n + 1)) (hqOf_lt n) (hw_lt n)).choose := by
        have hf := hfol n
        simp only [σ, hstepsA n] at hf
        simpa only [pOf, qOf, stateB, dite_eq_left hcond] using hf
      have hspec := (hex_step (pOf (n + 1)) (qOf n) (w n).1
          (hpOf_lt (n + 1)) (hqOf_lt n) (hw_lt n)).choose_spec.2
      rw [getElem_fin_congr_sim (hρ_odd_eq n), hspec, ← hρAn]
    have hGplay : G.IsPlay ρ := by
      refine ⟨by rw [hρ_ev 0, hinit]; rfl, fun k ↦ ?_⟩
      by_cases hev : k % 2 = 0
      · have hk : k = 2 * (k / 2) := by omega
        rw [getElem_fin_congr_sim (congrArg ρ (show k + 1 = 2 * (k / 2) + 1 by omega)),
          getElem_fin_congr_sim (congrArg ρ hk), hρ_odd (k / 2), hρ_ev (k / 2)]
      · have hk : k = 2 * (k / 2) + 1 := by omega
        rw [getElem_fin_congr_sim (congrArg ρ (show k + 1 = 2 * (k / 2 + 1) by omega)),
          getElem_fin_congr_sim (congrArg ρ hk), hρ_ev (k / 2 + 1), hρ_odd (k / 2)]
    have hGfol : ∀ k, G.owner.getD (G.edges[ρ k]).src false = true →
        ρ k = σG (G.edges[ρ k]).src := by
      intro k ho
      by_cases hev : k % 2 = 0
      · exfalso
        have hk : k = 2 * (k / 2) := by omega
        rw [getElem_fin_congr_sim (congrArg ρ hk), hρ_ev (k / 2)] at ho
        dsimp only at ho
        have hlt := adamV_lt (hpOf_lt (k / 2)) (hqOf_lt (k / 2))
        have hlen_lt : pOf (k / 2) * N₂ + qOf (k / 2) < G.owner.length := by rw [hlen]; omega
        rw [hown _ hlen_lt false, decide_eq_true_eq] at ho
        omega
      · have hk : k = 2 * (k / 2) + 1 := by omega
        rw [getElem_fin_congr_sim (congrArg ρ hk), hρ_odd (k / 2)]
        exact (congrArg ρ hk).trans (hρ_odd_eq (k / 2))
    have hsat1 : SatisfiesParity fun k ↦ (G.edges[ρ k]).prio1 := by
      refine (satisfiesParity_interleave (p := fun n ↦ (ρB n).prio) (d := max B.maxPrio 1)
        (c₀ := pad1) (fun n ↦ hstepB_bdd (ρB n)) (fun n ↦ pad1_le_step_prio hB (ρB n))
        hpad1_le_max (Or.inl fun n ↦ ⟨by rw [hρ_ev n], by rw [hρ_odd n]⟩)).mpr hparB
    have hsat2 := hσGw ρ hGplay hGfol hsat1
    exact (satisfiesParity_interleave (p := fun n ↦ (ρA n).prio) (d := max A.maxPrio 1)
      (c₀ := 0) (fun n ↦ hstepA_bdd (ρA n)) (fun _ ↦ Nat.zero_le _) (Nat.zero_le _)
      (Or.inr fun n ↦ ⟨by rw [hρ_ev n], by rw [hρ_odd n]⟩)).mp hsat2

private def simDecodeRounds {A B : ParityAutomaton} {G : TwoDimParityGame}
    (decAdam : TwoDimEdge → Fin B.alphabetSize × B.Step)
    (decEve : TwoDimEdge → A.Step) (h : List (Fin G.edges.length)) :
    List (Fin B.alphabetSize × B.Step × A.Step) :=
  List.ofFn fun i : Fin (h.length / 2) ↦
    let rA := decAdam (G.edges[h[2 * i.1]'(by omega)])
    let sE := decEve (G.edges[h[2 * i.1 + 1]'(by omega)])
    (rA.1, rA.2, sE)

private theorem simGame_hist_inv {A B : ParityAutomaton} {G : TwoDimParityGame}
    (hA : A.WellFormed) (hB : B.WellFormed) (hα : A.alphabetSize = B.alphabetSize)
    (hinit : G.init = B.init * (A.numStates + 1) + A.init)
    (decAdam : TwoDimEdge → Fin B.alphabetSize × B.Step)
    (decEve : TwoDimEdge → A.Step)
    (hdecAdam_spec : ∀ e ∈ G.edges, e.src < (B.numStates + 1) * (A.numStates + 1) →
      let r := decAdam e
      ∃ p < B.numStates + 1, ∃ q < A.numStates + 1,
        r.2.ValidFrom (natToOptState B.numStates p) r.1.1 ∧
        e = { src := p * (A.numStates + 1) + q,
              dst := (B.numStates + 1) * (A.numStates + 1) +
                (optStateToNat B.numStates r.2.dst * (A.numStates + 1) + q) * A.alphabetSize +
                  r.1.1,
              prio1 := r.2.prio, prio2 := 0 })
    (hdecEve_spec : ∀ e ∈ G.edges, (B.numStates + 1) * (A.numStates + 1) ≤ e.src →
      ∃ p' < B.numStates + 1, ∃ q < A.numStates + 1, ∃ a < A.alphabetSize,
        (decEve e).ValidFrom (natToOptState A.numStates q) a ∧
        e = { src := (B.numStates + 1) * (A.numStates + 1) +
                (p' * (A.numStates + 1) + q) * A.alphabetSize + a,
              dst := p' * (A.numStates + 1) + optStateToNat A.numStates (decEve e).dst,
              prio1 := if decide (B.minPrio = 0) then 0 else 1, prio2 := (decEve e).prio })
    (h : List (Fin G.edges.length)) (hh : G.IsHistory h) :
    let N₂ := A.numStates + 1
    let α := A.alphabetSize
    let N_A := (B.numStates + 1) * N₂
    (∀ k (hk : k < h.length),
      (k % 2 = 0 → (G.edges[h[k]]).src < N_A ∧ N_A ≤ (G.edges[h[k]]).dst) ∧
      (k % 2 = 1 → N_A ≤ (G.edges[h[k]]).src ∧ (G.edges[h[k]]).dst < N_A)) ∧
    (∀ (hodd : h.length % 2 = 1),
      let hist := simDecodeRounds decAdam decEve h
      let lastIdx := h[h.length - 1]'(by omega)
      let r := decAdam (G.edges[lastIdx])
      r.2.ValidFrom (B.stepsState (hist.map fun x ↦ x.2.1)) r.1.1 ∧
      G.lastVertex h =
        N_A + (optStateToNat B.numStates r.2.dst * N₂ +
          optStateToNat A.numStates (A.stepsState (hist.map fun x ↦ x.2.2))) * α + r.1.1 ∧
      optStateToNat A.numStates (A.stepsState (hist.map fun x ↦ x.2.2)) < N₂) := by
  set N₁ := B.numStates + 1
  set N₂ := A.numStates + 1
  set α := A.alphabetSize
  set N_A := N₁ * N₂
  have hdstA_lt : ∀ sA : A.Step, optStateToNat A.numStates sA.dst < N₂ := fun sA ↦ by
    cases sA with
    | sink => simp [N₂]
    | trans i =>
      have hlt := (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
      simp only [ParityAutomaton.Step.dst_trans, optStateToNat_some, N₂]; omega
  have halt : ∀ k (hk : k < h.length),
      (k % 2 = 0 → (G.edges[h[k]]).src < N_A ∧ N_A ≤ (G.edges[h[k]]).dst) ∧
      (k % 2 = 1 → N_A ≤ (G.edges[h[k]]).src ∧ (G.edges[h[k]]).dst < N_A) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (G.edges[h[0]'hk]).src = B.init * N₂ + A.init := (hh 0 hk).trans hinit
      have hsrc_lt : (G.edges[h[0]'hk]).src < N_A :=
        h0 ▸ adamV_lt (by have := hB.2.2.1; omega) (by have := hA.2.2.1; omega)
      obtain ⟨_, _, _, _, _, heq⟩ :=
        hdecAdam_spec (G.edges[h[0]'hk]) (List.getElem_mem (h[0]'hk).2) hsrc_lt
      refine ⟨fun _ ↦ ⟨hsrc_lt, by rw [heq]; dsimp only; omega⟩, fun h1 ↦ by omega⟩
    | succ k ih =>
      intro hk
      have hlink : (G.edges[h[k + 1]'hk]).src = (G.edges[h[k]'(by omega)]).dst := hh (k + 1) hk
      have ihk := ih (by omega)
      by_cases hev : k % 2 = 0
      · have hge : N_A ≤ (G.edges[h[k + 1]'hk]).src := hlink ▸ (ihk.1 hev).2
        obtain ⟨p', hp', _, _, _, _, _, heq⟩ :=
          hdecEve_spec (G.edges[h[k + 1]'hk]) (List.getElem_mem (h[k + 1]'hk).2) hge
        refine ⟨fun h0 ↦ by omega, fun _ ↦ ⟨hge, ?_⟩⟩
        rw [heq]; exact adamV_lt hp' (hdstA_lt _)
      · have hlt : (G.edges[h[k + 1]'hk]).src < N_A := hlink ▸ (ihk.2 (by omega)).2
        obtain ⟨_, _, _, _, _, heq⟩ :=
          hdecAdam_spec (G.edges[h[k + 1]'hk]) (List.getElem_mem (h[k + 1]'hk).2) hlt
        refine ⟨fun _ ↦ ⟨hlt, by rw [heq]; dsimp only; omega⟩, fun h1 ↦ by omega⟩
  refine ⟨halt, fun hodd ↦ ?_⟩
  set k := h.length / 2
  have hlen_eq : h.length = 2 * k + 1 := by omega
  have hstepB_bdd_opt : ∀ (s : B.Step) x, s.dst = some x → x < B.numStates := by
    intro s x hx
    cases s with
    | sink => simp at hx
    | trans idx =>
      exact (Option.some.inj hx) ▸ (hB.2.2.2.2.1 (B.trans[idx]) (List.getElem_mem idx.2)).2.2.1
  have hstepA_bdd_opt : ∀ (s : A.Step) x, s.dst = some x → x < A.numStates := by
    intro s x hx
    cases s with
    | sink => simp at hx
    | trans idx =>
      exact (Option.some.inj hx) ▸ (hA.2.2.2.2.1 (A.trans[idx]) (List.getElem_mem idx.2)).2.2.1
  have hsteps_and_src :
      (G.edges[h[2 * k]'(by omega)]).src =
        optStateToNat B.numStates
          (B.stepsState ((simDecodeRounds decAdam decEve h).map fun x ↦ x.2.1)) * N₂ +
          optStateToNat A.numStates
            (A.stepsState ((simDecodeRounds decAdam decEve h).map fun x ↦ x.2.2)) ∧
      (∀ x, B.stepsState ((simDecodeRounds decAdam decEve h).map fun x ↦ x.2.1) = some x →
        x < B.numStates) ∧
      (∀ x, A.stepsState ((simDecodeRounds decAdam decEve h).map fun x ↦ x.2.2) = some x →
        x < A.numStates) := by
    by_cases hk0 : k = 0
    · have hdiv0 : h.length / 2 = 0 := by omega
      have hdec0 : simDecodeRounds decAdam decEve h = [] :=
        List.eq_nil_of_length_eq_zero (by simp [simDecodeRounds, hdiv0])
      rw [hdec0]
      simp only [List.map_nil, ParityAutomaton.stepsState_nil]
      have h0eq : h[2 * k]'(by omega) = h[0]'(by omega) := by congr 1; omega
      refine ⟨by rw [getElem_fin_congr_sim h0eq]; exact (hh 0 (by omega)).trans hinit,
        fun x hx ↦ (Option.some.inj hx) ▸ hB.2.2.1,
        fun x hx ↦ (Option.some.inj hx) ▸ hA.2.2.1⟩
    · set j := k - 1
      have hkj : h.length / 2 = j + 1 := by omega
      have hB_eq : B.stepsState ((simDecodeRounds decAdam decEve h).map fun x ↦ x.2.1) =
          (decAdam (G.edges[h[2 * j]'(by omega)])).2.dst := by
        have h1 : ((simDecodeRounds decAdam decEve h).map fun x ↦ x.2.1) =
            List.ofFn fun i : Fin (j + 1) ↦
              (decAdam (G.edges[h[2 * i.1]'(by omega)])).2 := by
          apply List.ext_getElem
          · simp [simDecodeRounds, hkj]
          · intro i h1 h2; simp only [simDecodeRounds, List.getElem_map, List.getElem_ofFn]
        rw [h1, List.ofFn_succ', List.concat_eq_append, ParityAutomaton.stepsState_append_singleton]
        rfl
      have hA_eq : A.stepsState ((simDecodeRounds decAdam decEve h).map fun x ↦ x.2.2) =
          (decEve (G.edges[h[2 * j + 1]'(by omega)])).dst := by
        have h1 : ((simDecodeRounds decAdam decEve h).map fun x ↦ x.2.2) =
            List.ofFn fun i : Fin (j + 1) ↦
              decEve (G.edges[h[2 * i.1 + 1]'(by omega)]) := by
          apply List.ext_getElem
          · simp [simDecodeRounds, hkj]
          · intro i h1 h2; simp only [simDecodeRounds, List.getElem_map, List.getElem_ofFn]
        rw [h1, List.ofFn_succ', List.concat_eq_append, ParityAutomaton.stepsState_append_singleton]
        rfl
      rw [hB_eq, hA_eq]
      have hsrcA : (G.edges[h[2 * j]'(by omega)]).src < N_A :=
        (halt (2 * j) (by omega)).1 (by omega) |>.1
      obtain ⟨p, hp, q, hq, _, heqA⟩ :=
        hdecAdam_spec (G.edges[h[2 * j]'(by omega)]) (List.getElem_mem _) hsrcA
      have hsrcE : N_A ≤ (G.edges[h[2 * j + 1]'(by omega)]).src :=
        (halt (2 * j + 1) (by omega)).2 (by omega) |>.1
      obtain ⟨p', hp', q', hq', a', ha', _, heqE⟩ :=
        hdecEve_spec (G.edges[h[2 * j + 1]'(by omega)]) (List.getElem_mem _) hsrcE
      have hlink1 : (G.edges[h[2 * j + 1]'(by omega)]).src =
          (G.edges[h[2 * j]'(by omega)]).dst := hh (2 * j + 1) (by omega)
      rw [heqE, heqA] at hlink1
      have ha_lt : (decAdam (G.edges[h[2 * j]'(by omega)])).1.1 < α := by
        have := (decAdam (G.edges[h[2 * j]'(by omega)])).1.2; omega
      obtain ⟨hp'_eq, _, _⟩ := eveV_inj hq' hq ha' ha_lt hlink1
      have h2k_eq : h[2 * k]'(by omega) = h[2 * j + 2]'(by omega) := by congr 1; omega
      have hlink2 : (G.edges[h[2 * j + 2]'(by omega)]).src =
          (G.edges[h[2 * j + 1]'(by omega)]).dst := hh (2 * j + 2) (by omega)
      rw [heqE, hp'_eq] at hlink2
      refine ⟨by rw [getElem_fin_congr_sim h2k_eq]; exact hlink2,
        hstepB_bdd_opt _, hstepA_bdd_opt _⟩
  have hlast_eq : h[h.length - 1]'(by omega) = h[2 * k]'(by omega) := by congr 1; omega
  have hsrc_last : (G.edges[h[2 * k]'(by omega)]).src < N_A :=
    (halt (2 * k) (by omega)).1 (by omega) |>.1
  obtain ⟨pL, hpL, qL, hqL, hvalL, heqL⟩ :=
    hdecAdam_spec (G.edges[h[2 * k]'(by omega)]) (List.getElem_mem _) hsrc_last
  obtain ⟨hsrc_match, hpBdd, hqBdd⟩ := hsteps_and_src
  rw [heqL] at hsrc_match
  have hqOpt_lt :
      optStateToNat A.numStates
          (A.stepsState ((simDecodeRounds decAdam decEve h).map fun x ↦ x.2.2)) < N₂ :=
    Nat.lt_succ_of_le (optStateToNat_le hqBdd)
  obtain ⟨hp_eq, hq_eq⟩ := adamV_inj hqL hqOpt_lt hsrc_match
  have hgl : h.getLast? = some (h[2 * k]'(by omega)) := by
    rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_eq_add_one hlen_eq),
      List.getLast_eq_getElem]
    exact congrArg some hlast_eq
  refine ⟨?_, ?_, hqOpt_lt⟩
  · rw [getElem_fin_congr_sim hlast_eq]
    have hnat : natToOptState B.numStates pL =
        B.stepsState ((simDecodeRounds decAdam decEve h).map fun x ↦ x.2.1) := by
      rw [hp_eq]; exact natToOptState_optStateToNat hpBdd
    rwa [← hnat]
  · rw [TwoDimParityGame.lastVertex_of_getLast?_eq_some hgl, getElem_fin_congr_sim hlast_eq]
    conv_lhs => rw [heqL]
    dsimp only
    rw [hq_eq]

private theorem simGame_eveWins_mpr {A B : ParityAutomaton} {G : TwoDimParityGame}
    (hA : A.WellFormed) (hB : B.WellFormed) (hα : A.alphabetSize = B.alphabetSize)
    (hwf : G.WellFormed)
    (hlen : G.owner.length = (B.numStates + 1) * (A.numStates + 1) +
      (B.numStates + 1) * (A.numStates + 1) * A.alphabetSize)
    (hinit : G.init = B.init * (A.numStates + 1) + A.init)
    (hown : ∀ v < G.owner.length, ∀ d,
      G.owner.getD v d = decide ((B.numStates + 1) * (A.numStates + 1) ≤ v))
    (hmem_adam : ∀ e ∈ G.edges, e.src < (B.numStates + 1) * (A.numStates + 1) →
      ∃ p < B.numStates + 1, ∃ q < A.numStates + 1, ∃ a < A.alphabetSize, ∃ sB : B.Step,
        sB.ValidFrom (natToOptState B.numStates p) a ∧
        e = { src := p * (A.numStates + 1) + q,
              dst := (B.numStates + 1) * (A.numStates + 1) +
                (optStateToNat B.numStates sB.dst * (A.numStates + 1) + q) * A.alphabetSize + a,
              prio1 := sB.prio, prio2 := 0 })
    (hmem_eve : ∀ e ∈ G.edges, (B.numStates + 1) * (A.numStates + 1) ≤ e.src →
      ∃ p' < B.numStates + 1, ∃ q < A.numStates + 1, ∃ a < A.alphabetSize, ∃ sA : A.Step,
        sA.ValidFrom (natToOptState A.numStates q) a ∧
        e = { src := (B.numStates + 1) * (A.numStates + 1) +
                (p' * (A.numStates + 1) + q) * A.alphabetSize + a,
              dst := p' * (A.numStates + 1) + optStateToNat A.numStates sA.dst,
              prio1 := if decide (B.minPrio = 0) then 0 else 1, prio2 := sA.prio })
    (hex_eve_idx : ∀ p' < B.numStates + 1, ∀ q < A.numStates + 1, ∀ a < A.alphabetSize,
      ∀ sA : A.Step, sA.ValidFrom (natToOptState A.numStates q) a →
      ∃ idx : Fin G.edges.length,
        G.edges[idx] = { src := (B.numStates + 1) * (A.numStates + 1) +
                           (p' * (A.numStates + 1) + q) * A.alphabetSize + a,
                         dst := p' * (A.numStates + 1) + optStateToNat A.numStates sA.dst,
                         prio1 := if decide (B.minPrio = 0) then 0 else 1, prio2 := sA.prio })
    (hsim : Simulates A B) : G.EveWins := by
  classical
  set N₁ := B.numStates + 1
  set N₂ := A.numStates + 1
  set α := A.alphabetSize
  set N_A := N₁ * N₂
  set pad1 := if decide (B.minPrio = 0) then 0 else 1
  obtain ⟨_, σ, hσv, hσw⟩ := hsim
  have hdstB_lt : ∀ sB : B.Step, optStateToNat B.numStates sB.dst < N₁ := fun sB ↦ by
    cases sB with
    | sink => simp [N₁]
    | trans i =>
      have hlt := (hB.2.2.2.2.1 (B.trans[i]) (List.getElem_mem i.2)).2.2.1
      simp only [ParityAutomaton.Step.dst_trans, optStateToNat_some, N₁]; omega
  have hstepB_bdd : ∀ sB : B.Step, sB.prio ≤ max B.maxPrio 1 := fun sB ↦ by
    cases sB with
    | sink => simp
    | trans i => exact le_max_of_le_left (hB.2.2.2.2.1 (B.trans[i]) (List.getElem_mem i.2)).2.2.2.2
  have hstepA_bdd : ∀ sA : A.Step, sA.prio ≤ max A.maxPrio 1 := fun sA ↦ by
    cases sA with
    | sink => simp
    | trans i => exact le_max_of_le_left (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.2.2
  have hpad1_le_max : pad1 ≤ max B.maxPrio 1 := by
    dsimp only [pad1]; split_ifs <;> omega
  have hNA_pos : 0 < N_A := Nat.mul_pos (by omega) (by omega)
  have hdef_edge : 0 < G.edges.length := by
    obtain ⟨e, he, _⟩ := hwf.2.2.2 0 (by rw [hlen]; omega)
    exact List.length_pos_of_mem he
  obtain ⟨decAdam, hdecAdam_spec⟩ :
      ∃ decAdam : TwoDimEdge → Fin B.alphabetSize × B.Step,
        ∀ e ∈ G.edges, e.src < N_A →
          let r := decAdam e
          ∃ p < N₁, ∃ q < N₂,
            r.2.ValidFrom (natToOptState B.numStates p) r.1.1 ∧
            e = { src := p * N₂ + q,
                  dst := N_A + (optStateToNat B.numStates r.2.dst * N₂ + q) * α + r.1.1,
                  prio1 := r.2.prio, prio2 := 0 } := by
    refine ⟨fun e ↦
      if h : ∃ p < N₁, ∃ q < N₂, ∃ a < α, ∃ sB : B.Step,
          sB.ValidFrom (natToOptState B.numStates p) a ∧
          e = { src := p * N₂ + q,
                dst := N_A + (optStateToNat B.numStates sB.dst * N₂ + q) * α + a,
                prio1 := sB.prio, prio2 := 0 } then
        (⟨h.choose_spec.2.choose_spec.2.choose,
          hα ▸ h.choose_spec.2.choose_spec.2.choose_spec.1⟩,
          h.choose_spec.2.choose_spec.2.choose_spec.2.choose)
      else (⟨0, hB.2.1⟩, .sink), fun e he hlt ↦ ?_⟩
    have hex := hmem_adam e he hlt
    dsimp only
    rw [dite_eq_left hex]
    exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.choose,
      hex.choose_spec.2.choose_spec.1,
      hex.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.1,
      hex.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2⟩
  obtain ⟨decEve, hdecEve_spec⟩ :
      ∃ decEve : TwoDimEdge → A.Step,
        ∀ e ∈ G.edges, N_A ≤ e.src →
          ∃ p' < N₁, ∃ q < N₂, ∃ a < α,
            (decEve e).ValidFrom (natToOptState A.numStates q) a ∧
            e = { src := N_A + (p' * N₂ + q) * α + a,
                  dst := p' * N₂ + optStateToNat A.numStates (decEve e).dst,
                  prio1 := pad1, prio2 := (decEve e).prio } := by
    refine ⟨fun e ↦
      if h : ∃ p' < N₁, ∃ q < N₂, ∃ a < α, ∃ sA : A.Step,
          sA.ValidFrom (natToOptState A.numStates q) a ∧
          e = { src := N_A + (p' * N₂ + q) * α + a,
                dst := p' * N₂ + optStateToNat A.numStates sA.dst,
                prio1 := pad1, prio2 := sA.prio } then
        h.choose_spec.2.choose_spec.2.choose_spec.2.choose
      else .sink, fun e he hge ↦ ?_⟩
    have hex := hmem_eve e he hge
    dsimp only
    rw [dite_eq_left hex]
    exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.choose,
      hex.choose_spec.2.choose_spec.1, hex.choose_spec.2.choose_spec.2.choose,
      hex.choose_spec.2.choose_spec.2.choose_spec.1,
      hex.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.1,
      hex.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2⟩
  have hdecEve_eq : ∀ {e : TwoDimEdge} {p' q a : ℕ} {sA : A.Step},
      p' < N₁ → q < N₂ → a < α →
      sA.ValidFrom (natToOptState A.numStates q) a →
      e = { src := N_A + (p' * N₂ + q) * α + a,
            dst := p' * N₂ + optStateToNat A.numStates sA.dst,
            prio1 := pad1, prio2 := sA.prio } →
      decEve e = sA := by
    intro e p' q a sA hp' hq ha hval heq
    obtain ⟨idx, hidx⟩ := hex_eve_idx p' hp' q hq a ha sA hval
    have hmem : e ∈ G.edges := by rw [heq, ← hidx]; exact List.getElem_mem idx.2
    obtain ⟨p'', hp'', q'', hq'', a'', ha'', hval', heq'⟩ :=
      hdecEve_spec e hmem (by rw [heq]; dsimp only; omega)
    have hsrc : N_A + (p'' * N₂ + q'') * α + a'' = N_A + (p' * N₂ + q) * α + a :=
      congrArg TwoDimEdge.src (heq'.symm.trans heq)
    obtain ⟨rfl, rfl, rfl⟩ := eveV_inj hq'' hq ha'' ha hsrc
    have hdst : p'' * N₂ + optStateToNat A.numStates (decEve e).dst =
        p'' * N₂ + optStateToNat A.numStates sA.dst :=
      congrArg TwoDimEdge.dst (heq'.symm.trans heq)
    exact step_unique_of_validFrom_dst hA hval' hval (by omega)
  let decodeRounds := simDecodeRounds (G := G) decAdam decEve
  have hhist_inv := fun h hh ↦
    simGame_hist_inv hA hB hα hinit decAdam decEve hdecAdam_spec hdecEve_spec h hh
  let σG : G.Strategy := fun h ↦
    if hh : h.length % 2 = 1 then
      let hist := decodeRounds h
      let lastIdx := h[h.length - 1]'(by omega)
      let r := decAdam (G.edges[lastIdx])
      let sA := σ hist r.1 r.2
      let p' := optStateToNat B.numStates r.2.dst
      let q := optStateToNat A.numStates (A.stepsState (hist.map fun x ↦ x.2.2))
      if hex : p' < N₁ ∧ q < N₂ ∧ r.1.1 < α ∧
          sA.ValidFrom (natToOptState A.numStates q) r.1.1 then
        (hex_eve_idx p' hex.1 q hex.2.1 r.1.1 hex.2.2.1 sA hex.2.2.2).choose
      else ⟨0, hdef_edge⟩
    else ⟨0, hdef_edge⟩
  refine ⟨σG, ?_, ?_⟩
  · intro h hh ho
    have hodd : h.length % 2 = 1 := by
      by_contra hev
      have hlt_last : G.lastVertex h < N_A := by
        cases hlen0 : h.length with
        | zero =>
          have hemp : h = [] := List.eq_nil_of_length_eq_zero hlen0
          rw [hemp, TwoDimParityGame.lastVertex_nil, hinit]
          exact adamV_lt (by have := hB.2.2.1; omega) (by have := hA.2.2.1; omega)
        | succ m =>
          have hgl : h.getLast? = some (h[m]'(by omega)) := by
            rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_eq_add_one hlen0),
              List.getLast_eq_getElem]
            simp [hlen0]
          rw [TwoDimParityGame.lastVertex_of_getLast?_eq_some hgl]
          exact ((hhist_inv h hh).1 m (by omega)).2 (by omega) |>.2
      have hlt_len : G.lastVertex h < G.owner.length := by rw [hlen]; omega
      rw [hown _ hlt_len false, decide_eq_true_eq] at ho
      omega
    obtain ⟨hvalB, hlastV, hq_lt⟩ := (hhist_inv h hh).2 hodd
    set hist := decodeRounds h
    set lastIdx := h[h.length - 1]'(by omega)
    set r := decAdam (G.edges[lastIdx])
    set sA := σ hist r.1 r.2
    set p' := optStateToNat B.numStates r.2.dst
    set q := optStateToNat A.numStates (A.stepsState (hist.map fun x ↦ x.2.2))
    have hqBdd : ∀ x, A.stepsState (hist.map fun y ↦ y.2.2) = some x → x < A.numStates := by
      intro x hx
      cases hl : (hist.map fun y ↦ y.2.2).getLast? with
      | none =>
        rw [ParityAutomaton.stepsState_of_getLast?_eq_none hl] at hx
        exact (Option.some.inj hx) ▸ hA.2.2.1
      | some s =>
        rw [ParityAutomaton.stepsState_of_getLast?_eq_some hl] at hx
        cases s with
        | sink => simp at hx
        | trans i =>
          exact (Option.some.inj hx) ▸ (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
    have hvalA : sA.ValidFrom (natToOptState A.numStates q) r.1.1 := by
      have hnat : natToOptState A.numStates q = A.stepsState (hist.map fun x ↦ x.2.2) :=
        natToOptState_optStateToNat hqBdd
      rw [hnat]
      exact hσv hist r.1 r.2 hvalB
    have hcond : p' < N₁ ∧ q < N₂ ∧ r.1.1 < α ∧
        sA.ValidFrom (natToOptState A.numStates q) r.1.1 :=
      ⟨hdstB_lt r.2, hq_lt, by have := r.1.2; omega, hvalA⟩
    have hσG_eq : σG h =
        (hex_eve_idx p' hcond.1 q hcond.2.1 r.1.1 hcond.2.2.1 sA hcond.2.2.2).choose := by
      simp only [σG, dite_eq_left hodd, hist, lastIdx, r, sA, p', q, dite_eq_left hcond]
    rw [getElem_fin_congr_sim hσG_eq,
      (hex_eve_idx p' hcond.1 q hcond.2.1 r.1.1 hcond.2.2.1 sA hcond.2.2.2).choose_spec]
    exact hlastV.symm
  · intro ρ hplay hfol hsat1
    have hpref_hist : ∀ m, G.IsHistory (List.ofFn fun i : Fin m ↦ ρ i.1) := fun m k hk ↦ by
      simp only [List.length_ofFn] at hk
      simp only [List.getElem_ofFn]
      cases k with
      | zero => exact hplay.1
      | succ j => exact hplay.2 j
    let w : ωSequence (Fin B.alphabetSize) := ⟨fun n ↦ (decAdam (G.edges[ρ (2 * n)])).1⟩
    let ρB : ℕ → B.Step := fun n ↦ (decAdam (G.edges[ρ (2 * n)])).2
    let ρA : ℕ → A.Step := fun n ↦ decEve (G.edges[ρ (2 * n + 1)])
    have hdec_pref : ∀ n,
        simDecodeRounds decAdam decEve (List.ofFn fun i : Fin (2 * n + 1) ↦ ρ i.1) =
          List.ofFn fun i : Fin n ↦ (w i.1, ρB i.1, ρA i.1) := fun n ↦ by
      apply List.ext_getElem
      · simp only [simDecodeRounds, List.length_ofFn]; omega
      · intro i h1 h2
        simp only [simDecodeRounds, List.getElem_ofFn, w, ρB, ρA]
        rfl
    have hprios : ∀ n, (G.edges[ρ (2 * n)]).prio1 = (ρB n).prio ∧
        (G.edges[ρ (2 * n)]).prio2 = 0 ∧
        (G.edges[ρ (2 * n + 1)]).prio1 = pad1 ∧
        (G.edges[ρ (2 * n + 1)]).prio2 = (ρA n).prio := fun n ↦ by
      have hlt := ((hhist_inv _ (hpref_hist (2 * n + 2))).1 (2 * n) (by simp)).1 (by omega)
      have hge := ((hhist_inv _ (hpref_hist (2 * n + 2))).1 (2 * n + 1) (by simp)).2 (by omega)
      simp only [List.getElem_ofFn] at hlt hge
      obtain ⟨_, _, _, _, _, heqA⟩ :=
        hdecAdam_spec (G.edges[ρ (2 * n)]) (List.getElem_mem _) hlt.1
      obtain ⟨_, _, _, _, _, _, _, heqE⟩ :=
        hdecEve_spec (G.edges[ρ (2 * n + 1)]) (List.getElem_mem _) hge.1
      exact ⟨by rw [heqA], by rw [heqA], by rw [heqE], by rw [heqE]⟩
    have hsim_fol : FollowsSimStrategy A B σ w ρB ρA := fun n ↦ by
      set h := List.ofFn fun i : Fin (2 * n + 1) ↦ ρ i.1
      have hh : G.IsHistory h := hpref_hist (2 * n + 1)
      have hodd : h.length % 2 = 1 := by simp [h]
      obtain ⟨hvalB, hlastV, hq_lt⟩ := (hhist_inv h hh).2 hodd
      have hge : N_A ≤ (G.edges[ρ (2 * n + 1)]).src := by
        have := ((hhist_inv _ (hpref_hist (2 * n + 2))).1 (2 * n + 1) (by simp)).2 (by omega)
        simpa only [List.getElem_ofFn] using this.1
      have hsrc_lt : (G.edges[ρ (2 * n + 1)]).src < G.owner.length :=
        (hwf.2.2.1 (G.edges[ρ (2 * n + 1)]) (List.getElem_mem (ρ (2 * n + 1)).2)).1
      have ho : G.owner.getD (G.edges[ρ (2 * n + 1)]).src false = true := by
        rw [hown _ hsrc_lt false, decide_eq_true_eq]
        exact hge
      have hρ_eq : ρ (2 * n + 1) = σG h := hfol (2 * n + 1) ho
      have hlast_idx : h[h.length - 1]'(by omega) = ρ (2 * n) := by
        simp only [h, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
      set hist := decodeRounds h
      set r := decAdam (G.edges[ρ (2 * n)])
      set sA := σ hist r.1 r.2
      set p' := optStateToNat B.numStates r.2.dst
      set q := optStateToNat A.numStates (A.stepsState (hist.map fun x ↦ x.2.2))
      have hqBdd : ∀ x, A.stepsState (hist.map fun y ↦ y.2.2) = some x → x < A.numStates := by
        intro x hx
        cases hl : (hist.map fun y ↦ y.2.2).getLast? with
        | none =>
          rw [ParityAutomaton.stepsState_of_getLast?_eq_none hl] at hx
          exact (Option.some.inj hx) ▸ hA.2.2.1
        | some s =>
          rw [ParityAutomaton.stepsState_of_getLast?_eq_some hl] at hx
          cases s with
          | sink => simp at hx
          | trans i =>
            exact (Option.some.inj hx) ▸ (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
      rw [getElem_fin_congr_sim hlast_idx] at hvalB
      have hvalA : sA.ValidFrom (natToOptState A.numStates q) r.1.1 := by
        have hnat : natToOptState A.numStates q = A.stepsState (hist.map fun x ↦ x.2.2) :=
          natToOptState_optStateToNat hqBdd
        rw [hnat]
        exact hσv hist r.1 r.2 hvalB
      have hcond : p' < N₁ ∧ q < N₂ ∧ r.1.1 < α ∧
          sA.ValidFrom (natToOptState A.numStates q) r.1.1 :=
        ⟨hdstB_lt r.2, hq_lt, by have := r.1.2; omega, hvalA⟩
      have hσG_eq : σG h =
          (hex_eve_idx p' hcond.1 q hcond.2.1 r.1.1 hcond.2.2.1 sA hcond.2.2.2).choose := by
        simp only [σG, dite_eq_left hodd, getElem_fin_congr_sim hlast_idx, hist, r, sA, p', q,
          dite_eq_left hcond]
      have hedge_eq : G.edges[ρ (2 * n + 1)] =
          { src := N_A + (p' * N₂ + q) * α + r.1.1,
            dst := p' * N₂ + optStateToNat A.numStates sA.dst,
            prio1 := pad1, prio2 := sA.prio } := by
        rw [getElem_fin_congr_sim (hρ_eq.trans hσG_eq)]
        exact (hex_eve_idx p' hcond.1 q hcond.2.1 r.1.1 hcond.2.2.1 sA hcond.2.2.2).choose_spec
      have hdec := hdecEve_eq hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2 hedge_eq
      have hhist_eq : hist = List.ofFn fun i : Fin n ↦ (w i.1, ρB i.1, ρA i.1) := hdec_pref n
      exact hdec.trans (by rw [show sA = σ hist r.1 r.2 from rfl, hhist_eq]; rfl)
    have hsim_play : IsSimPlay A B hα w ρB ρA := by
      have hstepB : ∀ n, (ρB n).ValidFrom
          (match n with | 0 => some B.init | k + 1 => (ρB k).dst) (w n).1 := fun n ↦ by
        set h := List.ofFn fun i : Fin (2 * n + 1) ↦ ρ i.1
        obtain ⟨hvalB, _, _⟩ := (hhist_inv h (hpref_hist (2 * n + 1))).2 (by simp [h])
        have hlast_idx : h[h.length - 1]'(by simp [h]) = ρ (2 * n) := by
          simp only [h, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
        have hdec_h : simDecodeRounds decAdam decEve h =
            List.ofFn fun i : Fin n ↦ (w i.1, ρB i.1, ρA i.1) := hdec_pref n
        rw [getElem_fin_congr_sim hlast_idx, hdec_h] at hvalB
        cases n with
        | zero => simpa [w, ρB] using hvalB
        | succ k =>
          rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
            ParityAutomaton.stepsState_append_singleton] at hvalB
          exact hvalB
      have hstepA : ∀ n, (ρA n).ValidFrom
          (match n with | 0 => some A.init | k + 1 => (ρA k).dst) ((w n).cast hα.symm).1 :=
        fun n ↦ by
          rw [hsim_fol n]
          have hvalB' : (ρB n).ValidFrom
              (B.stepsState ((List.ofFn fun i : Fin n ↦ (w i.1, ρB i.1, ρA i.1)).map
                fun x ↦ x.2.1)) (w n).1 := by
            cases n with
            | zero => exact hstepB 0
            | succ k =>
              rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
                ParityAutomaton.stepsState_append_singleton]
              exact hstepB (k + 1)
          have hv := hσv (List.ofFn fun i : Fin n ↦ (w i.1, ρB i.1, ρA i.1)) (w n) (ρB n) hvalB'
          cases n with
          | zero => simpa using hv
          | succ k =>
            rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
              ParityAutomaton.stepsState_append_singleton] at hv
            exact hv
      exact ⟨⟨hstepB 0, fun n ↦ hstepB (n + 1)⟩, ⟨hstepA 0, fun n ↦ hstepA (n + 1)⟩⟩
    have hparB : SatisfiesParity fun n ↦ (ρB n).prio :=
      (satisfiesParity_interleave (p := fun n ↦ (ρB n).prio) (d := max B.maxPrio 1)
        (c₀ := pad1) (fun n ↦ hstepB_bdd (ρB n)) (fun n ↦ pad1_le_step_prio hB (ρB n))
        hpad1_le_max (Or.inl fun n ↦ ⟨(hprios n).1, (hprios n).2.2.1⟩)).mp hsat1
    have hparA := hσw w ρB ρA hsim_play hsim_fol hparB
    exact (satisfiesParity_interleave (p := fun n ↦ (ρA n).prio) (d := max A.maxPrio 1)
      (c₀ := 0) (fun n ↦ hstepA_bdd (ρA n)) (fun _ ↦ Nat.zero_le _) (Nat.zero_le _)
      (Or.inr fun n ↦ ⟨(hprios n).2.1, (hprios n).2.2.2⟩)).mpr hparA

/-- Eve wins `simToTwoDimParityGame A B` if and only if `A` simulates `B`. -/
theorem simToTwoDimParityGame_eveWins_iff {A B : ParityAutomaton}
    (hA : A.WellFormed) (hB : B.WellFormed) (hα : A.alphabetSize = B.alphabetSize) :
    (simToTwoDimParityGame A B).EveWins ↔ Simulates A B := by
  have hwf : (simToTwoDimParityGame A B).WellFormed := simToTwoDimParityGame_wellFormed hA hB
  have hlen : (simToTwoDimParityGame A B).owner.length =
      (B.numStates + 1) * (A.numStates + 1) +
        (B.numStates + 1) * (A.numStates + 1) * A.alphabetSize := by
    simp [simToTwoDimParityGame]
  have hinit : (simToTwoDimParityGame A B).init = B.init * (A.numStates + 1) + A.init := rfl
  have hown : ∀ v < (simToTwoDimParityGame A B).owner.length, ∀ d,
      (simToTwoDimParityGame A B).owner.getD v d =
        decide ((B.numStates + 1) * (A.numStates + 1) ≤ v) :=
    fun v hv d ↦ owner_getD_sim A B hv d
  have hmem_adam : ∀ e ∈ (simToTwoDimParityGame A B).edges,
      e.src < (B.numStates + 1) * (A.numStates + 1) →
      ∃ p < B.numStates + 1, ∃ q < A.numStates + 1, ∃ a < A.alphabetSize, ∃ sB : B.Step,
        sB.ValidFrom (natToOptState B.numStates p) a ∧
        e = { src := p * (A.numStates + 1) + q,
              dst := (B.numStates + 1) * (A.numStates + 1) +
                (optStateToNat B.numStates sB.dst * (A.numStates + 1) + q) * A.alphabetSize + a,
              prio1 := sB.prio, prio2 := 0 } := by
    intro e he hlt
    rcases List.mem_append.mp he with hAd | hEv
    · exact (mem_adamEdges_iff A B hB e).mp hAd
    · exfalso
      obtain ⟨p', _, q', _, a', _, _, _, rfl⟩ := (mem_eveEdges_iff A B hA e).mp hEv
      dsimp only at hlt; omega
  have hmem_eve : ∀ e ∈ (simToTwoDimParityGame A B).edges,
      (B.numStates + 1) * (A.numStates + 1) ≤ e.src →
      ∃ p' < B.numStates + 1, ∃ q < A.numStates + 1, ∃ a < A.alphabetSize, ∃ sA : A.Step,
        sA.ValidFrom (natToOptState A.numStates q) a ∧
        e = { src := (B.numStates + 1) * (A.numStates + 1) +
                (p' * (A.numStates + 1) + q) * A.alphabetSize + a,
              dst := p' * (A.numStates + 1) + optStateToNat A.numStates sA.dst,
              prio1 := if decide (B.minPrio = 0) then 0 else 1, prio2 := sA.prio } := by
    intro e he hge
    rcases List.mem_append.mp he with hAd | hEv
    · exfalso
      obtain ⟨p, hp, q, hq, _, _, _, _, rfl⟩ := (mem_adamEdges_iff A B hB e).mp hAd
      have hlt := adamV_lt hp hq
      dsimp only at hge; omega
    · exact (mem_eveEdges_iff A B hA e).mp hEv
  have hex_adam_idx : ∀ p < B.numStates + 1, ∀ q < A.numStates + 1, ∀ a < A.alphabetSize,
      ∀ sB : B.Step, sB.ValidFrom (natToOptState B.numStates p) a →
      ∃ idx : Fin (simToTwoDimParityGame A B).edges.length,
        (simToTwoDimParityGame A B).edges[idx] =
          { src := p * (A.numStates + 1) + q,
            dst := (B.numStates + 1) * (A.numStates + 1) +
              (optStateToNat B.numStates sB.dst * (A.numStates + 1) + q) * A.alphabetSize + a,
            prio1 := sB.prio, prio2 := 0 } := by
    intro p hp q hq a ha sB hval
    have hm : { src := p * (A.numStates + 1) + q,
                dst := (B.numStates + 1) * (A.numStates + 1) +
                  (optStateToNat B.numStates sB.dst * (A.numStates + 1) + q) * A.alphabetSize + a,
                prio1 := sB.prio, prio2 := 0 } ∈ (simToTwoDimParityGame A B).edges :=
      List.mem_append_left _ ((mem_adamEdges_iff A B hB _).mpr ⟨p, hp, q, hq, a, ha, sB, hval, rfl⟩)
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
    exact ⟨⟨i, hi⟩, heq⟩
  have hex_eve_idx : ∀ p' < B.numStates + 1, ∀ q < A.numStates + 1, ∀ a < A.alphabetSize,
      ∀ sA : A.Step, sA.ValidFrom (natToOptState A.numStates q) a →
      ∃ idx : Fin (simToTwoDimParityGame A B).edges.length,
        (simToTwoDimParityGame A B).edges[idx] =
          { src := (B.numStates + 1) * (A.numStates + 1) +
              (p' * (A.numStates + 1) + q) * A.alphabetSize + a,
            dst := p' * (A.numStates + 1) + optStateToNat A.numStates sA.dst,
            prio1 := if decide (B.minPrio = 0) then 0 else 1, prio2 := sA.prio } := by
    intro p' hp' q hq a ha sA hval
    have hm : { src := (B.numStates + 1) * (A.numStates + 1) +
                  (p' * (A.numStates + 1) + q) * A.alphabetSize + a,
                dst := p' * (A.numStates + 1) + optStateToNat A.numStates sA.dst,
                prio1 := if decide (B.minPrio = 0) then 0 else 1,
                prio2 := sA.prio } ∈ (simToTwoDimParityGame A B).edges :=
      List.mem_append_right _ ((mem_eveEdges_iff A B hA _).mpr
        ⟨p', hp', q, hq, a, ha, sA, hval, rfl⟩)
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
    exact ⟨⟨i, hi⟩, heq⟩
  exact ⟨simGame_eveWins_mp hA hB hα hwf hlen hinit hown hmem_eve hex_adam_idx,
    simGame_eveWins_mpr hA hB hα hwf hlen hinit hown hmem_adam hmem_eve hex_eve_idx⟩

end Papers.arxiv_2310_13498
