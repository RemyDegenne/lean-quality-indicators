module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berglund, Brink van der Merwe,
   Sicheol Sung, "Efficient Regex Matching with Sparse Counting-Sets", arXiv:2606.26679,
   https://arxiv.org/abs/2606.26679, DOI: https://doi.org/10.4204/EPTCS.446.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26679.PositionCA

import Mathlib.Tactic.Linarith

/-!
# Language Equivalence for Position Counter Automata

This module proves that the symbolic position counter automaton `positionCA B r` of any flat
c-regex `r` recognizes the exact language `r.language B` (`main.tex:616-688`).

## Main definitions

- `CRegex.initStepAssign`: counter assignment upon entering position `p` from outside its scope.
- `CRegex.exitOK`: exit acceptability condition at position `p` under assignment `α`.

## Main results

- `CRegex.positionCA_language`: `Acceptor.language (positionCA B r) = r.language B` for every
  flat c-regex `r`.
-/

public section

namespace Papers.arxiv_2606_26679

open Cslib Cslib.Automata

universe u v

namespace CRegex

variable {A : Type u} {P : Type v}

/-! ### Step-Level Characterizations of `positionCA` Runs -/

/-- Counter assignment obtained immediately upon entering position `p` from outside its counter
scope: sets the owning counter (if any) to `1` and all other counters to `0`. -/
@[expose]
def initStepAssign (r : CRegex P) (p : Pos r) : Assign (CounterVar r) :=
  fun c ↦ if owner r p = some c then 1 else 0

/-- Exit acceptability at position `p` with assignment `α`. -/
@[expose]
def exitOK (r : CRegex P) (p : Pos r) (α : Assign (CounterVar r)) : Prop :=
  p ∈ lastList r ∧ ∀ c : CounterVar r, owner r p = some c → effLow r c ≤ α c

/-- Scope-inactivity invariant: counters not owning `q` have value `0`. -/
private def ActiveOnly (r : CRegex P) (q : PosState r) (α : Assign (CounterVar r)) : Prop :=
  ∀ c : CounterVar r, q.bind (owner r) ≠ some c → α c = 0

private theorem activeOnly_initStepAssign (r : CRegex P) (p : Pos r) :
    ActiveOnly r (some p) (initStepAssign r p) := by
  intro c hc
  simp only [Option.bind_some] at hc
  simp [initStepAssign, hc]

private theorem activeOnly_step (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    {cfg₁ cfg₂ : CounterAutomaton.Config (PosState r) (CounterVar r)} {a : A}
    (ha : ActiveOnly r cfg₁.1 cfg₁.2) (hs : (positionCA B r).Step cfg₁ a cfg₂) :
    ActiveOnly r cfg₂.1 cfg₂.2 := by
  obtain ⟨t, ht, hsrc, hdst, _, _, hact⟩ := hs
  intro c hc
  rw [hact, Action.apply_eval]
  simp only [positionCA_transitions, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩
  · simp only [mkPosTransition_src, mkPosTransition_dst, mkPosTransition_action] at hsrc hdst hc ⊢
    rw [← hdst] at hc
    simp only [Option.bind_some] at hc
    rw [mkGuardAction_none]
    simp only [hc, ↓reduceIte, CounterOp.apply_nop]
    exact ha c (by rw [← hsrc]; simp)
  · simp only [mkPosTransition_src, mkPosTransition_dst, mkPosTransition_action] at hsrc hdst hc ⊢
    rw [← hdst] at hc
    simp only [Option.bind_some] at hc
    by_cases h1 : (some e.1).bind (owner r) = some c
    · rw [mkGuardAction_of_in_out r h1 hc]; rfl
    · rw [mkGuardAction_of_out_out r h1 hc, CounterOp.apply_nop]
      exact ha c (by rw [← hsrc]; exact h1)

private theorem activeOnly_mtr (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    {cfg₁ cfg₂ : CounterAutomaton.Config (PosState r) (CounterVar r)} {w : List A}
    (ha : ActiveOnly r cfg₁.1 cfg₁.2) (hm : (positionCA B r).toLTS.MTr cfg₁ w cfg₂) :
    ActiveOnly r cfg₂.1 cfg₂.2 := by
  induction hm with
  | refl => exact ha
  | stepL hs _ ih => exact ih (activeOnly_step B r ha hs)

private theorem pos_step_iff (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    {p : Pos r} {α : Assign (CounterVar r)} {a : A}
    {cfg₂ : CounterAutomaton.Config (PosState r) (CounterVar r)} :
    (positionCA B r).Step (some p, α) a cfg₂ ↔
      ∃ (k : EdgeKind) (q : Pos r),
        (p, k, q) ∈ followList r ∧
        a ∈ B.denote (predOf r q) ∧
        Guard.Satisfies α (fun c ↦ (mkGuardAction r (some p) k q c).1) ∧
        cfg₂ = (some q, Action.apply (fun c ↦ (mkGuardAction r (some p) k q c).2) α) := by
  constructor
  · rintro ⟨t, ht, hsrc, hdst, hguard, ha, hact⟩
    simp only [positionCA_transitions, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨v, _, rfl⟩ | ⟨e, he, rfl⟩
    · simp only [mkPosTransition_src] at hsrc; cases hsrc
    · simp only [mkPosTransition_src, mkPosTransition_dst, mkPosTransition_pred] at hsrc hdst ha
      injection hsrc with hp
      subst hp
      refine ⟨e.2.1, e.2.2, he, ha, hguard, Prod.ext hdst.symm hact⟩
  · rintro ⟨k, q, he, ha, hguard, rfl⟩
    refine ⟨mkPosTransition r (some p) k q, ?_, rfl, rfl, hguard, ha, rfl⟩
    simp only [positionCA_transitions, List.mem_append, List.mem_map]
    exact Or.inr ⟨(p, k, q), he, rfl⟩

private theorem init_step_iff (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    {a : A} {cfg : CounterAutomaton.Config (PosState r) (CounterVar r)} :
    (positionCA B r).Step (positionCA B r).initConfig a cfg ↔
      ∃ p ∈ firstList r, a ∈ B.denote (predOf r p) ∧ cfg = (some p, initStepAssign r p) := by
  constructor
  · rintro ⟨t, ht, hsrc, hdst, _, ha, hact⟩
    simp only [positionCA_transitions, List.mem_append, List.mem_map] at ht
    simp only [CounterAutomaton.initConfig_fst, positionCA_init] at hsrc
    rcases ht with ⟨p, hp, rfl⟩ | ⟨e, _, rfl⟩
    · simp only [mkPosTransition_dst, mkPosTransition_pred] at hdst ha
      refine ⟨p, hp, ha, Prod.ext hdst.symm ?_⟩
      funext c
      rw [hact, Action.apply_eval, mkPosTransition_action, mkGuardAction_none]
      simp only [initStepAssign, CounterAutomaton.initConfig_snd, CounterAutomaton.initAssign_apply]
      split_ifs <;> rfl
    · simp only [mkPosTransition_src] at hsrc; cases hsrc
  · rintro ⟨p, hp, ha, rfl⟩
    refine ⟨mkPosTransition r none .normal p, ?_, rfl, rfl, ?_, ha, ?_⟩
    · simp only [positionCA_transitions, List.mem_append, List.mem_map]
      exact Or.inl ⟨p, hp, rfl⟩
    · intro c
      rw [mkPosTransition_guard, mkGuardAction_none]
      split_ifs <;> rfl
    · funext c
      rw [Action.apply_eval, mkPosTransition_action, mkGuardAction_none,
        CounterAutomaton.initConfig_snd, CounterAutomaton.initAssign_apply]
      dsimp only [initStepAssign]
      split_ifs <;> rfl

private theorem mtr_from_some_dst_isSome (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    {p : Pos r} {α : Assign (CounterVar r)} {w : List A}
    {cfg : CounterAutomaton.Config (PosState r) (CounterVar r)}
    (hm : (positionCA B r).toLTS.MTr (some p, α) w cfg) :
    ∃ q : Pos r, cfg.1 = some q := by
  induction w generalizing p α with
  | nil => cases hm; exact ⟨p, rfl⟩
  | cons a ws ih =>
    rw [LTS.MTr.cons_iff] at hm
    obtain ⟨cfgm, hstep, hmtr⟩ := hm
    obtain ⟨_, q, _, _, _, rfl⟩ := (pos_step_iff B r).mp hstep
    exact ih hmtr

private theorem isFinal_some_iff (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    (p : Pos r) (α : Assign (CounterVar r)) :
    (positionCA B r).IsFinal (some p, α) ↔ exitOK r p α := by
  rw [CounterAutomaton.isFinal_iff, Guard.satisfies_iff]
  simp only [positionCA_isFinalState_some, positionCA_acceptGuard_some, decide_eq_true_eq, exitOK]
  refine ⟨fun ⟨hp, hg⟩ ↦ ⟨hp, fun c hc ↦ ?_⟩, fun ⟨hp, hg⟩ ↦ ⟨hp, fun c ↦ ?_⟩⟩
  · have hgc := hg c; simpa only [hp, ↓reduceIte, hc, CounterPred.eval_geLower] using hgc
  · simp only [hp, ↓reduceIte]
    split_ifs with hc
    · exact (CounterPred.eval_geLower _ _).mpr (hg c hc)
    · rfl

private theorem mem_language_positionCA_nil_iff (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    [] ∈ Acceptor.language (positionCA B r) ↔ nullable r = true := by
  simp only [CounterAutomaton.mem_language_iff, LTS.MTr.nil_iff, exists_eq_left',
    CounterAutomaton.isFinal_iff, CounterAutomaton.initConfig_fst, positionCA_init,
    positionCA_isFinalState_none, positionCA_acceptGuard_none, Guard.satisfies_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun c ↦ by simp [h]⟩⟩

private theorem mem_language_positionCA_cons_iff (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    (a : A) (w : List A) :
    a :: w ∈ Acceptor.language (positionCA B r) ↔
      ∃ p ∈ firstList r, a ∈ B.denote (predOf r p) ∧
        ∃ (q : Pos r) (β : Assign (CounterVar r)),
          (positionCA B r).toLTS.MTr (some p, initStepAssign r p) w (some q, β) ∧
          exitOK r q β := by
  simp only [CounterAutomaton.mem_language_iff, LTS.MTr.cons_iff]
  constructor
  · rintro ⟨⟨q', β⟩, ⟨cfg₁, hstep, hmtr⟩, hfin⟩
    obtain ⟨p, hp, ha, rfl⟩ := (init_step_iff B r).mp hstep
    obtain ⟨q, rfl⟩ := mtr_from_some_dst_isSome B r hmtr
    exact ⟨p, hp, ha, q, β, hmtr, (isFinal_some_iff B r q β).mp hfin⟩
  · rintro ⟨p, hp, ha, q, β, hmtr, hexit⟩
    exact ⟨(some q, β), ⟨(some p, initStepAssign r p),
      (init_step_iff B r).mpr ⟨p, hp, ha, rfl⟩, hmtr⟩, (isFinal_some_iff B r q β).mpr hexit⟩

/-! ### Structural Transport Lemmas for `alt`, `concat`, `opt`, `plus`, `star` -/

private theorem option_map_inl_eq_inl_iff {α β : Type*} (o : Option α) (a : α) :
    (o.map Sum.inl = (some (Sum.inl a) : Option (α ⊕ β))) ↔ o = some a := by cases o <;> simp

private theorem option_map_inr_eq_inr_iff {α β : Type*} (o : Option β) (b : β) :
    (o.map Sum.inr = (some (Sum.inr b) : Option (α ⊕ β))) ↔ o = some b := by cases o <;> simp

private theorem option_map_inl_ne_inr {α β : Type*} (o : Option α) (b : β) :
    o.map Sum.inl ≠ (some (Sum.inr b) : Option (α ⊕ β)) := by cases o <;> simp

private theorem option_map_inr_ne_inl {α β : Type*} (o : Option β) (a : α) :
    o.map Sum.inr ≠ (some (Sum.inl a) : Option (α ⊕ β)) := by cases o <;> simp

private theorem mkGuardAction_alt_inl_inl (r₁ r₂ : CRegex P) (p₁ v₁ : Pos r₁) (k : EdgeKind)
    (c₁ : CounterVar r₁) :
    mkGuardAction (.alt r₁ r₂) (some (Sum.inl p₁ : Pos (.alt r₁ r₂))) k
      (Sum.inl v₁ : Pos (.alt r₁ r₂)) (Sum.inl c₁ : CounterVar (.alt r₁ r₂)) =
      mkGuardAction r₁ (some p₁) k v₁ c₁ := by
  have h1 := option_map_inl_eq_inl_iff (β := CounterVar r₂) (owner r₁ p₁) c₁
  have h2 := option_map_inl_eq_inl_iff (β := CounterVar r₂) (owner r₁ v₁) c₁
  change (if (owner r₁ p₁).map Sum.inl = some (Sum.inl c₁) then
      if (owner r₁ v₁).map Sum.inl = some (Sum.inl c₁) then
        match k with
        | .normal => (CounterPred.top, CounterOp.nop)
        | .incLoop => (CounterPred.ltUpper (effHigh r₁ c₁), CounterOp.inc)
        | .resetLoop => (CounterPred.geLower (effLow r₁ c₁), CounterOp.reset)
      else (CounterPred.geLower (effLow r₁ c₁), CounterOp.inact)
    else if (owner r₁ v₁).map Sum.inl = some (Sum.inl c₁) then (CounterPred.top, CounterOp.reset)
    else (CounterPred.top, CounterOp.nop)) = _
  simp only [h1, h2]; rfl

private theorem mkGuardAction_alt_inl_inr (r₁ r₂ : CRegex P) (p₁ v₁ : Pos r₁) (k : EdgeKind)
    (c₂ : CounterVar r₂) :
    mkGuardAction (.alt r₁ r₂) (some (Sum.inl p₁ : Pos (.alt r₁ r₂))) k
      (Sum.inl v₁ : Pos (.alt r₁ r₂)) (Sum.inr c₂ : CounterVar (.alt r₁ r₂)) = (.top, .nop) :=
  mkGuardAction_of_out_out (.alt r₁ r₂)
    (option_map_inl_ne_inr (owner r₁ p₁) c₂) (option_map_inl_ne_inr (owner r₁ v₁) c₂)

private theorem mkGuardAction_alt_inr_inr (r₁ r₂ : CRegex P) (p₂ v₂ : Pos r₂) (k : EdgeKind)
    (c₂ : CounterVar r₂) :
    mkGuardAction (.alt r₁ r₂) (some (Sum.inr p₂ : Pos (.alt r₁ r₂))) k
      (Sum.inr v₂ : Pos (.alt r₁ r₂)) (Sum.inr c₂ : CounterVar (.alt r₁ r₂)) =
      mkGuardAction r₂ (some p₂) k v₂ c₂ := by
  have h1 := option_map_inr_eq_inr_iff (α := CounterVar r₁) (owner r₂ p₂) c₂
  have h2 := option_map_inr_eq_inr_iff (α := CounterVar r₁) (owner r₂ v₂) c₂
  change (if (owner r₂ p₂).map Sum.inr = some (Sum.inr c₂) then
      if (owner r₂ v₂).map Sum.inr = some (Sum.inr c₂) then
        match k with
        | .normal => (CounterPred.top, CounterOp.nop)
        | .incLoop => (CounterPred.ltUpper (effHigh r₂ c₂), CounterOp.inc)
        | .resetLoop => (CounterPred.geLower (effLow r₂ c₂), CounterOp.reset)
      else (CounterPred.geLower (effLow r₂ c₂), CounterOp.inact)
    else if (owner r₂ v₂).map Sum.inr = some (Sum.inr c₂) then (CounterPred.top, CounterOp.reset)
    else (CounterPred.top, CounterOp.nop)) = _
  simp only [h1, h2]; rfl

private theorem mkGuardAction_alt_inr_inl (r₁ r₂ : CRegex P) (p₂ v₂ : Pos r₂) (k : EdgeKind)
    (c₁ : CounterVar r₁) :
    mkGuardAction (.alt r₁ r₂) (some (Sum.inr p₂ : Pos (.alt r₁ r₂))) k
      (Sum.inr v₂ : Pos (.alt r₁ r₂)) (Sum.inl c₁ : CounterVar (.alt r₁ r₂)) = (.top, .nop) :=
  mkGuardAction_of_out_out (.alt r₁ r₂)
    (option_map_inr_ne_inl (owner r₂ p₂) c₁) (option_map_inr_ne_inl (owner r₂ v₂) c₁)

private theorem mkGuardAction_concat_inl_inl (r₁ r₂ : CRegex P) (p₁ v₁ : Pos r₁) (k : EdgeKind)
    (c₁ : CounterVar r₁) :
    mkGuardAction (.concat r₁ r₂) (some (Sum.inl p₁ : Pos (.concat r₁ r₂))) k
      (Sum.inl v₁ : Pos (.concat r₁ r₂)) (Sum.inl c₁ : CounterVar (.concat r₁ r₂)) =
      mkGuardAction r₁ (some p₁) k v₁ c₁ := mkGuardAction_alt_inl_inl r₁ r₂ p₁ v₁ k c₁

private theorem mkGuardAction_concat_inl_inr (r₁ r₂ : CRegex P) (p₁ v₁ : Pos r₁) (k : EdgeKind)
    (c₂ : CounterVar r₂) :
    mkGuardAction (.concat r₁ r₂) (some (Sum.inl p₁ : Pos (.concat r₁ r₂))) k
      (Sum.inl v₁ : Pos (.concat r₁ r₂)) (Sum.inr c₂ : CounterVar (.concat r₁ r₂)) =
      (.top, .nop) := mkGuardAction_alt_inl_inr r₁ r₂ p₁ v₁ k c₂

private theorem mkGuardAction_concat_bridge_inl (r₁ r₂ : CRegex P) (p₁ : Pos r₁) (v₂ : Pos r₂)
    (c₁ : CounterVar r₁) :
    mkGuardAction (.concat r₁ r₂) (some (Sum.inl p₁ : Pos (.concat r₁ r₂))) .normal
      (Sum.inr v₂ : Pos (.concat r₁ r₂)) (Sum.inl c₁ : CounterVar (.concat r₁ r₂)) =
      if owner r₁ p₁ = some c₁ then (.geLower (effLow r₁ c₁), .inact) else (.top, .nop) := by
  have h2 := option_map_inr_ne_inl (owner r₂ v₂) c₁
  split_ifs with h1
  · exact mkGuardAction_of_in_out (.concat r₁ r₂)
      ((option_map_inl_eq_inl_iff (β := CounterVar r₂) (owner r₁ p₁) c₁).mpr h1) h2
  · exact mkGuardAction_of_out_out (.concat r₁ r₂)
      (mt (option_map_inl_eq_inl_iff (β := CounterVar r₂) (owner r₁ p₁) c₁).mp h1) h2

private theorem mkGuardAction_concat_bridge_inr (r₁ r₂ : CRegex P) (p₁ : Pos r₁) (v₂ : Pos r₂)
    (c₂ : CounterVar r₂) :
    mkGuardAction (.concat r₁ r₂) (some (Sum.inl p₁ : Pos (.concat r₁ r₂))) .normal
      (Sum.inr v₂ : Pos (.concat r₁ r₂)) (Sum.inr c₂ : CounterVar (.concat r₁ r₂)) =
      if owner r₂ v₂ = some c₂ then (.top, .reset) else (.top, .nop) := by
  have h1 := option_map_inl_ne_inr (owner r₁ p₁) c₂
  split_ifs with h2
  · exact mkGuardAction_of_out_in (.concat r₁ r₂) h1
      ((option_map_inr_eq_inr_iff (α := CounterVar r₁) (owner r₂ v₂) c₂).mpr h2)
  · exact mkGuardAction_of_out_out (.concat r₁ r₂) h1
      (mt (option_map_inr_eq_inr_iff (α := CounterVar r₁) (owner r₂ v₂) c₂).mp h2)

private theorem initStepAssign_alt_inl_inl (r₁ r₂ : CRegex P) (p₁ : Pos r₁) :
    initStepAssign (.alt r₁ r₂) (Sum.inl p₁) ∘ Sum.inl = initStepAssign r₁ p₁ := by
  funext c₁; change (if (owner r₁ p₁).map Sum.inl = some (Sum.inl c₁) then 1 else 0) = _
  simp only [option_map_inl_eq_inl_iff]; rfl

private theorem initStepAssign_alt_inl_inr (r₁ r₂ : CRegex P) (p₁ : Pos r₁) (c₂ : CounterVar r₂) :
    initStepAssign (.alt r₁ r₂) (Sum.inl p₁) (Sum.inr c₂) = 0 := by
  change (if (owner r₁ p₁).map Sum.inl = some (Sum.inr c₂) then 1 else 0) = 0
  simp only [option_map_inl_ne_inr, ↓reduceIte]

private theorem initStepAssign_alt_inr_inr (r₁ r₂ : CRegex P) (p₂ : Pos r₂) :
    initStepAssign (.alt r₁ r₂) (Sum.inr p₂) ∘ Sum.inr = initStepAssign r₂ p₂ := by
  funext c₂; change (if (owner r₂ p₂).map Sum.inr = some (Sum.inr c₂) then 1 else 0) = _
  simp only [option_map_inr_eq_inr_iff]; rfl

private theorem initStepAssign_alt_inr_inl (r₁ r₂ : CRegex P) (p₂ : Pos r₂) (c₁ : CounterVar r₁) :
    initStepAssign (.alt r₁ r₂) (Sum.inr p₂) (Sum.inl c₁) = 0 := by
  change (if (owner r₂ p₂).map Sum.inr = some (Sum.inl c₁) then 1 else 0) = 0
  simp only [option_map_inr_ne_inl, ↓reduceIte]

private theorem mtr_alt_inl_iff (B : EffectiveBooleanAlgebra A P) (r₁ r₂ : CRegex P)
    (p₁ : Pos r₁) (α : Assign (CounterVar (.alt r₁ r₂))) (w : List A)
    (q : Pos r₁ ⊕ Pos r₂) (β : Assign (CounterVar (.alt r₁ r₂))) :
    (positionCA B (.alt r₁ r₂)).toLTS.MTr (some (Sum.inl p₁), α) w (some q, β) ↔
      ∃ q₁ : Pos r₁, q = Sum.inl q₁ ∧
        (∀ c₂ : CounterVar r₂, β (Sum.inr c₂) = α (Sum.inr c₂)) ∧
        (positionCA B r₁).toLTS.MTr (some p₁, α ∘ Sum.inl) w (some q₁, β ∘ Sum.inl) := by
  induction w generalizing p₁ α with
  | nil =>
    constructor
    · intro hm; cases hm; exact ⟨p₁, rfl, fun _ ↦ rfl, LTS.MTr.refl⟩
    · rintro ⟨q₁, rfl, h₂, hmtr₁⟩
      rw [LTS.MTr.nil_iff] at hmtr₁
      have h1 : some p₁ = some q₁ := congrArg Prod.fst hmtr₁
      have h2 : α ∘ Sum.inl = β ∘ Sum.inl := congrArg Prod.snd hmtr₁
      injection h1 with hpq; subst hpq
      have hαβ : α = β := funext fun c ↦ by
        cases c with
        | inl c₁ => exact congrFun h2 c₁
        | inr c₂ => exact (h₂ c₂).symm
      subst hαβ; exact LTS.MTr.refl
  | cons a ws ih =>
    rw [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨cfgm, hstep, hmtr⟩
      obtain ⟨k, qm, he, ha, hguard, rfl⟩ := (pos_step_iff B (.alt r₁ r₂)).mp hstep
      rcases (mem_followList_alt_iff r₁ r₂ (Sum.inl p₁, k, qm)).mp he with
        ⟨u₁, k', v₁, he₁', heq⟩ | ⟨_, _, _, _, heq⟩
      · injection heq with h1 h2; injection h2 with h2' h3; injection h1 with h1'
        subst h1'; subst h2'; subst h3
        have hstep₁ : (positionCA B r₁).Step (some p₁, α ∘ Sum.inl) a
            (some v₁, (Action.apply (fun c ↦ (mkGuardAction (.alt r₁ r₂)
              (some (Sum.inl p₁)) k (Sum.inl v₁) c).2) α) ∘ Sum.inl) := by
          refine (pos_step_iff B r₁).mpr ⟨k, v₁, he₁', ha, ?_, ?_⟩
          · intro c₁
            have hg := hguard (Sum.inl c₁)
            dsimp only at hg; rwa [mkGuardAction_alt_inl_inl] at hg
          · congr 1; funext c₁
            exact congrArg (fun x ↦ x.2.apply (α (Sum.inl c₁)))
              (mkGuardAction_alt_inl_inl r₁ r₂ p₁ v₁ k c₁)
        obtain ⟨q₁, rfl, h₂, hmtr₁⟩ := (ih v₁ _).mp hmtr
        refine ⟨q₁, rfl, fun c₂ ↦ ?_, LTS.MTr.stepL hstep₁ hmtr₁⟩
        rw [h₂ c₂]
        exact congrArg (fun x ↦ x.2.apply (α (Sum.inr c₂)))
          (mkGuardAction_alt_inl_inr r₁ r₂ p₁ v₁ k c₂)
      · cases heq
    · rintro ⟨q₁, rfl, h₂, hmtr₁⟩
      rw [LTS.MTr.cons_iff] at hmtr₁
      obtain ⟨cfgm, hstep₁, hmtr₁'⟩ := hmtr₁
      obtain ⟨k, v₁, he₁, ha, hguard₁, rfl⟩ := (pos_step_iff B r₁).mp hstep₁
      let α' : Assign (CounterVar (.alt r₁ r₂)) :=
        Action.apply (fun c ↦ (mkGuardAction (.alt r₁ r₂)
          (some (Sum.inl p₁)) k (Sum.inl v₁) c).2) α
      have hstep : (positionCA B (.alt r₁ r₂)).Step (some (Sum.inl p₁), α) a
          (some (Sum.inl v₁), α') := by
        refine (pos_step_iff B (.alt r₁ r₂)).mpr ⟨k, Sum.inl v₁,
          (mem_followList_alt_iff r₁ r₂ _).mpr (Or.inl ⟨p₁, k, v₁, he₁, rfl⟩), ha, ?_, rfl⟩
        intro c
        cases c with
        | inl c₁ => dsimp only; rw [mkGuardAction_alt_inl_inl]; exact hguard₁ c₁
        | inr c₂ => dsimp only; rw [mkGuardAction_alt_inl_inr]; rfl
      have hα₁ : α' ∘ Sum.inl = Action.apply (fun c ↦ (mkGuardAction r₁ (some p₁) k v₁ c).2)
          (α ∘ Sum.inl) := funext fun c₁ ↦
        congrArg (fun x ↦ x.2.apply (α (Sum.inl c₁))) (mkGuardAction_alt_inl_inl r₁ r₂ p₁ v₁ k c₁)
      have hα₂ : ∀ c₂, α' (Sum.inr c₂) = α (Sum.inr c₂) := fun c₂ ↦
        congrArg (fun x ↦ x.2.apply (α (Sum.inr c₂))) (mkGuardAction_alt_inl_inr r₁ r₂ p₁ v₁ k c₂)
      refine ⟨(some (Sum.inl v₁), α'), hstep, (ih v₁ α').mpr ⟨q₁, rfl, ?_, ?_⟩⟩
      · intro c₂; rw [h₂ c₂, hα₂ c₂]
      · rwa [hα₁]

private theorem mtr_alt_inr_iff (B : EffectiveBooleanAlgebra A P) (r₁ r₂ : CRegex P)
    (p₂ : Pos r₂) (α : Assign (CounterVar (.alt r₁ r₂))) (w : List A)
    (q : Pos r₁ ⊕ Pos r₂) (β : Assign (CounterVar (.alt r₁ r₂))) :
    (positionCA B (.alt r₁ r₂)).toLTS.MTr (some (Sum.inr p₂), α) w (some q, β) ↔
      ∃ q₂ : Pos r₂, q = Sum.inr q₂ ∧
        (∀ c₁ : CounterVar r₁, β (Sum.inl c₁) = α (Sum.inl c₁)) ∧
        (positionCA B r₂).toLTS.MTr (some p₂, α ∘ Sum.inr) w (some q₂, β ∘ Sum.inr) := by
  induction w generalizing p₂ α with
  | nil =>
    constructor
    · intro hm; cases hm; exact ⟨p₂, rfl, fun _ ↦ rfl, LTS.MTr.refl⟩
    · rintro ⟨q₂, rfl, h₁, hmtr₂⟩
      rw [LTS.MTr.nil_iff] at hmtr₂
      have hpq : p₂ = q₂ := Option.some.inj (congrArg Prod.fst hmtr₂)
      have h2 : α ∘ Sum.inr = β ∘ Sum.inr := congrArg Prod.snd hmtr₂
      subst hpq
      have hαβ : α = β := funext fun c ↦ by
        cases c with | inl c₁ => exact (h₁ c₁).symm | inr c₂ => exact congrFun h2 c₂
      subst hαβ; exact LTS.MTr.refl
  | cons a ws ih =>
    rw [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨cfgm, hstep, hmtr⟩
      obtain ⟨k, qm, he, ha, hguard, rfl⟩ := (pos_step_iff B (.alt r₁ r₂)).mp hstep
      rcases (mem_followList_alt_iff r₁ r₂ (Sum.inr p₂, k, qm)).mp he with
        ⟨_, _, _, _, heq⟩ | ⟨u₂, k', v₂, he₂', heq⟩
      · cases heq
      · injection heq with h1 h2; injection h2 with h2' h3; injection h1 with h1'
        subst h1'; subst h2'; subst h3
        have hstep₂ : (positionCA B r₂).Step (some p₂, α ∘ Sum.inr) a
            (some v₂, (Action.apply (fun c ↦ (mkGuardAction (.alt r₁ r₂)
              (some (Sum.inr p₂)) k (Sum.inr v₂) c).2) α) ∘ Sum.inr) := by
          refine (pos_step_iff B r₂).mpr ⟨k, v₂, he₂', ha, ?_, ?_⟩
          · intro c₂
            have hg := hguard (Sum.inr c₂)
            dsimp only at hg; rwa [mkGuardAction_alt_inr_inr] at hg
          · congr 1; funext c₂
            exact congrArg (fun x ↦ x.2.apply (α (Sum.inr c₂)))
              (mkGuardAction_alt_inr_inr r₁ r₂ p₂ v₂ k c₂)
        obtain ⟨q₂, rfl, h₁, hmtr₂⟩ := (ih v₂ _).mp hmtr
        refine ⟨q₂, rfl, fun c₁ ↦ ?_, LTS.MTr.stepL hstep₂ hmtr₂⟩
        rw [h₁ c₁]
        exact congrArg (fun x ↦ x.2.apply (α (Sum.inl c₁)))
          (mkGuardAction_alt_inr_inl r₁ r₂ p₂ v₂ k c₁)
    · rintro ⟨q₂, rfl, h₁, hmtr₂⟩
      rw [LTS.MTr.cons_iff] at hmtr₂
      obtain ⟨cfgm, hstep₂, hmtr₂'⟩ := hmtr₂
      obtain ⟨k, v₂, he₂, ha, hguard₂, rfl⟩ := (pos_step_iff B r₂).mp hstep₂
      let α' : Assign (CounterVar (.alt r₁ r₂)) :=
        Action.apply (fun c ↦ (mkGuardAction (.alt r₁ r₂)
          (some (Sum.inr p₂)) k (Sum.inr v₂) c).2) α
      have hstep : (positionCA B (.alt r₁ r₂)).Step (some (Sum.inr p₂), α) a
          (some (Sum.inr v₂), α') := by
        refine (pos_step_iff B (.alt r₁ r₂)).mpr ⟨k, Sum.inr v₂,
          (mem_followList_alt_iff r₁ r₂ _).mpr (Or.inr ⟨p₂, k, v₂, he₂, rfl⟩), ha, ?_, rfl⟩
        intro c
        cases c with
        | inl c₁ => dsimp only; rw [mkGuardAction_alt_inr_inl]; rfl
        | inr c₂ => dsimp only; rw [mkGuardAction_alt_inr_inr]; exact hguard₂ c₂
      have hα₂ : α' ∘ Sum.inr = Action.apply (fun c ↦ (mkGuardAction r₂ (some p₂) k v₂ c).2)
          (α ∘ Sum.inr) := funext fun c₂ ↦
        congrArg (fun x ↦ x.2.apply (α (Sum.inr c₂))) (mkGuardAction_alt_inr_inr r₁ r₂ p₂ v₂ k c₂)
      have hα₁ : ∀ c₁, α' (Sum.inl c₁) = α (Sum.inl c₁) := fun c₁ ↦
        congrArg (fun x ↦ x.2.apply (α (Sum.inl c₁))) (mkGuardAction_alt_inr_inl r₁ r₂ p₂ v₂ k c₁)
      refine ⟨(some (Sum.inr v₂), α'), hstep, (ih v₂ α').mpr ⟨q₂, rfl, ?_, ?_⟩⟩
      · intro c₁; rw [h₁ c₁, hα₁ c₁]
      · rwa [hα₂]

private theorem mtr_concat_inr_iff (B : EffectiveBooleanAlgebra A P) (r₁ r₂ : CRegex P)
    (p₂ : Pos r₂) (α : Assign (CounterVar (.concat r₁ r₂))) (w : List A)
    (q : Pos r₁ ⊕ Pos r₂) (β : Assign (CounterVar (.concat r₁ r₂))) :
    (positionCA B (.concat r₁ r₂)).toLTS.MTr (some (Sum.inr p₂), α) w (some q, β) ↔
      ∃ q₂ : Pos r₂, q = Sum.inr q₂ ∧
        (∀ c₁ : CounterVar r₁, β (Sum.inl c₁) = α (Sum.inl c₁)) ∧
        (positionCA B r₂).toLTS.MTr (some p₂, α ∘ Sum.inr) w (some q₂, β ∘ Sum.inr) := by
  have hstep_eq : ∀ (u₂ : Pos r₂) (γ : Assign (CounterVar (.alt r₁ r₂))) (a : A) cfg',
      (positionCA B (.concat r₁ r₂)).Step (some (Sum.inr u₂), γ) a cfg' ↔
      (positionCA B (.alt r₁ r₂)).Step (some (Sum.inr u₂), γ) a cfg' := by
    intro u₂ γ a cfg'
    refine (pos_step_iff B (.concat r₁ r₂)).trans
      ((exists_congr fun k ↦ exists_congr fun v ↦ and_congr ?_ Iff.rfl).trans
        (pos_step_iff B (.alt r₁ r₂)).symm)
    constructor
    · intro h
      rcases (mem_followList_concat_iff r₁ r₂ (Sum.inr u₂, k, v)).mp h with
        ⟨_, _, _, _, heq⟩ | ⟨x, k', y, h2, heq⟩ | ⟨_, _, _, _, heq⟩
      · cases heq
      · exact (mem_followList_alt_iff r₁ r₂ (Sum.inr u₂, k, v)).mpr (Or.inr ⟨x, k', y, h2, heq⟩)
      · cases heq
    · intro h
      rcases (mem_followList_alt_iff r₁ r₂ (Sum.inr u₂, k, v)).mp h with
        ⟨_, _, _, _, heq⟩ | ⟨x, k', y, h2, heq⟩
      · cases heq
      · exact (mem_followList_concat_iff r₁ r₂ (Sum.inr u₂, k, v)).mpr
          (Or.inr (Or.inl ⟨x, k', y, h2, heq⟩))
  have hmtr_eq : ∀ (w : List A) (u₂ : Pos r₂) (γ : Assign (CounterVar (.alt r₁ r₂))),
      (positionCA B (.concat r₁ r₂)).toLTS.MTr (some (Sum.inr u₂), γ) w (some q, β) ↔
      (positionCA B (.alt r₁ r₂)).toLTS.MTr (some (Sum.inr u₂), γ) w (some q, β) := by
    intro ws
    induction ws with
    | nil => intro _ _; rw [LTS.MTr.nil_iff, LTS.MTr.nil_iff]; rfl
    | cons a bs ih =>
      intro u₂ γ
      rw [LTS.MTr.cons_iff, LTS.MTr.cons_iff]
      refine exists_congr fun cfgm ↦ ⟨fun ⟨hs, hm⟩ ↦ ?_, fun ⟨hs, hm⟩ ↦ ?_⟩
      · have hs' := (hstep_eq u₂ γ a cfgm).mp hs
        obtain ⟨k, v, he, _, _, rfl⟩ := (pos_step_iff B (.alt r₁ r₂)).mp hs'
        rcases (mem_followList_alt_iff r₁ r₂ (Sum.inr u₂, k, v)).mp he with
          ⟨_, _, _, _, heq⟩ | ⟨_, _, v₂, _, heq⟩
        · cases heq
        · injection heq with _ h2; injection h2 with _ h3; subst h3
          exact ⟨hs', (ih v₂ _).mp hm⟩
      · have hs' := (hstep_eq u₂ γ a cfgm).mpr hs
        obtain ⟨k, v, he, _, _, rfl⟩ := (pos_step_iff B (.alt r₁ r₂)).mp hs
        rcases (mem_followList_alt_iff r₁ r₂ (Sum.inr u₂, k, v)).mp he with
          ⟨_, _, _, _, heq⟩ | ⟨_, _, v₂, _, heq⟩
        · cases heq
        · injection heq with _ h2; injection h2 with _ h3; subst h3
          exact ⟨hs', (ih v₂ _).mpr hm⟩
  exact (hmtr_eq w p₂ α).trans (mtr_alt_inr_iff B r₁ r₂ p₂ α w q β)

private theorem mtr_concat_inl_lift (B : EffectiveBooleanAlgebra A P) (r₁ r₂ : CRegex P)
    {p₁ q₁ : Pos r₁} {α₁ β₁ : Assign (CounterVar r₁)} {w : List A}
    (hm : (positionCA B r₁).toLTS.MTr (some p₁, α₁) w (some q₁, β₁)) :
    (positionCA B (.concat r₁ r₂)).toLTS.MTr
      (some (Sum.inl p₁), Sum.elim α₁ (fun _ ↦ 0)) w
      (some (Sum.inl q₁), Sum.elim β₁ (fun _ ↦ 0)) := by
  induction w generalizing p₁ α₁ with
  | nil => cases hm; exact LTS.MTr.refl
  | cons a ws ih =>
    rw [LTS.MTr.cons_iff] at hm ⊢
    obtain ⟨cfgm, hstep₁, hmtr₁⟩ := hm
    obtain ⟨k, v₁, he₁, ha, hguard₁, rfl⟩ := (pos_step_iff B r₁).mp hstep₁
    refine ⟨(some (Sum.inl v₁), Sum.elim
      (Action.apply (fun c ↦ (mkGuardAction r₁ (some p₁) k v₁ c).2) α₁) (fun _ ↦ 0)), ?_, ih hmtr₁⟩
    refine (pos_step_iff B (.concat r₁ r₂)).mpr ⟨k, Sum.inl v₁,
      (mem_followList_concat_iff r₁ r₂ _).mpr (Or.inl ⟨p₁, k, v₁, he₁, rfl⟩), ha, ?_, ?_⟩
    · intro c
      cases c with
      | inl c₁ => dsimp only; rw [mkGuardAction_concat_inl_inl]; exact hguard₁ c₁
      | inr c₂ => dsimp only; rw [mkGuardAction_concat_inl_inr]; rfl
    · congr 1; funext c
      cases c with
      | inl c₁ => exact (congrArg (fun x ↦ x.2.apply (α₁ c₁))
          (mkGuardAction_concat_inl_inl r₁ r₂ p₁ v₁ k c₁)).symm
      | inr c₂ => exact (congrArg (fun x ↦ x.2.apply 0)
          (mkGuardAction_concat_inl_inr r₁ r₂ p₁ v₁ k c₂)).symm

private theorem mtr_concat_inl_split (B : EffectiveBooleanAlgebra A P) (r₁ r₂ : CRegex P)
    {p₁ : Pos r₁} {α : Assign (CounterVar (.concat r₁ r₂))} {w : List A}
    {q : Pos r₁ ⊕ Pos r₂} {β : Assign (CounterVar (.concat r₁ r₂))}
    (hact : ActiveOnly (.concat r₁ r₂) (some (Sum.inl p₁)) α)
    (hm : (positionCA B (.concat r₁ r₂)).toLTS.MTr (some (Sum.inl p₁), α) w (some q, β)) :
    (∃ q₁ : Pos r₁, q = Sum.inl q₁ ∧
      (positionCA B r₁).toLTS.MTr (some p₁, α ∘ Sum.inl) w (some q₁, β ∘ Sum.inl)) ∨
    (∃ (w₁ : List A) (b : A) (w₂ : List A) (u₁ : Pos r₁) (γ₁ : Assign (CounterVar r₁))
        (v₂ q₂ : Pos r₂),
      w = w₁ ++ b :: w₂ ∧ q = Sum.inr q₂ ∧
      (positionCA B r₁).toLTS.MTr (some p₁, α ∘ Sum.inl) w₁ (some u₁, γ₁) ∧
      exitOK r₁ u₁ γ₁ ∧
      v₂ ∈ firstList r₂ ∧ b ∈ B.denote (predOf r₂ v₂) ∧
      (positionCA B r₂).toLTS.MTr (some v₂, initStepAssign r₂ v₂) w₂ (some q₂, β ∘ Sum.inr)) := by
  induction w generalizing p₁ α with
  | nil => cases hm; exact Or.inl ⟨p₁, rfl, LTS.MTr.refl⟩
  | cons a ws ih =>
    rw [LTS.MTr.cons_iff] at hm
    obtain ⟨cfgm, hstep, hmtr⟩ := hm
    have hactm := activeOnly_step B (.concat r₁ r₂) hact hstep
    obtain ⟨k, qm, he, ha, hguard, rfl⟩ := (pos_step_iff B (.concat r₁ r₂)).mp hstep
    rcases (mem_followList_concat_iff r₁ r₂ (Sum.inl p₁, k, qm)).mp he with
      ⟨u₁, k', v₁, he₁', heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨u₁, hu₁, v₂, hv₂, heq⟩
    · injection heq with h1 h2; injection h2 with h2' h3; injection h1 with h1'
      subst h1'; subst h2'; subst h3
      have hstep₁ : (positionCA B r₁).Step (some p₁, α ∘ Sum.inl) a
          (some v₁, (Action.apply (fun c ↦ (mkGuardAction (.concat r₁ r₂)
            (some (Sum.inl p₁)) k (Sum.inl v₁) c).2) α) ∘ Sum.inl) := by
        refine (pos_step_iff B r₁).mpr ⟨k, v₁, he₁', ha, ?_, ?_⟩
        · intro c₁
          have hg := hguard (Sum.inl c₁)
          dsimp only at hg; rwa [mkGuardAction_concat_inl_inl] at hg
        · congr 1; funext c₁
          exact congrArg (fun x ↦ x.2.apply (α (Sum.inl c₁)))
            (mkGuardAction_concat_inl_inl r₁ r₂ p₁ v₁ k c₁)
      rcases ih hactm hmtr with ⟨q₁, rfl, hmtr₁⟩ | ⟨w₁, b, w₂, u, γ₁, v₂, q₂, hw, rfl, h1, hex,
          hv₂, hb, h2⟩
      · exact Or.inl ⟨q₁, rfl, LTS.MTr.stepL hstep₁ hmtr₁⟩
      · exact Or.inr ⟨a :: w₁, b, w₂, u, γ₁, v₂, q₂, by simp [hw], rfl,
          LTS.MTr.stepL hstep₁ h1, hex, hv₂, hb, h2⟩
    · cases heq
    · injection heq with h1 h2; injection h2 with h2' h3; injection h1 with h1'
      subst h1'; subst h2'; subst h3
      have hex : exitOK r₁ p₁ (α ∘ Sum.inl) := by
        refine ⟨hu₁, fun c₁ hc₁ ↦ ?_⟩
        have hgc := hguard (Sum.inl c₁)
        dsimp only at hgc; rw [mkGuardAction_concat_bridge_inl] at hgc
        simp only [hc₁, ↓reduceIte, CounterPred.eval_geLower] at hgc
        exact hgc
      obtain ⟨q₂, rfl, _, hmtr₂⟩ := (mtr_concat_inr_iff B r₁ r₂ v₂ _ ws q β).mp hmtr
      have hinit₂ : (Action.apply (fun c ↦ (mkGuardAction (.concat r₁ r₂)
          (some (Sum.inl p₁)) .normal (Sum.inr v₂) c).2) α) ∘ Sum.inr = initStepAssign r₂ v₂ := by
        funext c₂
        have heq2 : (Action.apply (fun c ↦ (mkGuardAction (.concat r₁ r₂)
            (some (Sum.inl p₁)) .normal (Sum.inr v₂) c).2) α ∘ Sum.inr) c₂ =
            (if owner r₂ v₂ = some c₂ then CounterOp.reset else .nop).apply (α (Sum.inr c₂)) :=
          (congrArg (fun x ↦ x.2.apply (α (Sum.inr c₂)))
            (mkGuardAction_concat_bridge_inr r₁ r₂ p₁ v₂ c₂)).trans (by split_ifs <;> rfl)
        rw [heq2]; simp only [initStepAssign]
        split_ifs with hv2
        · rfl
        · exact hact (Sum.inr c₂) (option_map_inl_ne_inr (owner r₁ p₁) c₂)
      rw [hinit₂] at hmtr₂
      exact Or.inr ⟨[], a, ws, p₁, α ∘ Sum.inl, v₂, q₂, rfl, rfl, LTS.MTr.refl, hex, hv₂, ha, hmtr₂⟩

private theorem mtr_iff_of_step_iff {S L : Type*} {lts₁ lts₂ : LTS S L}
    (hstep : ∀ s₁ a s₂, lts₁.Tr s₁ a s₂ ↔ lts₂.Tr s₁ a s₂) (s₁ s₂ : S) (w : List L) :
    lts₁.MTr s₁ w s₂ ↔ lts₂.MTr s₁ w s₂ :=
  ⟨fun hm ↦ by
    induction hm with
    | refl => exact .refl | stepL hs _ ih => exact .stepL ((hstep _ _ _).mp hs) ih,
   fun hm ↦ by
    induction hm with
    | refl => exact .refl | stepL hs _ ih => exact .stepL ((hstep _ _ _).mpr hs) ih⟩

private theorem closure_edge_guard_action (r : CRegex P)
    {u v : Pos r} {α : Assign (CounterVar r)} (hact : ActiveOnly r (some u) α)
    (hu : u ∈ lastList r) :
    let k : EdgeKind := if (owner r u).isSome ∧ owner r u = owner r v then .resetLoop else .normal
    (Guard.Satisfies α (fun c ↦ (mkGuardAction r (some u) k v c).1) ↔ exitOK r u α) ∧
    Action.apply (fun c ↦ (mkGuardAction r (some u) k v c).2) α = initStepAssign r v := by
  intro k
  refine ⟨⟨fun hg ↦ ⟨hu, fun c hc ↦ ?_⟩, fun ⟨_, hex⟩ c ↦ ?_⟩, funext fun c ↦ ?_⟩
  · have hgc : (mkGuardAction r (some u) k v c).1.eval (α c) = true := hg c
    by_cases hv : owner r v = some c
    · have hk : k = .resetLoop := by simp [k, hc, hv]
      rw [mkGuardAction_of_in_in r (u := some u) (by simpa using hc) hv, hk] at hgc
      exact (CounterPred.eval_geLower _ _).mp hgc
    · rw [mkGuardAction_of_in_out r (u := some u) (by simpa using hc) hv] at hgc
      exact (CounterPred.eval_geLower _ _).mp hgc
  · dsimp only
    by_cases hc : owner r u = some c
    · by_cases hv : owner r v = some c
      · have hk : k = .resetLoop := by simp [k, hc, hv]
        rw [mkGuardAction_of_in_in r (u := some u) (by simpa using hc) hv, hk]
        exact (CounterPred.eval_geLower _ _).mpr (hex c hc)
      · rw [mkGuardAction_of_in_out r (u := some u) (by simpa using hc) hv]
        exact (CounterPred.eval_geLower _ _).mpr (hex c hc)
    · by_cases hv : owner r v = some c
      · rw [mkGuardAction_of_out_in r (u := some u) (by simpa using hc) hv]; rfl
      · rw [mkGuardAction_of_out_out r (u := some u) (by simpa using hc) hv]; rfl
  · rw [Action.apply_eval]
    dsimp only [initStepAssign]
    by_cases hc : owner r u = some c
    · by_cases hv : owner r v = some c
      · have hk : k = .resetLoop := by simp [k, hc, hv]
        rw [mkGuardAction_of_in_in r (u := some u) (by simpa using hc) hv, hk]
        simp [hv]
      · rw [mkGuardAction_of_in_out r (u := some u) (by simpa using hc) hv]
        simp [hv]
    · by_cases hv : owner r v = some c
      · rw [mkGuardAction_of_out_in r (u := some u) (by simpa using hc) hv]
        simp [hv]
      · rw [mkGuardAction_of_out_out r (u := some u) (by simpa using hc) hv]
        simp only [hv, ↓reduceIte, CounterOp.apply_nop]
        exact hact c (by simpa using hc)

private theorem positionCA_plus_lift_mtr (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    {p q : Pos r} {α β : Assign (CounterVar r)} {w : List A}
    (hm : (positionCA B r).toLTS.MTr (some p, α) w (some q, β)) :
    (positionCA B (.plus r)).toLTS.MTr (some p, α) w (some q, β) := by
  induction w generalizing p α with
  | nil => cases hm; exact LTS.MTr.refl
  | cons a ws ih =>
    rw [LTS.MTr.cons_iff] at hm ⊢
    obtain ⟨cfgm, hstep, hmtr⟩ := hm
    obtain ⟨k, v, he, ha, hguard, rfl⟩ := (pos_step_iff B r).mp hstep
    exact ⟨_, (pos_step_iff B (.plus r)).mpr ⟨k, v,
      (mem_followList_plus_iff r _).mpr (Or.inl he), ha, hguard, rfl⟩, ih hmtr⟩

private theorem positionCA_plus_decompose (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    (ws : List A) :
    ∀ (p : Pos r) (α : Assign (CounterVar r)) (q : Pos r) (β : Assign (CounterVar r)),
      ActiveOnly r (some p) α →
      (positionCA B (.plus r)).toLTS.MTr (some p, α) ws (some q, β) →
      exitOK r q β →
      ∃ w₁ w₂, ws = w₁ ++ w₂ ∧
        (∃ q₁ β₁, (positionCA B r).toLTS.MTr (some p, α) w₁ (some q₁, β₁) ∧ exitOK r q₁ β₁) ∧
        w₂ ∈ KStar.kstar (Acceptor.language (positionCA B r)) := by
  induction ws with
  | nil => intro p α q β _ hmtr hex; cases hmtr
           exact ⟨[], [], rfl, ⟨p, α, LTS.MTr.refl, hex⟩, Language.nil_mem_kstar _⟩
  | cons b bs ih =>
    intro p α q β hact hmtr hex
    rw [LTS.MTr.cons_iff] at hmtr
    obtain ⟨cfgm, hstep, hmtr'⟩ := hmtr
    have hactm : ActiveOnly r cfgm.1 cfgm.2 :=
      activeOnly_step B (.plus r) (show ActiveOnly (.plus r) (some p) α from hact) hstep
    obtain ⟨k, v, he, hb, hguard, rfl⟩ := (pos_step_iff B (.plus r)).mp hstep
    rcases (mem_followList_plus_iff r (p, k, v)).mp he with he_old | ⟨u, hu, v', hv', heq⟩
    · have hstep_r := (pos_step_iff B r).mpr ⟨k, v, he_old, hb, hguard, rfl⟩
      obtain ⟨w₁, w₂, hsplit, ⟨q₁, β₁, hmtr₁, hex₁⟩, hw₂⟩ := ih v _ q β hactm hmtr' hex
      exact ⟨b :: w₁, w₂, by simp [hsplit], ⟨q₁, β₁, LTS.MTr.stepL hstep_r hmtr₁, hex₁⟩, hw₂⟩
    · injection heq with h1 h2; injection h2 with h2' h3; subst h1; subst h2'; subst h3
      have hce := closure_edge_guard_action r (v := v) hact hu
      have hmtr'' : (positionCA B (.plus r)).toLTS.MTr (some v, initStepAssign r v) bs
          (some q, β) := hce.2 ▸ hmtr'
      obtain ⟨w₁, w₂, hsplit, ⟨q₁, β₁, hmtr₁, hex₁⟩, hw₂⟩ :=
        ih v (initStepAssign r v) q β (activeOnly_initStepAssign r v) hmtr'' hex
      have hbw₁ : b :: w₁ ∈ Acceptor.language (positionCA B r) :=
        (mem_language_positionCA_cons_iff B r b w₁).mpr ⟨v, hv', hb, q₁, β₁, hmtr₁, hex₁⟩
      have hstar : b :: bs ∈ KStar.kstar (Acceptor.language (positionCA B r)) := by
        rw [hsplit]; change (b :: w₁) ++ w₂ ∈ _
        rw [Language.mem_kstar] at hw₂ ⊢
        obtain ⟨L, rfl, hL⟩ := hw₂
        refine ⟨(b :: w₁) :: L, rfl, fun y hy ↦ ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hbw₁
        · exact hL y hy
      exact ⟨[], b :: bs, rfl, ⟨p, α, LTS.MTr.refl, hce.1.mp hguard⟩, hstar⟩

private theorem positionCA_plus_append (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    {u v : List A} (hu : u ∈ Acceptor.language (positionCA B (.plus r)))
    (hv : v ∈ Acceptor.language (positionCA B r)) :
    u ++ v ∈ Acceptor.language (positionCA B (.plus r)) := by
  cases u with
  | nil =>
    simp only [List.nil_append]
    cases v with
    | nil => exact hu
    | cons b bs =>
      rw [mem_language_positionCA_cons_iff] at hv ⊢
      obtain ⟨p, hp, hb, q, β, hmtr, hex⟩ := hv
      exact ⟨p, hp, hb, q, β, positionCA_plus_lift_mtr B r hmtr, hex⟩
  | cons a as =>
    cases v with
    | nil => simpa using hu
    | cons b bs =>
      rw [mem_language_positionCA_cons_iff] at hu hv
      obtain ⟨p₁, hp₁, ha, q₁, β₁, hmtr₁, hex₁⟩ := hu
      obtain ⟨p₂, hp₂, hb, q₂, β₂, hmtr₂, hex₂⟩ := hv
      rw [List.cons_append, mem_language_positionCA_cons_iff]
      refine ⟨p₁, hp₁, ha, q₂, β₂, ?_, hex₂⟩
      have hact₁ : ActiveOnly r (some q₁) β₁ :=
        activeOnly_mtr B (.plus r) (activeOnly_initStepAssign (.plus r) p₁) hmtr₁
      let k : EdgeKind :=
        if (owner r q₁).isSome ∧ owner r q₁ = owner r p₂ then .resetLoop else .normal
      have hce := closure_edge_guard_action r (v := p₂) hact₁ hex₁.1
      have hbridge : (positionCA B (.plus r)).Step (some q₁, β₁) b
          (some p₂, initStepAssign r p₂) :=
        (pos_step_iff B (.plus r)).mpr ⟨k, p₂,
          (mem_followList_plus_iff r _).mpr (Or.inr ⟨q₁, hex₁.1, p₂, hp₂, rfl⟩),
          hb, hce.1.mpr hex₁, congrArg (Prod.mk (some p₂)) hce.2.symm⟩
      exact hmtr₁.comp _ (LTS.MTr.stepL hbridge (positionCA_plus_lift_mtr B r hmtr₂))

private theorem positionCA_plus_language (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    Acceptor.language (positionCA B (.plus r)) =
      Acceptor.language (positionCA B r) * KStar.kstar (Acceptor.language (positionCA B r)) := by
  ext w
  constructor
  · cases w with
    | nil =>
      rw [mem_language_positionCA_nil_iff]
      exact fun h ↦ Language.append_mem_mul ((mem_language_positionCA_nil_iff B r).mpr h)
        (Language.nil_mem_kstar _)
    | cons a ws =>
      rw [mem_language_positionCA_cons_iff]
      rintro ⟨p, hp, ha, q, β, hmtr, hexit⟩
      obtain ⟨w₁, w₂, hsplit, ⟨q₁, β₁, hmtr₁, hex₁⟩, hw₂⟩ :=
        positionCA_plus_decompose B r ws p (initStepAssign r p) q β
          (activeOnly_initStepAssign r p) hmtr hexit
      rw [hsplit]; change (a :: w₁) ++ w₂ ∈ _
      exact Language.append_mem_mul
        ((mem_language_positionCA_cons_iff B r a w₁).mpr ⟨p, hp, ha, q₁, β₁, hmtr₁, hex₁⟩) hw₂
  · intro hw
    rw [Language.mem_mul] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    obtain ⟨k, hvk⟩ := (mem_kstar_iff_exists_pow _ v).mp hv
    have hu_plus : u ∈ Acceptor.language (positionCA B (.plus r)) := by
      cases u with
      | nil =>
        exact (mem_language_positionCA_nil_iff B (.plus r)).mpr
          ((mem_language_positionCA_nil_iff B r).mp hu)
      | cons a as =>
        rw [mem_language_positionCA_cons_iff] at hu ⊢
        obtain ⟨p, hp, ha, q, β, hmtr, hex⟩ := hu
        exact ⟨p, hp, ha, q, β, positionCA_plus_lift_mtr B r hmtr, hex⟩
    clear hu hv
    induction k generalizing v with
    | zero => rw [pow_zero, Language.mem_one] at hvk; subst hvk; simpa using hu_plus
    | succ k ih =>
      rw [pow_succ, Language.mem_mul] at hvk
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hvk
      rw [← List.append_assoc]; exact positionCA_plus_append B r (ih v₁ hv₁) hv₂

private theorem positionCA_star_language (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    Acceptor.language (positionCA B (.star r)) =
      KStar.kstar (Acceptor.language (positionCA B r)) := by
  have hmtr_eq := mtr_iff_of_step_iff (lts₁ := (positionCA B (.star r)).toLTS)
    (lts₂ := (positionCA B (.plus r)).toLTS) (fun _ _ _ ↦ Iff.rfl)
  ext w
  cases w with
  | nil => rw [mem_language_positionCA_nil_iff]; simp [nullable_star, Language.nil_mem_kstar]
  | cons a ws =>
    have hiff : (a :: ws ∈ Acceptor.language (positionCA B (.plus r))) ↔
        (a :: ws ∈ KStar.kstar (Acceptor.language (positionCA B r))) := by
      rw [positionCA_plus_language, Language.mem_mul]
      refine ⟨fun ⟨u, hu, v, hv, heq⟩ ↦ ?_, fun hstar ↦ ?_⟩
      · rw [← heq, Language.mem_kstar]; rw [Language.mem_kstar] at hv
        obtain ⟨L, rfl, hL⟩ := hv
        refine ⟨u :: L, rfl, fun y hy ↦ ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hu
        · exact hL y hy
      · rw [Language.mem_kstar] at hstar; obtain ⟨L, heq, hL⟩ := hstar
        cases L with
        | nil => simp at heq
        | cons u us =>
          exact ⟨u, hL u (by simp), us.flatten,
            Language.join_mem_kstar (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)), heq.symm⟩
    rw [← hiff, mem_language_positionCA_cons_iff, mem_language_positionCA_cons_iff]
    exact ⟨fun ⟨p, hp, ha, q, β, hmtr, hex⟩ ↦ ⟨p, hp, ha, q, β, (hmtr_eq _ _ _).mp hmtr, hex⟩,
      fun ⟨p, hp, ha, q, β, hmtr, hex⟩ ↦ ⟨p, hp, ha, q, β, (hmtr_eq _ _ _).mpr hmtr, hex⟩⟩

/-! ### Counting-Operator Transport and Main Equivalence Theorem -/

private theorem mem_count_cons_iff_nonempty_pow {L : Language A} [Decidable ([] ∈ L)]
    {l : ℕ} {h : ℕ∞} (hlh : (l : ℕ∞) ≤ h) {a : A} {w : List A} :
    (∃ i : ℕ, l ≤ i ∧ (i : ℕ∞) ≤ h ∧ a :: w ∈ L ^ i) ↔
      ∃ m : ℕ, 1 ≤ m ∧ (if [] ∈ L then 0 else l) ≤ m ∧ (m : ℕ∞) ≤ h ∧
        a :: w ∈ (L - 1) ^ m := by
  classical
  constructor
  · rintro ⟨i, hli, hih, hpow⟩
    obtain ⟨ws, hlen, hflat, hws⟩ := (mem_pow_iff_exists_list L i (a :: w)).mp hpow
    let ws' := ws.filter (fun u ↦ decide (u ≠ []))
    have hflat_aux : ∀ ls : List (List A),
        (ls.filter (fun u ↦ decide (u ≠ []))).flatten = ls.flatten := by
      intro ls
      induction ls with
      | nil => rfl
      | cons u us ih =>
        cases u with
        | nil =>
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            ↓reduceIte, List.flatten_cons, List.nil_append, ih]
        | cons c cs =>
          simp only [List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true,
            ↓reduceIte, List.flatten_cons, ih]
    have hflat' : ws'.flatten = ws.flatten := hflat_aux ws
    have hne : ws' ≠ [] := by
      intro hemp
      rw [hemp, List.flatten_nil] at hflat'
      have h0 : ([] : List A) = a :: w := hflat'.trans hflat.symm
      cases h0
    have hm1 : 1 ≤ ws'.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hne).ne'
    have hmlen : ws'.length ≤ i := hlen ▸ List.length_filter_le _ _
    have hmh : (ws'.length : ℕ∞) ≤ h := le_trans (by exact_mod_cast hmlen) hih
    have hml : (if [] ∈ L then 0 else l) ≤ ws'.length := by
      split_ifs with hnil
      · exact Nat.zero_le _
      · have hfilt : ws' = ws := List.filter_eq_self.mpr (fun u hu ↦ by
          simp only [decide_eq_true_eq]
          intro h0; subst h0; exact hnil (hws [] hu))
        rw [hfilt, hlen]
        exact hli
    refine ⟨ws'.length, hm1, hml, hmh, (mem_pow_iff_exists_list (L - 1) ws'.length (a :: w)).mpr
      ⟨ws', rfl, by rw [hflat', hflat], fun u hu ↦ ?_⟩⟩
    rw [List.mem_filter] at hu
    rw [Language.mem_sub, Language.mem_one]
    exact ⟨hws u hu.1, of_decide_eq_true hu.2⟩
  · rintro ⟨m, _, hlm, hmh, hpow⟩
    have hsub : ∀ k (x : List A), x ∈ (L - 1) ^ k → x ∈ L ^ k := by
      intro k
      induction k with
      | zero => intro x hx; exact hx
      | succ k ih =>
        intro x hx
        rw [pow_succ, Language.mem_mul] at hx ⊢
        obtain ⟨u, hu, v, hv, rfl⟩ := hx
        exact ⟨u, ih u hu, v, ((Language.mem_sub _ _ _).mp hv).1, rfl⟩
    by_cases hnil : [] ∈ L
    · refine ⟨max l m, le_max_left l m, max_le hlh hmh, ?_⟩
      have hle : m ≤ max l m := le_max_right l m
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, pow_add]
      have hnil_d : [] ∈ L ^ d := nil_mem_pow_iff.mpr (Or.inr hnil)
      have hmul := Language.append_mem_mul (hsub m (a :: w) hpow) hnil_d
      rwa [List.append_nil] at hmul
    · simp only [hnil, ↓reduceIte] at hlm
      exact ⟨m, hlm, hmh, hsub m (a :: w) hpow⟩

private theorem counterFree_followList_kind_normal {s : CRegex P} (hs : s.countingHeight = 0)
    {p q : Pos s} {ek : EdgeKind} (he : (p, ek, q) ∈ followList s) : ek = .normal := by
  induction s with
  | eps => simp [followList_eps] at he
  | pred _ => simp [followList_pred] at he
  | alt s₁ s₂ ih₁ ih₂ =>
    simp only [countingHeight_alt] at hs
    rcases (mem_followList_alt_iff s₁ s₂ (p, ek, q)).mp he with
      ⟨_, k₁, _, he₁, heq⟩ | ⟨_, k₂, _, he₂, heq⟩
    · injection heq with _ h2; injection h2 with h2' _; subst h2'; exact ih₁ (by omega) he₁
    · injection heq with _ h2; injection h2 with h2' _; subst h2'; exact ih₂ (by omega) he₂
  | concat s₁ s₂ ih₁ ih₂ =>
    simp only [countingHeight_concat] at hs
    rcases (mem_followList_concat_iff s₁ s₂ (p, ek, q)).mp he with
      ⟨_, k₁, _, he₁, heq⟩ | ⟨_, k₂, _, he₂, heq⟩ | ⟨_, _, _, _, heq⟩
    · injection heq with _ h2; injection h2 with h2' _; subst h2'; exact ih₁ (by omega) he₁
    · injection heq with _ h2; injection h2 with h2' _; subst h2'; exact ih₂ (by omega) he₂
    · exact (Prod.mk.inj (Prod.mk.inj heq).2).1
  | star s' ih' =>
    rcases (mem_followList_star_iff s' (p, ek, q)).mp he with h₁ | ⟨u, _, _, _, heq⟩
    · exact ih' hs h₁
    · have h2' : ek = _ := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have ho : owner s' u = none := owner_eq_none_of_height_zero hs u
      simpa [ho] using h2'
  | plus s' ih' =>
    rcases (mem_followList_plus_iff s' (p, ek, q)).mp he with h₁ | ⟨u, _, _, _, heq⟩
    · exact ih' hs h₁
    · have h2' : ek = _ := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have ho : owner s' u = none := owner_eq_none_of_height_zero hs u
      simpa [ho] using h2'
  | opt s' ih' => exact ih' hs he
  | count _ _ _ _ => simp [countingHeight_count] at hs

private theorem mkGuardAction_count_normal {s : CRegex P} {l : ℕ} {h : ℕ∞} {hlh : (l : ℕ∞) ≤ h}
    (hh : h ≠ 0) (p v : Pos s) :
    mkGuardAction (.count s l h hlh) (some p : PosState (.count s l h hlh)) .normal
      (v : Pos (.count s l h hlh)) (Sum.inl () : CounterVar (.count s l h hlh)) = (.top, .nop) := by
  change (if (if h = 0 then none else some (Sum.inl ())) = some (Sum.inl ()) then
      if (if h = 0 then none else some (Sum.inl ())) = some (Sum.inl ()) then
        (CounterPred.top, CounterOp.nop) else _ else _) = _
  simp [hh]

private theorem mkGuardAction_count_inc {s : CRegex P} {l : ℕ} {h : ℕ∞} {hlh : (l : ℕ∞) ≤ h}
    (hh : h ≠ 0) (p v : Pos s) :
    mkGuardAction (.count s l h hlh) (some p : PosState (.count s l h hlh)) .incLoop
      (v : Pos (.count s l h hlh)) (Sum.inl () : CounterVar (.count s l h hlh)) =
      (.ltUpper h, .inc) := by
  change (if (if h = 0 then none else some (Sum.inl ())) = some (Sum.inl ()) then
      if (if h = 0 then none else some (Sum.inl ())) = some (Sum.inl ()) then
        (CounterPred.ltUpper h, CounterOp.inc) else _ else _) = _
  simp [hh]

private theorem mtr_count_decompose (B : EffectiveBooleanAlgebra A P) {s : CRegex P}
    (hs : s.countingHeight = 0) (l : ℕ) (h : ℕ∞) (hlh : (l : ℕ∞) ≤ h) (hh : h ≠ 0)
    (ws : List A) :
    ∀ (p : Pos s) (k : ℕ) (q : Pos s) (m : ℕ),
      (positionCA B (.count s l h hlh)).toLTS.MTr
        (some p, fun _ ↦ k) ws (some q, fun _ ↦ m) →
      q ∈ lastList s →
      k ≤ m ∧ (m = k ∨ (m : ℕ∞) ≤ h) ∧
      ∃ (w₁ w₂ : List A) (q₁ : Pos s),
        ws = w₁ ++ w₂ ∧
        (positionCA B s).toLTS.MTr (some p, CounterAutomaton.initAssign) w₁
          (some q₁, CounterAutomaton.initAssign) ∧
        q₁ ∈ lastList s ∧
        w₂ ∈ (Acceptor.language (positionCA B s) - 1) ^ (m - k) := by
  have hempty := isEmpty_counterVar_of_height_zero hs
  have hassign_s : ∀ (α : Assign (CounterVar s)), α = CounterAutomaton.initAssign := by
    intro α; funext c; exact hempty.elim c
  induction ws with
  | nil =>
    intro p k q m hmtr hq
    rw [LTS.MTr.nil_iff] at hmtr
    have hpq : p = q := Option.some.inj (congrArg Prod.fst hmtr)
    have hkm : k = m := congrFun (congrArg Prod.snd hmtr) (Sum.inl ())
    subst hpq; subst hkm
    exact ⟨le_rfl, Or.inl rfl, [], [], p, rfl, LTS.MTr.refl, hq, by simp⟩
  | cons b bs ih =>
    intro p k q m hmtr hq
    rw [LTS.MTr.cons_iff] at hmtr
    obtain ⟨cfgm, hstep, hmtr'⟩ := hmtr
    obtain ⟨ek, v, he, hb, hguard, rfl⟩ := (pos_step_iff B (.count s l h hlh)).mp hstep
    rcases ((mem_followList_count_iff s l h hlh (p, ek, v)).mp he).2 with
      he_old | ⟨u, hu, v', hv', heq⟩
    · have hek : ek = .normal := counterFree_followList_kind_normal hs he_old
      subst hek
      have hact_eq : Action.apply (fun c ↦
          (mkGuardAction (.count s l h hlh) (some p) .normal v c).2) (fun _ ↦ k) = fun _ ↦ k := by
        funext c
        cases c with
        | inl u => cases u; exact congrArg (fun x ↦ x.2.apply k) (mkGuardAction_count_normal hh p v)
        | inr c' => exact hempty.elim c'
      have hmtr'' : (positionCA B (.count s l h hlh)).toLTS.MTr
          (some v, fun _ ↦ k) bs (some q, fun _ ↦ m) := hact_eq ▸ hmtr'
      obtain ⟨hkm, hmh, w₁, w₂, q₁, hsplit, hmtr_s, hq₁, hw₂⟩ := ih v k q m hmtr'' hq
      have hstep_s : (positionCA B s).Step (some p, CounterAutomaton.initAssign) b
          (some v, CounterAutomaton.initAssign) :=
        (pos_step_iff B s).mpr ⟨.normal, v, he_old, hb, fun c ↦ hempty.elim c,
          congrArg (Prod.mk (some v)) (hassign_s _).symm⟩
      exact ⟨hkm, hmh, b :: w₁, w₂, q₁, by simp [hsplit],
        LTS.MTr.stepL hstep_s hmtr_s, hq₁, hw₂⟩
    · injection heq with h1 h2; injection h2 with h2' h3
      subst h1; subst h2'; subst h3
      have hlt : (k : ℕ∞) < h := by
        have hgc := hguard (Sum.inl ())
        have heq1 : ((mkGuardAction (.count s l h hlh) (some p) .incLoop v (Sum.inl ())).1.eval k) =
            (CounterPred.ltUpper h).eval k :=
          congrArg (fun x ↦ x.1.eval k) (mkGuardAction_count_inc hh p v)
        exact (CounterPred.eval_ltUpper h k).mp (heq1 ▸ hgc)
      have hact_eq : Action.apply (fun c ↦
          (mkGuardAction (.count s l h hlh) (some p) .incLoop v c).2) (fun _ ↦ k) =
          fun _ ↦ k + 1 := by
        funext c
        cases c with
        | inl u => cases u; exact congrArg (fun x ↦ x.2.apply k) (mkGuardAction_count_inc hh p v)
        | inr c' => exact hempty.elim c'
      have hmtr'' : (positionCA B (.count s l h hlh)).toLTS.MTr
          (some v, fun _ ↦ k + 1) bs (some q, fun _ ↦ m) := hact_eq ▸ hmtr'
      obtain ⟨hkm', hmh', w₁, w₂, q₁, hsplit, hmtr_s, hq₁, hw₂⟩ := ih v (k + 1) q m hmtr'' hq
      have hkm : k ≤ m := by omega
      have hmh : (m : ℕ∞) ≤ h := by
        rcases hmh' with rfl | hm'
        · cases h with
          | top => exact le_top
          | coe n =>
            have hkn : k < n := by exact_mod_cast hlt
            exact_mod_cast Nat.succ_le_of_lt hkn
        · exact hm'
      have hbw₁ : b :: w₁ ∈ Acceptor.language (positionCA B s) - 1 := by
        rw [Language.mem_sub, Language.mem_one]
        refine ⟨(mem_language_positionCA_cons_iff B s b w₁).mpr ?_, List.cons_ne_nil b w₁⟩
        refine ⟨v, hv', hb, q₁, CounterAutomaton.initAssign, ?_, hq₁, fun c _ ↦ hempty.elim c⟩
        rwa [hassign_s (initStepAssign s v)]
      have hdiff : m - k = (m - (k + 1)) + 1 := by omega
      have hpow : b :: bs ∈ (Acceptor.language (positionCA B s) - 1) ^ (m - k) := by
        rw [hsplit, hdiff, pow_succ']
        exact Language.append_mem_mul hbw₁ hw₂
      exact ⟨hkm, Or.inr hmh, [], b :: bs, p, rfl, LTS.MTr.refl, hu, hpow⟩

private theorem mtr_count_lift_s (B : EffectiveBooleanAlgebra A P) {s : CRegex P}
    (hs : s.countingHeight = 0) (l : ℕ) (h : ℕ∞) (hlh : (l : ℕ∞) ≤ h) (hh : h ≠ 0)
    (k : ℕ) {p q : Pos s} {w : List A}
    (hm : (positionCA B s).toLTS.MTr
      (some p, CounterAutomaton.initAssign) w (some q, CounterAutomaton.initAssign)) :
    (positionCA B (.count s l h hlh)).toLTS.MTr (some p, fun _ ↦ k) w (some q, fun _ ↦ k) := by
  have hempty := isEmpty_counterVar_of_height_zero hs
  have hassign_s : ∀ (α : Assign (CounterVar s)), α = CounterAutomaton.initAssign := by
    intro α; funext c; exact hempty.elim c
  induction w generalizing p with
  | nil => cases hm; exact LTS.MTr.refl
  | cons a ws ih =>
    rw [LTS.MTr.cons_iff] at hm ⊢
    obtain ⟨cfgm, hstep, hmtr⟩ := hm
    obtain ⟨ek, v, he, ha, _, rfl⟩ := (pos_step_iff B s).mp hstep
    rw [hassign_s (Action.apply _ _)] at hmtr
    have hek : ek = .normal := counterFree_followList_kind_normal hs he
    subst hek
    refine ⟨(some v, fun _ ↦ k), ?_, ih hmtr⟩
    refine (pos_step_iff B (.count s l h hlh)).mpr ⟨.normal, v,
      (mem_followList_count_iff s l h hlh _).mpr ⟨hh, Or.inl he⟩, ha, ?_, ?_⟩
    · intro c
      cases c with
      | inl u => cases u; dsimp only; rw [mkGuardAction_count_normal hh]; rfl
      | inr c' => exact hempty.elim c'
    · congr 1; funext c
      cases c with
      | inl u =>
        cases u
        change k = ((mkGuardAction (.count s l h hlh) (some p) .normal v (Sum.inl ())).2).apply k
        rw [mkGuardAction_count_normal hh]; rfl
      | inr c' => exact hempty.elim c'

private theorem mtr_count_build (B : EffectiveBooleanAlgebra A P) {s : CRegex P}
    (hs : s.countingHeight = 0) (l : ℕ) (h : ℕ∞) (hlh : (l : ℕ∞) ≤ h) (hh : h ≠ 0) :
    ∀ (d k : ℕ) (w : List A),
      ((k + d : ℕ) : ℕ∞) ≤ h →
      w ∈ (Acceptor.language (positionCA B s) - 1) ^ (d + 1) →
      ∃ (p : Pos s) (a : A) (ws : List A) (q : Pos s),
        w = a :: ws ∧ p ∈ firstList s ∧ a ∈ B.denote (predOf s p) ∧ q ∈ lastList s ∧
        (positionCA B (.count s l h hlh)).toLTS.MTr
          (some p, fun _ ↦ k) ws (some q, fun _ ↦ k + d) := by
  have hempty := isEmpty_counterVar_of_height_zero hs
  have hassign_s : ∀ (α : Assign (CounterVar s)), α = CounterAutomaton.initAssign := by
    intro α; funext c; exact hempty.elim c
  intro d
  induction d with
  | zero =>
    intro k w _ hw
    rw [pow_one, Language.mem_sub, Language.mem_one] at hw
    cases w with
    | nil => exact absurd rfl hw.2
    | cons a ws =>
      obtain ⟨p, hp, ha, q, β, hmtr, hex⟩ := (mem_language_positionCA_cons_iff B s a ws).mp hw.1
      rw [hassign_s (initStepAssign s p), hassign_s β] at hmtr
      exact ⟨p, a, ws, q, rfl, hp, ha, hex.1, mtr_count_lift_s B hs l h hlh hh k hmtr⟩
  | succ d ih =>
    intro k w hkh hw
    rw [pow_succ', Language.mem_mul] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    rw [Language.mem_sub, Language.mem_one] at hu
    cases u with
    | nil => exact absurd rfl hu.2
    | cons a as =>
      obtain ⟨p₁, hp₁, ha, q₁, β₁, hmtr₁, hex₁⟩ :=
        (mem_language_positionCA_cons_iff B s a as).mp hu.1
      rw [hassign_s (initStepAssign s p₁), hassign_s β₁] at hmtr₁
      have hkh' : ((k + 1 + d : ℕ) : ℕ∞) ≤ h := by convert hkh using 2; omega
      obtain ⟨p₂, b, bs, q₂, rfl, hp₂, hb, hq₂, hmtr₂⟩ := ih (k + 1) v hkh' hv
      have hlt : (k : ℕ∞) < h := by
        cases h with
        | top => exact ENat.natCast_lt_top k
        | coe n =>
          have hle : k + (d + 1) ≤ n := by exact_mod_cast hkh
          have : k < n := by omega
          exact_mod_cast this
      have hstep_inc : (positionCA B (.count s l h hlh)).Step
          (some q₁, fun _ ↦ k) b (some p₂, fun _ ↦ k + 1) := by
        refine (pos_step_iff B (.count s l h hlh)).mpr ⟨.incLoop, p₂,
          (mem_followList_count_iff s l h hlh _).mpr ⟨hh, Or.inr ⟨q₁, hex₁.1, p₂, hp₂, rfl⟩⟩,
          hb, ?_, ?_⟩
        · intro c
          cases c with
          | inl u =>
            cases u; dsimp only; rw [mkGuardAction_count_inc hh]
            exact (CounterPred.eval_ltUpper h k).mpr hlt
          | inr c' => exact hempty.elim c'
        · congr 1; funext c
          cases c with
          | inl u =>
            cases u
            change k + 1 =
              ((mkGuardAction (.count s l h hlh) (some q₁) .incLoop p₂ (Sum.inl ())).2).apply k
            rw [mkGuardAction_count_inc hh]; rfl
          | inr c' => exact hempty.elim c'
      have hmtr_all : (positionCA B (.count s l h hlh)).toLTS.MTr
          (some p₁, fun _ ↦ k) (as ++ b :: bs) (some q₂, fun _ ↦ k + (d + 1)) := by
        have hm1 := mtr_count_lift_s B hs l h hlh hh k hmtr₁
        have hm2 := LTS.MTr.stepL hstep_inc hmtr₂
        have heq : k + 1 + d = k + (d + 1) := by omega
        rw [heq] at hm2
        exact hm1.comp _ hm2
      exact ⟨p₁, a, as ++ b :: bs, q₂, rfl, hp₁, ha, hq₂, hmtr_all⟩

private theorem exit_bound_inl {r₁ r₂ : CRegex P} {q₁ : Pos r₁} {β₁ : Assign (CounterVar r₁)}
    (h : ∀ c₁, owner r₁ q₁ = some c₁ → effLow r₁ c₁ ≤ β₁ c₁) (c : CounterVar r₁ ⊕ CounterVar r₂) :
    (owner r₁ q₁).map Sum.inl = some c →
      Sum.elim (effLow r₁) (effLow r₂) c ≤ Sum.elim β₁ (fun _ ↦ 0) c := by
  intro hc
  cases c with
  | inl c₁ =>
    have hc₁ := (option_map_inl_eq_inl_iff (β := CounterVar r₂) (owner r₁ q₁) c₁).mp hc
    exact h c₁ hc₁
  | inr c₂ => exact absurd hc (option_map_inl_ne_inr _ c₂)

private theorem exit_bound_inr {r₁ r₂ : CRegex P} {q₂ : Pos r₂} {β₂ : Assign (CounterVar r₂)}
    (h : ∀ c₂, owner r₂ q₂ = some c₂ → effLow r₂ c₂ ≤ β₂ c₂) (c : CounterVar r₁ ⊕ CounterVar r₂) :
    (owner r₂ q₂).map Sum.inr = some c →
      Sum.elim (effLow r₁) (effLow r₂) c ≤ Sum.elim (fun _ ↦ 0) β₂ c := by
  intro hc
  cases c with
  | inl c₁ => exact absurd hc (option_map_inr_ne_inl _ c₁)
  | inr c₂ =>
    have hc₂ := (option_map_inr_eq_inr_iff (α := CounterVar r₁) (owner r₂ q₂) c₂).mp hc
    exact h c₂ hc₂

private theorem positionCA_alt_language (B : EffectiveBooleanAlgebra A P) (r₁ r₂ : CRegex P) :
    Acceptor.language (positionCA B (.alt r₁ r₂)) =
      Acceptor.language (positionCA B r₁) + Acceptor.language (positionCA B r₂) := by
  ext w
  cases w with
  | nil =>
    rw [Language.mem_add, mem_language_positionCA_nil_iff, mem_language_positionCA_nil_iff,
      mem_language_positionCA_nil_iff]
    simp [nullable_alt]
  | cons a ws =>
    rw [Language.mem_add, mem_language_positionCA_cons_iff,
      mem_language_positionCA_cons_iff, mem_language_positionCA_cons_iff]
    constructor
    · rintro ⟨p, hp, ha, q, β, hmtr, hex⟩
      rcases (mem_firstList_alt_iff r₁ r₂ p).mp hp with ⟨p₁, hp₁, rfl⟩ | ⟨p₂, hp₂, rfl⟩
      · obtain ⟨q₁, rfl, _, hmtr₁⟩ := (mtr_alt_inl_iff B r₁ r₂ p₁ _ ws q β).mp hmtr
        rw [initStepAssign_alt_inl_inl] at hmtr₁
        refine Or.inl ⟨p₁, hp₁, ha, q₁, β ∘ Sum.inl, hmtr₁, ?_,
          fun c₁ hc₁ ↦ hex.2 (Sum.inl c₁) (congrArg (Option.map Sum.inl) hc₁)⟩
        rcases (mem_lastList_alt_iff r₁ r₂ (Sum.inl q₁)).mp hex.1 with ⟨x, hx, hxx⟩ | ⟨_, _, hxx⟩
        · injection hxx with hxx'; rwa [hxx']
        · cases hxx
      · obtain ⟨q₂, rfl, _, hmtr₂⟩ := (mtr_alt_inr_iff B r₁ r₂ p₂ _ ws q β).mp hmtr
        rw [initStepAssign_alt_inr_inr] at hmtr₂
        refine Or.inr ⟨p₂, hp₂, ha, q₂, β ∘ Sum.inr, hmtr₂, ?_,
          fun c₂ hc₂ ↦ hex.2 (Sum.inr c₂) (congrArg (Option.map Sum.inr) hc₂)⟩
        rcases (mem_lastList_alt_iff r₁ r₂ (Sum.inr q₂)).mp hex.1 with ⟨_, _, hxx⟩ | ⟨x, hx, hxx⟩
        · cases hxx
        · injection hxx with hxx'; rwa [hxx']
    · rintro (⟨p₁, hp₁, ha, q₁, β₁, hmtr₁, hex₁⟩ | ⟨p₂, hp₂, ha, q₂, β₂, hmtr₂, hex₂⟩)
      · refine ⟨Sum.inl p₁, (mem_firstList_alt_iff r₁ r₂ _).mpr (Or.inl ⟨p₁, hp₁, rfl⟩), ha,
          Sum.inl q₁, Sum.elim β₁ (fun _ ↦ 0), ?_,
          (mem_lastList_alt_iff r₁ r₂ _).mpr (Or.inl ⟨q₁, hex₁.1, rfl⟩), exit_bound_inl hex₁.2⟩
        refine (mtr_alt_inl_iff B r₁ r₂ p₁ _ ws (Sum.inl q₁) _).mpr
          ⟨q₁, rfl, fun c₂ ↦ (initStepAssign_alt_inl_inr r₁ r₂ p₁ c₂).symm, ?_⟩
        rw [initStepAssign_alt_inl_inl]; exact hmtr₁
      · refine ⟨Sum.inr p₂, (mem_firstList_alt_iff r₁ r₂ _).mpr (Or.inr ⟨p₂, hp₂, rfl⟩), ha,
          Sum.inr q₂, Sum.elim (fun _ ↦ 0) β₂, ?_,
          (mem_lastList_alt_iff r₁ r₂ _).mpr (Or.inr ⟨q₂, hex₂.1, rfl⟩), exit_bound_inr hex₂.2⟩
        refine (mtr_alt_inr_iff B r₁ r₂ p₂ _ ws (Sum.inr q₂) _).mpr
          ⟨q₂, rfl, fun c₁ ↦ (initStepAssign_alt_inr_inl r₁ r₂ p₂ c₁).symm, ?_⟩
        rw [initStepAssign_alt_inr_inr]; exact hmtr₂

private theorem positionCA_concat_language (B : EffectiveBooleanAlgebra A P) (r₁ r₂ : CRegex P) :
    Acceptor.language (positionCA B (.concat r₁ r₂)) =
      Acceptor.language (positionCA B r₁) * Acceptor.language (positionCA B r₂) := by
  ext w
  cases w with
  | nil =>
    rw [mem_language_positionCA_nil_iff, Language.mem_mul]
    simp only [nullable_concat, Bool.and_eq_true]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨[], (mem_language_positionCA_nil_iff B r₁).mpr h₁,
        [], (mem_language_positionCA_nil_iff B r₂).mpr h₂, rfl⟩
    · rintro ⟨u, hu, v, hv, heq⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp heq
      exact ⟨(mem_language_positionCA_nil_iff B r₁).mp hu,
        (mem_language_positionCA_nil_iff B r₂).mp hv⟩
  | cons a ws =>
    rw [Language.mem_mul]
    constructor
    · rw [mem_language_positionCA_cons_iff]
      rintro ⟨p, hp, ha, q, β, hmtr, hex⟩
      rcases (mem_firstList_concat_iff r₁ r₂ p).mp hp with
        ⟨p₁, hp₁', rfl⟩ | ⟨hn₁, p₂, hp₂', rfl⟩
      · have hinit₁ : initStepAssign (.concat r₁ r₂) (Sum.inl p₁) ∘ Sum.inl =
            initStepAssign r₁ p₁ := initStepAssign_alt_inl_inl r₁ r₂ p₁
        rcases mtr_concat_inl_split B r₁ r₂
            (activeOnly_initStepAssign (.concat r₁ r₂) (Sum.inl p₁)) hmtr with
          ⟨q₁, rfl, hmtr₁⟩ | ⟨w₁, b, w₂, u₁, γ₁, v₂, q₂, hsplit, rfl, hmtr₁, hex₁, hv₂, hb,
            hmtr₂⟩
        · rw [hinit₁] at hmtr₁
          rcases (mem_lastList_concat_iff r₁ r₂ (Sum.inl q₁)).mp hex.1 with
            ⟨hn₂, x, hx, hxx⟩ | ⟨_, _, hxx⟩
          · injection hxx with hxx'; subst hxx'
            refine ⟨a :: ws, ?_, [], (mem_language_positionCA_nil_iff B r₂).mpr hn₂, by simp⟩
            exact (mem_language_positionCA_cons_iff B r₁ a ws).mpr
              ⟨p₁, hp₁', ha, q₁, β ∘ Sum.inl, hmtr₁, hx, fun c₁ hc₁ ↦
                hex.2 (Sum.inl c₁) (congrArg (Option.map Sum.inl) hc₁)⟩
          · cases hxx
        · rw [hinit₁] at hmtr₁
          have hq₂ : q₂ ∈ lastList r₂ := by
            rcases (mem_lastList_concat_iff r₁ r₂ (Sum.inr q₂)).mp hex.1 with
              ⟨_, _, _, hxx⟩ | ⟨x, hx, hxx⟩
            · cases hxx
            · injection hxx with hxx'; rwa [hxx']
          refine ⟨a :: w₁, ?_, b :: w₂, ?_, by simp [hsplit]⟩
          · exact (mem_language_positionCA_cons_iff B r₁ a w₁).mpr
              ⟨p₁, hp₁', ha, u₁, γ₁, hmtr₁, hex₁⟩
          · exact (mem_language_positionCA_cons_iff B r₂ b w₂).mpr
              ⟨v₂, hv₂, hb, q₂, β ∘ Sum.inr, hmtr₂, hq₂, fun c₂ hc₂ ↦
                hex.2 (Sum.inr c₂) (congrArg (Option.map Sum.inr) hc₂)⟩
      · obtain ⟨q₂, rfl, _, hmtr₂⟩ := (mtr_concat_inr_iff B r₁ r₂ p₂ _ ws q β).mp hmtr
        have hinit₂ : initStepAssign (.concat r₁ r₂) (Sum.inr p₂) ∘ Sum.inr =
            initStepAssign r₂ p₂ := initStepAssign_alt_inr_inr r₁ r₂ p₂
        rw [hinit₂] at hmtr₂
        have hq₂ : q₂ ∈ lastList r₂ := by
          rcases (mem_lastList_concat_iff r₁ r₂ (Sum.inr q₂)).mp hex.1 with
            ⟨_, _, _, hxx⟩ | ⟨x, hx, hxx⟩
          · cases hxx
          · injection hxx with hxx'; rwa [hxx']
        refine ⟨[], (mem_language_positionCA_nil_iff B r₁).mpr hn₁, a :: ws, ?_, rfl⟩
        exact (mem_language_positionCA_cons_iff B r₂ a ws).mpr
          ⟨p₂, hp₂', ha, q₂, β ∘ Sum.inr, hmtr₂, hq₂, fun c₂ hc₂ ↦
            hex.2 (Sum.inr c₂) (congrArg (Option.map Sum.inr) hc₂)⟩
    · rintro ⟨u, hu, v, hv, heq⟩
      cases u with
      | nil =>
        simp only [List.nil_append] at heq; subst heq
        have hn₁ : nullable r₁ = true := (mem_language_positionCA_nil_iff B r₁).mp hu
        obtain ⟨p₂, hp₂, ha, q₂, β₂, hmtr₂, hex₂⟩ :=
          (mem_language_positionCA_cons_iff B r₂ a ws).mp hv
        rw [mem_language_positionCA_cons_iff]
        refine ⟨Sum.inr p₂, (mem_firstList_concat_iff r₁ r₂ _).mpr (Or.inr ⟨hn₁, p₂, hp₂, rfl⟩),
          ha, Sum.inr q₂, Sum.elim (fun _ ↦ 0) β₂, ?_,
          (mem_lastList_concat_iff r₁ r₂ _).mpr (Or.inr ⟨q₂, hex₂.1, rfl⟩), exit_bound_inr hex₂.2⟩
        refine (mtr_concat_inr_iff B r₁ r₂ p₂ _ ws (Sum.inr q₂) _).mpr
          ⟨q₂, rfl, fun c₁ ↦ (initStepAssign_alt_inr_inl r₁ r₂ p₂ c₁).symm, ?_⟩
        have hinit₂ : initStepAssign (.concat r₁ r₂) (Sum.inr p₂) ∘ Sum.inr =
            initStepAssign r₂ p₂ := initStepAssign_alt_inr_inr r₁ r₂ p₂
        rw [hinit₂]; exact hmtr₂
      | cons a' w₁ =>
        injection heq with ha' hws; subst a'
        have hinit_elim : ∀ (p₁ : Pos r₁),
            initStepAssign (.concat r₁ r₂) (Sum.inl p₁) =
              Sum.elim (initStepAssign r₁ p₁) (fun _ ↦ 0) := by
          intro p₁; funext c
          cases c with
          | inl c₁ => exact congrFun (initStepAssign_alt_inl_inl r₁ r₂ p₁) c₁
          | inr c₂ => exact initStepAssign_alt_inl_inr r₁ r₂ p₁ c₂
        cases v with
        | nil =>
          change w₁ ++ [] = ws at hws; rw [List.append_nil] at hws; subst hws
          have hn₂ : nullable r₂ = true := (mem_language_positionCA_nil_iff B r₂).mp hv
          obtain ⟨p₁, hp₁, ha, q₁, β₁, hmtr₁, hex₁⟩ :=
            (mem_language_positionCA_cons_iff B r₁ a w₁).mp hu
          rw [mem_language_positionCA_cons_iff]
          refine ⟨Sum.inl p₁, (mem_firstList_concat_iff r₁ r₂ _).mpr (Or.inl ⟨p₁, hp₁, rfl⟩),
            ha, Sum.inl q₁, Sum.elim β₁ (fun _ ↦ 0), ?_,
            (mem_lastList_concat_iff r₁ r₂ _).mpr (Or.inl ⟨hn₂, q₁, hex₁.1, rfl⟩),
            exit_bound_inl hex₁.2⟩
          rw [hinit_elim p₁]
          exact mtr_concat_inl_lift B r₁ r₂ hmtr₁
        | cons b w₂ =>
          subst hws
          obtain ⟨p₁, hp₁, ha, q₁, β₁, hmtr₁, hex₁⟩ :=
            (mem_language_positionCA_cons_iff B r₁ a w₁).mp hu
          obtain ⟨p₂, hp₂, hb, q₂, β₂, hmtr₂, hex₂⟩ :=
            (mem_language_positionCA_cons_iff B r₂ b w₂).mp hv
          rw [mem_language_positionCA_cons_iff]
          refine ⟨Sum.inl p₁, (mem_firstList_concat_iff r₁ r₂ _).mpr (Or.inl ⟨p₁, hp₁, rfl⟩),
            ha, Sum.inr q₂, Sum.elim (fun _ ↦ 0) β₂, ?_,
            (mem_lastList_concat_iff r₁ r₂ _).mpr (Or.inr ⟨q₂, hex₂.1, rfl⟩), exit_bound_inr hex₂.2⟩
          have hm1 : (positionCA B (.concat r₁ r₂)).toLTS.MTr
              (some (Sum.inl p₁), initStepAssign (.concat r₁ r₂) (Sum.inl p₁)) w₁
              (some (Sum.inl q₁), Sum.elim β₁ (fun _ ↦ 0)) := by
            rw [hinit_elim p₁]; exact mtr_concat_inl_lift B r₁ r₂ hmtr₁
          have hbridge : (positionCA B (.concat r₁ r₂)).Step
              (some (Sum.inl q₁), Sum.elim β₁ (fun _ ↦ 0)) b
              (some (Sum.inr p₂), Sum.elim (fun _ ↦ 0) (initStepAssign r₂ p₂)) := by
            refine (pos_step_iff B (.concat r₁ r₂)).mpr ⟨.normal, Sum.inr p₂,
              (mem_followList_concat_iff r₁ r₂ _).mpr
                (Or.inr (Or.inr ⟨q₁, hex₁.1, p₂, hp₂, rfl⟩)), hb, ?_, ?_⟩
            · intro c
              cases c with
              | inl c₁ =>
                dsimp only; rw [mkGuardAction_concat_bridge_inl]
                split_ifs with hq1
                · exact (CounterPred.eval_geLower _ _).mpr (hex₁.2 c₁ hq1)
                · rfl
              | inr c₂ =>
                dsimp only; rw [mkGuardAction_concat_bridge_inr]; split_ifs <;> rfl
            · congr 1; funext c
              cases c with
              | inl c₁ =>
                change (0 : ℕ) = ((mkGuardAction (.concat r₁ r₂) (some (Sum.inl q₁)) .normal
                  (Sum.inr p₂) (Sum.inl c₁)).2).apply (β₁ c₁)
                rw [mkGuardAction_concat_bridge_inl]
                split_ifs with hq1
                · rfl
                · exact (activeOnly_mtr B r₁ (activeOnly_initStepAssign r₁ p₁) hmtr₁ c₁
                    (by simpa using hq1)).symm
              | inr c₂ =>
                change initStepAssign r₂ p₂ c₂ = ((mkGuardAction (.concat r₁ r₂)
                  (some (Sum.inl q₁)) .normal (Sum.inr p₂) (Sum.inr c₂)).2).apply 0
                dsimp only [initStepAssign]
                rw [mkGuardAction_concat_bridge_inr]
                split_ifs <;> rfl
          have hm2 : (positionCA B (.concat r₁ r₂)).toLTS.MTr
              (some (Sum.inr p₂), Sum.elim (fun _ ↦ 0) (initStepAssign r₂ p₂)) w₂
              (some (Sum.inr q₂), Sum.elim (fun _ ↦ 0) β₂) :=
            (mtr_concat_inr_iff B r₁ r₂ p₂ _ w₂ (Sum.inr q₂) _).mpr
              ⟨q₂, rfl, fun _ ↦ rfl, hmtr₂⟩
          exact hm1.comp _ (LTS.MTr.stepL hbridge hm2)

/-- The position counter automaton `positionCA B r` of any flat c-regex `r` recognizes the exact
language `r.language B` (`main.tex:616-688`). -/
theorem positionCA_language (B : EffectiveBooleanAlgebra A P) {r : CRegex P} (hf : r.IsFlat) :
    Acceptor.language (positionCA B r) = r.language B := by
  induction r with
  | eps =>
    ext w
    cases w with
    | nil => rw [mem_language_positionCA_nil_iff]; simp [nullable_eps]
    | cons a ws =>
      simp only [mem_language_positionCA_cons_iff, firstList_eps, List.not_mem_nil, false_and,
        exists_false, language_eps, Language.mem_one, reduceCtorEq]
  | pred σ =>
    ext w
    cases w with
    | nil =>
      rw [mem_language_positionCA_nil_iff, language_pred]
      simp only [nullable_pred, Bool.false_eq_true, false_iff]
      rintro ⟨a, _, ha⟩; cases ha
    | cons a ws =>
      rw [mem_language_positionCA_cons_iff, language_pred]
      cases ws with
      | nil =>
        refine ⟨fun ⟨_, _, ha, _, _, _, _⟩ ↦ ⟨a, ha, rfl⟩, fun ⟨a', ha', heq⟩ ↦ ?_⟩
        injection heq with ha; subst a'
        exact ⟨(), List.mem_singleton_self _, ha', (), initStepAssign (.pred σ) (),
          LTS.MTr.refl, List.mem_singleton_self _, fun c _ ↦ by cases c⟩
      | cons b bs =>
        refine ⟨fun ⟨_, _, _, _, _, hmtr, _⟩ ↦ ?_, fun ⟨_, _, hc⟩ ↦ by cases hc⟩
        obtain ⟨_, hstep, _⟩ := (LTS.MTr.cons_iff.mp hmtr)
        obtain ⟨_, _, he, _, _, _⟩ := (pos_step_iff B (.pred σ)).mp hstep
        simp [followList_pred] at he
  | opt r ih =>
    have hL := ih hf
    have hmtr := mtr_iff_of_step_iff (lts₁ := (positionCA B (.opt r)).toLTS)
      (lts₂ := (positionCA B r).toLTS) (fun _ _ _ ↦ Iff.rfl)
    ext w
    cases w with
    | nil => rw [mem_language_positionCA_nil_iff]; simp [nullable_opt, Language.mem_add]
    | cons a ws =>
      rw [language_opt, Language.mem_add, Language.mem_one]
      simp only [reduceCtorEq, or_false, ← hL, mem_language_positionCA_cons_iff]
      exact ⟨fun ⟨p, hp, ha, q, β, hm, hex⟩ ↦ ⟨p, hp, ha, q, β, (hmtr _ _ _).mp hm, hex⟩,
        fun ⟨p, hp, ha, q, β, hm, hex⟩ ↦ ⟨p, hp, ha, q, β, (hmtr _ _ _).mpr hm, hex⟩⟩
  | alt r₁ r₂ ih₁ ih₂ =>
    rw [isFlat_alt_iff] at hf
    rw [positionCA_alt_language, ih₁ hf.1, ih₂ hf.2, language_alt]
  | concat r₁ r₂ ih₁ ih₂ =>
    rw [isFlat_concat_iff] at hf
    rw [positionCA_concat_language, ih₁ hf.1, ih₂ hf.2, language_concat]
  | plus r ih =>
    rw [positionCA_plus_language, ih hf, language_plus]
  | star r ih =>
    rw [positionCA_star_language, ih hf, language_star]
  | count s l h hlh ih =>
    have hs : s.countingHeight = 0 := isFlat_count_iff.mp hf
    have hL : Acceptor.language (positionCA B s) = s.language B :=
      ih (show s.countingHeight ≤ 1 by omega)
    have hempty := isEmpty_counterVar_of_height_zero hs
    have hassign_s : ∀ (α : Assign (CounterVar s)), α = CounterAutomaton.initAssign := by
      intro α; funext c; exact hempty.elim c
    ext w
    cases w with
    | nil =>
      rw [mem_language_positionCA_nil_iff, ← nullable_iff_nil_mem]
    | cons a ws =>
      classical
      rw [mem_language_count_iff, mem_count_cons_iff_nonempty_pow hlh]
      by_cases hh : h = 0
      · subst hh
        rw [mem_language_positionCA_cons_iff]
        refine ⟨fun ⟨p, hp, _⟩ ↦ ?_, fun ⟨m, hm1, _, hm0, _⟩ ↦ ?_⟩
        · rw [firstList_count] at hp; simp only [↓reduceIte] at hp; cases hp
        · have hm0' : m ≤ 0 := by change (m : ℕ∞) ≤ (0 : ℕ) at hm0; exact_mod_cast hm0
          omega
      · rw [mem_language_positionCA_cons_iff]
        have hnil_eq : (if [] ∈ s.language B then 0 else l) =
            (if nullable s = true then 0 else l) := by
          by_cases hn : nullable s = true
          · simp [hn, (nullable_iff_nil_mem B s).mp hn]
          · have hnot : [] ∉ s.language B := fun hmem ↦ hn ((nullable_iff_nil_mem B s).mpr hmem)
            simp [hn, hnot]
        have how : ∀ x : Pos s, owner (.count s l h hlh) x = some (Sum.inl ()) := fun x ↦ by
          rw [owner_count]; simp only [hh, ↓reduceIte]; rfl
        rw [hnil_eq, ← hL]
        constructor
        · rintro ⟨p, hp, ha, q, β, hmtr, hex⟩
          have hp' : p ∈ firstList s := by
            have hp0 : p ∈ (if h = 0 then [] else firstList s : List (Pos s)) := hp
            simpa [hh] using hp0
          have hq : q ∈ lastList s := by
            have hq0 : q ∈ (if h = 0 then [] else lastList s : List (Pos s)) := hex.1
            simpa [hh] using hq0
          have hinit_eq : initStepAssign (.count s l h hlh) p = fun _ ↦ 1 := by
            funext c
            cases c with
            | inl u => cases u; dsimp only [initStepAssign]; rw [how p]; rfl
            | inr c' => exact hempty.elim c'
          let m := β (Sum.inl ())
          have hβ_eq : β = fun _ ↦ m := by
            funext c
            cases c with
            | inl u => cases u; rfl
            | inr c' => exact hempty.elim c'
          rw [hinit_eq, hβ_eq] at hmtr
          obtain ⟨hm1, hmh_or, w₁, w₂, q₁, hsplit, hmtr_s, hq₁, hw₂⟩ :=
            mtr_count_decompose B hs l h hlh hh ws p 1 q m hmtr hq
          have hmh : (m : ℕ∞) ≤ h := by
            rcases hmh_or with hm1' | hmh'
            · rw [hm1']
              exact one_le_effHigh_of_owner (r := .count s l h hlh) (p := p) (c := Sum.inl ())
                (how p)
            · exact hmh'
          have hlm : (if nullable s = true then 0 else l) ≤ m := by
            have h2 := hex.2 (Sum.inl ()) (how q)
            simpa [effLow_count_inl, m] using h2
          have haw₁ : a :: w₁ ∈ Acceptor.language (positionCA B s) - 1 := by
            rw [Language.mem_sub, Language.mem_one]
            refine ⟨(mem_language_positionCA_cons_iff B s a w₁).mpr ?_, List.cons_ne_nil a w₁⟩
            refine ⟨p, hp', ha, q₁, CounterAutomaton.initAssign, ?_, hq₁, fun c _ ↦ hempty.elim c⟩
            rwa [hassign_s (initStepAssign s p)]
          refine ⟨m, hm1, hlm, hmh, ?_⟩
          have hmeq : m = (m - 1) + 1 := by omega
          rw [hmeq, pow_succ', hsplit]
          exact Language.append_mem_mul haw₁ hw₂
        · rintro ⟨m, hm1, hlm, hmh, hw⟩
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm1
          have hkh : ((1 + d : ℕ) : ℕ∞) ≤ h := hmh
          have hw' : a :: ws ∈ (Acceptor.language (positionCA B s) - 1) ^ (d + 1) := by
            rwa [Nat.add_comm] at hw
          obtain ⟨p, a', ws', q, heq, hp, ha, hq, hmtr⟩ :=
            mtr_count_build B hs l h hlh hh d 1 (a :: ws) hkh hw'
          injection heq with ha' hws'
          subst ha'; subst hws'
          refine ⟨p, (show p ∈ (if h = 0 then [] else firstList s : List (Pos s)) by simp [hh, hp]),
            ha, q, fun _ ↦ 1 + d, ?_,
            (show q ∈ (if h = 0 then [] else lastList s : List (Pos s)) by simp [hh, hq]), ?_⟩
          · convert hmtr using 2
            funext c
            cases c with
            | inl u => cases u; dsimp only [initStepAssign]; rw [how p]; rfl
            | inr c' => exact hempty.elim c'
          · intro c _
            cases c with
            | inl u => cases u; simpa [effLow_count_inl] using hlm
            | inr c' => exact hempty.elim c'

end CRegex

end Papers.arxiv_2606_26679
