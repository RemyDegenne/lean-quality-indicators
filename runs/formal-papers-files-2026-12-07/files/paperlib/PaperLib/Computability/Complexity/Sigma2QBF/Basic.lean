module

public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\Sigma_2^{\mathrm{P}}$-Hardness and Canonical $\Sigma_2$-3-SAT

Develops $\Sigma_2^{\mathrm{P}}$-hardness and $\Sigma_2^{\mathrm{P}}$-completeness
(`Computability.IsSigma2PHard`, `Computability.IsSigma2PComplete`), canonical two-level
quantified 3-SAT (`Computability.Sigma2ThreeSATInstance`, `Computability.sigma2ThreeSATLanguage`,
`Computability.sigma2DistinctThreeSATLanguage`), binary token encodings, deterministic
polynomial-time token extractors, and unconditional $\Sigma_2^{\mathrm{P}}$ membership.

## Main declarations

- **$\Sigma_2^{\mathrm{P}}$-hardness & collapse criteria**: `Computability.IsSigma2PHard`,
  `Computability.IsSigma2PComplete`, `Computability.IsSigma2PHard.of_manyOneReducible`,
  `Computability.IsSigma2PHard.of_retract_manyOneReducible`,
  `Computability.IsSigma2PComplete.of_manyOneReducible`,
  `Computability.IsSigma2PComplete.inP_iff_subset`, `Computability.IsSigma2PComplete.inP_iff_eq`,
  `Computability.IsSigma2PComplete.inNP_iff_subset`, `Computability.IsSigma2PComplete.inNP_iff_eq`,
  `Computability.InSigma2P.inter_inP`.
- **Canonical $\Sigma_2$-3-SAT & distinct-variable variant**:
  `Computability.Sigma2ThreeSATInstance`, `Computability.Sigma2ThreeSATInstance.Holds`,
  `Computability.ThreeSATClause.IsDistinctVar`,
  `Computability.Sigma2ThreeSATInstance.IsDistinctVar`, `Computability.sigma2ThreeSATLanguage`,
  `Computability.sigma2DistinctThreeSATLanguage`, and separation witnesses.
- **Encoding, extractors, & $\Sigma_2^{\mathrm{P}}$ membership**:
  `Computability.encodeSigma2ThreeSAT`, `Computability.encodeSigma2ThreeSAT_injective`,
  `Computability.computableInPolyTime_list_drop`, `Computability.sigma2ToThreeSAT`,
  `Computability.computableInPolyTime_sigma2ToThreeSAT`,
  `Computability.computableInPolyTime_numX_sigma2`,
  `Computability.computableInPolyTime_numY_sigma2`,
  `Computability.computableInPolyTime_numVars_sigma2`,
  `Computability.computableInPolyTime_numClauses_sigma2`,
  `Computability.computableInPolyTime_isDistinctVar_sigma2`,
  `Computability.sigma2ThreeSATLanguage_inSigma2P`,
  `Computability.sigma2DistinctThreeSATLanguage_inSigma2P`.
-/

@[expose] public section

namespace Computability

open Turing StateTransition

/-! ### Section 1: $\Sigma_2^{\mathrm{P}}$-Hardness, Completeness, and Collapse Criteria -/

/-- $\Sigma_2^{\mathrm{P}}$-hardness on an encoding `ea : α → List αΓ`: every language
`L' ∈ InSigma2P ea` polynomial-time many-one reduces to `L`. -/
def IsSigma2PHard {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ L' : Set α, InSigma2P ea L' → PolyTimeManyOneReducible ea ea L' L

/-- Definitional unfolding of `Computability.IsSigma2PHard`. -/
lemma isSigma2PHard_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsSigma2PHard ea L =
      (∀ L' : Set α, InSigma2P ea L' → PolyTimeManyOneReducible ea ea L' L) := rfl

/-- Equivalence characterization of `Computability.IsSigma2PHard`. -/
@[simp, grind =] lemma isSigma2PHard_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsSigma2PHard ea L ↔ ∀ L' : Set α, InSigma2P ea L' → PolyTimeManyOneReducible ea ea L' L := .rfl

/-- $\Sigma_2^{\mathrm{P}}$-completeness on `ea`: membership in `InSigma2P ea` together with
`IsSigma2PHard ea`. -/
def IsSigma2PComplete {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  InSigma2P ea L ∧ IsSigma2PHard ea L

/-- Definitional unfolding of `Computability.IsSigma2PComplete`. -/
lemma isSigma2PComplete_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsSigma2PComplete ea L = (InSigma2P ea L ∧ IsSigma2PHard ea L) := rfl

/-- Equivalence characterization of `Computability.IsSigma2PComplete`. -/
@[simp, grind =] lemma isSigma2PComplete_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsSigma2PComplete ea L ↔ InSigma2P ea L ∧ IsSigma2PHard ea L := Iff.rfl

/-- Same-encoding upward transfer of `IsSigma2PHard` along a Karp reduction. -/
theorem IsSigma2PHard.of_manyOneReducible {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (hHard : IsSigma2PHard ea L₁) (hRed : PolyTimeManyOneReducible ea ea L₁ L₂) :
    IsSigma2PHard ea L₂ :=
  fun L' hL' ↦ (hHard L' hL').trans hRed

/-- Cross-encoding `IsSigma2PHard` transfer along a polynomial-time retract pair `(embed, retract)`
and a polynomial-time many-one reduction `L₁ ≤_m^p L₂`. -/
theorem IsSigma2PHard.of_retract_manyOneReducible
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hHard : IsSigma2PHard ea L₁) (hRed : PolyTimeManyOneReducible ea eb L₁ L₂)
    (embed : β → α) (retract : α → β)
    (hembed : ComputableInPolyTime eb ea embed) (hretract : ComputableInPolyTime ea eb retract)
    (hinv : ∀ y, retract (embed y) = y) : IsSigma2PHard eb L₂ := by
  intro L' hL'
  have hS2 : InSigma2P ea (retract ⁻¹' L') :=
    InSigma2P.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨retract, hretract,
      fun _ ↦ Iff.rfl⟩) hL'
  have hEmb : PolyTimeManyOneReducible eb ea L' (retract ⁻¹' L') :=
    polyTimeManyOneReducible_iff.mpr ⟨embed, hembed, fun y ↦ by simp [hinv y]⟩
  exact hEmb.trans ((hHard (retract ⁻¹' L') hS2).trans hRed)

/-- Upward transfer of `IsSigma2PComplete` along a Karp reduction inside `InSigma2P`. -/
theorem IsSigma2PComplete.of_manyOneReducible {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : IsSigma2PComplete ea L₁) (h₂ : InSigma2P ea L₂)
    (hred : PolyTimeManyOneReducible ea ea L₁ L₂) : IsSigma2PComplete ea L₂ :=
  ⟨h₂, h₁.2.of_manyOneReducible hred⟩

/-- Collapse criterion to $\mathrm{P}$: a $\Sigma_2^{\mathrm{P}}$-complete language `L` belongs to
`InP ea` if and only if `{S | InSigma2P ea S} ⊆ {S | InP ea S}`. -/
theorem IsSigma2PComplete.inP_iff_subset {α αΓ : Type} {ea : α → List αΓ} {L : Set α}
    (hL : IsSigma2PComplete ea L) :
    InP ea L ↔ {S : Set α | InSigma2P ea S} ⊆ {S : Set α | InP ea S} :=
  ⟨fun hLP _ hS ↦ InP.of_manyOneReducible (hL.2 _ hS) hLP, fun hSub ↦ hSub hL.1⟩

/-- Equality collapse criterion to $\mathrm{P}$: a $\Sigma_2^{\mathrm{P}}$-complete language `L`
belongs to `InP ea` if and only if `{S | InSigma2P ea S} = {S | InP ea S}`. -/
theorem IsSigma2PComplete.inP_iff_eq {α αΓ : Type} {ea : α → List αΓ} {L : Set α}
    (hL : IsSigma2PComplete ea L) :
    InP ea L ↔ {S : Set α | InSigma2P ea S} = {S : Set α | InP ea S} := by
  rw [hL.inP_iff_subset]
  exact ⟨fun hSub ↦ Set.Subset.antisymm hSub fun _ hS ↦ hS.inSigma2P, fun hEq ↦ hEq.subset⟩

/-- Collapse criterion to $\mathrm{NP}$: a $\Sigma_2^{\mathrm{P}}$-complete language `L` belongs to
`InNP ea` if and only if `{S | InSigma2P ea S} ⊆ {S | InNP ea S}`. -/
theorem IsSigma2PComplete.inNP_iff_subset {α αΓ : Type} {ea : α → List αΓ} {L : Set α}
    (hL : IsSigma2PComplete ea L) :
    InNP ea L ↔ {S : Set α | InSigma2P ea S} ⊆ {S : Set α | InNP ea S} :=
  ⟨fun hLNP _ hS ↦ InNP.of_manyOneReducible (hL.2 _ hS) hLNP, fun hSub ↦ hSub hL.1⟩

/-- Equality collapse criterion to $\mathrm{NP}$: a $\Sigma_2^{\mathrm{P}}$-complete language `L`
belongs to `InNP ea` if and only if `{S | InSigma2P ea S} = {S | InNP ea S}`. -/
theorem IsSigma2PComplete.inNP_iff_eq {α αΓ : Type} {ea : α → List αΓ} {L : Set α}
    (hL : IsSigma2PComplete ea L) :
    InNP ea L ↔ {S : Set α | InSigma2P ea S} = {S : Set α | InNP ea S} := by
  rw [hL.inNP_iff_subset]
  exact ⟨fun hSub ↦ Set.Subset.antisymm hSub fun _ hS ↦ hS.inSigma2P, fun hEq ↦ hEq.subset⟩

/-- Intersecting a language in `InSigma2P` with a language in `InP` remains in `InSigma2P`. -/
theorem InSigma2P.inter_inP {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : InSigma2P ea L₁) (h₂ : InP ea L₂) : InSigma2P ea (L₁ ∩ L₂) := by
  rcases inSigma2P_iff.mp h₁ with ⟨q₁, q₂, V, hVP, hVL⟩
  rcases inP_iff.mp h₂ with ⟨d, hdL, hdP⟩
  rcases computableInPolyTime_iff.mp hdP with ⟨Md⟩
  let _ := Md.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ Md.inputAlphabet
  have hf1 : ComputableInPolyTime (encodeProdList (encodeProdList ea id) id) ea
      (fun p : (α × List Bool) × List Bool ↦ p.1.1) :=
    (computableInPolyTime_fst (encodeProdList ea id) id).comp (computableInPolyTime_fst ea id)
  refine inSigma2P_iff.mpr ⟨q₁, q₂, fun p ↦ V p && d p.1.1, hVP.and (hf1.comp hdP), fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, hVL x, hdL x, Bool.and_eq_true]
  refine ⟨fun ⟨⟨u, hu, hV⟩, hdx⟩ ↦ ⟨u, hu, fun v hv ↦ ⟨hV v hv, hdx⟩⟩, fun ⟨u, hu, hV⟩ ↦ ?_⟩
  exact ⟨⟨u, hu, fun v hv ↦ (hV v hv).1⟩, (hV [] (Nat.zero_le _)).2⟩

/-! ### Section 2: `Sigma2ThreeSATInstance`, Languages, and Separation Witnesses -/

/-- Canonical two-level quantified 3-SAT instance ($\exists X \in \mathbb{B}^{n_X}\, \neg \exists
Y \in \mathbb{B}^{n_Y}$ satisfying all 3-clauses over `Fin (numX + numY)`). -/
structure Sigma2ThreeSATInstance where
  /-- Number of outer existentially quantified Boolean variables. -/
  numX : ℕ
  /-- Number of inner universally quantified Boolean variables (under negated satisfiability). -/
  numY : ℕ
  /-- List of 3-clauses over `Fin (numX + numY)`. -/
  clauses : List (ThreeSATClause (numX + numY))
  deriving DecidableEq

/-- Extensionality for `Sigma2ThreeSATInstance`. -/
@[ext] theorem Sigma2ThreeSATInstance.ext {Φ₁ Φ₂ : Sigma2ThreeSATInstance}
    (hx : Φ₁.numX = Φ₂.numX) (hy : Φ₁.numY = Φ₂.numY)
    (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; simp only at hx hy hc; subst hx hy; cases hc; rfl

namespace ThreeSATClause
/-- Predicate asserting that the three literal variable indices of `c` are pairwise distinct. -/
def IsDistinctVar {n : ℕ} (c : ThreeSATClause n) : Prop :=
  c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1

/-- Definitional unfolding of `ThreeSATClause.IsDistinctVar`. -/
lemma isDistinctVar_def {n : ℕ} (c : ThreeSATClause n) :
    c.IsDistinctVar = (c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1) := rfl

/-- Equivalence characterization of `ThreeSATClause.IsDistinctVar`. -/
@[simp, grind =] lemma isDistinctVar_iff {n : ℕ} {c : ThreeSATClause n} :
    c.IsDistinctVar ↔ c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1 := Iff.rfl

/-- Decidability of `ThreeSATClause.IsDistinctVar`. -/
instance instDecidableIsDistinctVar {n : ℕ} (c : ThreeSATClause n) : Decidable c.IsDistinctVar :=
  inferInstanceAs (Decidable (c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1))
end ThreeSATClause

namespace Sigma2ThreeSATInstance

/-- Semantic truth of `Φ : Sigma2ThreeSATInstance`: there exists `X : Fin Φ.numX → Bool` such that
no `Y : Fin Φ.numY → Bool` satisfies every clause of `Φ` under `qbfAssign X Y`. -/
def Holds (Φ : Sigma2ThreeSATInstance) : Prop :=
  ∃ X : Fin Φ.numX → Bool, ¬ ∃ Y : Fin Φ.numY → Bool,
    ∀ c ∈ Φ.clauses, c.Satisfies (fun k ↦ qbfAssign X Y k.1)

/-- Definitional unfolding of `Sigma2ThreeSATInstance.Holds`. -/
lemma holds_def (Φ : Sigma2ThreeSATInstance) :
    Φ.Holds = (∃ X : Fin Φ.numX → Bool, ¬ ∃ Y : Fin Φ.numY → Bool,
      ∀ c ∈ Φ.clauses, c.Satisfies (fun k ↦ qbfAssign X Y k.1)) := rfl

/-- Equivalence characterization of `Sigma2ThreeSATInstance.Holds`. -/
@[simp, grind =] lemma holds_iff {Φ : Sigma2ThreeSATInstance} :
    Φ.Holds ↔ ∃ X : Fin Φ.numX → Bool, ¬ ∃ Y : Fin Φ.numY → Bool,
      ∀ c ∈ Φ.clauses, c.Satisfies (fun k ↦ qbfAssign X Y k.1) := Iff.rfl

/-- Universal-inner characterization of `Sigma2ThreeSATInstance.Holds`. -/
lemma holds_iff_forall {Φ : Sigma2ThreeSATInstance} :
    Φ.Holds ↔ ∃ X : Fin Φ.numX → Bool, ∀ Y : Fin Φ.numY → Bool,
      ¬ ∀ c ∈ Φ.clauses, c.Satisfies (fun k ↦ qbfAssign X Y k.1) := by
  simp only [holds_iff, not_exists]

/-- Decidability of `Sigma2ThreeSATInstance.Holds`. -/
instance instDecidableHolds (Φ : Sigma2ThreeSATInstance) : Decidable Φ.Holds :=
  inferInstanceAs (Decidable (∃ X : Fin Φ.numX → Bool, ¬ ∃ Y : Fin Φ.numY → Bool,
    ∀ c ∈ Φ.clauses, c.Satisfies (fun k ↦ qbfAssign X Y k.1)))

/-- Predicate asserting that every clause of `Φ` has three pairwise distinct variable indices. -/
def IsDistinctVar (Φ : Sigma2ThreeSATInstance) : Prop := ∀ c ∈ Φ.clauses, c.IsDistinctVar

/-- Definitional unfolding of `Sigma2ThreeSATInstance.IsDistinctVar`. -/
lemma isDistinctVar_def (Φ : Sigma2ThreeSATInstance) :
    Φ.IsDistinctVar = (∀ c ∈ Φ.clauses, c.IsDistinctVar) := rfl

/-- Equivalence characterization of `Sigma2ThreeSATInstance.IsDistinctVar`. -/
@[simp, grind =] lemma isDistinctVar_iff {Φ : Sigma2ThreeSATInstance} :
    Φ.IsDistinctVar ↔ ∀ c ∈ Φ.clauses, c.IsDistinctVar := Iff.rfl

/-- Decidability of `Sigma2ThreeSATInstance.IsDistinctVar`. -/
instance instDecidableIsDistinctVar (Φ : Sigma2ThreeSATInstance) : Decidable Φ.IsDistinctVar :=
  inferInstanceAs (Decidable (∀ c ∈ Φ.clauses, c.IsDistinctVar))

end Sigma2ThreeSATInstance

/-- Canonical $\Sigma_2$-3-SAT decision language over `Sigma2ThreeSATInstance`. -/
def sigma2ThreeSATLanguage : Set Sigma2ThreeSATInstance := {Φ | Φ.Holds}

/-- Definitional unfolding of `Computability.sigma2ThreeSATLanguage`. -/
lemma sigma2ThreeSATLanguage_def :
    sigma2ThreeSATLanguage = {Φ : Sigma2ThreeSATInstance | Φ.Holds} := rfl

/-- Membership characterization for `Computability.sigma2ThreeSATLanguage`. -/
@[simp, grind =] lemma mem_sigma2ThreeSATLanguage_iff {Φ : Sigma2ThreeSATInstance} :
    Φ ∈ sigma2ThreeSATLanguage ↔ Φ.Holds := Iff.rfl

/-- Distinct-variable $\Sigma_2$-3-SAT decision language with at least seven clauses. -/
def sigma2DistinctThreeSATLanguage : Set Sigma2ThreeSATInstance :=
  {Φ | Φ.Holds ∧ Φ.IsDistinctVar ∧ 6 < Φ.clauses.length}

/-- Definitional unfolding of `Computability.sigma2DistinctThreeSATLanguage`. -/
lemma sigma2DistinctThreeSATLanguage_def :
    sigma2DistinctThreeSATLanguage =
      {Φ : Sigma2ThreeSATInstance | Φ.Holds ∧ Φ.IsDistinctVar ∧ 6 < Φ.clauses.length} := rfl

/-- Membership characterization for `Computability.sigma2DistinctThreeSATLanguage`. -/
@[simp, grind =] lemma mem_sigma2DistinctThreeSATLanguage_iff {Φ : Sigma2ThreeSATInstance} :
    Φ ∈ sigma2DistinctThreeSATLanguage ↔ Φ.Holds ∧ Φ.IsDistinctVar ∧ 6 < Φ.clauses.length :=
  Iff.rfl

/-- Concrete yes-witness in `sigma2DistinctThreeSATLanguage` (8 distinct-variable clauses over
`1 + 3` variables; setting `X 0 = true` leaves no satisfying assignment `Y`). -/
def satWitnessSigma2DistinctThreeSAT : Sigma2ThreeSATInstance :=
  ⟨1, 3,
    [((0, false), (2, true), (3, true)), ((1, false), (2, true), (3, true)),
     ((1, true), (2, false), (3, true)), ((1, true), (2, true), (3, false)),
     ((1, false), (2, false), (3, true)), ((1, false), (2, true), (3, false)),
     ((1, true), (2, false), (3, false)), ((1, false), (2, false), (3, false))]⟩

/-- Concrete no-witness not in `sigma2ThreeSATLanguage` (7 distinct-variable clauses over `1 + 3`
variables; `Y = (true, true, true)` satisfies all clauses for every `X`). -/
def unsatWitnessSigma2DistinctThreeSAT : Sigma2ThreeSATInstance :=
  ⟨1, 3,
    [((0, false), (2, true), (3, true)), ((1, false), (2, true), (3, true)),
     ((1, true), (2, false), (3, true)), ((1, true), (2, true), (3, false)),
     ((1, false), (2, false), (3, true)), ((1, false), (2, true), (3, false)),
     ((1, true), (2, false), (3, false))]⟩

/-- `satWitnessSigma2DistinctThreeSAT` belongs to `sigma2DistinctThreeSATLanguage`. -/
theorem satWitnessSigma2DistinctThreeSAT_mem :
    satWitnessSigma2DistinctThreeSAT ∈ sigma2DistinctThreeSATLanguage := by
  let xTrue : Fin satWitnessSigma2DistinctThreeSAT.numX → Bool := fun _ ↦ true
  refine ⟨⟨xTrue, fun ⟨Y, hY⟩ ↦ ?_⟩, fun c hc ↦ ?_, by simp [satWitnessSigma2DistinctThreeSAT]⟩
  · let Y' : Fin 3 → Bool := fun k ↦ Y ⟨k.1, k.2⟩
    have hq0 : qbfAssign xTrue Y 0 = true := qbfAssign_left xTrue Y ⟨0, by decide⟩
    have hq (k : Fin 3) (n : ℕ) (hn : n = 1 + k.1) :
        qbfAssign xTrue Y n = Y' k := hn ▸ qbfAssign_right xTrue Y ⟨k.1, k.2⟩
    have hc (i : Fin 8) := ThreeSATClause.satisfies_iff.mp (hY _ (List.getElem_mem (i.2 : i.1 < 8)))
    dsimp only [satWitnessSigma2DistinctThreeSAT] at hq0 hq
    rcases h0 : Y' 0 <;> rcases h1 : Y' 1 <;> rcases h2 : Y' 2
    · simpa [satWitnessSigma2DistinctThreeSAT, hq0, hq 1 2 rfl, hq 2 3 rfl, h1, h2] using hc 0
    all_goals
      have h1' := hc 1; have h2' := hc 2; have h3' := hc 3; have h4' := hc 4
      have h5' := hc 5; have h6' := hc 6; have h7' := hc 7
      simp [satWitnessSigma2DistinctThreeSAT, hq 0 1 rfl, hq 1 2 rfl, hq 2 3 rfl,
        h0, h1, h2] at h1' h2' h3' h4' h5' h6' h7'
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hj8 : j < 8 := hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [satWitnessSigma2DistinctThreeSAT, List.getElem_cons_zero, List.getElem_cons_succ,
          ThreeSATClause.isDistinctVar_iff]; exact ⟨by decide, by decide, by decide⟩

/-- `unsatWitnessSigma2DistinctThreeSAT` does not belong to `sigma2ThreeSATLanguage`. -/
theorem unsatWitnessSigma2DistinctThreeSAT_not_mem :
    unsatWitnessSigma2DistinctThreeSAT ∉ sigma2ThreeSATLanguage := by
  rintro ⟨X, hX⟩
  refine hX ⟨fun _ ↦ true, fun c hc ↦ ?_⟩
  have hq (k : Fin 3) (n : ℕ) (hn : n = 1 + k.1) :
      qbfAssign X (fun _ : Fin unsatWitnessSigma2DistinctThreeSAT.numY ↦ true) n = true :=
    hn ▸ qbfAssign_right X _ ⟨k.1, k.2⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hj7 : j < 7 := hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [unsatWitnessSigma2DistinctThreeSAT, ThreeSATClause.satisfies_iff,
        List.getElem_cons_zero, List.getElem_cons_succ,
        show (1 : Fin 4).1 = 1 from rfl, show (2 : Fin 4).1 = 2 from rfl,
        show (3 : Fin 4).1 = 3 from rfl]
      dsimp only [unsatWitnessSigma2DistinctThreeSAT] at hq
      simp only [hq 0 1 rfl, hq 1 2 rfl, hq 2 3 rfl, or_true, true_or]

/-- Non-vacuity: `sigma2ThreeSATLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_sigma2ThreeSATLanguage :
    ∃ Φ₁ Φ₂ : Sigma2ThreeSATInstance,
      Φ₁ ∈ sigma2ThreeSATLanguage ∧ Φ₂ ∉ sigma2ThreeSATLanguage :=
  ⟨satWitnessSigma2DistinctThreeSAT, unsatWitnessSigma2DistinctThreeSAT,
    satWitnessSigma2DistinctThreeSAT_mem.1, unsatWitnessSigma2DistinctThreeSAT_not_mem⟩

/-- Non-vacuity: `sigma2DistinctThreeSATLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_sigma2DistinctThreeSATLanguage :
    ∃ Φ₁ Φ₂ : Sigma2ThreeSATInstance,
      Φ₁ ∈ sigma2DistinctThreeSATLanguage ∧ Φ₂ ∉ sigma2DistinctThreeSATLanguage :=
  ⟨satWitnessSigma2DistinctThreeSAT, unsatWitnessSigma2DistinctThreeSAT,
    satWitnessSigma2DistinctThreeSAT_mem,
    fun h ↦ unsatWitnessSigma2DistinctThreeSAT_not_mem h.1⟩

/-! ### Section 3: Canonical Encoding, Token Extractors, and $\Sigma_2^{\mathrm{P}}$ Membership -/

/-- Prefix-free unary bit-string encoding of `Φ : Sigma2ThreeSATInstance`: `encodeUnaryNat Φ.numX`
followed by `encodeThreeSAT ⟨Φ.numX + Φ.numY, Φ.clauses⟩`. -/
def encodeSigma2ThreeSAT (Φ : Sigma2ThreeSATInstance) : List Bool :=
  encodeUnaryNat Φ.numX ++ encodeThreeSAT ⟨Φ.numX + Φ.numY, Φ.clauses⟩

/-- Definitional unfolding of `Computability.encodeSigma2ThreeSAT`. -/
lemma encodeSigma2ThreeSAT_def (Φ : Sigma2ThreeSATInstance) :
    encodeSigma2ThreeSAT Φ = encodeUnaryNat Φ.numX ++ encodeThreeSAT ⟨Φ.numX + Φ.numY, Φ.clauses⟩ :=
  rfl

/-- `encodeSigma2ThreeSAT` is injective on `Sigma2ThreeSATInstance`. -/
theorem encodeSigma2ThreeSAT_injective : Function.Injective encodeSigma2ThreeSAT := by
  intro ⟨x₁, y₁, cs₁⟩ ⟨x₂, y₂, cs₂⟩ heq
  have hdec := congrArg decodeUnaryNat heq
  simp only [encodeSigma2ThreeSAT_def, decodeUnaryNat_encodeUnaryNat_append, Option.some.injEq,
    Prod.mk.injEq] at hdec
  rcases hdec with ⟨rfl, h3⟩
  have hinst := encodeThreeSAT_injective h3
  have hxy : x₁ + y₁ = x₁ + y₂ := congrArg ThreeSATInstance.numVars hinst
  have hy : y₁ = y₂ := by omega
  subst hy
  exact congrArg (Sigma2ThreeSATInstance.mk x₁ y₁) (eq_of_heq (by cases hinst; exact HEq.rfl))

/-- `Φ.numX` is bounded by `(encodeSigma2ThreeSAT Φ).length`. -/
theorem numX_le_length_encodeSigma2ThreeSAT (Φ : Sigma2ThreeSATInstance) :
    Φ.numX ≤ (encodeSigma2ThreeSAT Φ).length := by
  rw [encodeSigma2ThreeSAT_def, List.length_append, length_encodeUnaryNat]; omega

/-- `Φ.numY` is bounded by `(encodeSigma2ThreeSAT Φ).length`. -/
theorem numY_le_length_encodeSigma2ThreeSAT (Φ : Sigma2ThreeSATInstance) :
    Φ.numY ≤ (encodeSigma2ThreeSAT Φ).length := by
  have h := le_length_encodeThreeSAT ⟨Φ.numX + Φ.numY, Φ.clauses⟩
  rw [encodeSigma2ThreeSAT_def, List.length_append]; dsimp only at h; omega

/-- `Φ.numX + Φ.numY` is bounded by `(encodeSigma2ThreeSAT Φ).length`. -/
theorem numVars_le_length_encodeSigma2ThreeSAT (Φ : Sigma2ThreeSATInstance) :
    Φ.numX + Φ.numY ≤ (encodeSigma2ThreeSAT Φ).length := by
  have h := le_length_encodeThreeSAT ⟨Φ.numX + Φ.numY, Φ.clauses⟩
  rw [encodeSigma2ThreeSAT_def, List.length_append]; dsimp only at h; omega

/-- `1 + 6 * Φ.clauses.length` is bounded by `(encodeSigma2ThreeSAT Φ).length`. -/
theorem one_add_six_mul_clauses_le_length_encodeSigma2ThreeSAT (Φ : Sigma2ThreeSATInstance) :
    1 + 6 * Φ.clauses.length ≤ (encodeSigma2ThreeSAT Φ).length := by
  have h := one_add_six_mul_clauses_le_length_encodeThreeSAT ⟨Φ.numX + Φ.numY, Φ.clauses⟩
  rw [encodeSigma2ThreeSAT_def, List.length_append]; dsimp only at h; omega

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

/-- Dropping the first `k` elements of `L : List Bool` is computable in polynomial time. -/
theorem computableInPolyTime_list_drop :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p : List Bool × ℕ ↦ p.1.drop p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have htail_drop : ∀ (k : ℕ) (L : List Bool), (L.drop k).tail = L.drop (k + 1) := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hinv : ∀ p k, iterUnary step Prod.fst p k = p.1.drop k := fun ⟨L, _⟩ k ↦ by
    induction k with
    | zero => rw [iterUnary_zero, List.drop_zero]
    | succ k ih => rw [iterUnary_succ, ih]; exact htail_drop k L
  exact (psnd.iterate_unary (ea := enc) (step := step) pfst
    (psnd.comp computableInPolyTime_list_tail) Polynomial.X fun ⟨L, i⟩ j _ ↦ by
      rw [hinv (L, i) j]; simp only [enc, List.length_drop, Polynomial.eval_X,
        length_encodeProdList, id_eq, length_unaryUnit]; omega).of_eq fun ⟨L, i⟩ ↦ hinv (L, i) i

/-- Viewing `encodeSigma2ThreeSAT Φ` as a bit-string is computable in polynomial time. -/
theorem sigma2_encode_id :
    ComputableInPolyTime encodeSigma2ThreeSAT (id : List Bool → List Bool) encodeSigma2ThreeSAT :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `Φ.numX` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numX_sigma2 :
    ComputableInPolyTime encodeSigma2ThreeSAT unaryUnit (fun Φ ↦ Φ.numX) :=
  ((sigma2_encode_id.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun Φ ↦ by
    dsimp only [Function.comp_apply]
    rw [encodeSigma2ThreeSAT_def, nthUnaryToken_encodeUnaryNat_append]

/-- Underlying 3-SAT instance of a `Sigma2ThreeSATInstance`, forgetting the `X`/`Y` partition. -/
def sigma2ToThreeSAT (Φ : Sigma2ThreeSATInstance) : ThreeSATInstance :=
  ⟨Φ.numX + Φ.numY, Φ.clauses⟩

/-- Definitional unfolding of `Computability.sigma2ToThreeSAT`. -/
lemma sigma2ToThreeSAT_def (Φ : Sigma2ThreeSATInstance) :
    sigma2ToThreeSAT Φ = ⟨Φ.numX + Φ.numY, Φ.clauses⟩ := rfl

/-- Converting `Φ` to its underlying `ThreeSATInstance` is computable in polynomial time. -/
theorem computableInPolyTime_sigma2ToThreeSAT :
    ComputableInPolyTime encodeSigma2ThreeSAT encodeThreeSAT sigma2ToThreeSAT :=
  ((sigma2_encode_id.prodMk (padd computableInPolyTime_numX_sigma2 (pconst 1))).comp
    computableInPolyTime_list_drop).of_encode_eq fun Φ ↦ by
      dsimp only [Function.comp_apply]
      rw [sigma2ToThreeSAT_def, encodeSigma2ThreeSAT_def,
        show Φ.numX + 1 = (encodeUnaryNat Φ.numX).length by simp, List.drop_left]

/-- Extracting `Φ.numX + Φ.numY` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numVars_sigma2 :
    ComputableInPolyTime encodeSigma2ThreeSAT unaryUnit (fun Φ ↦ Φ.numX + Φ.numY) :=
  computableInPolyTime_sigma2ToThreeSAT.comp computableInPolyTime_numVars_threeSAT

/-- Extracting `Φ.numY` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numY_sigma2 :
    ComputableInPolyTime encodeSigma2ThreeSAT unaryUnit (fun Φ ↦ Φ.numY) :=
  (psub computableInPolyTime_numVars_sigma2 computableInPolyTime_numX_sigma2).of_eq
    fun Φ ↦ by omega

/-- Extracting `Φ.clauses.length` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numClauses_sigma2 :
    ComputableInPolyTime encodeSigma2ThreeSAT unaryUnit (fun Φ ↦ Φ.clauses.length) :=
  computableInPolyTime_sigma2ToThreeSAT.comp computableInPolyTime_numClauses_threeSAT

private lemma poly_sigma2_clauseVar (g : ThreeSATInstance → ℕ → ℕ)
    (hg : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ g p.1 p.2)) :
    ComputableInPolyTime (encodeProdList encodeSigma2ThreeSAT unaryUnit) unaryUnit
      (fun p ↦ g (sigma2ToThreeSAT p.1) p.2) :=
  ((pfst.comp computableInPolyTime_sigma2ToThreeSAT).prodMk psnd).comp hg

private lemma poly_sigma2_clausePol (g : ThreeSATInstance → ℕ → Bool)
    (hg : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ g p.1 p.2)) :
    ComputableInPolyTime (encodeProdList encodeSigma2ThreeSAT unaryUnit) encodeBool
      (fun p ↦ g (sigma2ToThreeSAT p.1) p.2) :=
  ((pfst.comp computableInPolyTime_sigma2ToThreeSAT).prodMk psnd).comp hg

/-- `sigma2ThreeSATLanguage` belongs to `InSigma2P encodeSigma2ThreeSAT`. -/
theorem sigma2ThreeSATLanguage_inSigma2P :
    InSigma2P encodeSigma2ThreeSAT sigma2ThreeSATLanguage := by
  let enc1 := encodeProdList encodeSigma2ThreeSAT (id : List Bool → List Bool)
  let enc2 := encodeProdList enc1 (id : List Bool → List Bool)
  let encJ := encodeProdList enc2 unaryUnit
  have hΦ : ComputableInPolyTime enc2 encodeSigma2ThreeSAT
      (fun q : (Sigma2ThreeSATInstance × List Bool) × List Bool ↦ q.1.1) := pfst.comp pfst
  have hu : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (Sigma2ThreeSATInstance × List Bool) × List Bool ↦ q.1.2) := pfst.comp psnd
  have hv : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (Sigma2ThreeSATInstance × List Bool) × List Bool ↦ q.2) := psnd
  have hUNorm : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ (List.range q.1.1.numX).map fun i ↦ q.1.2.getD i false) :=
    (hΦ.comp computableInPolyTime_numX_sigma2).build_bool_list (pgetD (pfst.comp hu) psnd)
  have hw : ComputableInPolyTime encJ (id : List Bool → List Bool)
      (fun r ↦ (List.range r.1.1.1.numX).map (fun i ↦ r.1.1.2.getD i false) ++ r.1.2) :=
    pfst.comp (papp hUNorm hv)
  have hΦj : ComputableInPolyTime encJ (encodeProdList encodeSigma2ThreeSAT unaryUnit)
      (fun r : ((Sigma2ThreeSATInstance × List Bool) × List Bool) × ℕ ↦ (r.1.1.1, r.2)) :=
    (pfst.comp hΦ).prodMk psnd
  let litOk (gv : ThreeSATInstance → ℕ → ℕ)
      (hgv : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
        (fun p ↦ gv p.1 p.2))
      (gp : ThreeSATInstance → ℕ → Bool)
      (hgp : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
        (fun p ↦ gp p.1 p.2)) :=
    (pgetD hw (hΦj.comp (poly_sigma2_clauseVar _ hgv))).beq_bool
      (hΦj.comp (poly_sigma2_clausePol _ hgp))
  have h1 := litOk _ computableInPolyTime_clauseLit1Var _ computableInPolyTime_clauseLit1Pol
  have h2 := litOk _ computableInPolyTime_clauseLit2Var _ computableInPolyTime_clauseLit2Pol
  have h3 := litOk _ computableInPolyTime_clauseLit3Var _ computableInPolyTime_clauseLit3Pol
  have hV := ((hΦ.comp computableInPolyTime_numClauses_sigma2).forall_lt ((h1.or h2).or h3)).not
  refine inSigma2P_iff.mpr ⟨Polynomial.X, Polynomial.X, _, hV, fun Φ ↦ ?_⟩
  simp only [mem_sigma2ThreeSATLanguage_iff, Sigma2ThreeSATInstance.holds_iff_forall,
    Polynomial.eval_X, Function.comp_apply, Bool.not_eq_true']
  have hgetW : ∀ (u v : List Bool) (k : Fin (Φ.numX + Φ.numY)),
      ((List.range Φ.numX).map (fun i ↦ u.getD i false) ++ v).getD k.1 false =
        qbfAssign (fun i : Fin Φ.numX ↦ u.getD i.1 false)
          (fun j : Fin Φ.numY ↦ v.getD j.1 false) k.1 := by
    intro u v k
    by_cases hk : k.1 < Φ.numX
    · have hk' : k.1 < ((List.range Φ.numX).map fun i ↦ u.getD i false).length := by simpa using hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk',
        List.getElem?_map, List.getElem?_range hk]
      simp [qbfAssign_def, hk]
    · have hk' : ((List.range Φ.numX).map fun i ↦ u.getD i false).length ≤ k.1 := by
        simpa using hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hk', List.length_map,
        List.length_range, ← List.getD_eq_getElem?_getD]
      simp [qbfAssign_def, hk, show k.1 - Φ.numX < Φ.numY by omega]
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨(List.finRange Φ.numX).map X,
      by simpa using numX_le_length_encodeSigma2ThreeSAT Φ, fun v _ ↦ ?_⟩
    rw [← Bool.not_eq_true, List.all_eq_true]
    intro hall
    apply hX (fun j ↦ v.getD j.1 false)
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hcj := hall j (List.mem_range.mpr hj)
    have hu : ∀ i : Fin Φ.numX, ((List.finRange Φ.numX).map X).getD i.1 false = X i := by
      intro i; rw [List.getD_eq_getElem?_getD, List.getElem?_map]; simp
    have hval : ∀ k : Fin (Φ.numX + Φ.numY),
        ((List.range Φ.numX).map (fun i ↦ ((List.finRange Φ.numX).map X).getD i false) ++
          v).getD k.1 false = qbfAssign X (fun j : Fin Φ.numY ↦ v.getD j.1 false) k.1 := by
      intro k; rw [hgetW]; simp only [hu]
    have hj' : j < (sigma2ToThreeSAT Φ).clauses.length := hj
    simp only [Bool.or_eq_true, beq_iff_eq, clauseLit1Var_of_lt hj', clauseLit1Pol_of_lt hj',
      clauseLit2Var_of_lt hj', clauseLit2Pol_of_lt hj', clauseLit3Var_of_lt hj',
      clauseLit3Pol_of_lt hj'] at hcj
    have hcj' : (((List.range Φ.numX).map (fun i ↦ ((List.finRange Φ.numX).map X).getD i false) ++
        v).getD (Φ.clauses[j]'hj).1.1.1 false = (Φ.clauses[j]'hj).1.2 ∨
      ((List.range Φ.numX).map (fun i ↦ ((List.finRange Φ.numX).map X).getD i false) ++
        v).getD (Φ.clauses[j]'hj).2.1.1.1 false = (Φ.clauses[j]'hj).2.1.2) ∨
      ((List.range Φ.numX).map (fun i ↦ ((List.finRange Φ.numX).map X).getD i false) ++
        v).getD (Φ.clauses[j]'hj).2.2.1.1 false = (Φ.clauses[j]'hj).2.2.2 := hcj
    rw [hval (Φ.clauses[j]'hj).1.1, hval (Φ.clauses[j]'hj).2.1.1,
      hval (Φ.clauses[j]'hj).2.2.1] at hcj'
    exact ThreeSATClause.satisfies_iff.mpr (hcj'.elim (Or.imp id Or.inl) (Or.inr ∘ Or.inr))
  · rintro ⟨u, _, hu⟩
    refine ⟨fun i ↦ u.getD i.1 false, fun Y hY ↦ ?_⟩
    have hfalse := hu ((List.finRange Φ.numY).map Y)
      (by simpa using numY_le_length_encodeSigma2ThreeSAT Φ)
    rw [← Bool.not_eq_true, List.all_eq_true] at hfalse
    apply hfalse
    intro j hj
    have hjl := List.mem_range.mp hj
    have hv : ∀ j' : Fin Φ.numY, ((List.finRange Φ.numY).map Y).getD j'.1 false = Y j' := by
      intro j'; rw [List.getD_eq_getElem?_getD, List.getElem?_map]; simp
    have hval : ∀ k : Fin (Φ.numX + Φ.numY),
        ((List.range Φ.numX).map (fun i ↦ u.getD i false) ++
          (List.finRange Φ.numY).map Y).getD k.1 false =
          qbfAssign (fun i : Fin Φ.numX ↦ u.getD i.1 false) Y k.1 := by
      intro k; rw [hgetW]; simp only [hv]
    have hc := ThreeSATClause.satisfies_iff.mp (hY (Φ.clauses[j]'hjl) (List.getElem_mem hjl))
    have hjl' : j < (sigma2ToThreeSAT Φ).clauses.length := hjl
    simp only [Bool.or_eq_true, beq_iff_eq, clauseLit1Var_of_lt hjl', clauseLit1Pol_of_lt hjl',
      clauseLit2Var_of_lt hjl', clauseLit2Pol_of_lt hjl', clauseLit3Var_of_lt hjl',
      clauseLit3Pol_of_lt hjl']
    rw [show ((sigma2ToThreeSAT Φ).clauses[j]'hjl').1.1.1 = (Φ.clauses[j]'hjl).1.1.1 from rfl,
      show ((sigma2ToThreeSAT Φ).clauses[j]'hjl').2.1.1.1 = (Φ.clauses[j]'hjl).2.1.1.1 from rfl,
      show ((sigma2ToThreeSAT Φ).clauses[j]'hjl').2.2.1.1 = (Φ.clauses[j]'hjl).2.2.1.1 from rfl,
      hval (Φ.clauses[j]'hjl).1.1, hval (Φ.clauses[j]'hjl).2.1.1, hval (Φ.clauses[j]'hjl).2.2.1]
    exact hc.elim (Or.inl ∘ Or.inl) (Or.imp Or.inr id)

/-- Deciding `Φ.IsDistinctVar` is computable in polynomial time under `encodeSigma2ThreeSAT`. -/
theorem computableInPolyTime_isDistinctVar_sigma2 :
    ComputableInPolyTime encodeSigma2ThreeSAT encodeBool (fun Φ ↦ decide Φ.IsDistinctVar) := by
  have hv1 := poly_sigma2_clauseVar _ computableInPolyTime_clauseLit1Var
  have hv2 := poly_sigma2_clauseVar _ computableInPolyTime_clauseLit2Var
  have hv3 := poly_sigma2_clauseVar _ computableInPolyTime_clauseLit3Var
  have hbody := ((peq hv1 hv2).not.and (peq hv1 hv3).not).and (peq hv2 hv3).not
  refine (computableInPolyTime_numClauses_sigma2.forall_lt hbody).of_eq fun Φ ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Sigma2ThreeSATInstance.isDistinctVar_iff]
  constructor
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hj' : j < (sigma2ToThreeSAT Φ).clauses.length := hj
    have hdj := h j hj
    simp only [clauseLit1Var_of_lt hj', clauseLit2Var_of_lt hj', clauseLit3Var_of_lt hj'] at hdj
    exact ⟨Fin.ext_iff.not.mpr hdj.1.1, Fin.ext_iff.not.mpr hdj.1.2, Fin.ext_iff.not.mpr hdj.2⟩
  · intro h j hj
    have hj' : j < (sigma2ToThreeSAT Φ).clauses.length := hj
    have hdj := h (Φ.clauses[j]'hj) (List.getElem_mem hj)
    simp only [ThreeSATClause.isDistinctVar_iff] at hdj
    simp only [clauseLit1Var_of_lt hj', clauseLit2Var_of_lt hj', clauseLit3Var_of_lt hj']
    exact ⟨⟨Fin.val_ne_of_ne hdj.1, Fin.val_ne_of_ne hdj.2.1⟩, Fin.val_ne_of_ne hdj.2.2⟩

/-- `sigma2DistinctThreeSATLanguage` belongs to `InSigma2P encodeSigma2ThreeSAT`. -/
theorem sigma2DistinctThreeSATLanguage_inSigma2P :
    InSigma2P encodeSigma2ThreeSAT sigma2DistinctThreeSATLanguage := by
  rcases inP_iff.mp (InP.of_bool_computableInPolyTime _
      (computableInPolyTime_isDistinctVar_sigma2.and
        (plt (pconst 6) computableInPolyTime_numClauses_sigma2))) with ⟨d, hd, hdP⟩
  have hP : InP encodeSigma2ThreeSAT
      {Φ : Sigma2ThreeSATInstance | Φ.IsDistinctVar ∧ 6 < Φ.clauses.length} :=
    inP_iff.mpr ⟨d, fun Φ ↦ by simpa [Bool.and_eq_true] using hd Φ, hdP⟩
  exact sigma2ThreeSATLanguage_inSigma2P.inter_inP hP

end Computability
