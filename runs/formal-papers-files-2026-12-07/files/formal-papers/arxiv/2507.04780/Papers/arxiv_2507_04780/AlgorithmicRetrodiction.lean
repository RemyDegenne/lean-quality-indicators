module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Dingle, Boumediene Hamzi, Marcus
   Hutter, Houman Owhadi, "Retrodicting Chaotic Systems: An Algorithmic Information Theory
   Approach", arXiv:2507.04780v2, https://arxiv.org/abs/2507.04780. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.KolmogorovComplexity.UpperBound
public import PaperLib.Computability.KolmogorovComplexity.Uncomputability
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding

/-!
# Algorithmic Retrodiction: Universal Invariance, Uncomputability, and Orbit/Preimage Bounds

Formalization of the prefix Kolmogorov complexity foundations, universal invariance,
uncomputability, forward iterate upper bounds, and preimage search upper bounds from Sections IV.A
and IV.B of Kamal Dingle, Boumediene Hamzi, Marcus Hutter, and Houman Owhadi, *Retrodicting Chaotic
Systems: An Algorithmic Information Theory Approach*, `arXiv:2507.04780v2`
(`main_PhysD_revision.tex`), proved under standard Lean axioms.

## Main declarations

* Section IV.A (Invariance and uncomputability):
  `Papers.arxiv_2507_04780.encodeWord`,
  `Papers.arxiv_2507_04780.canonicalDecode`,
  `Papers.arxiv_2507_04780.prefixComplexityCondOf`,
  `Papers.arxiv_2507_04780.prefixComplexityOf`,
  `Papers.arxiv_2507_04780.prefixComplexityNat_asymptoticEq_prefixComplexityOf`,
  `Papers.arxiv_2507_04780.prefixComplexityOf_nat_le_two_log`,
  `Papers.arxiv_2507_04780.prefixComplexityCondOf_map_le`,
  `Papers.arxiv_2507_04780.prefixComplexityOf_map_le`,
  `Papers.arxiv_2507_04780.IsUniversalPrefixFreeMachine`,
  `Papers.arxiv_2507_04780.machineComplexity`,
  `Papers.arxiv_2507_04780.prefixComplexityCond_invariance_symmetric`,
  `Papers.arxiv_2507_04780.uncomputable_prefixComplexity`,
  `Papers.arxiv_2507_04780.uncomputable₂_prefixComplexityCond`,
  `Papers.arxiv_2507_04780.uncomputablePred_prefixComplexity_le`,
  `Papers.arxiv_2507_04780.not_computable_prefixComplexityOf_nat`,
  `Papers.arxiv_2507_04780.not_computable_prefixComplexityOf_rat`.
* Section IV.B (Prefix-free composition, forward iterate bounds, and preimage search bounds):
  `Papers.arxiv_2507_04780.unpairStrings`,
  `Papers.arxiv_2507_04780.prefixComplexity_post_seq3`,
  `Papers.arxiv_2507_04780.evalPlainIter`,
  `Papers.arxiv_2507_04780.prefixComplexity_evalPlainIter_le`,
  `Papers.arxiv_2507_04780.ComputesWordMap`,
  `Papers.arxiv_2507_04780.exists_code_computesWordMap`,
  `Papers.arxiv_2507_04780.prefixComplexityOf_iterate_le`,
  `Papers.arxiv_2507_04780.prefixComplexity_preimageCode_le`,
  `Papers.arxiv_2507_04780.prefixComplexityOf_searchPreimage_le`,
  `Papers.arxiv_2507_04780.prefixComplexityNat_two_pow_le`.

## Source correspondence

Corresponds to `main_PhysD_revision.tex` (`arXiv:2507.04780v2`):
* Section IV.A (lines 319–333), Eq. (9): prefix Kolmogorov complexity definition, universal machine
  invariance up to $O(1)$, and uncomputability of $K$.
* Section IV.B (lines 338–379), Eqs. (10)–(12): forward iterate complexity upper bound
  $K(y) \le K(x_0) + K(n) + K(f) + O(1)$ and preimage candidate enumerator complexity upper bound
  $K(x^i) \le K(f) + K(n) + K(y) + K(i) + O(1)$ via bounded effective search.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04780

open Computability InformationTheory Filter Function Set
open scoped KolmogorovComplexity

/-! ### Section 1: Prefix Kolmogorov Complexity Invariance and Uncomputability -/

section InvarianceAndUncomputability

/-- Canonical binary word encoding of an element `x : α` for any `[Primcodable α]`. -/
@[nolint defsWithUnderscore] def encodeWord {α : Type*} [Primcodable α] (x : α) : List Bool :=
  binaryWordEquiv (Encodable.encode x)

/-- Definitional unfolding of `encodeWord`. -/
lemma encodeWord_def {α : Type*} [Primcodable α] (x : α) :
    encodeWord x = binaryWordEquiv (Encodable.encode x) := by rfl

/-- `encodeWord` is injective on any `[Primcodable α]`. -/
theorem encodeWord_injective {α : Type*} [Primcodable α] :
    Function.Injective (encodeWord (α := α)) :=
  binaryWordEquiv.injective.comp Encodable.encode_injective

/-- `encodeWord` is primitive recursive on any `[Primcodable α]`. -/
theorem primrec_encodeWord {α : Type*} [Primcodable α] : Primrec (encodeWord (α := α)) :=
  primrec_binaryWordEquiv.comp Primrec.encode

/-- `encodeWord` is computable on any `[Primcodable α]`. -/
theorem computable_encodeWord {α : Type*} [Primcodable α] : Computable (encodeWord (α := α)) :=
  primrec_encodeWord.to_comp

/-- Canonical partial decoder inverting `encodeWord` via `Encodable.encode`. -/
@[nolint defsWithUnderscore] def canonicalDecode (α : Type*) [Encodable α] (k : ℕ) : Option α :=
  (Encodable.decode (α := α) k).bind fun x ↦ if Encodable.encode x = k then some x else none

/-- Characterization of `canonicalDecode α k = some x`. -/
@[simp, grind =] lemma canonicalDecode_eq_some_iff {α : Type*} [Encodable α] {k : ℕ} {x : α} :
    canonicalDecode α k = some x ↔ Encodable.encode x = k := by
  simp only [canonicalDecode, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨y, _, hy⟩
    split_ifs at hy with heq
    cases hy
    exact heq
  · intro heq
    subst heq
    exact ⟨x, Encodable.encodek x, by simp⟩

/-- `canonicalDecode` is primitive recursive on any `[Primcodable α]`. -/
lemma primrec_canonicalDecode (α : Type*) [Primcodable α] : Primrec (canonicalDecode α) := by
  have hstep : Primrec (fun p : ℕ × α ↦ if Encodable.encode p.2 = p.1 then some p.2 else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind Primrec.decode hstep.to₂

/-- Conditional prefix-free Kolmogorov complexity of `x : α` given `y : β` via `encodeWord`. -/
@[nolint defsWithUnderscore]
noncomputable def prefixComplexityCondOf {α β : Type*} [Primcodable α] [Primcodable β]
    (x : α) (y : β) : ℕ :=
  prefixComplexityCond (encodeWord x) (encodeWord y)

/-- Definitional unfolding of `prefixComplexityCondOf`. -/
lemma prefixComplexityCondOf_def {α β : Type*} [Primcodable α] [Primcodable β] (x : α) (y : β) :
    prefixComplexityCondOf x y =
      prefixComplexityCond (binaryWordEquiv (Encodable.encode x))
        (binaryWordEquiv (Encodable.encode y)) := by rfl

/-- Unconditional prefix-free Kolmogorov complexity of `x : α` via `encodeWord`. -/
@[nolint defsWithUnderscore]
noncomputable def prefixComplexityOf {α : Type*} [Primcodable α] (x : α) : ℕ :=
  prefixComplexity (encodeWord x)

/-- Definitional unfolding of `prefixComplexityOf`. -/
lemma prefixComplexityOf_def {α : Type*} [Primcodable α] (x : α) :
    prefixComplexityOf x = prefixComplexity (binaryWordEquiv (Encodable.encode x)) := by rfl

/-- Equivalence up to an additive constant between `prefixComplexityNat` and `prefixComplexityOf`
on `ℕ`. -/
theorem prefixComplexityNat_asymptoticEq_prefixComplexityOf :
    prefixComplexityNat =⁺ (prefixComplexityOf (α := ℕ)) := by
  have hf₁ : Computable (fun w : List Bool ↦ natAsString (binaryWordEquiv.symm w)) :=
    computable_natAsString.comp computable_binaryWordEquiv_symm
  have hf₂ : Computable (fun w : List Bool ↦ binaryWordEquiv w.length) :=
    computable_binaryWordEquiv.comp Primrec.list_length.to_comp
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map_le hf₁
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_map_le hf₂
  refine ⟨⟨c₁, fun n ↦ ?_⟩, ⟨c₂, fun n ↦ ?_⟩⟩
  · simpa [prefixComplexityNat_def, prefixComplexityOf_def, Encodable.encode_nat] using
      hc₁ (binaryWordEquiv n)
  · simpa [prefixComplexityNat_def, prefixComplexityOf_def, Encodable.encode_nat] using
      hc₂ (natAsString n)

/-- On `ℕ`, `prefixComplexityOf n` is bounded above by `2 * Nat.log2 n + c`. -/
theorem prefixComplexityOf_nat_le_two_log :
    ∃ c : ℕ, ∀ n : ℕ, prefixComplexityOf n ≤ 2 * Nat.log2 n + c := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexityNat_asymptoticEq_prefixComplexityOf.2
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNat_le_two_log
  exact ⟨c₁ + c₂, fun n ↦ by have h₁ := hc₁ n; have h₂ := hc₂ n; omega⟩

/-- Applying any computable map `g : α → β` increases `prefixComplexityCond (encodeWord ·) z`
by at most a uniform additive constant. -/
theorem prefixComplexityCondOf_map_le {α β : Type*} [Primcodable α] [Primcodable β]
    {g : α → β} (hg : Computable g) :
    ∃ c : ℕ, ∀ (x : α) (z : List Bool),
      prefixComplexityCond (encodeWord (g x)) z ≤ prefixComplexityCond (encodeWord x) z + c := by
  let h : List Bool → List Bool := fun w ↦
    Option.casesOn (canonicalDecode α (binaryWordEquiv.symm w)) [] fun x ↦ encodeWord (g x)
  have hh : Computable h :=
    Computable.option_casesOn
      ((primrec_canonicalDecode α).to_comp.comp computable_binaryWordEquiv_symm)
      (Computable.const [])
      ((computable_encodeWord.comp hg).comp Computable.snd).to₂
  obtain ⟨c, hc⟩ := prefixComplexityCond_map_le hh
  refine ⟨c, fun x z ↦ ?_⟩
  have hdec : canonicalDecode α (binaryWordEquiv.symm (encodeWord x)) = some x := by
    rw [encodeWord_def, binaryWordEquiv.symm_apply_apply]
    exact canonicalDecode_eq_some_iff.mpr rfl
  have hx : h (encodeWord x) = encodeWord (g x) := by simp [h, hdec]
  simpa [hx] using hc (encodeWord x) z

/-- Applying any computable map `g : α → β` increases `prefixComplexityOf` by at most a uniform
additive constant. -/
theorem prefixComplexityOf_map_le {α β : Type*} [Primcodable α] [Primcodable β]
    {g : α → β} (hg : Computable g) :
    ∃ c : ℕ, ∀ x : α, prefixComplexityOf (g x) ≤ prefixComplexityOf x + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCondOf_map_le hg
  refine ⟨c, fun x ↦ ?_⟩
  simpa only [prefixComplexityOf_def, encodeWord_def, prefixComplexityCond_nil] using hc x []

/-- A prefix-free machine `M` is universal if it simulates every prefix-free machine `N` by
constant prefix adjunction. -/
@[nolint defsWithUnderscore]
def IsUniversalPrefixFreeMachine (M : List Bool → List Bool →. List Bool) : Prop :=
  IsPrefixFreeMachine M ∧
    ∀ {N : List Bool → List Bool →. List Bool}, IsPrefixFreeMachine N →
      ∃ π : List Bool, ∀ p y : List Bool, M (π ++ p) y = N p y

/-- Definitional unfolding of `IsUniversalPrefixFreeMachine`. -/
lemma isUniversalPrefixFreeMachine_def (M : List Bool → List Bool →. List Bool) :
    IsUniversalPrefixFreeMachine M =
      (IsPrefixFreeMachine M ∧
        ∀ {N : List Bool → List Bool →. List Bool}, IsPrefixFreeMachine N →
          ∃ π : List Bool, ∀ p y : List Bool, M (π ++ p) y = N p y) := by rfl

/-- The normalized canonical machine `univPrefixMachine` is universal. -/
theorem isUniversalPrefixFreeMachine_univPrefixMachine :
    IsUniversalPrefixFreeMachine univPrefixMachine :=
  ⟨isPrefixFreeMachine_univPrefixMachine, fun hN ↦ universal_univPrefixMachine hN⟩

/-- The raw universal prefix machine `rawUnivPrefix` is also universal. -/
theorem isUniversalPrefixFreeMachine_rawUnivPrefix :
    IsUniversalPrefixFreeMachine rawUnivPrefix :=
  ⟨isPrefixFreeMachine_rawUnivPrefix, fun hN ↦ universal_rawUnivPrefix hN⟩

/-- Minimal halting program length producing `x` given `y` on a machine `M`. -/
@[nolint defsWithUnderscore]
noncomputable def machineComplexity (M : List Bool → List Bool →. List Bool)
    (x y : List Bool) : ℕ :=
  sInf {n : ℕ | ∃ p : List Bool, p.length = n ∧ x ∈ M p y}

/-- Definitional unfolding of `machineComplexity`. -/
lemma machineComplexity_def (M : List Bool → List Bool →. List Bool) (x y : List Bool) :
    machineComplexity M x y = sInf {n : ℕ | ∃ p : List Bool, p.length = n ∧ x ∈ M p y} := by rfl

private lemma exists_prog_machineComplexity {M : List Bool → List Bool →. List Bool}
    (hM : IsUniversalPrefixFreeMachine M) (x y : List Bool) :
    ∃ p : List Bool, p.length = machineComplexity M x y ∧ x ∈ M p y := by
  obtain ⟨π, hπ⟩ := hM.2 (isPrefixFreeMachine_constNilMachine x)
  have hne : {n : ℕ | ∃ p : List Bool, p.length = n ∧ x ∈ M p y}.Nonempty := by
    refine ⟨π.length, π, rfl, ?_⟩
    have hEq := hπ [] y
    rw [List.append_nil, constNilMachine_nil] at hEq
    rw [hEq]
    exact Part.mem_some x
  exact Nat.sInf_mem hne

private lemma machineComplexity_le_of_mem {M : List Bool → List Bool →. List Bool}
    {p x y : List Bool} (hp : x ∈ M p y) :
    machineComplexity M x y ≤ p.length :=
  Nat.sInf_le ⟨p, rfl, hp⟩

/-- On `univPrefixMachine`, `machineComplexity` agrees identically with `prefixComplexityCond`. -/
theorem machineComplexity_univPrefixMachine (x y : List Bool) :
    machineComplexity univPrefixMachine x y = prefixComplexityCond x y := by
  obtain ⟨p, hlen, hp⟩ := exists_prog_prefixComplexityCond x y
  obtain ⟨q, hqlen, hq⟩ :=
    exists_prog_machineComplexity isUniversalPrefixFreeMachine_univPrefixMachine x y
  exact le_antisymm ((machineComplexity_le_of_mem hp).trans hlen.le)
    ((prefixComplexityCond_le hq).trans hqlen.le)

/-- Symmetric invariance theorem for conditional prefix-free Kolmogorov complexity across any two
universal prefix-free machines `U` and `V`. -/
theorem prefixComplexityCond_invariance_symmetric
    {U V : List Bool → List Bool →. List Bool}
    (hU : IsUniversalPrefixFreeMachine U) (hV : IsUniversalPrefixFreeMachine V) :
    ∃ c : ℤ, ∀ x y : List Bool,
      (machineComplexity U x y : ℤ) - (machineComplexity V x y : ℤ) ≤ c ∧
      (machineComplexity V x y : ℤ) - (machineComplexity U x y : ℤ) ≤ c := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hU.1
  obtain ⟨c₂, hc₂⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hV.1
  obtain ⟨π₁, hπ₁⟩ := hU.2 isPrefixFreeMachine_univPrefixMachine
  obtain ⟨π₂, hπ₂⟩ := hV.2 isPrefixFreeMachine_univPrefixMachine
  refine ⟨(max c₁ c₂ : ℤ) + (max π₁.length π₂.length : ℤ), fun x y ↦ ?_⟩
  obtain ⟨pU, hpU_len, hpU⟩ := exists_prog_machineComplexity hU x y
  obtain ⟨pV, hpV_len, hpV⟩ := exists_prog_machineComplexity hV x y
  obtain ⟨pK, hpK_len, hpK⟩ := exists_prog_prefixComplexityCond x y
  have hKU : prefixComplexityCond x y ≤ machineComplexity U x y + c₁ := by
    simpa [hpU_len] using hc₁ pU x y hpU
  have hKV : prefixComplexityCond x y ≤ machineComplexity V x y + c₂ := by
    simpa [hpV_len] using hc₂ pV x y hpV
  have hUK : machineComplexity U x y ≤ prefixComplexityCond x y + π₁.length := by
    have hmem : x ∈ U (π₁ ++ pK) y := by rw [hπ₁ pK y]; exact hpK
    simpa [List.length_append, hpK_len, add_comm] using machineComplexity_le_of_mem hmem
  have hVK : machineComplexity V x y ≤ prefixComplexityCond x y + π₂.length := by
    have hmem : x ∈ V (π₂ ++ pK) y := by rw [hπ₂ pK y]; exact hpK
    simpa [List.length_append, hpK_len, add_comm] using machineComplexity_le_of_mem hmem
  omega

/-- Uncomputability of `prefixComplexity`. -/
theorem uncomputable_prefixComplexity : ¬ Computable prefixComplexity :=
  not_computable_prefixComplexity

/-- Uncomputability of conditional `prefixComplexityCond`. -/
theorem uncomputable₂_prefixComplexityCond : ¬ Computable₂ prefixComplexityCond :=
  not_computable₂_prefixComplexityCond

/-- Uncomputability of the complexity threshold predicate `prefixComplexity x ≤ k`. -/
theorem uncomputablePred_prefixComplexity_le :
    ¬ ComputablePred (fun p : List Bool × ℕ ↦ prefixComplexity p.1 ≤ p.2) :=
  not_computablePred_prefixComplexity_le

/-- Uncomputability of `prefixComplexityOf` on `ℕ`. -/
theorem not_computable_prefixComplexityOf_nat :
    ¬ Computable (prefixComplexityOf (α := ℕ)) := by
  intro hcomp
  apply uncomputable_prefixComplexity
  refine (hcomp.comp computable_binaryWordEquiv_symm).of_eq fun w ↦ ?_
  simp [prefixComplexityOf_def, Encodable.encode_nat]

/-- Uncomputability of `prefixComplexityOf` on `ℚ`. -/
theorem not_computable_prefixComplexityOf_rat :
    ¬ Computable (prefixComplexityOf (α := ℚ)) := by
  intro hcomp
  apply uncomputable_prefixComplexity
  refine (hcomp.comp ((Computable.ofNat ℚ).comp computable_binaryWordEquiv_symm)).of_eq fun w ↦ ?_
  rw [prefixComplexityOf_def, Denumerable.encode_ofNat, binaryWordEquiv.apply_symm_apply]

end InvarianceAndUncomputability

/-! ### Section 2: Prefix-Free Composition, Kleene Orbit Bounds, and Preimage Enumeration -/

section OrbitAndPreimageBounds

/-- Canonical inverse of `pairStrings`, decoding `(x, y)` from `pairStrings x y`. -/
@[nolint defsWithUnderscore] def unpairStrings (u : List Bool) : Option (List Bool × List Bool) :=
  (decodeWithIndex u).bind fun p ↦
    if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none

/-- Definitional unfolding of `unpairStrings`. -/
lemma unpairStrings_def (u : List Bool) :
    unpairStrings u =
      (decodeWithIndex u).bind fun p ↦
        if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none := by rfl

/-- Left-inverse property `unpairStrings (pairStrings x y) = some (x, y)`. -/
@[simp, grind =] lemma unpairStrings_pairStrings (x y : List Bool) :
    unpairStrings (pairStrings x y) = some (x, y) := by
  simp [unpairStrings, pairStrings_def]

/-- `unpairStrings` is primitive recursive. -/
lemma primrec_unpairStrings : Primrec unpairStrings := by
  have hstep : Primrec (fun a : List Bool × (ℕ × List Bool) ↦
      if a.2.1 ≤ a.2.2.length then some (a.2.2.take a.2.1, a.2.2.drop a.2.1) else none) :=
    Primrec.ite
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.option_some.comp
        ((Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).pair
          (Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
      (Primrec.const none)
  exact Primrec.option_bind primrec_decodeWithIndex hstep.to₂

private lemma isPrefixFreeMachine_postBind {M : List Bool → List Bool →. List Bool}
    (hM : IsPrefixFreeMachine M) {Φ : List Bool → List Bool →. List Bool} (hΦ : Partrec₂ Φ) :
    IsPrefixFreeMachine (fun w y ↦ (M w y).bind fun z ↦ Φ z y) := by
  refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr ?_, fun y ↦ ?_⟩
  · exact Partrec.bind (isPlainMachine_iff.mp hM.isPlainMachine)
      (hΦ.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂
  · refine (hM.isPrefixFree_dom y).anti fun w hw ↦ ?_
    simp only [Set.mem_ofPred_eq, Part.bind_dom] at hw
    exact hw.1

private noncomputable def seqPairCode (c₁ c₂ : Nat.Partrec.Code) : Nat.Partrec.Code :=
  Classical.choose
    (exists_evalPrefixCode_eq (isPrefixFreeMachine_seqPrefixMachine c₁ c₂ primrec_pairStrings))

private lemma evalPrefixCode_seqPairCode (c₁ c₂ : Nat.Partrec.Code) :
    evalPrefixCode (seqPairCode c₁ c₂) =
      seqPrefixMachine c₁ c₂ (fun p ↦ pairStrings p.1 p.2) :=
  Classical.choose_spec
    (exists_evalPrefixCode_eq (isPrefixFreeMachine_seqPrefixMachine c₁ c₂ primrec_pairStrings))

private lemma prefixComplexityCond_post_seq3 {Φ : List Bool → List Bool →. List Bool}
    (hΦ : Partrec₂ Φ) :
    ∃ C : ℕ, ∀ x₁ x₂ x₃ y out : List Bool,
      out ∈ Φ (pairStrings x₁ (pairStrings x₂ x₃)) y →
      prefixComplexityCond out y ≤
        prefixComplexityCond x₁ y + prefixComplexityCond x₂ y + prefixComplexityCond x₃ y + C := by
  let c₂ := seqPairCode univPrefixCode univPrefixCode
  let M₃ := seqPrefixMachine univPrefixCode c₂ (fun p ↦ pairStrings p.1 p.2)
  have hM₃ : IsPrefixFreeMachine M₃ :=
    isPrefixFreeMachine_seqPrefixMachine univPrefixCode c₂ primrec_pairStrings
  obtain ⟨C, hC⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    (isPrefixFreeMachine_postBind hM₃ hΦ)
  refine ⟨C, fun x₁ x₂ x₃ y out hout ↦ ?_⟩
  obtain ⟨p₁, hp₁, hx₁⟩ := exists_prog_prefixComplexityCond x₁ y
  obtain ⟨p₂, hp₂, hx₂⟩ := exists_prog_prefixComplexityCond x₂ y
  obtain ⟨p₃, hp₃, hx₃⟩ := exists_prog_prefixComplexityCond x₃ y
  rw [← evalPrefixCode_univPrefixCode] at hx₁ hx₂ hx₃
  have h₂ : pairStrings x₂ x₃ ∈ evalPrefixCode c₂ (p₂ ++ p₃) y := by
    rw [evalPrefixCode_seqPairCode]
    exact mem_seqPrefixMachine_of_mem hx₂ hx₃
  have h₃ : pairStrings x₁ (pairStrings x₂ x₃) ∈ M₃ (p₁ ++ (p₂ ++ p₃)) y :=
    mem_seqPrefixMachine_of_mem hx₁ h₂
  have hmem : out ∈ (M₃ (p₁ ++ (p₂ ++ p₃)) y).bind fun z ↦ Φ z y :=
    Part.mem_bind_iff.mpr ⟨_, h₃, hout⟩
  have hle := hC (p₁ ++ (p₂ ++ p₃)) out y hmem
  rw [List.length_append, List.length_append, hp₁, hp₂, hp₃] at hle
  omega

/-- Post-composition complexity bound for any partial recursive function `Φ` applied to a nested
triple `pairStrings x₁ (pairStrings x₂ x₃)`. -/
theorem prefixComplexity_post_seq3 {Φ : List Bool →. List Bool} (hΦ : Partrec Φ) :
    ∃ C : ℕ, ∀ x₁ x₂ x₃ out : List Bool,
      out ∈ Φ (pairStrings x₁ (pairStrings x₂ x₃)) →
      prefixComplexity out ≤
        prefixComplexity x₁ + prefixComplexity x₂ + prefixComplexity x₃ + C := by
  obtain ⟨C, hC⟩ := prefixComplexityCond_post_seq3 ((hΦ.comp Computable.fst).to₂)
  exact ⟨C, fun x₁ x₂ x₃ out hout ↦ by
    simpa only [prefixComplexityCond_nil] using hC x₁ x₂ x₃ [] out hout⟩

private lemma prefixComplexity_post_seq4 {Φ : List Bool →. List Bool} (hΦ : Partrec Φ) :
    ∃ C : ℕ, ∀ x₁ x₂ x₃ x₄ out : List Bool,
      out ∈ Φ (pairStrings x₁ (pairStrings x₂ (pairStrings x₃ x₄))) →
      prefixComplexity out ≤
        prefixComplexity x₁ + prefixComplexity x₂ + prefixComplexity x₃ +
          prefixComplexity x₄ + C := by
  let c₂ := seqPairCode univPrefixCode univPrefixCode
  let c₃ := seqPairCode univPrefixCode c₂
  let M₄ := seqPrefixMachine univPrefixCode c₃ (fun p ↦ pairStrings p.1 p.2)
  have hM₄ : IsPrefixFreeMachine M₄ :=
    isPrefixFreeMachine_seqPrefixMachine univPrefixCode c₃ primrec_pairStrings
  obtain ⟨C, hC⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    (isPrefixFreeMachine_postBind hM₄ (hΦ.comp Computable.fst).to₂)
  refine ⟨C, fun x₁ x₂ x₃ x₄ out hout ↦ ?_⟩
  obtain ⟨p₁, hp₁, hx₁⟩ := exists_prog_prefixComplexity x₁
  obtain ⟨p₂, hp₂, hx₂⟩ := exists_prog_prefixComplexity x₂
  obtain ⟨p₃, hp₃, hx₃⟩ := exists_prog_prefixComplexity x₃
  obtain ⟨p₄, hp₄, hx₄⟩ := exists_prog_prefixComplexity x₄
  rw [← evalPrefixCode_univPrefixCode] at hx₁ hx₂ hx₃ hx₄
  have h₂ : pairStrings x₃ x₄ ∈ evalPrefixCode c₂ (p₃ ++ p₄) [] := by
    rw [evalPrefixCode_seqPairCode]
    exact mem_seqPrefixMachine_of_mem hx₃ hx₄
  have h₃ : pairStrings x₂ (pairStrings x₃ x₄) ∈ evalPrefixCode c₃ (p₂ ++ (p₃ ++ p₄)) [] := by
    rw [evalPrefixCode_seqPairCode]
    exact mem_seqPrefixMachine_of_mem hx₂ h₂
  have h₄ : pairStrings x₁ (pairStrings x₂ (pairStrings x₃ x₄)) ∈
      M₄ (p₁ ++ (p₂ ++ (p₃ ++ p₄))) [] :=
    mem_seqPrefixMachine_of_mem hx₁ h₃
  have hmem : out ∈ (M₄ (p₁ ++ (p₂ ++ (p₃ ++ p₄))) []).bind fun z ↦ Φ z :=
    Part.mem_bind_iff.mpr ⟨_, h₄, hout⟩
  have hle := hC (p₁ ++ (p₂ ++ (p₃ ++ p₄))) out [] hmem
  rw [List.length_append, List.length_append, List.length_append, hp₁, hp₂, hp₃, hp₄,
    prefixComplexityCond_nil] at hle
  omega

private lemma mem_rfindOpt_of_unique {α : Type*} {f : ℕ → Option α}
    (huniq : ∀ {a b m n}, a ∈ f m → b ∈ f n → a = b) {a : α} {n : ℕ} (ha : a ∈ f n) :
    a ∈ Nat.rfindOpt f := by
  have hdom : (Nat.rfindOpt f).Dom := Nat.rfindOpt_dom.mpr ⟨n, a, ha⟩
  obtain ⟨m, hm⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  rw [huniq ha hm]
  exact Part.get_mem hdom

/-- Partial recursive `n`-step iteration of a Kleene code `c` on `x : List Bool` via
`evalPlainCode c · []`. -/
@[nolint defsWithUnderscore]
def evalPlainIter (c : Nat.Partrec.Code) : ℕ → List Bool → Part (List Bool)
  | 0, x => Part.some x
  | n + 1, x => (evalPlainIter c n x).bind fun z ↦ evalPlainCode c z []

/-- Base case `evalPlainIter c 0 x = Part.some x`. -/
@[simp, grind =] lemma evalPlainIter_zero (c : Nat.Partrec.Code) (x : List Bool) :
    evalPlainIter c 0 x = Part.some x := by rfl

/-- Recursive step `evalPlainIter c (n + 1) x`. -/
@[simp, grind =] lemma evalPlainIter_succ (c : Nat.Partrec.Code) (n : ℕ) (x : List Bool) :
    evalPlainIter c (n + 1) x = (evalPlainIter c n x).bind fun z ↦ evalPlainCode c z [] := by rfl

private def evalPlainIterStep (c : Nat.Partrec.Code) : ℕ → List Bool → ℕ → Option (List Bool)
  | 0, x, _ => some x
  | n + 1, x, k => (evalPlainIterStep c n x k).bind fun z ↦ evalPlainStep c z [] k

private lemma evalPlainStep_mono {c : Nat.Partrec.Code} {p y x : List Bool} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (hx : x ∈ evalPlainStep c p y k₁) : x ∈ evalPlainStep c p y k₂ := by
  rcases mem_evalPlainStep_iff.mp hx with ⟨n, hn, rfl⟩
  exact mem_evalPlainStep_iff.mpr ⟨n, Nat.Partrec.Code.evaln_mono hle hn, rfl⟩

private lemma evalPlainIterStep_mono {c : Nat.Partrec.Code} {n : ℕ} {x y : List Bool} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (hy : y ∈ evalPlainIterStep c n x k₁) : y ∈ evalPlainIterStep c n x k₂ := by
  induction n generalizing y with
  | zero => simpa [evalPlainIterStep] using hy
  | succ n ih =>
    rw [evalPlainIterStep, Option.mem_def, Option.bind_eq_some_iff] at hy
    rcases hy with ⟨z, hz, hzy⟩
    rw [evalPlainIterStep, Option.mem_def, Option.bind_eq_some_iff]
    exact ⟨z, ih hz, evalPlainStep_mono hle hzy⟩

private lemma evalPlainIter_eq_rfindOpt (c : Nat.Partrec.Code) (n : ℕ) (x : List Bool) :
    evalPlainIter c n x = Nat.rfindOpt (evalPlainIterStep c n x) := by
  ext y
  refine Iff.trans ?_ (Nat.rfindOpt_mono (fun hle hy ↦ evalPlainIterStep_mono hle hy)).symm
  induction n generalizing y with
  | zero =>
    simp [evalPlainIterStep, eq_comm]
  | succ n ih =>
    rw [evalPlainIter_succ, Part.mem_bind_iff]
    constructor
    · rintro ⟨z, hz, hzy⟩
      obtain ⟨k₁, hk₁⟩ := (ih z).mp hz
      obtain ⟨k₂, hk₂⟩ := exists_mem_evalPlainStep_of_mem_evalPlainCode hzy
      refine ⟨max k₁ k₂, ?_⟩
      rw [evalPlainIterStep, Option.mem_def, Option.bind_eq_some_iff]
      exact ⟨z, evalPlainIterStep_mono (le_max_left _ _) hk₁,
        evalPlainStep_mono (le_max_right _ _) hk₂⟩
    · rintro ⟨k, hk⟩
      rw [evalPlainIterStep, Option.mem_def, Option.bind_eq_some_iff] at hk
      rcases hk with ⟨z, hz, hzy⟩
      exact ⟨z, (ih z).mpr ⟨k, hz⟩, mem_evalPlainCode_of_mem_evalPlainStep hzy⟩

private lemma primrec_evalPlainIterStep :
    Primrec (fun a : (Nat.Partrec.Code × ℕ × List Bool) × ℕ ↦
      evalPlainIterStep a.1.1 a.1.2.1 a.1.2.2 a.2) := by
  have hstep : Primrec₂ (fun (a : (Nat.Partrec.Code × ℕ × List Bool) × ℕ)
      (p : ℕ × Option (List Bool)) ↦ p.2.bind fun z ↦ evalPlainStep a.1.1 z [] a.2) := by
    refine Primrec.option_bind (Primrec.snd.comp Primrec.snd) ?_
    have harg : Primrec (fun q : (((Nat.Partrec.Code × ℕ × List Bool) × ℕ) ×
        (ℕ × Option (List Bool))) × List Bool ↦
        ((q.1.1.1.1, q.2, ([] : List Bool)), q.1.1.2)) :=
      ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.pair (Primrec.const ([] : List Bool)))).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    exact (primrec_evalPlainStep.comp harg).to₂
  refine (Primrec.nat_rec' (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) hstep).of_eq
    fun a ↦ ?_
  rcases a with ⟨⟨c, n, x⟩, k⟩
  induction n with
  | zero => rfl
  | succ n ih => simp [evalPlainIterStep, ih]

private lemma partrec_evalPlainIter :
    Partrec (fun a : Nat.Partrec.Code × ℕ × List Bool ↦ evalPlainIter a.1 a.2.1 a.2.2) :=
  (Partrec.rfindOpt primrec_evalPlainIterStep.to_comp.to₂).of_eq fun a ↦
    (evalPlainIter_eq_rfindOpt a.1 a.2.1 a.2.2).symm

/-- Forward orbit complexity upper bound (variable Kleene-code version): running any `c` for `n`
steps from `x₀` produces outputs of complexity at most `K(c) + K(n) + K(x₀) + C`. -/
theorem prefixComplexity_evalPlainIter_le :
    ∃ C : ℕ, ∀ (c : Nat.Partrec.Code) (n : ℕ) (x₀ y : List Bool),
      y ∈ evalPlainIter c n x₀ →
      prefixComplexity y ≤
        prefixComplexityOf c + prefixComplexityNat n + prefixComplexity x₀ + C := by
  let Φ : List Bool →. List Bool := fun w ↦
    (Part.ofOption (unpairStrings w)).bind fun p₁ ↦
      (Part.ofOption (unpairStrings p₁.2)).bind fun p₂ ↦
        (Part.ofOption (canonicalDecode Nat.Partrec.Code (binaryWordEquiv.symm p₁.1))).bind fun c ↦
          evalPlainIter c p₂.1.length p₂.2
  have hΦ : Partrec Φ := by
    have h₁ : Partrec (fun a : List Bool × (List Bool × List Bool) ↦
        Part.ofOption (unpairStrings a.2.2)) :=
      ((primrec_unpairStrings.comp (Primrec.snd.comp Primrec.snd)).to_comp).ofOption
    have h₂ : Partrec (fun a : (List Bool × (List Bool × List Bool)) × (List Bool × List Bool) ↦
        Part.ofOption (canonicalDecode Nat.Partrec.Code (binaryWordEquiv.symm a.1.2.1))) :=
      ((primrec_canonicalDecode Nat.Partrec.Code).to_comp.comp
        (computable_binaryWordEquiv_symm.comp (Computable.fst.comp (Computable.snd.comp
          Computable.fst)))).ofOption
    have h₃ : Partrec (fun a : ((List Bool × (List Bool × List Bool)) ×
          (List Bool × List Bool)) × Nat.Partrec.Code ↦
        evalPlainIter a.2 a.1.2.1.length a.1.2.2) :=
      partrec_evalPlainIter.comp
        (Computable.snd.pair
          ((Primrec.list_length.to_comp.comp
            (Computable.fst.comp (Computable.snd.comp Computable.fst))).pair
            (Computable.snd.comp (Computable.snd.comp Computable.fst))))
    exact Partrec.bind (primrec_unpairStrings.to_comp).ofOption
      (Partrec.bind h₁.to₂ (Partrec.bind h₂.to₂ h₃.to₂).to₂).to₂
  obtain ⟨C, hC⟩ := prefixComplexity_post_seq3 hΦ
  refine ⟨C, fun c n x₀ y hy ↦ ?_⟩
  have hmem : y ∈ Φ (pairStrings (encodeWord c) (pairStrings (natAsString n) x₀)) := by
    simpa [Φ, encodeWord_def] using hy
  simpa [prefixComplexityOf_def, encodeWord_def, prefixComplexityNat_def] using
    hC (encodeWord c) (natAsString n) x₀ y hmem

/-- Predicate asserting that Kleene code `c` computes `f : α → α` on `encodeWord`. -/
@[nolint defsWithUnderscore]
def ComputesWordMap {α : Type*} [Primcodable α] (c : Nat.Partrec.Code) (f : α → α) : Prop :=
  ∀ x : α, evalPlainCode c (encodeWord x) [] = Part.some (encodeWord (f x))

/-- Every computable endomap `f : α → α` is realized by a Kleene code under `ComputesWordMap`. -/
theorem exists_code_computesWordMap {α : Type*} [Primcodable α] {f : α → α} (hf : Computable f) :
    ∃ c : Nat.Partrec.Code, ComputesWordMap c f := by
  let g : List Bool → List Bool := fun w ↦
    Option.casesOn (canonicalDecode α (binaryWordEquiv.symm w)) [] fun x ↦ encodeWord (f x)
  have hg : Computable g :=
    Computable.option_casesOn
      ((primrec_canonicalDecode α).to_comp.comp computable_binaryWordEquiv_symm)
      (Computable.const []) ((computable_encodeWord.comp hf).comp Computable.snd).to₂
  let M : List Bool → List Bool →. List Bool := fun w _ ↦ Part.some (g w)
  have hM : IsPlainMachine M := isPlainMachine_iff.mpr (hg.comp Computable.fst).partrec
  obtain ⟨c, hc⟩ := exists_evalPlainCode_eq hM
  refine ⟨c, fun x ↦ ?_⟩
  have hdec : canonicalDecode α (binaryWordEquiv.symm (encodeWord x)) = some x := by
    rw [encodeWord_def, binaryWordEquiv.symm_apply_apply]
    exact canonicalDecode_eq_some_iff.mpr rfl
  simp [hc, M, g, hdec]

/-- If `c` computes `f`, then `evalPlainIter c n (encodeWord x₀)` outputs
`encodeWord ((f^[n]) x₀)`. -/
lemma evalPlainIter_of_computesWordMap {α : Type*} [Primcodable α] {c : Nat.Partrec.Code}
    {f : α → α} (hc : ComputesWordMap c f) (n : ℕ) (x₀ : α) :
    evalPlainIter c n (encodeWord x₀) = Part.some (encodeWord ((f^[n]) x₀)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evalPlainIter_succ, ih, Part.bind_some, hc, Function.iterate_succ_apply']

/-- Fixed computable map forward complexity bound: `K(f^n(x₀)) ≤ K(x₀) + K(n) + C`. -/
theorem prefixComplexityOf_iterate_le {α : Type*} [Primcodable α] {f : α → α} (hf : Computable f) :
    ∃ C : ℕ, ∀ (n : ℕ) (x₀ : α),
      prefixComplexityOf ((f^[n]) x₀) ≤ prefixComplexityOf x₀ + prefixComplexityNat n + C := by
  obtain ⟨c, hc⟩ := exists_code_computesWordMap hf
  obtain ⟨C, hC⟩ := prefixComplexity_evalPlainIter_le
  refine ⟨prefixComplexityOf c + C, fun n x₀ ↦ ?_⟩
  have hmem : encodeWord ((f^[n]) x₀) ∈ evalPlainIter c n (encodeWord x₀) := by
    rw [evalPlainIter_of_computesWordMap hc]
    exact Part.mem_some _
  have hle := hC c n (encodeWord x₀) (encodeWord ((f^[n]) x₀)) hmem
  dsimp only [prefixComplexityOf] at hle ⊢
  omega

/-- Variable Kleene-code preimage enumerator upper bound: if `c_pre` maps `(n, y, i)` to `x_i`,
then `K(x_i) ≤ K(c_pre) + K(n) + K(y) + K(i) + C`. -/
theorem prefixComplexity_preimageCode_le :
    ∃ C : ℕ, ∀ (c_pre : Nat.Partrec.Code) (n : ℕ) (y : List Bool) (i : ℕ) (x_i : List Bool),
      x_i ∈ evalPlainCode c_pre (pairStrings (natAsString n) (pairStrings y (natAsString i))) [] →
      prefixComplexity x_i ≤
        prefixComplexityOf c_pre + prefixComplexityNat n + prefixComplexity y +
          prefixComplexityNat i + C := by
  let Φ : List Bool →. List Bool := fun w ↦
    (Part.ofOption (unpairStrings w)).bind fun p ↦
      (Part.ofOption (canonicalDecode Nat.Partrec.Code (binaryWordEquiv.symm p.1))).bind fun c ↦
        evalPlainCode c p.2 []
  have hΦ : Partrec Φ := by
    have h₁ : Partrec (fun a : List Bool × (List Bool × List Bool) ↦
        Part.ofOption (canonicalDecode Nat.Partrec.Code (binaryWordEquiv.symm a.2.1))) :=
      ((primrec_canonicalDecode Nat.Partrec.Code).to_comp.comp
        (computable_binaryWordEquiv_symm.comp (Computable.fst.comp Computable.snd))).ofOption
    have h₂ : Partrec (fun a : (List Bool × (List Bool × List Bool)) × Nat.Partrec.Code ↦
        evalPlainCode a.2 a.1.2.2 []) :=
      partrec_evalPlainCode.comp
        (Computable.snd.pair ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair
          (Computable.const ([] : List Bool))))
    exact Partrec.bind (primrec_unpairStrings.to_comp).ofOption (Partrec.bind h₁.to₂ h₂.to₂).to₂
  obtain ⟨C, hC⟩ := prefixComplexity_post_seq4 hΦ
  refine ⟨C, fun c_pre n y i x_i hx ↦ ?_⟩
  have hmem : x_i ∈ Φ (pairStrings (encodeWord c_pre)
      (pairStrings (natAsString n) (pairStrings y (natAsString i)))) := by
    simpa [Φ, encodeWord_def] using hx
  simpa [prefixComplexityOf_def, encodeWord_def, prefixComplexityNat_def] using
    hC (encodeWord c_pre) (natAsString n) y (natAsString i) x_i hmem

private def decodeWord (α : Type*) [Primcodable α] (k : ℕ) : Option (List Bool) :=
  (canonicalDecode α k).map encodeWord

private lemma primrec_decodeWord (α : Type*) [Primcodable α] : Primrec (decodeWord α) :=
  Primrec.option_map (primrec_canonicalDecode α) (primrec_encodeWord.comp Primrec.snd).to₂

private def collectPreimagesStep (α : Type*) [Primcodable α] (c : Nat.Partrec.Code) (n : ℕ)
    (y_word : List Bool) (S k : ℕ) (acc : Option (List (List Bool))) : Option (List (List Bool)) :=
  acc.bind fun L ↦
    Option.casesOn (decodeWord α k) (some L) fun w ↦
      (evalPlainIterStep c n w S).map fun out ↦
        if out = y_word then L ++ [w] else L

private def collectPreimages (α : Type*) [Primcodable α] (c : Nat.Partrec.Code) (n : ℕ)
    (y_word : List Bool) (B S : ℕ) : Option (List (List Bool)) :=
  Nat.rec (some []) (fun k acc ↦ collectPreimagesStep α c n y_word S k acc) B

private def checkCandidate (α : Type*) [Primcodable α] (p : ℕ × ℕ) :
    Option (Option (List Bool)) :=
  (Encodable.decode (α := Nat.Partrec.Code × ℕ × List Bool) p.1).bind fun q ↦
    Option.casesOn (decodeWord α p.2.unpair.2) (some none) fun w ↦
      (evalPlainIterStep q.1 q.2.1 w p.2.unpair.1).map fun out ↦
        if out = q.2.2 then some w else none

private lemma primrec_checkCandidate (α : Type*) [Primcodable α] :
    Primrec (checkCandidate α) := by
  refine Primrec.option_bind (Primrec.decode.comp Primrec.fst) ?_
  let δ := (ℕ × ℕ) × (Nat.Partrec.Code × ℕ × List Bool)
  have hk : Primrec (fun r : δ ↦ r.1.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  refine Primrec.option_casesOn (σ := Option (Option (List Bool)))
    ((primrec_decodeWord α).comp hk) (Primrec.const (some none)) ?_
  have hc : Primrec (fun r : δ × List Bool ↦ r.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hn : Primrec (fun r : δ × List Bool ↦ r.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hS : Primrec (fun r : δ × List Bool ↦ r.1.1.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hev : Primrec (fun r : δ × List Bool ↦
      evalPlainIterStep r.1.2.1 r.1.2.2.1 r.2 r.1.1.2.unpair.1) :=
    primrec_evalPlainIterStep.comp ((hc.pair (hn.pair Primrec.snd)).pair hS)
  have hw : Primrec (fun p : (δ × List Bool) × List Bool ↦ p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hyw : Primrec (fun p : (δ × List Bool) × List Bool ↦ p.1.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hite : Primrec (fun p : (δ × List Bool) × List Bool ↦
      if p.2 = p.1.1.2.2.2 then some p.1.2 else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd hyw)
      (Primrec.option_some.comp hw) (Primrec.const none)
  exact Primrec.option_map hev hite.to₂

private def collectPreimagesRaw (α : Type*) [Primcodable α] (p : ℕ × ℕ) :
    Option (List (List Bool)) :=
  Nat.rec (some [])
    (fun k acc ↦ acc.bind fun L ↦
      (checkCandidate α (p.1, Nat.pair p.2.unpair.2 k)).map fun ow ↦
        Option.casesOn ow L fun w ↦ L ++ [w])
    p.2.unpair.1

private lemma primrec_collectPreimagesRaw (α : Type*) [Primcodable α] :
    Primrec (collectPreimagesRaw α) := by
  let step : (ℕ × ℕ) → ℕ × Option (List (List Bool)) → Option (List (List Bool)) := fun a s ↦
    s.2.bind fun L ↦
      (checkCandidate α (a.1, Nat.pair a.2.unpair.2 s.1)).map fun ow ↦
        Option.casesOn ow L fun w ↦ L ++ [w]
  have hstep : Primrec₂ step := by
    refine Primrec.option_bind (Primrec.snd.comp Primrec.snd) ?_
    let η := ((ℕ × ℕ) × (ℕ × Option (List (List Bool)))) × List (List Bool)
    have harg : Primrec (fun r : η ↦ (r.1.1.1, Nat.pair r.1.1.2.unpair.2 r.1.2.1)) :=
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.encode.comp
          ((Primrec.snd.comp (Primrec.unpair.comp
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
    refine Primrec.option_map ((primrec_checkCandidate α).comp harg) ?_
    have hL : Primrec (fun q : η × Option (List Bool) ↦ q.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hsome : Primrec (fun q : (η × Option (List Bool)) × List Bool ↦ q.1.1.2 ++ [q.2]) :=
      Primrec.list_append.comp (hL.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
    exact (Primrec.option_casesOn Primrec.snd hL hsome.to₂).to₂
  exact Primrec.nat_rec'
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    (Primrec.const (some ([] : List (List Bool))))
    hstep

private lemma collectPreimagesRaw_eq (α : Type*) [Primcodable α] (c : Nat.Partrec.Code) (n : ℕ)
    (y_word : List Bool) (B S : ℕ) :
    collectPreimagesRaw α (Encodable.encode (c, n, y_word), Nat.pair B S) =
      collectPreimages α c n y_word B S := by
  simp only [collectPreimagesRaw, Nat.unpair_pair]
  let f : ℕ → Option (List (List Bool)) → Option (List (List Bool)) := fun k acc ↦
    acc.bind fun L ↦
      (checkCandidate α (Encodable.encode (c, n, y_word), Nat.pair S k)).map fun ow ↦
        Option.casesOn ow L fun w ↦ L ++ [w]
  change Nat.rec (some []) f B = collectPreimages α c n y_word B S
  induction B with
  | zero => rfl
  | succ B ih =>
    change f B (Nat.rec (some []) f B) =
      collectPreimagesStep α c n y_word S B (collectPreimages α c n y_word B S)
    rw [ih]
    simp only [f, collectPreimagesStep, checkCandidate, Encodable.encodek,
      Option.bind_some, Nat.unpair_pair]
    cases hL : collectPreimages α c n y_word B S with
    | none => rfl
    | some L =>
      simp only [Option.bind_some]
      cases hdec : decodeWord α B with
      | none => rfl
      | some w =>
        simp only [Option.map_map]
        cases hev : evalPlainIterStep c n w S with
        | none => rfl
        | some out =>
          simp only [Option.map_some]
          split_ifs with h <;> simp [h]

private lemma collectPreimages_eq_of_some {α : Type*} [Primcodable α] {c : Nat.Partrec.Code}
    {n : ℕ} {y_word : List Bool} {B S : ℕ} {L : List (List Bool)}
    (hL : collectPreimages α c n y_word B S = some L) :
    ∀ S' L', collectPreimages α c n y_word B S' = some L' → L = L' := by
  induction B generalizing L with
  | zero =>
    intro S' L' hL'
    simp only [collectPreimages] at hL hL'
    cases hL; cases hL'; rfl
  | succ B ih =>
    intro S' L' hL'
    simp only [collectPreimages, collectPreimagesStep, decodeWord,
      Option.bind_eq_some_iff] at hL hL'
    rcases hL with ⟨L₁, hL₁, hstep₁⟩
    rcases hL' with ⟨L₂, hL₂, hstep₂⟩
    obtain rfl := ih hL₁ S' L₂ hL₂
    cases hdec : canonicalDecode α B with
    | none =>
      rw [hdec] at hstep₁ hstep₂
      cases hstep₁; cases hstep₂; rfl
    | some z =>
      rw [hdec, Option.map_some, Option.map_eq_some_iff] at hstep₁ hstep₂
      rcases hstep₁ with ⟨o₁, ho₁, rfl⟩
      rcases hstep₂ with ⟨o₂, ho₂, rfl⟩
      have h1 : o₁ ∈ evalPlainIter c n (encodeWord z) :=
        (evalPlainIter_eq_rfindOpt c n (encodeWord z)).symm ▸
          (Nat.rfindOpt_mono (fun hle hy ↦ evalPlainIterStep_mono hle hy)).mpr ⟨S, ho₁⟩
      have h2 : o₂ ∈ evalPlainIter c n (encodeWord z) :=
        (evalPlainIter_eq_rfindOpt c n (encodeWord z)).symm ▸
          (Nat.rfindOpt_mono (fun hle hy ↦ evalPlainIterStep_mono hle hy)).mpr ⟨S', ho₂⟩
      rw [Part.mem_unique h1 h2]

private lemma collectPreimages_prefix {α : Type*} [Primcodable α] {c : Nat.Partrec.Code}
    {n : ℕ} {y_word : List Bool} {B₁ B₂ S₁ S₂ : ℕ} {L₁ L₂ : List (List Bool)}
    (hB : B₁ ≤ B₂) (h₁ : collectPreimages α c n y_word B₁ S₁ = some L₁)
    (h₂ : collectPreimages α c n y_word B₂ S₂ = some L₂) :
    L₁ <+: L₂ := by
  induction B₂, hB using Nat.le_induction generalizing L₂ with
  | base =>
    rw [collectPreimages_eq_of_some h₁ S₂ L₂ h₂]
  | succ k _ ih =>
    simp only [collectPreimages, collectPreimagesStep, decodeWord, Option.bind_eq_some_iff] at h₂
    rcases h₂ with ⟨L₀, hL₀, hstep⟩
    have hpre := ih hL₀
    cases hdec : canonicalDecode α k with
    | none =>
      rw [hdec] at hstep; cases hstep; exact hpre
    | some z =>
      rw [hdec, Option.map_some, Option.map_eq_some_iff] at hstep
      rcases hstep with ⟨out, _, rfl⟩
      split_ifs
      · exact hpre.trans (List.prefix_append _ _)
      · exact hpre

private lemma collectPreimages_mem_iff {α : Type*} [Primcodable α] {c : Nat.Partrec.Code}
    {f : α → α} (hc : ComputesWordMap c f) {n : ℕ} {y : α} {B S : ℕ} {L : List (List Bool)}
    (hL : collectPreimages α c n (encodeWord y) B S = some L) {w : List Bool} :
    w ∈ L ↔ ∃ x : α, Encodable.encode x < B ∧ (f^[n]) x = y ∧ encodeWord x = w := by
  induction B generalizing L with
  | zero =>
    simp only [collectPreimages] at hL
    cases hL
    simp
  | succ B ih =>
    simp only [collectPreimages, collectPreimagesStep, decodeWord, Option.bind_eq_some_iff] at hL
    rcases hL with ⟨L₀, hL₀, hstep⟩
    have ih' := ih hL₀
    cases hdec : canonicalDecode α B with
    | none =>
      rw [hdec] at hstep
      cases hstep
      rw [ih']
      constructor
      · rintro ⟨x, hxB, hfx, rfl⟩
        exact ⟨x, Nat.lt_succ_of_lt hxB, hfx, rfl⟩
      · rintro ⟨x, hxB, hfx, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hxB with hx | heq
        · exact ⟨x, hx, hfx, rfl⟩
        · have hs := canonicalDecode_eq_some_iff.mpr heq
          rw [hdec] at hs
          simp at hs
    | some z =>
      have hz : Encodable.encode z = B := canonicalDecode_eq_some_iff.mp hdec
      rw [hdec, Option.map_some, Option.map_eq_some_iff] at hstep
      rcases hstep with ⟨out, houtStep, hEq⟩
      have hout : out ∈ evalPlainIter c n (encodeWord z) :=
        (evalPlainIter_eq_rfindOpt c n (encodeWord z)).symm ▸
          (Nat.rfindOpt_mono (fun hle hy ↦ evalPlainIterStep_mono hle hy)).mpr ⟨S, houtStep⟩
      have hfz : out = encodeWord ((f^[n]) z) := by
        rw [evalPlainIter_of_computesWordMap hc] at hout
        exact Part.mem_some_iff.mp hout
      have hfz_iff : out = encodeWord y ↔ (f^[n]) z = y := by
        rw [hfz]
        exact encodeWord_injective.eq_iff
      subst hEq
      split_ifs with houty
      · simp only [List.mem_append, List.mem_singleton, ih']
        constructor
        · rintro (⟨x, hxB, hfx, rfl⟩ | rfl)
          · exact ⟨x, Nat.lt_succ_of_lt hxB, hfx, rfl⟩
          · exact ⟨z, hz ▸ Nat.lt_succ_self B, hfz_iff.mp houty, rfl⟩
        · rintro ⟨x, hxB, hfx, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hxB with hx | heq
          · exact Or.inl ⟨x, hx, hfx, rfl⟩
          · have hxz : x = z := Encodable.encode_injective (heq.trans hz.symm)
            subst hxz
            exact Or.inr rfl
      · rw [ih']
        constructor
        · rintro ⟨x, hxB, hfx, rfl⟩
          exact ⟨x, Nat.lt_succ_of_lt hxB, hfx, rfl⟩
        · rintro ⟨x, hxB, hfx, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hxB with hx | heq
          · exact ⟨x, hx, hfx, rfl⟩
          · have hxz : x = z := Encodable.encode_injective (heq.trans hz.symm)
            subst hxz
            exact absurd (hfz_iff.mpr hfx) houty

private lemma collectPreimages_nodup {α : Type*} [Primcodable α] {c : Nat.Partrec.Code}
    {f : α → α} (hc : ComputesWordMap c f) {n : ℕ} {y : α} {B S : ℕ} {L : List (List Bool)}
    (hL : collectPreimages α c n (encodeWord y) B S = some L) : L.Nodup := by
  induction B generalizing L with
  | zero =>
    simp only [collectPreimages] at hL; cases hL; exact List.nodup_nil
  | succ B ih =>
    simp only [collectPreimages, collectPreimagesStep, decodeWord, Option.bind_eq_some_iff] at hL
    rcases hL with ⟨L₀, hL₀, hstep⟩
    have hnd := ih hL₀
    cases hdec : canonicalDecode α B with
    | none => rw [hdec] at hstep; cases hstep; exact hnd
    | some z =>
      have hz : Encodable.encode z = B := canonicalDecode_eq_some_iff.mp hdec
      rw [hdec, Option.map_some, Option.map_eq_some_iff] at hstep
      rcases hstep with ⟨out, _, rfl⟩
      split_ifs
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, fun w hw₁ u hu hwu ↦ ?_⟩
        rw [List.mem_singleton] at hu
        subst hu hwu
        obtain ⟨x, hxB, _, hxw⟩ := (collectPreimages_mem_iff hc hL₀).mp hw₁
        have hxz : x = z := encodeWord_injective hxw
        subst hxz
        omega
      · exact hnd

private lemma collectPreimages_mono_S {α : Type*} [Primcodable α] {c : Nat.Partrec.Code}
    {n : ℕ} {y_word : List Bool} {B S₁ S₂ : ℕ} {L : List (List Bool)} (hS : S₁ ≤ S₂)
    (hL : collectPreimages α c n y_word B S₁ = some L) :
    collectPreimages α c n y_word B S₂ = some L := by
  induction B generalizing L with
  | zero => simpa [collectPreimages] using hL
  | succ B ih =>
    simp only [collectPreimages, collectPreimagesStep, decodeWord,
      Option.bind_eq_some_iff] at hL ⊢
    rcases hL with ⟨L₀, hL₀, hstep⟩
    refine ⟨L₀, ih hL₀, ?_⟩
    cases hdec : canonicalDecode α B with
    | none => simpa [hdec] using hstep
    | some z =>
      rw [hdec, Option.map_some, Option.map_eq_some_iff] at hstep
      rcases hstep with ⟨out, hout, rfl⟩
      rw [Option.map_some, Option.map_eq_some_iff]
      exact ⟨out, evalPlainIterStep_mono hS hout, rfl⟩

private lemma exists_collectPreimages_some {α : Type*} [Primcodable α] {c : Nat.Partrec.Code}
    {f : α → α} (hc : ComputesWordMap c f) (n : ℕ) (y : α) (B : ℕ) :
    ∃ S : ℕ, ∃ L : List (List Bool), collectPreimages α c n (encodeWord y) B S = some L := by
  induction B with
  | zero => exact ⟨0, [], rfl⟩
  | succ B ih =>
    obtain ⟨S₀, L₀, hL₀⟩ := ih
    cases hdec : canonicalDecode α B with
    | none =>
      refine ⟨S₀, L₀, ?_⟩
      change collectPreimagesStep α c n (encodeWord y) S₀ B
        (collectPreimages α c n (encodeWord y) B S₀) = some L₀
      rw [hL₀, collectPreimagesStep, decodeWord, Option.bind_some, hdec]
      rfl
    | some z =>
      have hmem : encodeWord ((f^[n]) z) ∈ evalPlainIter c n (encodeWord z) := by
        rw [evalPlainIter_of_computesWordMap hc]; exact Part.mem_some _
      obtain ⟨S₁, hS₁⟩ :=
        ((Nat.rfindOpt_mono (fun hle hy ↦ evalPlainIterStep_mono hle hy)).mp
          ((evalPlainIter_eq_rfindOpt c n (encodeWord z)).symm ▸ hmem))
      let S := max S₀ S₁
      have hL₀' := collectPreimages_mono_S (le_max_left S₀ S₁) hL₀
      have hS₁' := evalPlainIterStep_mono (le_max_right S₀ S₁) hS₁
      refine ⟨S, if encodeWord ((f^[n]) z) = encodeWord y then L₀ ++ [encodeWord z] else L₀, ?_⟩
      change collectPreimagesStep α c n (encodeWord y) S B
        (collectPreimages α c n (encodeWord y) B S) = _
      rw [hL₀', collectPreimagesStep, decodeWord, Option.bind_some, hdec]
      dsimp only [Option.map_some]
      rw [Option.mem_def.mp hS₁']
      rfl

private def parseSearchQuad (w : List Bool) : Option (ℕ × ℕ) :=
  (unpairStrings w).bind fun p₁ ↦
    (unpairStrings p₁.2).bind fun p₂ ↦
      (unpairStrings p₂.2).bind fun p₃ ↦
        (canonicalDecode Nat.Partrec.Code (binaryWordEquiv.symm p₁.1)).map fun c ↦
          (Encodable.encode (c, p₂.1.length, p₃.1), p₃.2.length)

private lemma primrec_parseSearchQuad : Primrec parseSearchQuad := by
  refine Primrec.option_bind primrec_unpairStrings ?_
  refine Primrec.option_bind (primrec_unpairStrings.comp (Primrec.snd.comp Primrec.snd)) ?_
  refine Primrec.option_bind (primrec_unpairStrings.comp (Primrec.snd.comp Primrec.snd)) ?_
  let δ := ((List Bool × (List Bool × List Bool)) × (List Bool × List Bool)) ×
    (List Bool × List Bool)
  have hc : Primrec (fun p : δ ↦
      canonicalDecode Nat.Partrec.Code (binaryWordEquiv.symm p.1.1.2.1)) :=
    (primrec_canonicalDecode Nat.Partrec.Code).comp
      (primrec_binaryWordEquiv_symm.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  refine Primrec.option_map hc ?_
  have hn : Primrec (fun q : δ × Nat.Partrec.Code ↦ q.1.1.2.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hy : Primrec (fun q : δ × Nat.Partrec.Code ↦ q.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun q : δ × Nat.Partrec.Code ↦ q.1.2.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  exact (Primrec.encode.comp (Primrec.snd.pair (hn.pair hy))).pair hi

/-- Bounded-search preimage complexity upper bound: given map code `c_f` computing `f : α → α`,
`n`, target `y`, and exact finite preimage set `C` of `y` under `f^[n]`, the `i`-th preimage in
canonical encoding order satisfies both the `K(i)` bound and the `K(C.card) + K(i)` bound. -/
theorem prefixComplexityOf_searchPreimage_le {α : Type*} [Primcodable α] {f : α → α} :
    ∃ C₀ : ℕ, ∀ (c_f : Nat.Partrec.Code), ComputesWordMap c_f f →
      ∀ (n : ℕ) (y : α) (C : Finset α), (∀ x : α, x ∈ C ↔ (f^[n]) x = y) →
        ∃ L : List α, L.Nodup ∧ L.length = C.card ∧ (∀ x : α, x ∈ L ↔ x ∈ C) ∧
          ∀ i (hi : i < L.length),
            prefixComplexityOf L[i] ≤
              prefixComplexityOf c_f + prefixComplexityNat n + prefixComplexityOf y +
                prefixComplexityNat i + C₀ ∧
            prefixComplexityOf L[i] ≤
              prefixComplexityOf c_f + prefixComplexityNat n + prefixComplexityNat C.card +
                prefixComplexityOf y + prefixComplexityNat i + C₀ := by
  let searchStep : List Bool → ℕ → Option (List Bool) := fun w t ↦
    (parseSearchQuad w).bind fun qi ↦
      (collectPreimagesRaw α (qi.1, t)).bind fun L ↦ L[qi.2]?
  have hsearch : Partrec (fun w : List Bool ↦ Nat.rfindOpt (searchStep w)) := by
    have hp : Primrec₂ searchStep := by
      refine Primrec.option_bind (primrec_parseSearchQuad.comp Primrec.fst) ?_
      have harg : Primrec (fun r : (List Bool × ℕ) × (ℕ × ℕ) ↦ (r.2.1, r.1.2)) :=
        (Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.fst)
      refine Primrec.option_bind ((primrec_collectPreimagesRaw α).comp harg) ?_
      have hi : Primrec (fun s : ((List Bool × ℕ) × (ℕ × ℕ)) × List (List Bool) ↦ s.1.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
      exact Primrec₂.comp Primrec.list_getElem? Primrec.snd hi
    exact Partrec.rfindOpt hp.to_comp
  obtain ⟨C₀, hC₀⟩ := prefixComplexity_post_seq4 hsearch
  refine ⟨C₀, fun c_f hcf n y C hC ↦ ?_⟩
  let B := C.sup Encodable.encode + 1
  obtain ⟨S, Lw, hLw⟩ := exists_collectPreimages_some hcf n y B
  have hmem_iff : ∀ {w : List Bool},
      w ∈ Lw ↔ ∃ x : α, Encodable.encode x < B ∧ (f^[n]) x = y ∧ encodeWord x = w :=
    fun {w} ↦ collectPreimages_mem_iff hcf hLw (w := w)
  have hLw_nd : Lw.Nodup := collectPreimages_nodup hcf hLw
  let L : List α := Lw.filterMap (fun w ↦ canonicalDecode α (binaryWordEquiv.symm w))
  have hmem_only : ∀ w ∈ Lw, ∃ x : α, Encodable.encode x < B ∧ (f^[n]) x = y ∧ encodeWord x = w :=
    fun w hw ↦ (hmem_iff (w := w)).mp hw
  have hL_map : L.map encodeWord = Lw := by
    dsimp [L]
    clear hLw hLw_nd hmem_iff
    induction Lw with
    | nil => rfl
    | cons w ws ih =>
      have hw := hmem_only w (by simp)
      rcases hw with ⟨x, _, _, rfl⟩
      have hws : ∀ u ∈ ws, ∃ x : α, Encodable.encode x < B ∧ (f^[n]) x = y ∧ encodeWord x = u :=
        fun u hu ↦ hmem_only u (by simp [hu])
      have hdec : canonicalDecode α (binaryWordEquiv.symm (encodeWord x)) = some x := by
        rw [encodeWord_def, binaryWordEquiv.symm_apply_apply]
        exact canonicalDecode_eq_some_iff.mpr rfl
      simp [hdec, ih hws]
  have hL_len_eq : L.length = Lw.length := by rw [← hL_map, List.length_map]
  have hL_nd : L.Nodup := by
    have hnd := hLw_nd
    rw [← hL_map] at hnd
    exact List.Nodup.of_map encodeWord hnd
  have hL_mem : ∀ x : α, x ∈ L ↔ x ∈ C := fun x ↦ by
    have hx_iff : encodeWord x ∈ Lw ↔ x ∈ L := by
      rw [← hL_map]
      exact List.mem_map_of_injective encodeWord_injective
    rw [← hx_iff, hmem_iff]
    constructor
    · rintro ⟨a, _, hfa, hea⟩
      obtain rfl := encodeWord_injective hea
      exact (hC a).mpr hfa
    · intro hxC
      refine ⟨x, ?_, (hC x).mp hxC, rfl⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := Encodable.encode) hxC)
  have hL_card : L.length = C.card := by
    classical
    have htoF : L.toFinset = C := by ext x; simp [hL_mem]
    rw [← List.toFinset_card_of_nodup hL_nd, htoF]
  refine ⟨L, hL_nd, hL_card, hL_mem, fun i hiL ↦ ?_⟩
  have hiLw : i < Lw.length := hL_len_eq ▸ hiL
  let w_i := Lw[i]
  have hw_i_eq : encodeWord L[i] = w_i := by
    have h := List.getElem_map (f := encodeWord) (l := L) (i := i) (h := by simp [hiL])
    simp only [hL_map] at h
    exact h.symm
  let arg := pairStrings (encodeWord c_f)
    (pairStrings (natAsString n) (pairStrings (encodeWord y) (natAsString i)))
  have hparse_arg :
      parseSearchQuad arg = some (Encodable.encode (c_f, n, encodeWord y), i) := by
    have hdec_cf : canonicalDecode Nat.Partrec.Code (binaryWordEquiv.symm (encodeWord c_f)) =
        some c_f := by
      rw [encodeWord_def, binaryWordEquiv.symm_apply_apply]
      exact canonicalDecode_eq_some_iff.mpr rfl
    simp [parseSearchQuad, arg, hdec_cf]
  have hstep_mem : w_i ∈ searchStep arg (Nat.pair B S) := by
    simp only [searchStep, hparse_arg, Option.mem_def, Option.bind_eq_some_iff]
    refine ⟨_, rfl, Lw, ?_, ?_⟩
    · rw [collectPreimagesRaw_eq]; exact hLw
    · simp [w_i]
  have huniq : ∀ {a b t₁ t₂}, a ∈ searchStep arg t₁ → b ∈ searchStep arg t₂ → a = b := by
    intro a b t₁ t₂ ha hb
    simp only [searchStep, hparse_arg, Option.mem_def, Option.bind_eq_some_iff] at ha hb
    rcases ha with ⟨_, hq1, L₁, hL₁, ha₁⟩
    rcases hb with ⟨_, hq2, L₂, hL₂, hb₂⟩
    cases hq1; cases hq2
    dsimp only at hL₁ ha₁ hL₂ hb₂
    rw [← Nat.pair_unpair t₁, collectPreimagesRaw_eq] at hL₁
    rw [← Nat.pair_unpair t₂, collectPreimagesRaw_eq] at hL₂
    rcases le_total t₁.unpair.1 t₂.unpair.1 with hB | hB
    · obtain ⟨r, hr⟩ := collectPreimages_prefix hB hL₁ hL₂
      have hi1 : i < L₁.length := by
        by_contra hle
        rw [List.getElem?_eq_none (not_lt.mp hle)] at ha₁
        cases ha₁
      rw [List.getElem?_eq_getElem hi1] at ha₁
      cases ha₁
      rw [← hr, List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1] at hb₂
      cases hb₂; rfl
    · obtain ⟨r, hr⟩ := collectPreimages_prefix hB hL₂ hL₁
      have hi2 : i < L₂.length := by
        by_contra hle
        rw [List.getElem?_eq_none (not_lt.mp hle)] at hb₂
        cases hb₂
      rw [List.getElem?_eq_getElem hi2] at hb₂
      cases hb₂
      rw [← hr, List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2] at ha₁
      cases ha₁; rfl
  have hmem_rf : w_i ∈ Nat.rfindOpt (searchStep arg) :=
    mem_rfindOpt_of_unique huniq hstep_mem
  have hbound := hC₀ (encodeWord c_f) (natAsString n) (encodeWord y) (natAsString i) w_i hmem_rf
  simp only [prefixComplexityOf_def, prefixComplexityNat_def, ← encodeWord_def]
  rw [← hw_i_eq] at hbound
  exact ⟨hbound, hbound.trans (by omega)⟩

/-- Complexity of `2 ^ n` is bounded above by `K(n) + C`. -/
theorem prefixComplexityNat_two_pow_le :
    ∃ C : ℕ, ∀ n : ℕ, prefixComplexityNat (2 ^ n) ≤ prefixComplexityNat n + C := by
  have hpow : Primrec (fun n : ℕ ↦ 2 ^ n) :=
    (Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
      fun n ↦ by
        dsimp only [id_eq]
        induction n with
        | zero => rfl
        | succ n ih => simp [pow_succ', ih]
  have hf : Computable (fun w : List Bool ↦ natAsString (2 ^ w.length)) :=
    computable_natAsString.comp (hpow.comp Primrec.list_length).to_comp
  obtain ⟨C, hC⟩ := prefixComplexity_map_le hf
  refine ⟨C, fun n ↦ ?_⟩
  simpa [prefixComplexityNat_def] using hC (natAsString n)

end OrbitAndPreimageBounds

end Papers.arxiv_2507_04780
