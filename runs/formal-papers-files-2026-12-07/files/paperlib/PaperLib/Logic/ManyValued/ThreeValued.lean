module

public import PaperLib.Order.Lattice.BelnapBilattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.NormNum

/-!
# Three-Valued Logics, Valuation Schemes, and Intersective Mixed Consequence

Formalization of three-valued propositional logics over `KleeneThreeChain` under standard Lean
axioms: embeddings, $\alpha$-collapsers, Fitting's information order, setwise extrema,
truth-table predicates, constant-free $(\neg, \wedge, \vee)$-formulas with **LK** rules,
valuation schemes (`strongKleeneScheme`, `weakKleeneScheme`, `lispScheme`, `cantwellScheme`),
and the five intersective mixed consequence relations (`ss`, `tt`, `st`, `ts`, `ss ∩ tt`).

## Main definitions

- `PaperLib.KleeneThreeChain.{toRat, fromBool, IsBooleanVal, collapser, fittingLE}`,
  `PaperLib.KleeneThreeChain.{infoPartialOrder, setInf, setSup}`: chain embeddings, collapsers,
  information order, and setwise extrema.
- `PaperLib.KleeneThreeChain.{IsBooleanNormalNary, IsInfoMonotonicNary, IsCollapsibleNary}` (with
  unary/binary variants): truth-table operator predicates.
- `PaperLib.ThreeValuedLogic.PropositionalFormula` (`IsAtomic`, `complexity`, `vars`, `renameVars`,
  `evalBool`, `classicalEntails`): constant-free formulas and classical consequence.
- `PaperLib.ThreeValuedLogic.{ThreeValuedScheme, evalScheme, strongKleeneScheme}`,
  `PaperLib.ThreeValuedLogic.{weakKleeneScheme, lispScheme, cantwellScheme, cantwellCondOp}`:
  valuation schemes and canonical three-valued operators.
- `PaperLib.ThreeValuedLogic.{ThreeValuedConsequence, schemeEntails}` and
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.IsInferentiallyClassical`: mixed consequence.

## Main results

- `PaperLib.KleeneThreeChain.not_isInfoMonotonicUnary_of_isCollapsibleUnary_not` and
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.not_isCollapsible_of_isMonotonic`: incompatibility
  of $\alpha$-collapsibility and information monotonicity.
- `PaperLib.ThreeValuedLogic.PropositionalFormula.classicalEntails_neg_left_iff` (and the other
  five **LK** equivalences): bidirectional classical sequent rules.
- `PaperLib.ThreeValuedLogic.evalScheme_fromBool`,
  `PaperLib.ThreeValuedLogic.collapser_true_evalScheme_of_isTruthCollapsible`,
  `PaperLib.ThreeValuedLogic.collapser_false_evalScheme_of_isFalsityCollapsible`, and
  `PaperLib.ThreeValuedLogic.evalScheme_fittingLE_of_isMonotonic`: compositional lifting theorems.
- `PaperLib.ThreeValuedLogic.strongKleeneScheme_ssInterTt_sep_ts`, `strongKleeneScheme_ss_sep_tt`,
  `strongKleeneScheme_tt_sep_ss`, `strongKleeneScheme_st_sep_ss_and_tt`,
  `isInferentiallyClassical_st_strongKleeneScheme`, `not_isInferentiallyClassical_ts`, and
  `not_isInferentiallyClassical_ssInterTt`: Strong Kleene separations and classicality.

## References

- D. A. Bochvar and M. Bergmann, *Hist. Philos. Logic* **2** (1981), 87–112,
  `doi:10.1080/01445348108837023`.
- G. Cattaneo and G. Nisticò, *Fuzzy Sets Syst.* **33** (1989), 165–190,
  `doi:10.1016/0165-0114(89)90239-x`.
- J. Cantwell, *Notre Dame J. Form. Log.* **49** (2008), 245–260, `doi:10.1215/00294527-2008-010`.
- B. Mobasher, D. Pigozzi, G. Slutzki, and G. Voutsadakis, *Algebra Univers.* **43** (2000),
  109–125, `doi:10.1007/s000120050149`.
-/

public section

universe u

namespace PaperLib

/-! ### Part 1: Rational/Boolean Embeddings, Information Order, and Truth-Table Properties -/

namespace KleeneThreeChain

/-- Rational embedding of `KleeneThreeChain` sending `.bot ↦ 0`, `.mid ↦ 1 / 2`, `.top ↦ 1`. -/
@[expose] def toRat : KleeneThreeChain → ℚ
  | .bot => 0 | .mid => 1 / 2 | .top => 1

@[simp, grind =] lemma toRat_bot : toRat .bot = 0 := rfl

@[simp, grind =] lemma toRat_mid : toRat .mid = 1 / 2 := rfl

@[simp, grind =] lemma toRat_top : toRat .top = 1 := rfl

/-- The rational embedding `toRat` is injective. -/
theorem toRat_injective : Function.Injective toRat := by
  intro x y h; cases x <;> cases y <;> simp_all

/-- Injectivity characterization `toRat x = toRat y ↔ x = y`. -/
@[simp, grind =] theorem toRat_inj {x y : KleeneThreeChain} : toRat x = toRat y ↔ x = y :=
  toRat_injective.eq_iff

/-- The rational embedding `toRat` reflects and preserves `≤`. -/
@[simp, grind =] theorem toRat_le_iff (x y : KleeneThreeChain) : toRat x ≤ toRat y ↔ x ≤ y := by
  cases x <;> cases y <;> first
    | exact iff_of_true (by norm_num) (by decide) | exact iff_of_false (by norm_num) (by decide)

/-- The rational embedding `toRat` reflects and preserves `<`. -/
@[simp, grind =] theorem toRat_lt_iff (x y : KleeneThreeChain) : toRat x < toRat y ↔ x < y := by
  cases x <;> cases y <;> first
    | exact iff_of_true (by norm_num) (by decide) | exact iff_of_false (by norm_num) (by decide)

/-- Classical Boolean embedding `false ↦ .bot`, `true ↦ .top` into `KleeneThreeChain`. -/
@[expose] def fromBool : Bool → KleeneThreeChain | false => .bot | true => .top

@[simp, grind =] lemma fromBool_false : fromBool false = .bot := rfl

@[simp, grind =] lemma fromBool_true : fromBool true = .top := rfl

/-- `fromBool` intertwines Boolean negation with Kleene involution. -/
@[simp, grind =] theorem fromBool_not (b : Bool) : fromBool (!b) = (fromBool b).inv := by
  cases b <;> rfl

/-- `fromBool` intertwines Boolean conjunction with lattice meet. -/
@[simp, grind =] theorem fromBool_and (a b : Bool) :
    fromBool (a && b) = fromBool a ⊓ fromBool b := by cases a <;> cases b <;> rfl

/-- `fromBool` intertwines Boolean disjunction with lattice join. -/
@[simp, grind =] theorem fromBool_or (a b : Bool) :
    fromBool (a || b) = fromBool a ⊔ fromBool b := by cases a <;> cases b <;> rfl

/-- The Boolean embedding `fromBool` is injective. -/
theorem fromBool_injective : Function.Injective fromBool := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-- Injectivity characterization `fromBool a = fromBool b ↔ a = b`. -/
@[simp, grind =] theorem fromBool_inj {a b : Bool} : fromBool a = fromBool b ↔ a = b :=
  fromBool_injective.eq_iff

/-- `fromBool` is an order embedding from `Bool` into `KleeneThreeChain`. -/
@[simp, grind =] theorem fromBool_le_fromBool_iff (a b : Bool) :
    fromBool a ≤ fromBool b ↔ a ≤ b := by cases a <;> cases b <;> decide

/-- Predicate identifying the two classical truth values `.top` and `.bot`. -/
@[expose] def IsBooleanVal (x : KleeneThreeChain) : Prop := x = .top ∨ x = .bot

instance instDecidablePredIsBooleanVal : DecidablePred IsBooleanVal :=
  fun x ↦ inferInstanceAs (Decidable (x = .top ∨ x = .bot))

/-- Characterization of `IsBooleanVal x` as `x = .top ∨ x = .bot`. -/
@[grind =] theorem isBooleanVal_iff (x : KleeneThreeChain) :
    IsBooleanVal x ↔ x = .top ∨ x = .bot := Iff.rfl

/-- A value in `KleeneThreeChain` is Boolean if and only if it is not `.mid`. -/
@[grind =] theorem isBooleanVal_iff_ne_mid (x : KleeneThreeChain) :
    IsBooleanVal x ↔ x ≠ .mid := by cases x <;> decide

/-- Every embedded Boolean value satisfies `IsBooleanVal`. -/
theorem isBooleanVal_fromBool (b : Bool) : IsBooleanVal (fromBool b) := by cases b <;> decide

/-- The middle truth value `.mid` is not Boolean. -/
theorem not_isBooleanVal_mid : ¬IsBooleanVal .mid := by decide

/-- The range of `fromBool` equals the set of Boolean values in `KleeneThreeChain`. -/
@[grind =] theorem mem_range_fromBool_iff (x : KleeneThreeChain) :
    x ∈ Set.range fromBool ↔ IsBooleanVal x := by
  cases x with
  | bot => exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨false, rfl⟩⟩
  | mid => exact ⟨fun ⟨b, hb⟩ ↦ by cases b <;> simp at hb, fun h ↦ absurd h not_isBooleanVal_mid⟩
  | top => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨true, rfl⟩⟩

/-- The $\alpha$-collapser $\tau_\alpha : \mathcal{L}_3 \to \mathbf{2}$, sending `.mid` to `α`. -/
@[expose] def collapser (α : Bool) : KleeneThreeChain → Bool
  | .top => true | .bot => false | .mid => α

@[simp, grind =] lemma collapser_top (α : Bool) : collapser α .top = true := rfl

@[simp, grind =] lemma collapser_bot (α : Bool) : collapser α .bot = false := rfl

@[simp, grind =] lemma collapser_mid (α : Bool) : collapser α .mid = α := rfl

/-- Every $\alpha$-collapser is a left inverse to `fromBool`. -/
@[simp, grind =] theorem collapser_fromBool (α b : Bool) : collapser α (fromBool b) = b := by
  cases b <;> rfl

/-- The truth collapser `collapser true` sends `x` to `true` iff `x` is designated. -/
@[simp, grind =] theorem collapser_true_eq_true_iff (x : KleeneThreeChain) :
    collapser true x = true ↔ x.IsDesignated := by cases x <;> decide

/-- The falsity collapser `collapser false` sends `x` to `true` iff `x = .top`. -/
@[simp, grind =] theorem collapser_false_eq_true_iff (x : KleeneThreeChain) :
    collapser false x = true ↔ x = .top := by cases x <;> decide

/-- On Boolean values, `fromBool ∘ collapser α` is the identity. -/
theorem fromBool_collapser_eq_self {x : KleeneThreeChain} (hx : IsBooleanVal x) (α : Bool) :
    fromBool (collapser α x) = x := by cases x <;> simp_all [isBooleanVal_iff]

/-- Fitting's information ordering $\le_{\mathrm{I}}$ on `KleeneThreeChain`. -/
@[expose] def fittingLE (x y : KleeneThreeChain) : Prop := x = .mid ∨ x = y

instance instDecidableRelFittingLE : DecidableRel fittingLE :=
  fun x y ↦ inferInstanceAs (Decidable (x = .mid ∨ x = y))

/-- Unfolding characterization of Fitting's information ordering `fittingLE`. -/
@[grind =] theorem fittingLE_iff (x y : KleeneThreeChain) :
    fittingLE x y ↔ x = .mid ∨ x = y := Iff.rfl

/-- Reflexivity of Fitting's information ordering `fittingLE`. -/
theorem fittingLE_refl (x : KleeneThreeChain) : fittingLE x x := Or.inr rfl

/-- Antisymmetry of Fitting's information ordering `fittingLE`. -/
theorem fittingLE_antisymm {x y : KleeneThreeChain}
    (h₁ : fittingLE x y) (h₂ : fittingLE y x) : x = y := by
  cases x <;> cases y <;> simp_all [fittingLE]

/-- Transitivity of Fitting's information ordering `fittingLE`. -/
theorem fittingLE_trans {x y z : KleeneThreeChain}
    (h₁ : fittingLE x y) (h₂ : fittingLE y z) : fittingLE x z := by
  cases x <;> cases y <;> cases z <;> simp_all [fittingLE]

/-- Named `PartialOrder` for `fittingLE` (kept as a `def` to avoid clashing with truth order). -/
@[expose, instance_reducible] def infoPartialOrder : PartialOrder KleeneThreeChain where
  le := fittingLE; lt x y := fittingLE x y ∧ ¬fittingLE y x; le_refl := fittingLE_refl
  le_trans _ _ _ := fittingLE_trans; le_antisymm _ _ := fittingLE_antisymm
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Characterization of `infoPartialOrder.le` as `fittingLE`. -/
theorem infoPartialOrder_le_iff (x y : KleeneThreeChain) :
    infoPartialOrder.le x y ↔ fittingLE x y := Iff.rfl

/-- `.mid` is the least element under Fitting's information ordering. -/
theorem mid_fittingLE (x : KleeneThreeChain) : fittingLE .mid x := Or.inl rfl

/-- Only `.mid` lies below `.mid` in Fitting's information ordering. -/
@[grind =] theorem fittingLE_mid_iff (x : KleeneThreeChain) :
    fittingLE x .mid ↔ x = .mid := by cases x <;> decide

/-- `.top` is maximal in Fitting's information ordering. -/
@[grind =] theorem top_fittingLE_iff (x : KleeneThreeChain) :
    fittingLE .top x ↔ x = .top := by cases x <;> decide

/-- `.bot` is maximal in Fitting's information ordering. -/
@[grind =] theorem bot_fittingLE_iff (x : KleeneThreeChain) :
    fittingLE .bot x ↔ x = .bot := by cases x <;> decide

/-- `.mid` lies below `.top` in Fitting's information ordering. -/
theorem mid_fittingLE_top : fittingLE .mid .top := mid_fittingLE .top

/-- `.mid` lies below `.bot` in Fitting's information ordering. -/
theorem mid_fittingLE_bot : fittingLE .mid .bot := mid_fittingLE .bot

/-- `.bot` does not lie below `.top` in Fitting's information ordering. -/
theorem not_bot_fittingLE_top : ¬fittingLE .bot .top := by decide

/-- `.top` does not lie below `.bot` in Fitting's information ordering. -/
theorem not_top_fittingLE_bot : ¬fittingLE .top .bot := by decide

/-- Infimum of a set `S : Set KleeneThreeChain` in the truth chain (`∅ ↦ .top`). -/
@[expose] noncomputable def setInf (S : Set KleeneThreeChain) : KleeneThreeChain := by
  classical exact if .bot ∈ S then .bot else if .mid ∈ S then .mid else .top

/-- Supremum of a set `S : Set KleeneThreeChain` in the truth chain (`∅ ↦ .bot`). -/
@[expose] noncomputable def setSup (S : Set KleeneThreeChain) : KleeneThreeChain := by
  classical exact if .top ∈ S then .top else if .mid ∈ S then .mid else .bot

/-- The infimum of the empty set is `.top`. -/
@[simp, grind =] theorem setInf_empty : setInf ∅ = .top := by classical simp [setInf]

/-- The supremum of the empty set is `.bot`. -/
@[simp, grind =] theorem setSup_empty : setSup ∅ = .bot := by classical simp [setSup]

/-- `setInf S = .top` if and only if every element of `S` is `.top`. -/
@[grind =] theorem setInf_eq_top_iff (S : Set KleeneThreeChain) :
    setInf S = .top ↔ ∀ x ∈ S, x = .top := by
  classical dsimp only [setInf]; split_ifs with hb hm
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (h .bot hb) (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (h .mid hm) (by decide)⟩
  · exact ⟨fun _ x hx ↦ by cases x <;> simp_all, fun _ ↦ rfl⟩

/-- `setInf S = .bot` if and only if `.bot ∈ S`. -/
@[simp, grind =] theorem setInf_eq_bot_iff (S : Set KleeneThreeChain) :
    setInf S = .bot ↔ .bot ∈ S := by
  classical dsimp only [setInf]; split_ifs with hb hm <;> simp_all

/-- `setInf S = .mid` if and only if `.bot ∉ S` and `.mid ∈ S`. -/
@[grind =] theorem setInf_eq_mid_iff (S : Set KleeneThreeChain) :
    setInf S = .mid ↔ .bot ∉ S ∧ .mid ∈ S := by
  classical dsimp only [setInf]; split_ifs with hb hm <;> simp_all

/-- `setSup S = .top` if and only if `.top ∈ S`. -/
@[simp, grind =] theorem setSup_eq_top_iff (S : Set KleeneThreeChain) :
    setSup S = .top ↔ .top ∈ S := by
  classical dsimp only [setSup]; split_ifs with ht hm <;> simp_all

/-- `setSup S = .bot` if and only if every element of `S` is `.bot`. -/
@[grind =] theorem setSup_eq_bot_iff (S : Set KleeneThreeChain) :
    setSup S = .bot ↔ ∀ x ∈ S, x = .bot := by
  classical dsimp only [setSup]; split_ifs with ht hm
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (h .top ht) (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (h .mid hm) (by decide)⟩
  · exact ⟨fun _ x hx ↦ by cases x <;> simp_all, fun _ ↦ rfl⟩

/-- `setSup S = .mid` if and only if `.top ∉ S` and `.mid ∈ S`. -/
@[grind =] theorem setSup_eq_mid_iff (S : Set KleeneThreeChain) :
    setSup S = .mid ↔ .top ∉ S ∧ .mid ∈ S := by
  classical dsimp only [setSup]; split_ifs with ht hm <;> simp_all

/-- `setInf S` is a lower bound for `S` in the truth chain. -/
theorem setInf_le_of_mem {S : Set KleeneThreeChain} {x : KleeneThreeChain} (hx : x ∈ S) :
    setInf S ≤ x := by
  cases hS : setInf S with
  | bot => exact bot_le | top => rw [(setInf_eq_top_iff S).mp hS x hx]
  | mid => cases x with
    | bot => exact absurd hx ((setInf_eq_mid_iff S).mp hS).1
    | mid => exact le_rfl | top => exact le_top

/-- `setInf S` is the greatest lower bound of `S` in the truth chain. -/
@[grind =] theorem le_setInf_iff (S : Set KleeneThreeChain) (a : KleeneThreeChain) :
    a ≤ setInf S ↔ ∀ x ∈ S, a ≤ x := by
  refine ⟨fun h x hx ↦ h.trans (setInf_le_of_mem hx), fun h ↦ ?_⟩
  cases hS : setInf S with
  | bot => exact h .bot ((setInf_eq_bot_iff S).mp hS)
  | mid => exact h .mid ((setInf_eq_mid_iff S).mp hS).2 | top => exact le_top

/-- `setSup S` is an upper bound for `S` in the truth chain. -/
theorem le_setSup_of_mem {S : Set KleeneThreeChain} {x : KleeneThreeChain} (hx : x ∈ S) :
    x ≤ setSup S := by
  cases hS : setSup S with
  | bot => rw [(setSup_eq_bot_iff S).mp hS x hx] | top => exact le_top
  | mid => cases x with
    | bot => exact bot_le | mid => exact le_rfl
    | top => exact absurd hx ((setSup_eq_mid_iff S).mp hS).1

/-- `setSup S` is the least upper bound of `S` in the truth chain. -/
@[grind =] theorem setSup_le_iff (S : Set KleeneThreeChain) (a : KleeneThreeChain) :
    setSup S ≤ a ↔ ∀ x ∈ S, x ≤ a := by
  refine ⟨fun h x hx ↦ (le_setSup_of_mem hx).trans h, fun h ↦ ?_⟩
  cases hS : setSup S with
  | bot => exact bot_le | mid => exact h .mid ((setSup_eq_mid_iff S).mp hS).2
  | top => exact h .top ((setSup_eq_top_iff S).mp hS)

/-- `setInf S` is designated if and only if every element of `S` is designated. -/
theorem isDesignated_setInf_iff (S : Set KleeneThreeChain) :
    (setInf S).IsDesignated ↔ ∀ x ∈ S, x.IsDesignated := by
  rw [(setInf S).isDesignated_iff_ne_bot, ne_eq, setInf_eq_bot_iff]
  exact ⟨fun hnb x hx ↦ x.isDesignated_iff_ne_bot.mpr fun e ↦ hnb (e ▸ hx),
    fun h hb ↦ absurd (h .bot hb) (by decide)⟩

/-- `setSup S` is designated if and only if some element of `S` is designated. -/
theorem isDesignated_setSup_iff (S : Set KleeneThreeChain) :
    (setSup S).IsDesignated ↔ ∃ x ∈ S, x.IsDesignated := by
  rw [(setSup S).isDesignated_iff_ne_bot, ne_eq, setSup_eq_bot_iff]
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hxd⟩ hall ↦ absurd (hall x hx ▸ hxd) (by decide)⟩
  by_contra hn; push Not at hn
  exact h fun x hx ↦ by have d := hn x hx; rwa [x.isDesignated_iff_ne_bot, not_not] at d

/-- Characterization of `setInf S ≤ setSup T` via strict and tolerant truth implications. -/
theorem setInf_le_setSup_iff (S T : Set KleeneThreeChain) : setInf S ≤ setSup T ↔
    ((∀ x ∈ S, x = .top) → ∃ y ∈ T, y = .top) ∧
      ((∀ x ∈ S, x.IsDesignated) → ∃ y ∈ T, y.IsDesignated) := by
  have hT : (∃ y ∈ T, y = .top) ↔ setSup T = .top := by
    rw [setSup_eq_top_iff]; exact ⟨fun ⟨_, hy, e⟩ ↦ e ▸ hy, fun h ↦ ⟨.top, h, rfl⟩⟩
  rw [← setInf_eq_top_iff S, hT, ← isDesignated_setInf_iff S, ← isDesignated_setSup_iff T]
  cases setInf S <;> cases setSup T <;> decide

section OperatorPredicates

section Nary
variable (α : Bool) {n : ℕ} (f : (Fin n → KleeneThreeChain) → KleeneThreeChain)
  (g : (Fin n → Bool) → Bool)

/-- Boolean normality of an $n$-ary truth-table operation relative to `g`. -/
@[expose] def IsBooleanNormalNary : Prop :=
  ∀ x : Fin n → Bool, f (fun i ↦ fromBool (x i)) = fromBool (g x)

instance instDecidableIsBooleanNormalNary : Decidable (IsBooleanNormalNary f g) :=
  Fintype.decidableForallFintype

/-- Logical characterization of `IsBooleanNormalNary`. -/
@[grind =] theorem isBooleanNormalNary_iff : IsBooleanNormalNary f g ↔
    ∀ x : Fin n → Bool, f (fun i ↦ fromBool (x i)) = fromBool (g x) := Iff.rfl

/-- Information monotonicity of an $n$-ary operation with respect to `fittingLE`. -/
@[expose] def IsInfoMonotonicNary : Prop :=
  ∀ x y : Fin n → KleeneThreeChain, (∀ i, fittingLE (x i) (y i)) → fittingLE (f x) (f y)

instance instDecidableIsInfoMonotonicNary : Decidable (IsInfoMonotonicNary f) :=
  Fintype.decidableForallFintype

/-- Logical characterization of `IsInfoMonotonicNary`. -/
@[grind =] theorem isInfoMonotonicNary_iff : IsInfoMonotonicNary f ↔
    ∀ x y : Fin n → KleeneThreeChain, (∀ i, fittingLE (x i) (y i)) →
      fittingLE (f x) (f y) := Iff.rfl

/-- `α`-collapsibility of an $n$-ary truth-table operation relative to `g`. -/
@[expose] def IsCollapsibleNary : Prop :=
  ∀ x : Fin n → KleeneThreeChain, collapser α (f x) = g (fun i ↦ collapser α (x i))

instance instDecidableIsCollapsibleNary : Decidable (IsCollapsibleNary α f g) :=
  Fintype.decidableForallFintype

/-- Logical characterization of `IsCollapsibleNary`. -/
@[grind =] theorem isCollapsibleNary_iff : IsCollapsibleNary α f g ↔
    ∀ x : Fin n → KleeneThreeChain, collapser α (f x) = g (fun i ↦ collapser α (x i)) := Iff.rfl
end Nary

section Unary
variable (α : Bool) (f : KleeneThreeChain → KleeneThreeChain) (g : Bool → Bool)

/-- Boolean normality of a unary truth-table operation relative to `g`. -/
@[expose] def IsBooleanNormalUnary : Prop := ∀ b : Bool, f (fromBool b) = fromBool (g b)

instance instDecidableIsBooleanNormalUnary : Decidable (IsBooleanNormalUnary f g) :=
  Fintype.decidableForallFintype

/-- Logical characterization of `IsBooleanNormalUnary`. -/
@[grind =] theorem isBooleanNormalUnary_iff :
    IsBooleanNormalUnary f g ↔ ∀ b : Bool, f (fromBool b) = fromBool (g b) := Iff.rfl

/-- Information monotonicity of a unary operation with respect to `fittingLE`. -/
@[expose] def IsInfoMonotonicUnary : Prop :=
  ∀ x y : KleeneThreeChain, fittingLE x y → fittingLE (f x) (f y)

instance instDecidableIsInfoMonotonicUnary : Decidable (IsInfoMonotonicUnary f) :=
  Fintype.decidableForallFintype

/-- Logical characterization of `IsInfoMonotonicUnary`. -/
@[grind =] theorem isInfoMonotonicUnary_iff : IsInfoMonotonicUnary f ↔
    ∀ x y : KleeneThreeChain, fittingLE x y → fittingLE (f x) (f y) := Iff.rfl

/-- `α`-collapsibility of a unary truth-table operation relative to `g`. -/
@[expose] def IsCollapsibleUnary : Prop :=
  ∀ x : KleeneThreeChain, collapser α (f x) = g (collapser α x)

instance instDecidableIsCollapsibleUnary : Decidable (IsCollapsibleUnary α f g) :=
  Fintype.decidableForallFintype

/-- Logical characterization of `IsCollapsibleUnary`. -/
@[grind =] theorem isCollapsibleUnary_iff :
    IsCollapsibleUnary α f g ↔ ∀ x : KleeneThreeChain, collapser α (f x) = g (collapser α x) :=
  Iff.rfl
end Unary

section Binary
variable (α : Bool) (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain)
  (g : Bool → Bool → Bool)

/-- Boolean normality of a binary truth-table operation relative to `g`. -/
@[expose] def IsBooleanNormalBinary : Prop :=
  ∀ a b : Bool, f (fromBool a) (fromBool b) = fromBool (g a b)

instance instDecidableIsBooleanNormalBinary : Decidable (IsBooleanNormalBinary f g) :=
  Fintype.decidableForallFintype

/-- Logical characterization of `IsBooleanNormalBinary`. -/
@[grind =] theorem isBooleanNormalBinary_iff :
    IsBooleanNormalBinary f g ↔ ∀ a b : Bool, f (fromBool a) (fromBool b) = fromBool (g a b) :=
  Iff.rfl

/-- Information monotonicity of a binary operation with respect to `fittingLE`. -/
@[expose] def IsInfoMonotonicBinary : Prop :=
  ∀ x₁ x₂ y₁ y₂ : KleeneThreeChain,
    fittingLE x₁ x₂ → fittingLE y₁ y₂ → fittingLE (f x₁ y₁) (f x₂ y₂)

instance instDecidableIsInfoMonotonicBinary : Decidable (IsInfoMonotonicBinary f) :=
  Fintype.decidableForallFintype

/-- Logical characterization of `IsInfoMonotonicBinary`. -/
@[grind =] theorem isInfoMonotonicBinary_iff : IsInfoMonotonicBinary f ↔
    ∀ x₁ x₂ y₁ y₂ : KleeneThreeChain,
      fittingLE x₁ x₂ → fittingLE y₁ y₂ → fittingLE (f x₁ y₁) (f x₂ y₂) := Iff.rfl

/-- `α`-collapsibility of a binary truth-table operation relative to `g`. -/
@[expose] def IsCollapsibleBinary : Prop :=
  ∀ x y : KleeneThreeChain, collapser α (f x y) = g (collapser α x) (collapser α y)

instance instDecidableIsCollapsibleBinary : Decidable (IsCollapsibleBinary α f g) :=
  Fintype.decidableForallFintype

/-- Logical characterization of `IsCollapsibleBinary`. -/
@[grind =] theorem isCollapsibleBinary_iff : IsCollapsibleBinary α f g ↔
    ∀ x y : KleeneThreeChain, collapser α (f x y) = g (collapser α x) (collapser α y) := Iff.rfl
end Binary

end OperatorPredicates

/-- No $\alpha$-collapsible negation operator on `KleeneThreeChain` is information-monotonic. -/
theorem not_isInfoMonotonicUnary_of_isCollapsibleUnary_not {α : Bool}
    {f : KleeneThreeChain → KleeneThreeChain} (hf : IsCollapsibleUnary α f (!·)) :
    ¬IsInfoMonotonicUnary f := by
  intro hm; have hmid := hf .mid
  cases α
  · have htop := hf .top; have hm1 := hm .mid .top (mid_fittingLE .top)
    cases h1 : f .mid <;> cases h2 : f .top <;> simp_all [fittingLE]
  · have hbot := hf .bot; have hm1 := hm .mid .bot (mid_fittingLE .bot)
    cases h1 : f .mid <;> cases h2 : f .bot <;> simp_all [fittingLE]

end KleeneThreeChain

/-! ### Part 2: Constant-Free Propositional Syntax and Classical Semantics -/

namespace ThreeValuedLogic

/-- Constant-free propositional formulas over `P` in the signature $(\neg, \wedge, \vee)$. -/
inductive PropositionalFormula (P : Type u) : Type u
  /-- Atomic proposition `p : P`. -/
  | atom : P → PropositionalFormula P
  /-- Negation `¬φ`. -/
  | neg : PropositionalFormula P → PropositionalFormula P
  /-- Conjunction `φ ∧ ψ`. -/
  | conj : PropositionalFormula P → PropositionalFormula P → PropositionalFormula P
  /-- Disjunction `φ ∨ ψ`. -/
  | disj : PropositionalFormula P → PropositionalFormula P → PropositionalFormula P
  deriving DecidableEq

namespace PropositionalFormula

instance instInhabited {P : Type*} [Inhabited P] : Inhabited (PropositionalFormula P) :=
  ⟨.atom default⟩

section SyntaxAndClassical
variable {P Q : Type*}

/-- Predicate asserting that a formula is an atomic proposition. -/
@[expose] def IsAtomic (φ : PropositionalFormula P) : Prop := ∃ p : P, φ = .atom p

instance instDecidablePredIsAtomic : DecidablePred (IsAtomic (P := P))
  | .atom p => isTrue ⟨p, rfl⟩ | .neg _ => isFalse fun ⟨_, h⟩ ↦ by cases h
  | .conj _ _ => isFalse fun ⟨_, h⟩ ↦ by cases h | .disj _ _ => isFalse fun ⟨_, h⟩ ↦ by cases h

/-- Characterization of `IsAtomic φ`. -/
@[grind =] theorem isAtomic_iff (φ : PropositionalFormula P) :
    φ.IsAtomic ↔ ∃ p : P, φ = .atom p := Iff.rfl

/-- Every atomic formula satisfies `IsAtomic`. -/
theorem isAtomic_atom (p : P) : IsAtomic (.atom p) := ⟨p, rfl⟩

/-- A negated formula is never atomic. -/
theorem not_isAtomic_neg (φ : PropositionalFormula P) : ¬IsAtomic (.neg φ) := by
  rintro ⟨_, h⟩; cases h

/-- A conjunction is never atomic. -/
theorem not_isAtomic_conj (φ ψ : PropositionalFormula P) : ¬IsAtomic (.conj φ ψ) := by
  rintro ⟨_, h⟩; cases h

/-- A disjunction is never atomic. -/
theorem not_isAtomic_disj (φ ψ : PropositionalFormula P) : ¬IsAtomic (.disj φ ψ) := by
  rintro ⟨_, h⟩; cases h

/-- Syntactic connective count of a `PropositionalFormula P`. -/
@[expose] def complexity : PropositionalFormula P → ℕ
  | .atom _ => 0 | .neg φ => φ.complexity + 1
  | .conj φ ψ => φ.complexity + ψ.complexity + 1 | .disj φ ψ => φ.complexity + ψ.complexity + 1

@[simp, grind =] lemma complexity_atom (p : P) : complexity (.atom p) = 0 := rfl

@[simp, grind =] lemma complexity_neg (φ : PropositionalFormula P) :
    complexity (.neg φ) = complexity φ + 1 := rfl

@[simp, grind =] lemma complexity_conj (φ ψ : PropositionalFormula P) :
    complexity (.conj φ ψ) = complexity φ + complexity ψ + 1 := rfl

@[simp, grind =] lemma complexity_disj (φ ψ : PropositionalFormula P) :
    complexity (.disj φ ψ) = complexity φ + complexity ψ + 1 := rfl

/-- A formula has complexity `0` if and only if it is atomic. -/
theorem complexity_eq_zero_iff_isAtomic (φ : PropositionalFormula P) :
    φ.complexity = 0 ↔ φ.IsAtomic := by cases φ <;> simp [isAtomic_iff]

/-- Finite set of propositional atoms occurring in a formula. -/
@[expose] def vars [DecidableEq P] : PropositionalFormula P → Finset P
  | .atom p => {p} | .neg φ => φ.vars
  | .conj φ ψ => φ.vars ∪ ψ.vars | .disj φ ψ => φ.vars ∪ ψ.vars

section Vars
variable [DecidableEq P]

@[simp, grind =] lemma vars_atom (p : P) : vars (.atom p) = {p} := rfl

@[simp, grind =] lemma vars_neg (φ : PropositionalFormula P) : vars (.neg φ) = vars φ := rfl

@[simp, grind =] lemma vars_conj (φ ψ : PropositionalFormula P) :
    vars (.conj φ ψ) = vars φ ∪ vars ψ := rfl

@[simp, grind =] lemma vars_disj (φ ψ : PropositionalFormula P) :
    vars (.disj φ ψ) = vars φ ∪ vars ψ := rfl
end Vars

/-- Functorial renaming of atomic variables along `f : P → Q`. -/
@[expose] def renameVars (f : P → Q) : PropositionalFormula P → PropositionalFormula Q
  | .atom p => .atom (f p) | .neg φ => .neg (φ.renameVars f)
  | .conj φ ψ => .conj (φ.renameVars f) (ψ.renameVars f)
  | .disj φ ψ => .disj (φ.renameVars f) (ψ.renameVars f)

@[simp, grind =] lemma renameVars_atom (f : P → Q) (p : P) :
    renameVars f (.atom p) = .atom (f p) := rfl

@[simp, grind =] lemma renameVars_neg (f : P → Q) (φ : PropositionalFormula P) :
    renameVars f (.neg φ) = .neg (φ.renameVars f) := rfl

@[simp, grind =] lemma renameVars_conj (f : P → Q) (φ ψ : PropositionalFormula P) :
    renameVars f (.conj φ ψ) = .conj (φ.renameVars f) (ψ.renameVars f) := rfl

@[simp, grind =] lemma renameVars_disj (f : P → Q) (φ ψ : PropositionalFormula P) :
    renameVars f (.disj φ ψ) = .disj (φ.renameVars f) (ψ.renameVars f) := rfl

/-- Renaming variables by `id` leaves every formula unchanged. -/
@[simp, grind =] theorem renameVars_id (φ : PropositionalFormula P) : φ.renameVars id = φ := by
  induction φ <;> simp_all

/-- Functoriality of `renameVars` under function composition. -/
theorem renameVars_comp {R : Type*} (g : Q → R) (f : P → Q) (φ : PropositionalFormula P) :
    φ.renameVars (g ∘ f) = (φ.renameVars f).renameVars g := by induction φ <;> simp_all

/-- Variable renaming commutes with taking the `Finset` of occurring atoms. -/
@[simp, grind =] theorem vars_renameVars [DecidableEq P] [DecidableEq Q] (f : P → Q)
    (φ : PropositionalFormula P) : (φ.renameVars f).vars = φ.vars.image f := by
  induction φ <;> simp_all [Finset.image_union]

/-- Classical two-valued evaluation of a `PropositionalFormula P` under `v : P → Bool`. -/
@[expose] def evalBool (v : P → Bool) : PropositionalFormula P → Bool
  | .atom p => v p | .neg φ => !(φ.evalBool v)
  | .conj φ ψ => φ.evalBool v && ψ.evalBool v | .disj φ ψ => φ.evalBool v || ψ.evalBool v

@[simp, grind =] lemma evalBool_atom (v : P → Bool) (p : P) : evalBool v (.atom p) = v p := rfl

@[simp, grind =] lemma evalBool_neg (v : P → Bool) (φ : PropositionalFormula P) :
    evalBool v (.neg φ) = !(evalBool v φ) := rfl

@[simp, grind =] lemma evalBool_conj (v : P → Bool) (φ ψ : PropositionalFormula P) :
    evalBool v (.conj φ ψ) = (evalBool v φ && evalBool v ψ) := rfl

@[simp, grind =] lemma evalBool_disj (v : P → Bool) (φ ψ : PropositionalFormula P) :
    evalBool v (.disj φ ψ) = (evalBool v φ || evalBool v ψ) := rfl

/-- Classical evaluation of a renamed formula pulls back along the renaming map. -/
@[simp, grind =] theorem evalBool_renameVars (f : P → Q) (v : Q → Bool)
    (φ : PropositionalFormula P) : (φ.renameVars f).evalBool v = φ.evalBool (v ∘ f) := by
  induction φ <;> simp_all

/-- Classical evaluation depends only on the values assigned to occurring atoms. -/
theorem evalBool_eq_of_eqOn_vars [DecidableEq P] {v₁ v₂ : P → Bool} {φ : PropositionalFormula P}
    (h : ∀ p ∈ φ.vars, v₁ p = v₂ p) : φ.evalBool v₁ = φ.evalBool v₂ := by
  induction φ with
  | atom p => exact h p (by simp) | neg _ ih => simp [ih h]
  | conj _ _ i₁ i₂ | disj _ _ i₁ i₂ =>
    simp [i₁ (fun p hp ↦ h p (by simp [hp])), i₂ (fun p hp ↦ h p (by simp [hp]))]

/-- Classical multiple-conclusion semantic consequence $\Gamma \models_2 \Delta$. -/
@[expose] def classicalEntails (Γ Δ : Set (PropositionalFormula P)) : Prop :=
  ∀ v : P → Bool, (∀ φ ∈ Γ, φ.evalBool v = true) → ∃ ψ ∈ Δ, ψ.evalBool v = true

/-- Unfolding characterization of `classicalEntails`. -/
@[grind =] theorem classicalEntails_iff (Γ Δ : Set (PropositionalFormula P)) :
    classicalEntails Γ Δ ↔
      ∀ v : P → Bool, (∀ φ ∈ Γ, φ.evalBool v = true) → ∃ ψ ∈ Δ, ψ.evalBool v = true := Iff.rfl

/-- Weakening (monotonicity) for classical multiple-conclusion consequence. -/
theorem classicalEntails.mono {Γ Γ' Δ Δ' : Set (PropositionalFormula P)}
    (h : classicalEntails Γ Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') : classicalEntails Γ' Δ' :=
  fun v hv ↦ let ⟨ψ, hψ, hvψ⟩ := h v fun φ hφ ↦ hv φ (hΓ hφ); ⟨ψ, hΔ hψ, hvψ⟩

/-- Reflexivity (identity axiom) for classical multiple-conclusion consequence. -/
theorem classicalEntails_refl {Γ Δ : Set (PropositionalFormula P)} {φ : PropositionalFormula P}
    (hΓ : φ ∈ Γ) (hΔ : φ ∈ Δ) : classicalEntails Γ Δ := fun _ hv ↦ ⟨φ, hΔ, hv φ hΓ⟩

/-- Cut rule for classical multiple-conclusion consequence. -/
theorem classicalEntails_cut {Γ Δ : Set (PropositionalFormula P)} (φ : PropositionalFormula P)
    (h₁ : classicalEntails Γ (insert φ Δ)) (h₂ : classicalEntails (insert φ Γ) Δ) :
    classicalEntails Γ Δ := by
  intro v hv; by_cases hφ : φ.evalBool v = true
  · exact h₂ v fun γ hγ ↦ (Set.mem_insert_iff.mp hγ).elim (fun e ↦ e ▸ hφ) (hv γ)
  · obtain ⟨ψ, hψ, hval⟩ := h₁ v hv
    exact (Set.mem_insert_iff.mp hψ).elim (fun e ↦ absurd (e ▸ hval) hφ) (fun h ↦ ⟨ψ, h, hval⟩)

section LK
variable (Γ Δ : Set (PropositionalFormula P)) (φ ψ : PropositionalFormula P)

/-- Bidirectional **LK** rule for negation on the left. -/
theorem classicalEntails_neg_left_iff :
    classicalEntails (insert (.neg φ) Γ) Δ ↔ classicalEntails Γ (insert φ Δ) := by
  simp only [classicalEntails_iff, Set.mem_insert_iff, forall_eq_or_imp, evalBool_neg,
    Bool.not_eq_true', exists_eq_or_imp]
  refine ⟨fun h v hv ↦ ?_, fun h v ⟨hφ, hv⟩ ↦
    (h v hv).elim (fun h1 ↦ absurd (h1 ▸ hφ) (by decide)) id⟩
  cases hφ : φ.evalBool v <;> [exact Or.inr (h v ⟨hφ, hv⟩); exact Or.inl rfl]

/-- Bidirectional **LK** rule for negation on the right. -/
theorem classicalEntails_neg_right_iff :
    classicalEntails Γ (insert (.neg φ) Δ) ↔ classicalEntails (insert φ Γ) Δ := by
  simp only [classicalEntails_iff, Set.mem_insert_iff, forall_eq_or_imp, evalBool_neg,
    Bool.not_eq_true', exists_eq_or_imp]
  refine ⟨fun h v ⟨hφ, hv⟩ ↦ (h v hv).elim (fun h1 ↦ absurd (h1 ▸ hφ) (by decide)) id,
    fun h v hv ↦ ?_⟩
  cases hφ : φ.evalBool v <;> [exact Or.inl rfl; exact Or.inr (h v ⟨hφ, hv⟩)]

/-- Bidirectional **LK** rule for conjunction on the left. -/
theorem classicalEntails_conj_left_iff :
    classicalEntails (insert (.conj φ ψ) Γ) Δ ↔ classicalEntails (insert φ (insert ψ Γ)) Δ := by
  simp only [classicalEntails_iff, Set.mem_insert_iff, forall_eq_or_imp, evalBool_conj,
    Bool.and_eq_true, and_assoc]

/-- Bidirectional **LK** rule for conjunction on the right. -/
theorem classicalEntails_conj_right_iff :
    classicalEntails Γ (insert (.conj φ ψ) Δ) ↔
      classicalEntails Γ (insert φ Δ) ∧ classicalEntails Γ (insert ψ Δ) := by
  simp only [classicalEntails_iff, Set.mem_insert_iff, exists_eq_or_imp, evalBool_conj,
    Bool.and_eq_true]
  exact ⟨fun h ↦ ⟨fun v hv ↦ (h v hv).elim (fun ⟨hφ, _⟩ ↦ Or.inl hφ) Or.inr,
      fun v hv ↦ (h v hv).elim (fun ⟨_, hψ⟩ ↦ Or.inl hψ) Or.inr⟩,
    fun ⟨h₁, h₂⟩ v hv ↦
      (h₁ v hv).elim (fun hφ ↦ (h₂ v hv).elim (fun hψ ↦ Or.inl ⟨hφ, hψ⟩) Or.inr) Or.inr⟩

/-- Bidirectional **LK** rule for disjunction on the left. -/
theorem classicalEntails_disj_left_iff :
    classicalEntails (insert (.disj φ ψ) Γ) Δ ↔
      classicalEntails (insert φ Γ) Δ ∧ classicalEntails (insert ψ Γ) Δ := by
  simp only [classicalEntails_iff, Set.mem_insert_iff, forall_eq_or_imp, evalBool_disj,
    Bool.or_eq_true]
  exact ⟨fun h ↦ ⟨fun v ⟨hφ, hv⟩ ↦ h v ⟨Or.inl hφ, hv⟩, fun v ⟨hψ, hv⟩ ↦ h v ⟨Or.inr hψ, hv⟩⟩,
    fun ⟨h₁, h₂⟩ v ⟨hd, hv⟩ ↦ hd.elim (fun hφ ↦ h₁ v ⟨hφ, hv⟩) (fun hψ ↦ h₂ v ⟨hψ, hv⟩)⟩

/-- Bidirectional **LK** rule for disjunction on the right. -/
theorem classicalEntails_disj_right_iff :
    classicalEntails Γ (insert (.disj φ ψ) Δ) ↔ classicalEntails Γ (insert φ (insert ψ Δ)) := by
  simp only [classicalEntails_iff, Set.mem_insert_iff, exists_eq_or_imp, evalBool_disj,
    Bool.or_eq_true, or_assoc]
end LK

end SyntaxAndClassical

end PropositionalFormula

/-! ### Part 3: Three-Valued Valuation Schemes and Intersective Mixed Consequence -/

/-- A three-valued valuation scheme assigning truth tables on `KleeneThreeChain`. -/
@[ext]
structure ThreeValuedScheme : Type where
  /-- Truth-table function for negation. -/
  negOp : KleeneThreeChain → KleeneThreeChain
  /-- Truth-table function for conjunction. -/
  conjOp : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  /-- Truth-table function for disjunction. -/
  disjOp : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain

namespace ThreeValuedScheme

instance instDecidableEq : DecidableEq ThreeValuedScheme := fun X Y ↦
  decidable_of_iff (X.negOp = Y.negOp ∧ X.conjOp = Y.conjOp ∧ X.disjOp = Y.disjOp)
    ⟨fun ⟨h1, h2, h3⟩ ↦ ThreeValuedScheme.ext h1 h2 h3,
     fun h ↦ ⟨congrArg negOp h, congrArg conjOp h, congrArg disjOp h⟩⟩

/-- Equivalence between `ThreeValuedScheme` and the triple of its truth-table functions. -/
@[expose] def equivFunProd : ThreeValuedScheme ≃ (KleeneThreeChain → KleeneThreeChain) ×
    (KleeneThreeChain → KleeneThreeChain → KleeneThreeChain) ×
    (KleeneThreeChain → KleeneThreeChain → KleeneThreeChain) where
  toFun X := (X.negOp, X.conjOp, X.disjOp); invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl

@[simp] lemma equivFunProd_apply (X : ThreeValuedScheme) :
    equivFunProd X = (X.negOp, X.conjOp, X.disjOp) := rfl

@[simp] lemma equivFunProd_symm_apply (p : (KleeneThreeChain → KleeneThreeChain) ×
    (KleeneThreeChain → KleeneThreeChain → KleeneThreeChain) ×
    (KleeneThreeChain → KleeneThreeChain → KleeneThreeChain)) :
    equivFunProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

instance instFintype : Fintype ThreeValuedScheme := Fintype.ofEquiv _ equivFunProd.symm

instance instInhabited : Inhabited ThreeValuedScheme := ⟨⟨(·.inv), (· ⊓ ·), (· ⊔ ·)⟩⟩

end ThreeValuedScheme

section Evaluation
variable {P Q : Type*}

/-- Valuation of a `PropositionalFormula P` under scheme `X` and `v : P → KleeneThreeChain`. -/
@[expose] def evalScheme (X : ThreeValuedScheme) (v : P → KleeneThreeChain) :
    PropositionalFormula P → KleeneThreeChain
  | .atom p => v p | .neg φ => X.negOp (evalScheme X v φ)
  | .conj φ ψ => X.conjOp (evalScheme X v φ) (evalScheme X v ψ)
  | .disj φ ψ => X.disjOp (evalScheme X v φ) (evalScheme X v ψ)

@[simp, grind =] lemma evalScheme_atom (X : ThreeValuedScheme) (v : P → KleeneThreeChain)
    (p : P) : evalScheme X v (.atom p) = v p := rfl

@[simp, grind =] lemma evalScheme_neg (X : ThreeValuedScheme) (v : P → KleeneThreeChain)
    (φ : PropositionalFormula P) : evalScheme X v (.neg φ) = X.negOp (evalScheme X v φ) := rfl

@[simp, grind =] lemma evalScheme_conj (X : ThreeValuedScheme) (v : P → KleeneThreeChain)
    (φ ψ : PropositionalFormula P) :
    evalScheme X v (.conj φ ψ) = X.conjOp (evalScheme X v φ) (evalScheme X v ψ) := rfl

@[simp, grind =] lemma evalScheme_disj (X : ThreeValuedScheme) (v : P → KleeneThreeChain)
    (φ ψ : PropositionalFormula P) :
    evalScheme X v (.disj φ ψ) = X.disjOp (evalScheme X v φ) (evalScheme X v ψ) := rfl

/-- Three-valued evaluation of a renamed formula pulls back along the renaming map. -/
@[simp, grind =] theorem evalScheme_renameVars (X : ThreeValuedScheme) (f : P → Q)
    (v : Q → KleeneThreeChain) (φ : PropositionalFormula P) :
    evalScheme X v (φ.renameVars f) = evalScheme X (v ∘ f) φ := by induction φ <;> simp_all

/-- Three-valued evaluation depends only on the values assigned to occurring atoms. -/
theorem evalScheme_eq_of_eqOn_vars [DecidableEq P] (X : ThreeValuedScheme)
    {v₁ v₂ : P → KleeneThreeChain} {φ : PropositionalFormula P}
    (h : ∀ p ∈ φ.vars, v₁ p = v₂ p) : evalScheme X v₁ φ = evalScheme X v₂ φ := by
  induction φ with
  | atom p => exact h p (by simp) | neg _ ih => simp [ih h]
  | conj _ _ i₁ i₂ | disj _ _ i₁ i₂ =>
    simp [i₁ (fun p hp ↦ h p (by simp [hp])), i₂ (fun p hp ↦ h p (by simp [hp]))]
end Evaluation

namespace ThreeValuedScheme

section Predicates
open PaperLib.KleeneThreeChain
variable (X : ThreeValuedScheme)

/-- Boolean normality of a valuation scheme. -/
@[expose] def IsBooleanNormal : Prop := IsBooleanNormalUnary X.negOp (!·) ∧
  IsBooleanNormalBinary X.conjOp (· && ·) ∧ IsBooleanNormalBinary X.disjOp (· || ·)

instance instDecidablePredIsBooleanNormal : DecidablePred IsBooleanNormal := fun Y ↦
  inferInstanceAs (Decidable (IsBooleanNormalUnary Y.negOp (!·) ∧
    IsBooleanNormalBinary Y.conjOp (· && ·) ∧ IsBooleanNormalBinary Y.disjOp (· || ·)))

/-- Characterization of `ThreeValuedScheme.IsBooleanNormal`. -/
@[grind =] theorem isBooleanNormal_iff : X.IsBooleanNormal ↔ IsBooleanNormalUnary X.negOp (!·) ∧
    IsBooleanNormalBinary X.conjOp (· && ·) ∧ IsBooleanNormalBinary X.disjOp (· || ·) := Iff.rfl

/-- Information monotonicity of a valuation scheme with respect to `KleeneThreeChain.fittingLE`. -/
@[expose] def IsMonotonic : Prop :=
  IsInfoMonotonicUnary X.negOp ∧ IsInfoMonotonicBinary X.conjOp ∧ IsInfoMonotonicBinary X.disjOp

instance instDecidablePredIsMonotonic : DecidablePred IsMonotonic := fun Y ↦
  inferInstanceAs (Decidable (IsInfoMonotonicUnary Y.negOp ∧
    IsInfoMonotonicBinary Y.conjOp ∧ IsInfoMonotonicBinary Y.disjOp))

/-- Characterization of `ThreeValuedScheme.IsMonotonic`. -/
@[grind =] theorem isMonotonic_iff : X.IsMonotonic ↔ IsInfoMonotonicUnary X.negOp ∧
    IsInfoMonotonicBinary X.conjOp ∧ IsInfoMonotonicBinary X.disjOp := Iff.rfl

/-- Truth-collapsibility (`1`-collapsibility) of a valuation scheme via `collapser true`. -/
@[expose] def IsTruthCollapsible : Prop := IsCollapsibleUnary true X.negOp (!·) ∧
  IsCollapsibleBinary true X.conjOp (· && ·) ∧ IsCollapsibleBinary true X.disjOp (· || ·)

instance instDecidablePredIsTruthCollapsible : DecidablePred IsTruthCollapsible := fun Y ↦
  inferInstanceAs (Decidable (IsCollapsibleUnary true Y.negOp (!·) ∧
    IsCollapsibleBinary true Y.conjOp (· && ·) ∧ IsCollapsibleBinary true Y.disjOp (· || ·)))

/-- Characterization of `ThreeValuedScheme.IsTruthCollapsible`. -/
@[grind =] theorem isTruthCollapsible_iff :
    X.IsTruthCollapsible ↔ IsCollapsibleUnary true X.negOp (!·) ∧
      IsCollapsibleBinary true X.conjOp (· && ·) ∧
        IsCollapsibleBinary true X.disjOp (· || ·) := Iff.rfl

/-- Falsity-collapsibility (`0`-collapsibility) of a valuation scheme via `collapser false`. -/
@[expose] def IsFalsityCollapsible : Prop := IsCollapsibleUnary false X.negOp (!·) ∧
  IsCollapsibleBinary false X.conjOp (· && ·) ∧ IsCollapsibleBinary false X.disjOp (· || ·)

instance instDecidablePredIsFalsityCollapsible : DecidablePred IsFalsityCollapsible := fun Y ↦
  inferInstanceAs (Decidable (IsCollapsibleUnary false Y.negOp (!·) ∧
    IsCollapsibleBinary false Y.conjOp (· && ·) ∧ IsCollapsibleBinary false Y.disjOp (· || ·)))

/-- Characterization of `ThreeValuedScheme.IsFalsityCollapsible`. -/
@[grind =] theorem isFalsityCollapsible_iff :
    X.IsFalsityCollapsible ↔ IsCollapsibleUnary false X.negOp (!·) ∧
      IsCollapsibleBinary false X.conjOp (· && ·) ∧
        IsCollapsibleBinary false X.disjOp (· || ·) := Iff.rfl

/-- Collapsibility of a valuation scheme (`IsTruthCollapsible ∨ IsFalsityCollapsible`). -/
@[expose] def IsCollapsible : Prop := X.IsTruthCollapsible ∨ X.IsFalsityCollapsible

instance instDecidablePredIsCollapsible : DecidablePred IsCollapsible :=
  fun Y ↦ inferInstanceAs (Decidable (Y.IsTruthCollapsible ∨ Y.IsFalsityCollapsible))

/-- Characterization of `ThreeValuedScheme.IsCollapsible`. -/
@[grind =] theorem isCollapsible_iff :
    X.IsCollapsible ↔ X.IsTruthCollapsible ∨ X.IsFalsityCollapsible := Iff.rfl

section Projections
variable {X : ThreeValuedScheme}

/-- Negation in a Boolean normal scheme is Boolean normal. -/
theorem IsBooleanNormal.negOp (hX : X.IsBooleanNormal) : IsBooleanNormalUnary X.negOp (!·) := hX.1

/-- Conjunction in a Boolean normal scheme is Boolean normal. -/
theorem IsBooleanNormal.conjOp (hX : X.IsBooleanNormal) :
    IsBooleanNormalBinary X.conjOp (· && ·) := hX.2.1

/-- Disjunction in a Boolean normal scheme is Boolean normal. -/
theorem IsBooleanNormal.disjOp (hX : X.IsBooleanNormal) :
    IsBooleanNormalBinary X.disjOp (· || ·) := hX.2.2

/-- Negation in a monotonic scheme is information-monotonic. -/
theorem IsMonotonic.negOp (hX : X.IsMonotonic) : IsInfoMonotonicUnary X.negOp := hX.1

/-- Conjunction in a monotonic scheme is information-monotonic. -/
theorem IsMonotonic.conjOp (hX : X.IsMonotonic) : IsInfoMonotonicBinary X.conjOp := hX.2.1

/-- Disjunction in a monotonic scheme is information-monotonic. -/
theorem IsMonotonic.disjOp (hX : X.IsMonotonic) : IsInfoMonotonicBinary X.disjOp := hX.2.2

/-- Negation in a truth-collapsible scheme is truth-collapsible. -/
theorem IsTruthCollapsible.negOp (hX : X.IsTruthCollapsible) :
    IsCollapsibleUnary true X.negOp (!·) := hX.1

/-- Conjunction in a truth-collapsible scheme is truth-collapsible. -/
theorem IsTruthCollapsible.conjOp (hX : X.IsTruthCollapsible) :
    IsCollapsibleBinary true X.conjOp (· && ·) := hX.2.1

/-- Disjunction in a truth-collapsible scheme is truth-collapsible. -/
theorem IsTruthCollapsible.disjOp (hX : X.IsTruthCollapsible) :
    IsCollapsibleBinary true X.disjOp (· || ·) := hX.2.2

/-- Negation in a falsity-collapsible scheme is falsity-collapsible. -/
theorem IsFalsityCollapsible.negOp (hX : X.IsFalsityCollapsible) :
    IsCollapsibleUnary false X.negOp (!·) := hX.1

/-- Conjunction in a falsity-collapsible scheme is falsity-collapsible. -/
theorem IsFalsityCollapsible.conjOp (hX : X.IsFalsityCollapsible) :
    IsCollapsibleBinary false X.conjOp (· && ·) := hX.2.1

/-- Disjunction in a falsity-collapsible scheme is falsity-collapsible. -/
theorem IsFalsityCollapsible.disjOp (hX : X.IsFalsityCollapsible) :
    IsCollapsibleBinary false X.disjOp (· || ·) := hX.2.2

/-- Monotonicity and collapsibility are mutually exclusive. -/
theorem not_isCollapsible_of_isMonotonic (hX : X.IsMonotonic) : ¬X.IsCollapsible := fun h ↦
  h.elim (fun ht ↦ not_isInfoMonotonicUnary_of_isCollapsibleUnary_not ht.1 hX.1)
    (fun hf ↦ not_isInfoMonotonicUnary_of_isCollapsibleUnary_not hf.1 hX.1)

/-- Collapsibility implies failure of information monotonicity. -/
theorem not_isMonotonic_of_isCollapsible (hX : X.IsCollapsible) : ¬X.IsMonotonic :=
  fun hm ↦ not_isCollapsible_of_isMonotonic hm hX
end Projections

end Predicates

end ThreeValuedScheme

section SemanticLifting
variable {P : Type*}

/-- Boolean-normal schemes evaluate classical Boolean valuations via `fromBool ∘ evalBool`. -/
@[grind =] theorem evalScheme_fromBool {X : ThreeValuedScheme} (hX : X.IsBooleanNormal)
    (v : P → Bool) (φ : PropositionalFormula P) :
    evalScheme X (KleeneThreeChain.fromBool ∘ v) φ = KleeneThreeChain.fromBool (φ.evalBool v) := by
  induction φ with
  | atom p => rfl | neg φ ih => simp [ih, hX.1 (φ.evalBool v)]
  | conj φ ψ ih₁ ih₂ => simp [ih₁, ih₂, hX.2.1 (φ.evalBool v) (ψ.evalBool v)]
  | disj φ ψ ih₁ ih₂ => simp [ih₁, ih₂, hX.2.2 (φ.evalBool v) (ψ.evalBool v)]

private lemma collapser_evalScheme_aux {α : Bool} {X : ThreeValuedScheme}
    (h1 : KleeneThreeChain.IsCollapsibleUnary α X.negOp (!·))
    (h2 : KleeneThreeChain.IsCollapsibleBinary α X.conjOp (· && ·))
    (h3 : KleeneThreeChain.IsCollapsibleBinary α X.disjOp (· || ·))
    (v : P → KleeneThreeChain) (φ : PropositionalFormula P) :
    KleeneThreeChain.collapser α (evalScheme X v φ) =
      φ.evalBool (fun p ↦ KleeneThreeChain.collapser α (v p)) := by
  induction φ <;>
    simp_all [KleeneThreeChain.isCollapsibleUnary_iff, KleeneThreeChain.isCollapsibleBinary_iff]

/-- Truth-collapsibility lifts evaluation to classical evaluation via `collapser true`. -/
theorem collapser_true_evalScheme_of_isTruthCollapsible {X : ThreeValuedScheme}
    (hX : X.IsTruthCollapsible) (v : P → KleeneThreeChain) (φ : PropositionalFormula P) :
    KleeneThreeChain.collapser true (evalScheme X v φ) =
      φ.evalBool (fun p ↦ KleeneThreeChain.collapser true (v p)) :=
  collapser_evalScheme_aux hX.1 hX.2.1 hX.2.2 v φ

/-- Falsity-collapsibility lifts evaluation to classical evaluation via `collapser false`. -/
theorem collapser_false_evalScheme_of_isFalsityCollapsible {X : ThreeValuedScheme}
    (hX : X.IsFalsityCollapsible) (v : P → KleeneThreeChain) (φ : PropositionalFormula P) :
    KleeneThreeChain.collapser false (evalScheme X v φ) =
      φ.evalBool (fun p ↦ KleeneThreeChain.collapser false (v p)) :=
  collapser_evalScheme_aux hX.1 hX.2.1 hX.2.2 v φ

/-- Information-monotonic schemes preserve `KleeneThreeChain.fittingLE` across all formulas. -/
theorem evalScheme_fittingLE_of_isMonotonic {X : ThreeValuedScheme} (hX : X.IsMonotonic)
    {v₁ v₂ : P → KleeneThreeChain} (hv : ∀ p, KleeneThreeChain.fittingLE (v₁ p) (v₂ p))
    (φ : PropositionalFormula P) :
    KleeneThreeChain.fittingLE (evalScheme X v₁ φ) (evalScheme X v₂ φ) := by
  induction φ with
  | atom p => exact hv p | neg _ ih => exact hX.1 _ _ ih
  | conj _ _ ih₁ ih₂ => exact hX.2.1 _ _ _ _ ih₁ ih₂
  | disj _ _ ih₁ ih₂ => exact hX.2.2 _ _ _ _ ih₁ ih₂
end SemanticLifting

/-! #### Canonical Three-Valued Schemes and Operators -/

/-- Weak Kleene (Bochvar) conjunction: `.mid` is contagious, Boolean inputs use `⊓`. -/
@[expose] def weakKleeneConj : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | .mid, _ => .mid | _, .mid => .mid | x, y => x ⊓ y

@[simp, grind =] lemma weakKleeneConj_mid_left (y : KleeneThreeChain) :
    weakKleeneConj .mid y = .mid := rfl

@[simp, grind =] lemma weakKleeneConj_mid_right (x : KleeneThreeChain) :
    weakKleeneConj x .mid = .mid := by cases x <;> rfl

@[simp, grind =] lemma weakKleeneConj_fromBool (a b : Bool) :
    weakKleeneConj (KleeneThreeChain.fromBool a) (KleeneThreeChain.fromBool b) =
      KleeneThreeChain.fromBool (a && b) := by cases a <;> cases b <;> rfl

/-- Weak Kleene (Bochvar) disjunction: `.mid` is contagious, Boolean inputs use `⊔`. -/
@[expose] def weakKleeneDisj : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | .mid, _ => .mid | _, .mid => .mid | x, y => x ⊔ y

@[simp, grind =] lemma weakKleeneDisj_mid_left (y : KleeneThreeChain) :
    weakKleeneDisj .mid y = .mid := rfl

@[simp, grind =] lemma weakKleeneDisj_mid_right (x : KleeneThreeChain) :
    weakKleeneDisj x .mid = .mid := by cases x <;> rfl

@[simp, grind =] lemma weakKleeneDisj_fromBool (a b : Bool) :
    weakKleeneDisj (KleeneThreeChain.fromBool a) (KleeneThreeChain.fromBool b) =
      KleeneThreeChain.fromBool (a || b) := by cases a <;> cases b <;> rfl

/-- Lisp (McCarthy / Peters) sequential conjunction: Weak on 1st arg, Strong on 2nd. -/
@[expose] def lispConj : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | .mid, _ => .mid | .top, y => y | .bot, _ => .bot

@[simp, grind =] lemma lispConj_mid_left (y : KleeneThreeChain) : lispConj .mid y = .mid := rfl

@[simp, grind =] lemma lispConj_top_left (y : KleeneThreeChain) : lispConj .top y = y := rfl

@[simp, grind =] lemma lispConj_bot_left (y : KleeneThreeChain) : lispConj .bot y = .bot := rfl

/-- Lisp (McCarthy / Peters) sequential disjunction: Weak on 1st arg, Strong on 2nd. -/
@[expose] def lispDisj : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | .mid, _ => .mid | .top, _ => .top | .bot, y => y

@[simp, grind =] lemma lispDisj_mid_left (y : KleeneThreeChain) : lispDisj .mid y = .mid := rfl

@[simp, grind =] lemma lispDisj_top_left (y : KleeneThreeChain) : lispDisj .top y = .top := rfl

@[simp, grind =] lemma lispDisj_bot_left (y : KleeneThreeChain) : lispDisj .bot y = y := rfl

/-- Cantwell negation: `.bot ↦ .top`, `.mid ↦ .bot`, `.top ↦ .bot`. -/
@[expose] def cantwellNeg : KleeneThreeChain → KleeneThreeChain | .bot => .top | _ => .bot

@[simp, grind =] lemma cantwellNeg_bot : cantwellNeg .bot = .top := rfl

@[simp, grind =] lemma cantwellNeg_mid : cantwellNeg .mid = .bot := rfl

@[simp, grind =] lemma cantwellNeg_top : cantwellNeg .top = .bot := rfl

/-- Cantwell / Cooper conditional operator: `.bot → y = .mid`, and otherwise returns `y`. -/
@[expose] def cantwellCondOp : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | .bot, _ => .mid | _, y => y

@[simp, grind =] lemma cantwellCondOp_bot (y : KleeneThreeChain) :
    cantwellCondOp .bot y = .mid := rfl

@[simp, grind =] lemma cantwellCondOp_mid (y : KleeneThreeChain) : cantwellCondOp .mid y = y := rfl

@[simp, grind =] lemma cantwellCondOp_top (y : KleeneThreeChain) : cantwellCondOp .top y = y := rfl

/-- The Strong Kleene valuation scheme `(inv, · ⊓ ·, · ⊔ ·)`. -/
@[expose] def strongKleeneScheme : ThreeValuedScheme := ⟨(·.inv), (· ⊓ ·), (· ⊔ ·)⟩

@[simp, grind =] lemma strongKleeneScheme_negOp : strongKleeneScheme.negOp = (·.inv) := rfl

@[simp, grind =] lemma strongKleeneScheme_conjOp : strongKleeneScheme.conjOp = (· ⊓ ·) := rfl

@[simp, grind =] lemma strongKleeneScheme_disjOp : strongKleeneScheme.disjOp = (· ⊔ ·) := rfl

/-- The Weak Kleene (Bochvar) valuation scheme. -/
@[expose] def weakKleeneScheme : ThreeValuedScheme := ⟨(·.inv), weakKleeneConj, weakKleeneDisj⟩

@[simp, grind =] lemma weakKleeneScheme_negOp : weakKleeneScheme.negOp = (·.inv) := rfl

@[simp, grind =] lemma weakKleeneScheme_conjOp : weakKleeneScheme.conjOp = weakKleeneConj := rfl

@[simp, grind =] lemma weakKleeneScheme_disjOp : weakKleeneScheme.disjOp = weakKleeneDisj := rfl

/-- The Lisp (McCarthy / Peters) asymmetric valuation scheme. -/
@[expose] def lispScheme : ThreeValuedScheme := ⟨(·.inv), lispConj, lispDisj⟩

@[simp, grind =] lemma lispScheme_negOp : lispScheme.negOp = (·.inv) := rfl

@[simp, grind =] lemma lispScheme_conjOp : lispScheme.conjOp = lispConj := rfl

@[simp, grind =] lemma lispScheme_disjOp : lispScheme.disjOp = lispDisj := rfl

/-- Cantwell's non-bivalent classical valuation scheme. -/
@[expose] def cantwellScheme : ThreeValuedScheme := ⟨cantwellNeg, (· ⊓ ·), (· ⊔ ·)⟩

@[simp, grind =] lemma cantwellScheme_negOp : cantwellScheme.negOp = cantwellNeg := rfl

@[simp, grind =] lemma cantwellScheme_conjOp : cantwellScheme.conjOp = (· ⊓ ·) := rfl

@[simp, grind =] lemma cantwellScheme_disjOp : cantwellScheme.disjOp = (· ⊔ ·) := rfl

/-- Strong Kleene is Boolean normal. -/
theorem isBooleanNormal_strongKleeneScheme : strongKleeneScheme.IsBooleanNormal := by decide

/-- Strong Kleene is information-monotonic. -/
theorem isMonotonic_strongKleeneScheme : strongKleeneScheme.IsMonotonic := by decide

/-- Strong Kleene is not collapsible. -/
theorem not_isCollapsible_strongKleeneScheme : ¬strongKleeneScheme.IsCollapsible :=
  ThreeValuedScheme.not_isCollapsible_of_isMonotonic isMonotonic_strongKleeneScheme

/-- Weak Kleene is Boolean normal. -/
theorem isBooleanNormal_weakKleeneScheme : weakKleeneScheme.IsBooleanNormal := by decide

/-- Weak Kleene is information-monotonic. -/
theorem isMonotonic_weakKleeneScheme : weakKleeneScheme.IsMonotonic := by decide

/-- Weak Kleene is not collapsible. -/
theorem not_isCollapsible_weakKleeneScheme : ¬weakKleeneScheme.IsCollapsible :=
  ThreeValuedScheme.not_isCollapsible_of_isMonotonic isMonotonic_weakKleeneScheme

/-- The Lisp scheme is Boolean normal. -/
theorem isBooleanNormal_lispScheme : lispScheme.IsBooleanNormal := by decide

/-- The Lisp scheme is information-monotonic. -/
theorem isMonotonic_lispScheme : lispScheme.IsMonotonic := by decide

/-- The Lisp scheme is not collapsible. -/
theorem not_isCollapsible_lispScheme : ¬lispScheme.IsCollapsible :=
  ThreeValuedScheme.not_isCollapsible_of_isMonotonic isMonotonic_lispScheme

/-- Lisp conjunction is non-commutative (`lispConj .mid .bot ≠ lispConj .bot .mid`). -/
theorem lispScheme_conjOp_mid_bot_ne :
    lispScheme.conjOp .mid .bot ≠ lispScheme.conjOp .bot .mid := by decide

/-- Cantwell's scheme is Boolean normal. -/
theorem isBooleanNormal_cantwellScheme : cantwellScheme.IsBooleanNormal := by decide

/-- Cantwell's scheme is truth-collapsible. -/
theorem isTruthCollapsible_cantwellScheme : cantwellScheme.IsTruthCollapsible := by decide

/-- Cantwell's scheme is collapsible. -/
theorem isCollapsible_cantwellScheme : cantwellScheme.IsCollapsible :=
  Or.inl isTruthCollapsible_cantwellScheme

/-- Cantwell's scheme is not information-monotonic. -/
theorem not_isMonotonic_cantwellScheme : ¬cantwellScheme.IsMonotonic :=
  ThreeValuedScheme.not_isMonotonic_of_isCollapsible isCollapsible_cantwellScheme

/-- Cantwell's conditional is truth-collapsible relative to classical material implication. -/
theorem isCollapsibleBinary_cantwellCondOp :
    KleeneThreeChain.IsCollapsibleBinary true cantwellCondOp (!· || ·) := by decide

/-- Cantwell's conditional fails Boolean normality relative to classical material implication. -/
theorem not_isBooleanNormalBinary_cantwellCondOp :
    ¬KleeneThreeChain.IsBooleanNormalBinary cantwellCondOp (!· || ·) := by decide

/-! #### The Five Intersective Mixed Consequence Relations -/

/-- The five three-valued intersective mixed consequence relations of Chemla–Égré–Szmuc. -/
inductive ThreeValuedConsequence : Type
  /-- Strict-to-strict consequence (`⊤ ↦ ⊤`). -/ | ss
  /-- Tolerant-to-tolerant consequence (`IsDesignated ↦ IsDesignated`). -/ | tt
  /-- Strict-to-tolerant consequence (`⊤ ↦ IsDesignated`). -/ | st
  /-- Tolerant-to-strict consequence (`IsDesignated ↦ ⊤`). -/ | ts
  /-- Intersection of `ss` and `tt`. -/ | ssInterTt
  deriving DecidableEq, Repr

namespace ThreeValuedConsequence

instance instFintype : Fintype ThreeValuedConsequence :=
  ⟨{.ss, .tt, .st, .ts, .ssInterTt}, fun x ↦ by cases x <;> simp⟩

end ThreeValuedConsequence

section Consequence
variable {P : Type*}

/-- Semantic consequence $\Gamma \models_X^{\mathrm{kind}} \Delta$ for `X : ThreeValuedScheme`. -/
@[expose] def schemeEntails (kind : ThreeValuedConsequence) (X : ThreeValuedScheme)
    (Γ Δ : Set (PropositionalFormula P)) : Prop :=
  match kind with
  | .ss => ∀ v, (∀ φ ∈ Γ, evalScheme X v φ = .top) → ∃ ψ ∈ Δ, evalScheme X v ψ = .top
  | .tt => ∀ v, (∀ φ ∈ Γ, (evalScheme X v φ).IsDesignated) →
      ∃ ψ ∈ Δ, (evalScheme X v ψ).IsDesignated
  | .st => ∀ v, (∀ φ ∈ Γ, evalScheme X v φ = .top) → ∃ ψ ∈ Δ, (evalScheme X v ψ).IsDesignated
  | .ts => ∀ v, (∀ φ ∈ Γ, (evalScheme X v φ).IsDesignated) → ∃ ψ ∈ Δ, evalScheme X v ψ = .top
  | .ssInterTt => ∀ v,
      ((∀ φ ∈ Γ, evalScheme X v φ = .top) → ∃ ψ ∈ Δ, evalScheme X v ψ = .top) ∧
      ((∀ φ ∈ Γ, (evalScheme X v φ).IsDesignated) → ∃ ψ ∈ Δ, (evalScheme X v ψ).IsDesignated)

section EntailsIff
variable (X : ThreeValuedScheme) (Γ Δ : Set (PropositionalFormula P))

/-- Logical characterization of `schemeEntails .ss`. -/
@[grind =] theorem schemeEntails_ss_iff : schemeEntails .ss X Γ Δ ↔
    ∀ v, (∀ φ ∈ Γ, evalScheme X v φ = .top) → ∃ ψ ∈ Δ, evalScheme X v ψ = .top := Iff.rfl

/-- Logical characterization of `schemeEntails .tt`. -/
@[grind =] theorem schemeEntails_tt_iff : schemeEntails .tt X Γ Δ ↔ ∀ v,
    (∀ φ ∈ Γ, (evalScheme X v φ).IsDesignated) → ∃ ψ ∈ Δ, (evalScheme X v ψ).IsDesignated :=
  Iff.rfl

/-- Logical characterization of `schemeEntails .st`. -/
@[grind =] theorem schemeEntails_st_iff : schemeEntails .st X Γ Δ ↔
    ∀ v, (∀ φ ∈ Γ, evalScheme X v φ = .top) → ∃ ψ ∈ Δ, (evalScheme X v ψ).IsDesignated :=
  Iff.rfl

/-- Logical characterization of `schemeEntails .ts`. -/
@[grind =] theorem schemeEntails_ts_iff : schemeEntails .ts X Γ Δ ↔
    ∀ v, (∀ φ ∈ Γ, (evalScheme X v φ).IsDesignated) → ∃ ψ ∈ Δ, evalScheme X v ψ = .top :=
  Iff.rfl

/-- Logical characterization of `schemeEntails .ssInterTt`. -/
@[grind =] theorem schemeEntails_ssInterTt_iff : schemeEntails .ssInterTt X Γ Δ ↔
    ∀ v, ((∀ φ ∈ Γ, evalScheme X v φ = .top) → ∃ ψ ∈ Δ, evalScheme X v ψ = .top) ∧
      ((∀ φ ∈ Γ, (evalScheme X v φ).IsDesignated) →
        ∃ ψ ∈ Δ, (evalScheme X v ψ).IsDesignated) := Iff.rfl

/-- `ss ∩ tt` consequence is equivalent to the conjunction of `ss` and `tt` consequences. -/
theorem schemeEntails_ssInterTt_iff_and :
    schemeEntails .ssInterTt X Γ Δ ↔ schemeEntails .ss X Γ Δ ∧ schemeEntails .tt X Γ Δ := by
  rw [schemeEntails_ssInterTt_iff, schemeEntails_ss_iff, schemeEntails_tt_iff]; exact forall_and

/-- `ss ∩ tt` consequence holds iff the premise infimum is at most the conclusion supremum. -/
theorem schemeEntails_ssInterTt_iff_setInf_le_setSup :
    schemeEntails .ssInterTt X Γ Δ ↔ ∀ v,
      KleeneThreeChain.setInf (evalScheme X v '' Γ) ≤
        KleeneThreeChain.setSup (evalScheme X v '' Δ) := by
  simp only [schemeEntails_ssInterTt_iff, KleeneThreeChain.setInf_le_setSup_iff,
    Set.forall_mem_image, Set.exists_mem_image]
end EntailsIff

/-- Inferential classicality of `X` under `kind` over `P`. -/
@[expose] def ThreeValuedScheme.IsInferentiallyClassical (kind : ThreeValuedConsequence)
    (P : Type*) (X : ThreeValuedScheme) : Prop := ∀ Γ Δ : Set (PropositionalFormula P),
  schemeEntails kind X Γ Δ ↔ PropositionalFormula.classicalEntails Γ Δ

/-- Logical characterization of `ThreeValuedScheme.IsInferentiallyClassical`. -/
@[grind =] theorem ThreeValuedScheme.isInferentiallyClassical_iff
    (kind : ThreeValuedConsequence) (P : Type*) (X : ThreeValuedScheme) :
    ThreeValuedScheme.IsInferentiallyClassical kind P X ↔ ∀ Γ Δ : Set (PropositionalFormula P),
      schemeEntails kind X Γ Δ ↔ PropositionalFormula.classicalEntails Γ Δ := Iff.rfl

/-- Inferential classicality transfers semantic consequence to classical consequence. -/
theorem ThreeValuedScheme.IsInferentiallyClassical.classicalEntails_iff
    {kind : ThreeValuedConsequence} {P : Type*} {X : ThreeValuedScheme}
    (hX : ThreeValuedScheme.IsInferentiallyClassical kind P X)
    (Γ Δ : Set (PropositionalFormula P)) :
    schemeEntails kind X Γ Δ ↔ PropositionalFormula.classicalEntails Γ Δ := hX Γ Δ

/-- Monotonicity (weakening) for all five intersective mixed consequence relations. -/
theorem schemeEntails_mono {kind : ThreeValuedConsequence} {X : ThreeValuedScheme}
    {Γ Γ' Δ Δ' : Set (PropositionalFormula P)}
    (h : schemeEntails kind X Γ Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') :
    schemeEntails kind X Γ' Δ' := by
  cases kind with
  | ss | tt | st | ts =>
    exact fun v hv ↦ let ⟨ψ, hψ, hp⟩ := h v fun φ hφ ↦ hv φ (hΓ hφ); ⟨ψ, hΔ hψ, hp⟩
  | ssInterTt => exact fun v ↦
    ⟨fun hv ↦ let ⟨ψ, hψ, hp⟩ := (h v).1 fun φ hφ ↦ hv φ (hΓ hφ); ⟨ψ, hΔ hψ, hp⟩,
     fun hv ↦ let ⟨ψ, hψ, hp⟩ := (h v).2 fun φ hφ ↦ hv φ (hΓ hφ); ⟨ψ, hΔ hψ, hp⟩⟩

/-- Reflexivity for `ss`, `tt`, `st`, and `ssInterTt` (`kind ≠ .ts`). -/
theorem schemeEntails_refl {kind : ThreeValuedConsequence} (hk : kind ≠ .ts)
    {X : ThreeValuedScheme} {Γ Δ : Set (PropositionalFormula P)} {φ : PropositionalFormula P}
    (hΓ : φ ∈ Γ) (hΔ : φ ∈ Δ) : schemeEntails kind X Γ Δ := by
  cases kind with
  | ss | tt => exact fun _ hv ↦ ⟨φ, hΔ, hv φ hΓ⟩
  | st => exact fun _ hv ↦ ⟨φ, hΔ, hv φ hΓ ▸ KleeneThreeChain.isDesignated_top⟩
  | ts => exact absurd rfl hk
  | ssInterTt => exact fun _ ↦ ⟨fun hv ↦ ⟨φ, hΔ, hv φ hΓ⟩, fun hv ↦ ⟨φ, hΔ, hv φ hΓ⟩⟩

/-- Failure of reflexivity for `ts` on every valuation scheme. -/
theorem not_schemeEntails_ts_self (X : ThreeValuedScheme) (p : P) :
    ¬schemeEntails .ts X {.atom p} {.atom p} := by
  intro h; obtain ⟨ψ, hψ, htop⟩ := h (fun _ ↦ .mid) fun φ hφ ↦
    (Set.mem_singleton_iff.mp hφ) ▸ KleeneThreeChain.isDesignated_mid
  rcases Set.mem_singleton_iff.mp hψ with rfl; cases htop

private lemma schemeEntails_cut_pred (Q : KleeneThreeChain → Prop) {X : ThreeValuedScheme}
    {Γ Δ : Set (PropositionalFormula P)} (φ : PropositionalFormula P)
    (h₁ : ∀ v, (∀ γ ∈ Γ, Q (evalScheme X v γ)) → ∃ ψ ∈ insert φ Δ, Q (evalScheme X v ψ))
    (h₂ : ∀ v, (∀ γ ∈ insert φ Γ, Q (evalScheme X v γ)) → ∃ ψ ∈ Δ, Q (evalScheme X v ψ)) :
    ∀ v, (∀ γ ∈ Γ, Q (evalScheme X v γ)) → ∃ ψ ∈ Δ, Q (evalScheme X v ψ) := by
  intro v hv; by_cases hφ : Q (evalScheme X v φ)
  · exact h₂ v fun γ hγ ↦ (Set.mem_insert_iff.mp hγ).elim (fun e ↦ e ▸ hφ) (hv γ)
  · obtain ⟨ψ, hψ, hp⟩ := h₁ v hv
    exact (Set.mem_insert_iff.mp hψ).elim (fun e ↦ absurd (e ▸ hp) hφ) (fun h ↦ ⟨ψ, h, hp⟩)

/-- Cut (transitivity) holds for `ss`, `tt`, and `ssInterTt`. -/
theorem schemeEntails_trans {kind : ThreeValuedConsequence}
    (hk : kind = .ss ∨ kind = .tt ∨ kind = .ssInterTt) {X : ThreeValuedScheme}
    {Γ Δ : Set (PropositionalFormula P)} (φ : PropositionalFormula P)
    (h₁ : schemeEntails kind X Γ (insert φ Δ)) (h₂ : schemeEntails kind X (insert φ Γ) Δ) :
    schemeEntails kind X Γ Δ := by
  rcases hk with rfl | rfl | rfl
  · exact schemeEntails_cut_pred (· = .top) φ h₁ h₂
  · exact schemeEntails_cut_pred (·.IsDesignated) φ h₁ h₂
  · rw [schemeEntails_ssInterTt_iff_and] at h₁ h₂ ⊢
    exact ⟨schemeEntails_cut_pred (· = .top) φ h₁.1 h₂.1,
      schemeEntails_cut_pred (·.IsDesignated) φ h₁.2 h₂.2⟩

/-- General failure of Cut for `st` on a non-classical scheme with constant-`.mid` negation. -/
theorem exists_scheme_not_schemeEntails_st_trans (p : P) :
    ∃ (X : ThreeValuedScheme) (φ : PropositionalFormula P),
      schemeEntails .st X ∅ {φ} ∧ schemeEntails .st X {φ} ∅ ∧
        ¬schemeEntails .st X (∅ : Set (PropositionalFormula P)) ∅ := by
  refine ⟨⟨fun _ ↦ .mid, (· ⊓ ·), (· ⊔ ·)⟩, .neg (.atom p), ?_, ?_, ?_⟩
  · exact fun _ _ ↦ ⟨.neg (.atom p), rfl, KleeneThreeChain.isDesignated_mid⟩
  · intro v hv; have htop := hv (.neg (.atom p)) rfl; simp at htop
  · intro h; obtain ⟨_, hψ, _⟩ := h (fun _ ↦ .bot) fun _ hm ↦ False.elim hm; exact hψ

section Inclusions
variable {X : ThreeValuedScheme} {Γ Δ : Set (PropositionalFormula P)}

/-- `ts`-consequence implies `(ss ∩ tt)`-consequence. -/
theorem schemeEntails_ssInterTt_of_ts (h : schemeEntails .ts X Γ Δ) :
    schemeEntails .ssInterTt X Γ Δ := fun v ↦
  ⟨fun hv ↦ h v fun φ hφ ↦ hv φ hφ ▸ KleeneThreeChain.isDesignated_top,
   fun hv ↦ let ⟨ψ, hψ, htop⟩ := h v hv; ⟨ψ, hψ, htop ▸ KleeneThreeChain.isDesignated_top⟩⟩

/-- `(ss ∩ tt)`-consequence implies `ss`-consequence. -/
theorem schemeEntails_ss_of_ssInterTt (h : schemeEntails .ssInterTt X Γ Δ) :
    schemeEntails .ss X Γ Δ := ((schemeEntails_ssInterTt_iff_and X Γ Δ).mp h).1

/-- `(ss ∩ tt)`-consequence implies `tt`-consequence. -/
theorem schemeEntails_tt_of_ssInterTt (h : schemeEntails .ssInterTt X Γ Δ) :
    schemeEntails .tt X Γ Δ := ((schemeEntails_ssInterTt_iff_and X Γ Δ).mp h).2

/-- `ss`-consequence implies `st`-consequence. -/
theorem schemeEntails_st_of_ss (h : schemeEntails .ss X Γ Δ) : schemeEntails .st X Γ Δ :=
  fun v hv ↦ let ⟨ψ, hψ, htop⟩ := h v hv; ⟨ψ, hψ, htop ▸ KleeneThreeChain.isDesignated_top⟩

/-- `tt`-consequence implies `st`-consequence. -/
theorem schemeEntails_st_of_tt (h : schemeEntails .tt X Γ Δ) : schemeEntails .st X Γ Δ :=
  fun v hv ↦ h v fun φ hφ ↦ hv φ hφ ▸ KleeneThreeChain.isDesignated_top
end Inclusions

/-! #### Strict Separation Witnesses and Classicality Results -/

private lemma strongKleene_explosion_ss (p : P) :
    schemeEntails .ss strongKleeneScheme {.atom p, .neg (.atom p)} ∅ := by
  intro v hv; have hp := hv (.atom p) (Set.mem_insert _ _)
  have hnp := hv (.neg (.atom p)) (Set.mem_insert_of_mem _ rfl)
  simp only [evalScheme_atom, evalScheme_neg, strongKleeneScheme_negOp] at hp hnp
  rw [hp] at hnp; cases hnp

/-- On Strong Kleene, `ss ∩ tt` strictly extends `ts` (`p ⊨ p` separates them). -/
theorem strongKleeneScheme_ssInterTt_sep_ts [Nonempty P] :
    ∃ Γ Δ : Set (PropositionalFormula P), schemeEntails .ssInterTt strongKleeneScheme Γ Δ ∧
      ¬schemeEntails .ts strongKleeneScheme Γ Δ :=
  let ⟨p⟩ := ‹Nonempty P›
  ⟨{.atom p}, {.atom p}, schemeEntails_refl (by decide) rfl rfl,
    not_schemeEntails_ts_self strongKleeneScheme p⟩

/-- On Strong Kleene, `ss` is not contained in `tt` (`p, ¬p ⊨ ∅` separates them). -/
theorem strongKleeneScheme_ss_sep_tt [Nonempty P] :
    ∃ Γ Δ : Set (PropositionalFormula P), schemeEntails .ss strongKleeneScheme Γ Δ ∧
      ¬schemeEntails .tt strongKleeneScheme Γ Δ := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ⟨{.atom p, .neg (.atom p)}, ∅, strongKleene_explosion_ss p, fun h ↦ ?_⟩
  obtain ⟨_, hψ, _⟩ := h (fun _ ↦ .mid) fun φ hφ ↦ (Set.mem_insert_iff.mp hφ).elim
    (fun e ↦ e ▸ KleeneThreeChain.isDesignated_mid)
    (fun e ↦ (Set.mem_singleton_iff.mp e) ▸ KleeneThreeChain.isDesignated_mid)
  exact hψ

/-- On Strong Kleene, `tt` is not contained in `ss` (`∅ ⊨ p, ¬p` separates them). -/
theorem strongKleeneScheme_tt_sep_ss [Nonempty P] :
    ∃ Γ Δ : Set (PropositionalFormula P), schemeEntails .tt strongKleeneScheme Γ Δ ∧
      ¬schemeEntails .ss strongKleeneScheme Γ Δ := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ⟨∅, {.atom p, .neg (.atom p)}, fun v _ ↦ ?_, fun h ↦ ?_⟩
  · cases hv : v p <;> [exact ⟨.neg (.atom p), Set.mem_insert_of_mem _ rfl, by simp [hv]⟩;
      exact ⟨.atom p, Set.mem_insert _ _, by simp [hv]⟩;
      exact ⟨.atom p, Set.mem_insert _ _, by simp [hv]⟩]
  · obtain ⟨ψ, hψ, htop⟩ := h (fun _ ↦ .mid) fun _ hm ↦ False.elim hm
    exact (Set.mem_insert_iff.mp hψ).elim (fun e ↦ by cases e ▸ htop)
      (fun e ↦ by rw [Set.mem_singleton_iff.mp e] at htop; cases htop)

/-- On Strong Kleene, `st` strictly contains both `ss` and `tt`. -/
theorem strongKleeneScheme_st_sep_ss_and_tt [Nonempty P] :
    (∃ Γ Δ : Set (PropositionalFormula P),
      schemeEntails .st strongKleeneScheme Γ Δ ∧ ¬schemeEntails .ss strongKleeneScheme Γ Δ) ∧
    (∃ Γ Δ : Set (PropositionalFormula P),
      schemeEntails .st strongKleeneScheme Γ Δ ∧ ¬schemeEntails .tt strongKleeneScheme Γ Δ) :=
  let ⟨Γ₁, Δ₁, h₁tt, h₁nss⟩ := strongKleeneScheme_tt_sep_ss (P := P)
  let ⟨Γ₂, Δ₂, h₂ss, h₂ntt⟩ := strongKleeneScheme_ss_sep_tt (P := P)
  ⟨⟨Γ₁, Δ₁, schemeEntails_st_of_tt h₁tt, h₁nss⟩, ⟨Γ₂, Δ₂, schemeEntails_st_of_ss h₂ss, h₂ntt⟩⟩

/-- Every valuation scheme fails inferential classicality under `ts`. -/
theorem not_isInferentiallyClassical_ts [Nonempty P] (X : ThreeValuedScheme) :
    ¬ThreeValuedScheme.IsInferentiallyClassical .ts P X :=
  let ⟨p⟩ := ‹Nonempty P›
  fun h ↦ not_schemeEntails_ts_self X p ((h _ _).mpr
    (PropositionalFormula.classicalEntails_refl
      (Set.mem_singleton (PropositionalFormula.atom p)) rfl))

/-- Every valuation scheme fails inferential classicality under `ss ∩ tt`. -/
theorem not_isInferentiallyClassical_ssInterTt [Nonempty P] (X : ThreeValuedScheme) :
    ¬ThreeValuedScheme.IsInferentiallyClassical .ssInterTt P X := by
  obtain ⟨p⟩ := ‹Nonempty P›; intro h
  have hlem : PropositionalFormula.classicalEntails ∅ ({.atom p, .neg (.atom p)}) := fun v _ ↦ by
    cases hv : v p <;> [exact ⟨.neg (.atom p), Set.mem_insert_of_mem _ rfl, by simp [hv]⟩;
      exact ⟨.atom p, Set.mem_insert _ _, by simp [hv]⟩]
  have hexp : PropositionalFormula.classicalEntails ({.atom p, .neg (.atom p)}) ∅ := fun v hv ↦ by
    have h1 := hv (.atom p) (Set.mem_insert _ _)
    have h2 := hv (.neg (.atom p)) (Set.mem_insert_of_mem _ rfl); simp_all
  obtain ⟨ψ, hψ, htop⟩ := schemeEntails_ss_of_ssInterTt ((h _ _).mpr hlem) (fun _ ↦ .mid)
    (fun _ hm ↦ False.elim hm)
  have hmid_top : X.negOp .mid = .top := (Set.mem_insert_iff.mp hψ).elim
    (fun e ↦ by cases e ▸ htop) (fun e ↦ by rw [Set.mem_singleton_iff.mp e] at htop; exact htop)
  obtain ⟨_, hmem, _⟩ := schemeEntails_tt_of_ssInterTt ((h _ _).mpr hexp) (fun _ ↦ .mid)
    fun φ hφ ↦ (Set.mem_insert_iff.mp hφ).elim
      (fun e ↦ e ▸ KleeneThreeChain.isDesignated_mid)
      (fun e ↦ by rw [Set.mem_singleton_iff.mp e]; simp [hmid_top])
  exact hmem

private lemma evalBool_collapser_strongKleene (v : P → KleeneThreeChain)
    (φ : PropositionalFormula P) :
    (evalScheme strongKleeneScheme v φ = .top →
        φ.evalBool (fun p ↦ KleeneThreeChain.collapser false (v p)) = true) ∧
      (evalScheme strongKleeneScheme v φ = .bot →
        φ.evalBool (fun p ↦ KleeneThreeChain.collapser false (v p)) = false) := by
  have min_top : ∀ a b : KleeneThreeChain, min a b = .top ↔ a = .top ∧ b = .top := by decide
  have min_bot : ∀ a b : KleeneThreeChain, min a b = .bot ↔ a = .bot ∨ b = .bot := by decide
  have max_top : ∀ a b : KleeneThreeChain, max a b = .top ↔ a = .top ∨ b = .top := by decide
  have max_bot : ∀ a b : KleeneThreeChain, max a b = .bot ↔ a = .bot ∧ b = .bot := by decide
  induction φ with
  | atom p => cases hvp : v p <;> simp [hvp]
  | neg φ ih =>
    simp only [evalScheme_neg, strongKleeneScheme_negOp, PropositionalFormula.evalBool_neg,
      Bool.not_eq_true', Bool.not_eq_false']
    cases h : evalScheme strongKleeneScheme v φ <;> simp_all
  | conj φ ψ ih₁ ih₂ =>
    simp only [evalScheme_conj, strongKleeneScheme_conjOp, PropositionalFormula.evalBool_conj,
      Bool.and_eq_true, Bool.and_eq_false_iff, min_top, min_bot]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨ih₁.1 h1, ih₂.1 h2⟩,
      fun h ↦ h.elim (fun h1 ↦ Or.inl (ih₁.2 h1)) (fun h2 ↦ Or.inr (ih₂.2 h2))⟩
  | disj φ ψ ih₁ ih₂ =>
    simp only [evalScheme_disj, strongKleeneScheme_disjOp, PropositionalFormula.evalBool_disj,
      Bool.or_eq_true, Bool.or_eq_false_iff, max_top, max_bot]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (ih₁.1 h1)) (fun h2 ↦ Or.inr (ih₂.1 h2)),
      fun ⟨h1, h2⟩ ↦ ⟨ih₁.2 h1, ih₂.2 h2⟩⟩

/-- Strong Kleene `st`-consequence coincides with classical consequence. -/
theorem isInferentiallyClassical_st_strongKleeneScheme (P : Type*) :
    ThreeValuedScheme.IsInferentiallyClassical .st P strongKleeneScheme := by
  rw [ThreeValuedScheme.isInferentiallyClassical_iff]; intro Γ Δ
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨ψ, hψ, hdes⟩ := h (KleeneThreeChain.fromBool ∘ v) fun φ hφ ↦ by
      rw [evalScheme_fromBool isBooleanNormal_strongKleeneScheme, hv φ hφ]; rfl
    rw [evalScheme_fromBool isBooleanNormal_strongKleeneScheme] at hdes
    cases hval : ψ.evalBool v with
    | false =>
      exact absurd (hval ▸ hdes : (KleeneThreeChain.fromBool false).IsDesignated) (by decide)
    | true => exact ⟨ψ, hψ, hval⟩
  · obtain ⟨ψ, hψ, htrue⟩ := h (fun p ↦ KleeneThreeChain.collapser false (v p)) fun φ hφ ↦
      (evalBool_collapser_strongKleene v φ).1 (hv φ hφ)
    refine ⟨ψ, hψ, (evalScheme strongKleeneScheme v ψ).isDesignated_iff_ne_bot.mpr fun hb ↦ ?_⟩
    have hf := (evalBool_collapser_strongKleene v ψ).2 hb; rw [htrue] at hf; cases hf

end Consequence

end ThreeValuedLogic

end PaperLib
