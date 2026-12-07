module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Jubin, "On the independence of
   Robinson's set of axioms for propositional calculus", arXiv:2109.14745,
   https://arxiv.org/abs/2109.14745. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14745.Calculus

/-!
# Independence of `(S)` and `(K)` in Robinson's Set of Axioms

Formalization of the two main independence theorems in Benoît Jubin's note
*"On the independence of Robinson's set of axioms for propositional calculus"*
(`arXiv:2109.14745`):

1. **Independence of `(S)` via a normal five-valued truth table**:
   - The 5-valued algebra and logical matrix `robinsonFiveMatrix` on `Fin 5` with unique
     designated truth value `0` (`robFiveImp`, `robFiveAnd`, `robFiveOr`, `robFiveNeg`,
     `robFiveBot`).
   - Normality of `robinsonFiveMatrix` (`robinsonFiveMatrix_isNormal`) and soundness of modus
     ponens (`robinsonFiveMatrix_mp_sound`).
   - Validation of all 11 remaining Robinson axioms `(K)`, `peirce`, `andelimr`, `andeliml`,
     `andintro`, `orintror`, `orintrol`, `orelim` (as well as Robinson's commuted `orelim`),
     `contrap`, `notelim`, and `falseelim`.
   - Explicit countermodel evaluation of `(S)` at `[p ← 3, q ← 0, r ← 2]` yielding `1 ∉ {0}`,
     yielding syntactic unprovability of `(S)` from the remaining axioms
     (`not_provable_robinsonS_without_S`) and existence of a normal 5-valued logic satisfying
     modus ponens and all Robinson axioms except `(S)`
     (`exists_normal_fiveValued_logic_without_S`).
2. **Independence of `(K)` via a normal four-valued truth table**:
   - The 4-valued algebra and logical matrix `robinsonFourMatrix` on `Fin 4` with designated
     truth values `{0, 1, 2}` (`robFourImp`, `robFourAnd`, `robFourOr`, `robFourNeg`, `robFourBot`).
   - Normality of `robinsonFourMatrix` (`robinsonFourMatrix_isNormal`), soundness of modus ponens,
     and validation of all 11 remaining Robinson axioms (plus commuted `orelim`).
   - Explicit countermodel evaluation of `(K)` at `[p ← 2, q ← 1]` yielding `3 ∉ {0, 1, 2}`,
     yielding syntactic unprovability of `(K)` from the remaining axioms
     (`not_provable_robinsonK_without_K`) and existence of a normal 4-valued logic satisfying
     modus ponens and all Robinson axioms except `(K)`
     (`exists_normal_fourValued_logic_without_K`).

## Main declarations

- `Papers.arxiv_2109_14745.robFiveImp`, `Papers.arxiv_2109_14745.robFiveAnd`,
  `Papers.arxiv_2109_14745.robFiveOr`, `Papers.arxiv_2109_14745.robFiveNeg`,
  `Papers.arxiv_2109_14745.robFiveBot`, `Papers.arxiv_2109_14745.robinsonFiveMatrix`,
  `Papers.arxiv_2109_14745.robinsonFiveMatrix_isNormal`,
  `Papers.arxiv_2109_14745.robinsonS_five_counterexample_eval`,
  `Papers.arxiv_2109_14745.not_provable_robinsonS_without_S`,
  `Papers.arxiv_2109_14745.exists_normal_fiveValued_logic_without_S`.
- `Papers.arxiv_2109_14745.robFourImp`, `Papers.arxiv_2109_14745.robFourAnd`,
  `Papers.arxiv_2109_14745.robFourOr`, `Papers.arxiv_2109_14745.robFourNeg`,
  `Papers.arxiv_2109_14745.robFourBot`, `Papers.arxiv_2109_14745.robinsonFourMatrix`,
  `Papers.arxiv_2109_14745.robinsonFourMatrix_isNormal`,
  `Papers.arxiv_2109_14745.robinsonK_four_counterexample_eval`,
  `Papers.arxiv_2109_14745.not_provable_robinsonK_without_K`,
  `Papers.arxiv_2109_14745.exists_normal_fourValued_logic_without_K`.

## Source correspondence

- `main.tex`:
  - Lines 25–27, 49–110, Equation `(14)`: normal five-valued table validating modus ponens and
    all Robinson axioms except `(S)`, with countermodel `[p ← 3, q ← 0, r ← 2]`.
  - Lines 112–170, Equation `(15)`: normal four-valued table validating modus ponens and all
    Robinson axioms except `(K)`, with countermodel `[p ← 2, q ← 1]`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace Papers.arxiv_2109_14745

/-! ### Normal Five-Valued Truth Table and Independence of `(S)` -/

section FiveValuedIndependenceOfS

/-- Five-valued implication table on `Fin 5` for the independence of `(S)`. -/
def robFiveImp (x y : Fin 5) : Fin 5 :=
  match x, y with
  | 0, 0 => 0
  | 0, _ => 1
  | 1, _ => 0
  | 2, _ => 0
  | 3, 2 => 4
  | 3, 4 => 4
  | 3, _ => 0
  | 4, 2 => 3
  | 4, 3 => 3
  | 4, _ => 0

/-- Five-valued conjunction table on `Fin 5` for the independence of `(S)`. -/
def robFiveAnd (x y : Fin 5) : Fin 5 :=
  match x, y with
  | 0, 0 => 0
  | _, _ => 1

/-- Five-valued disjunction table on `Fin 5` for the independence of `(S)`. -/
def robFiveOr (x y : Fin 5) : Fin 5 :=
  match x, y with
  | 0, _ => 0
  | _, 0 => 0
  | _, _ => 1

/-- Five-valued negation table on `Fin 5` for the independence of `(S)`. -/
def robFiveNeg : Fin 5 → Fin 5
  | 0 => 2
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1

/-- Five-valued falsum constant `1 : Fin 5` for the independence of `(S)`. -/
def robFiveBot : Fin 5 := 1

/-- Five-valued `robinsonLanguage` algebra structure on `Fin 5`. -/
instance instRobFiveStructure : robinsonLanguage.Structure (Fin 5) :=
  mkRobinsonStructure (Fin 5) robFiveBot robFiveNeg robFiveImp robFiveAnd robFiveOr

@[simp]
theorem robFive_evalNull_bot : (robEvalNull .bot : Fin 5) = robFiveBot := rfl

@[simp]
theorem robFive_evalUnary_neg (x : Fin 5) : robEvalUnary .neg x = robFiveNeg x := rfl

@[simp]
theorem robFive_evalBin_imp (x y : Fin 5) : robEvalBin .imp x y = robFiveImp x y := rfl

@[simp]
theorem robFive_evalBin_and (x y : Fin 5) : robEvalBin .and x y = robFiveAnd x y := rfl

@[simp]
theorem robFive_evalBin_or (x y : Fin 5) : robEvalBin .or x y = robFiveOr x y := rfl

/-- Jubin's normal five-valued logical matrix on `Fin 5` with unique designated value `0`. -/
def robinsonFiveMatrix : LogicalMatrix robinsonLanguage (Fin 5) where
  designated := {0}

/-- Definitional expansion of `robinsonFiveMatrix`. -/
theorem robinsonFiveMatrix_def :
    robinsonFiveMatrix = (⟨{0}⟩ : LogicalMatrix robinsonLanguage (Fin 5)) :=
  rfl

/-- Membership characterization for `robinsonFiveMatrix.designated`: `0` is the unique designated
truth value. -/
@[simp, grind =]
theorem mem_robinsonFiveMatrix_designated_iff (x : Fin 5) :
    x ∈ robinsonFiveMatrix.designated ↔ x = 0 :=
  Iff.rfl

/-- Jubin's five-valued implication table is normal. -/
theorem robinsonFiveMatrix_isNormal : IsNormalMatrix robImpSchema robinsonFiveMatrix := by
  simp only [isNormalMatrix_iff, mem_robinsonFiveMatrix_designated_iff, evalBinOp_robImpSchema,
    robFive_evalBin_imp]
  decide

/-- Modus ponens is sound in `robinsonFiveMatrix` for all formulas. -/
theorem robinsonFiveMatrix_mp_sound {P : Type*} [Nontrivial P] :
    ∀ φ ψ : robinsonLanguage.Term P,
      robinsonFiveMatrix.setFmlaRel P {φ, robImpSchema.applyBin φ ψ} ψ :=
  (isNormalMatrix_iff_forall_mp robImpSchema robinsonFiveMatrix).mp robinsonFiveMatrix_isNormal

private theorem robFive_other_axioms_valid :
    (∀ a b : Fin 5, robFiveImp a (robFiveImp b a) = 0) ∧
    (∀ a b : Fin 5, robFiveImp (robFiveImp (robFiveImp a b) a) a = 0) ∧
    (∀ a b : Fin 5, robFiveImp (robFiveAnd a b) a = 0) ∧
    (∀ a b : Fin 5, robFiveImp (robFiveAnd a b) b = 0) ∧
    (∀ a b : Fin 5, robFiveImp a (robFiveImp b (robFiveAnd a b)) = 0) ∧
    (∀ a b : Fin 5, robFiveImp a (robFiveOr a b) = 0) ∧
    (∀ a b : Fin 5, robFiveImp a (robFiveOr b a) = 0) ∧
    (∀ a b c : Fin 5,
      robFiveImp (robFiveOr a b)
        (robFiveImp (robFiveImp a c) (robFiveImp (robFiveImp b c) c)) = 0) ∧
    (∀ a b c : Fin 5,
      robFiveImp (robFiveImp a c)
        (robFiveImp (robFiveImp b c) (robFiveImp (robFiveOr a b) c)) = 0) ∧
    (∀ a b : Fin 5,
      robFiveImp (robFiveImp a (robFiveNeg b)) (robFiveImp b (robFiveNeg a)) = 0) ∧
    (∀ a b : Fin 5, robFiveImp (robFiveNeg a) (robFiveImp a b) = 0) ∧
    (∀ a : Fin 5, robFiveImp robFiveBot a = 0) := by
  decide

/-- Robinson axiom `(K)` is valid in `robinsonFiveMatrix`. -/
theorem robinsonFiveMatrix_valid_K {P : Type*} (p q : P) :
    robinsonFiveMatrix.setFmlaRel P ∅ (robinsonK p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFiveMatrix_designated_iff, realize_robinsonK, robFive_evalBin_imp]
  exact robFive_other_axioms_valid.1 (v p) (v q)

/-- Robinson axiom `peirce` is valid in `robinsonFiveMatrix`. -/
theorem robinsonFiveMatrix_valid_peirce {P : Type*} (p q : P) :
    robinsonFiveMatrix.setFmlaRel P ∅ (robinsonPeirce p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFiveMatrix_designated_iff, realize_robinsonPeirce, robFive_evalBin_imp]
  exact robFive_other_axioms_valid.2.1 (v p) (v q)

/-- Robinson axiom `andelimr` is valid in `robinsonFiveMatrix`. -/
theorem robinsonFiveMatrix_valid_andElimR {P : Type*} (p q : P) :
    robinsonFiveMatrix.setFmlaRel P ∅ (robinsonAndElimR p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFiveMatrix_designated_iff, realize_robinsonAndElimR,
    robFive_evalBin_imp, robFive_evalBin_and]
  exact robFive_other_axioms_valid.2.2.1 (v p) (v q)

/-- Robinson axiom `andeliml` is valid in `robinsonFiveMatrix`. -/
theorem robinsonFiveMatrix_valid_andElimL {P : Type*} (p q : P) :
    robinsonFiveMatrix.setFmlaRel P ∅ (robinsonAndElimL p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFiveMatrix_designated_iff, realize_robinsonAndElimL,
    robFive_evalBin_imp, robFive_evalBin_and]
  exact robFive_other_axioms_valid.2.2.2.1 (v p) (v q)

/-- Robinson axiom `andintro` is valid in `robinsonFiveMatrix`. -/
theorem robinsonFiveMatrix_valid_andIntro {P : Type*} (p q : P) :
    robinsonFiveMatrix.setFmlaRel P ∅ (robinsonAndIntro p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFiveMatrix_designated_iff, realize_robinsonAndIntro,
    robFive_evalBin_imp, robFive_evalBin_and]
  exact robFive_other_axioms_valid.2.2.2.2.1 (v p) (v q)

/-- Robinson axiom `orintror` is valid in `robinsonFiveMatrix`. -/
theorem robinsonFiveMatrix_valid_orIntroR {P : Type*} (p q : P) :
    robinsonFiveMatrix.setFmlaRel P ∅ (robinsonOrIntroR p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFiveMatrix_designated_iff, realize_robinsonOrIntroR,
    robFive_evalBin_imp, robFive_evalBin_or]
  exact robFive_other_axioms_valid.2.2.2.2.2.1 (v p) (v q)

/-- Robinson axiom `orintrol` is valid in `robinsonFiveMatrix`. -/
theorem robinsonFiveMatrix_valid_orIntroL {P : Type*} (p q : P) :
    robinsonFiveMatrix.setFmlaRel P ∅ (robinsonOrIntroL p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFiveMatrix_designated_iff, realize_robinsonOrIntroL,
    robFive_evalBin_imp, robFive_evalBin_or]
  exact robFive_other_axioms_valid.2.2.2.2.2.2.1 (v p) (v q)

/-- Robinson axiom `orelim` is valid in `robinsonFiveMatrix`. -/
theorem robinsonFiveMatrix_valid_orElim {P : Type*} (p q r : P) :
    robinsonFiveMatrix.setFmlaRel P ∅ (robinsonOrElim p q r) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFiveMatrix_designated_iff, realize_robinsonOrElim,
    robFive_evalBin_imp, robFive_evalBin_or]
  exact robFive_other_axioms_valid.2.2.2.2.2.2.2.1 (v p) (v q) (v r)

/-- Robinson's commuted form of `orelim` (Footnote 2) is valid in `robinsonFiveMatrix`. -/
theorem robinsonFiveMatrix_valid_orElimComm {P : Type*} (p q r : P) :
    robinsonFiveMatrix.setFmlaRel P ∅ (robinsonOrElimComm p q r) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFiveMatrix_designated_iff, realize_robinsonOrElimComm,
    robFive_evalBin_imp, robFive_evalBin_or]
  exact robFive_other_axioms_valid.2.2.2.2.2.2.2.2.1 (v p) (v q) (v r)

/-- Robinson axiom `contrap` is valid in `robinsonFiveMatrix`. -/
theorem robinsonFiveMatrix_valid_contraP {P : Type*} (p q : P) :
    robinsonFiveMatrix.setFmlaRel P ∅ (robinsonContraP p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFiveMatrix_designated_iff, realize_robinsonContraP,
    robFive_evalBin_imp, robFive_evalUnary_neg]
  exact robFive_other_axioms_valid.2.2.2.2.2.2.2.2.2.1 (v p) (v q)

/-- Robinson axiom `notelim` is valid in `robinsonFiveMatrix`. -/
theorem robinsonFiveMatrix_valid_notElim {P : Type*} (p q : P) :
    robinsonFiveMatrix.setFmlaRel P ∅ (robinsonNotElim p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFiveMatrix_designated_iff, realize_robinsonNotElim,
    robFive_evalBin_imp, robFive_evalUnary_neg]
  exact robFive_other_axioms_valid.2.2.2.2.2.2.2.2.2.2.1 (v p) (v q)

/-- Robinson axiom `falseelim` is valid in `robinsonFiveMatrix`. -/
theorem robinsonFiveMatrix_valid_falseElim {P : Type*} (p : P) :
    robinsonFiveMatrix.setFmlaRel P ∅ (robinsonFalseElim p) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFiveMatrix_designated_iff, realize_robinsonFalseElim,
    robFive_evalBin_imp, robFive_evalNull_bot]
  exact robFive_other_axioms_valid.2.2.2.2.2.2.2.2.2.2.2 (v p)

/-- Counterexample valuation `[p ← 3, q ← 0, r ← 2]` falsifying `(S)` in `robinsonFiveMatrix`. -/
def robinsonFiveCounterVal : Fin 3 → Fin 5
  | 0 => 3
  | 1 => 0
  | 2 => 2

/-- Under `[p ← 3, q ← 0, r ← 2]`, `(S)` evaluates to `1 : Fin 5`. -/
theorem robinsonS_five_counterexample_eval :
    (robinsonS (0 : Fin 3) 1 2).realize robinsonFiveCounterVal = 1 := by
  simp only [realize_robinsonS, robFive_evalBin_imp]
  decide

/-- Under `[p ← 3, q ← 0, r ← 2]`, `(S)` does not take a designated value in `robinsonFiveMatrix`.
-/
theorem robinsonS_five_counterexample_not_designated :
    (robinsonS (0 : Fin 3) 1 2).realize robinsonFiveCounterVal ∉ robinsonFiveMatrix.designated := by
  rw [robinsonS_five_counterexample_eval, mem_robinsonFiveMatrix_designated_iff]
  decide

/-- For any three pairwise distinct variables `p, q, r`, `(S)` is not valid in
`robinsonFiveMatrix`. -/
theorem robinsonS_not_valid_robinsonFiveMatrix {P : Type*} {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ robinsonFiveMatrix.setFmlaRel P ∅ (robinsonS p q r) := by
  classical
  intro hrel
  rw [LogicalMatrix.setFmlaRel_iff] at hrel
  let v : P → Fin 5 := fun x ↦ if x = p then 3 else if x = q then 0 else if x = r then 2 else 0
  have hvp : v p = 3 := by simp only [v, ↓reduceIte]
  have hvq : v q = 0 := by simp only [v, hpq.symm, ↓reduceIte]
  have hvr : v r = 2 := by simp only [v, hpr.symm, hqr.symm, ↓reduceIte]
  have hv := hrel v fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)
  simp only [mem_robinsonFiveMatrix_designated_iff, realize_robinsonS, robFive_evalBin_imp,
    hvp, hvq, hvr] at hv
  exact absurd hv (by decide)

private theorem valid_empty_forall {L : Language.{0, 0}} {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) {P : Type*} (φ : L.Term P) (h : M.setFmlaRel P ∅ φ) :
    ∀ v : P → A, φ.realize v ∈ M.designated := by
  rw [LogicalMatrix.setFmlaRel_iff] at h
  exact fun v ↦ h v fun _ hm ↦ False.elim (Set.notMem_empty _ hm)

/-- Robinson's calculus with `(S)` removed is sound for `robinsonFiveMatrix`. -/
theorem robinsonCalculus_erase_S_soundFor_five {P : Type*} {p q r : P} (hpq : p ≠ q) :
    ((robinsonCalculus p q r).erase (axiomRule (robinsonS p q r))).SoundForMatrix
      robinsonFiveMatrix := by
  refine robinsonCalculus_soundForMatrix_of_subset robinsonFiveMatrix
    robinsonFiveMatrix_isNormal hpq
    (by rw [robinsonCalculus_def]; exact Set.sdiff_subset)
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_K p q))
    (fun hmem ↦ False.elim (hmem.2 rfl))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_peirce p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_andElimR p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_andElimL p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_andIntro p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_orIntroR p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_orIntroL p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_orElim p q r))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_contraP p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_notElim p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_falseElim p))

/-- Robinson's commuted-`orelim` calculus with `(S)` removed is sound for `robinsonFiveMatrix`. -/
theorem robinsonCalculusComm_erase_S_soundFor_five {P : Type*} {p q r : P} (hpq : p ≠ q) :
    ((robinsonCalculusComm p q r).erase (axiomRule (robinsonS p q r))).SoundForMatrix
      robinsonFiveMatrix := by
  refine robinsonCalculusComm_soundForMatrix_of_subset robinsonFiveMatrix
    robinsonFiveMatrix_isNormal hpq
    Set.sdiff_subset
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_K p q))
    (fun hmem ↦ False.elim (hmem.2 rfl))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_peirce p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_andElimR p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_andElimL p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_andIntro p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_orIntroR p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_orIntroL p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_orElimComm p q r))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_contraP p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_notElim p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFiveMatrix_valid_falseElim p))

/-- Independence of `(S)`: `(S)` is not provable in Robinson's Hilbert calculus from the
remaining 11 axioms and modus ponens. -/
theorem not_provable_robinsonS_without_S {P : Type*} {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ SetFmlaProvable
        ((robinsonCalculus p q r).erase (axiomRule (robinsonS p q r)))
        ∅
        (robinsonS p q r) := by
  intro hprov
  have hrel := SetFmlaCalculus.sound (robinsonCalculus_erase_S_soundFor_five hpq) hprov
  exact robinsonS_not_valid_robinsonFiveMatrix hpq hpr hqr hrel

/-- Independence of `(S)` in Robinson's commuted-`orelim` Hilbert calculus (Footnote 2). -/
theorem not_provable_robinsonS_comm_without_S {P : Type*} {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ SetFmlaProvable
        ((robinsonCalculusComm p q r).erase (axiomRule (robinsonS p q r)))
        ∅
        (robinsonS p q r) := by
  intro hprov
  have hrel := SetFmlaCalculus.sound (robinsonCalculusComm_erase_S_soundFor_five hpq) hprov
  exact robinsonS_not_valid_robinsonFiveMatrix hpq hpr hqr hrel

/-- Existence of a normal five-valued logic (Tarskian `SetFmlaRelation` over `Fin 5` with a
unique designated truth value) satisfying modus ponens and all of Robinson's axioms except `(S)`.
-/
theorem exists_normal_fiveValued_logic_without_S {P : Type*} [Nontrivial P] :
    ∃ (S : robinsonLanguage.Structure (Fin 5)) (M : @LogicalMatrix robinsonLanguage (Fin 5) S _),
      @IsNormalMatrix robinsonLanguage robImpSchema (Fin 5) S _ M ∧
      (∃ d : Fin 5, M.designated = {d}) ∧
      @IsSetFmlaLogic robinsonLanguage P
        (@LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P) ∧
      (∀ φ ψ : robinsonLanguage.Term P,
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P {φ, robImp φ ψ} ψ) ∧
      (∀ p q r : P,
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P ∅ (robinsonK p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P ∅ (robinsonPeirce p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P ∅ (robinsonAndElimR p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P ∅ (robinsonAndElimL p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P ∅ (robinsonAndIntro p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P ∅ (robinsonOrIntroR p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P ∅ (robinsonOrIntroL p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P ∅ (robinsonOrElim p q r) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P ∅ (robinsonOrElimComm p q r) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P ∅ (robinsonContraP p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P ∅ (robinsonNotElim p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P ∅ (robinsonFalseElim p)) ∧
      (∀ p q r : P, p ≠ q → p ≠ r → q ≠ r →
        ¬ @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 5) S _ M P ∅ (robinsonS p q r)) := by
  refine ⟨instRobFiveStructure, robinsonFiveMatrix, robinsonFiveMatrix_isNormal, ⟨0, rfl⟩,
    LogicalMatrix.isSetFmlaLogic_setFmlaRel robinsonFiveMatrix, ?_, ?_, ?_⟩
  · intro φ ψ
    simpa only [robImpSchema_applyBin] using robinsonFiveMatrix_mp_sound φ ψ
  · intro p q r
    exact ⟨robinsonFiveMatrix_valid_K p q, robinsonFiveMatrix_valid_peirce p q,
      robinsonFiveMatrix_valid_andElimR p q, robinsonFiveMatrix_valid_andElimL p q,
      robinsonFiveMatrix_valid_andIntro p q, robinsonFiveMatrix_valid_orIntroR p q,
      robinsonFiveMatrix_valid_orIntroL p q, robinsonFiveMatrix_valid_orElim p q r,
      robinsonFiveMatrix_valid_orElimComm p q r, robinsonFiveMatrix_valid_contraP p q,
      robinsonFiveMatrix_valid_notElim p q, robinsonFiveMatrix_valid_falseElim p⟩
  · intro p q r hpq hpr hqr
    exact robinsonS_not_valid_robinsonFiveMatrix hpq hpr hqr

end FiveValuedIndependenceOfS

/-! ### Normal Four-Valued Truth Table and Independence of `(K)` -/

section FourValuedIndependenceOfK

/-- Four-valued implication table on `Fin 4` for the independence of `(K)`. -/
def robFourImp (x y : Fin 4) : Fin 4 :=
  match x, y with
  | 0, 2 => 2
  | 0, 3 => 3
  | 0, _ => 0
  | 1, 2 => 3
  | 1, 3 => 3
  | 1, _ => 0
  | 2, 3 => 3
  | 2, _ => 0
  | 3, _ => 0

/-- Four-valued conjunction table on `Fin 4` for the independence of `(K)`. -/
def robFourAnd (x y : Fin 4) : Fin 4 :=
  match x, y with
  | 3, _ => 3
  | _, 3 => 3
  | _, _ => 0

/-- Four-valued disjunction table on `Fin 4` for the independence of `(K)`. -/
def robFourOr (x y : Fin 4) : Fin 4 :=
  match x, y with
  | 3, 3 => 3
  | _, _ => 0

/-- Four-valued negation table on `Fin 4` for the independence of `(K)`. -/
def robFourNeg : Fin 4 → Fin 4
  | 3 => 0
  | _ => 3

/-- Four-valued falsum constant `3 : Fin 4` for the independence of `(K)`. -/
def robFourBot : Fin 4 := 3

/-- Four-valued `robinsonLanguage` algebra structure on `Fin 4`. -/
instance instRobFourStructure : robinsonLanguage.Structure (Fin 4) :=
  mkRobinsonStructure (Fin 4) robFourBot robFourNeg robFourImp robFourAnd robFourOr

@[simp]
theorem robFour_evalNull_bot : (robEvalNull .bot : Fin 4) = robFourBot := rfl

@[simp]
theorem robFour_evalUnary_neg (x : Fin 4) : robEvalUnary .neg x = robFourNeg x := rfl

@[simp]
theorem robFour_evalBin_imp (x y : Fin 4) : robEvalBin .imp x y = robFourImp x y := rfl

@[simp]
theorem robFour_evalBin_and (x y : Fin 4) : robEvalBin .and x y = robFourAnd x y := rfl

@[simp]
theorem robFour_evalBin_or (x y : Fin 4) : robEvalBin .or x y = robFourOr x y := rfl

/-- Jubin's normal four-valued logical matrix on `Fin 4` with designated values `{0, 1, 2}`. -/
def robinsonFourMatrix : LogicalMatrix robinsonLanguage (Fin 4) where
  designated := {0, 1, 2}

/-- Definitional expansion of `robinsonFourMatrix`. -/
theorem robinsonFourMatrix_def :
    robinsonFourMatrix = (⟨{0, 1, 2}⟩ : LogicalMatrix robinsonLanguage (Fin 4)) :=
  rfl

/-- Membership characterization for `robinsonFourMatrix.designated`: `{0, 1, 2}` is the complement
of `3`. -/
@[simp, grind =]
theorem mem_robinsonFourMatrix_designated_iff (x : Fin 4) :
    x ∈ robinsonFourMatrix.designated ↔ x ≠ 3 := by
  simp only [robinsonFourMatrix, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases x <;> decide

/-- Jubin's four-valued implication table is normal. -/
theorem robinsonFourMatrix_isNormal : IsNormalMatrix robImpSchema robinsonFourMatrix := by
  simp only [isNormalMatrix_iff, mem_robinsonFourMatrix_designated_iff, evalBinOp_robImpSchema,
    robFour_evalBin_imp]
  decide

/-- Modus ponens is sound in `robinsonFourMatrix` for all formulas. -/
theorem robinsonFourMatrix_mp_sound {P : Type*} [Nontrivial P] :
    ∀ φ ψ : robinsonLanguage.Term P,
      robinsonFourMatrix.setFmlaRel P {φ, robImpSchema.applyBin φ ψ} ψ :=
  (isNormalMatrix_iff_forall_mp robImpSchema robinsonFourMatrix).mp robinsonFourMatrix_isNormal

private theorem robFour_other_axioms_valid :
    (∀ a b c : Fin 4,
      robFourImp (robFourImp a (robFourImp b c))
        (robFourImp (robFourImp a b) (robFourImp a c)) ≠ 3) ∧
    (∀ a b : Fin 4, robFourImp (robFourImp (robFourImp a b) a) a ≠ 3) ∧
    (∀ a b : Fin 4, robFourImp (robFourAnd a b) a ≠ 3) ∧
    (∀ a b : Fin 4, robFourImp (robFourAnd a b) b ≠ 3) ∧
    (∀ a b : Fin 4, robFourImp a (robFourImp b (robFourAnd a b)) ≠ 3) ∧
    (∀ a b : Fin 4, robFourImp a (robFourOr a b) ≠ 3) ∧
    (∀ a b : Fin 4, robFourImp a (robFourOr b a) ≠ 3) ∧
    (∀ a b c : Fin 4,
      robFourImp (robFourOr a b)
        (robFourImp (robFourImp a c) (robFourImp (robFourImp b c) c)) ≠ 3) ∧
    (∀ a b c : Fin 4,
      robFourImp (robFourImp a c)
        (robFourImp (robFourImp b c) (robFourImp (robFourOr a b) c)) ≠ 3) ∧
    (∀ a b : Fin 4,
      robFourImp (robFourImp a (robFourNeg b)) (robFourImp b (robFourNeg a)) ≠ 3) ∧
    (∀ a b : Fin 4, robFourImp (robFourNeg a) (robFourImp a b) ≠ 3) ∧
    (∀ a : Fin 4, robFourImp robFourBot a ≠ 3) := by
  decide

/-- Robinson axiom `(S)` is valid in `robinsonFourMatrix`. -/
theorem robinsonFourMatrix_valid_S {P : Type*} (p q r : P) :
    robinsonFourMatrix.setFmlaRel P ∅ (robinsonS p q r) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFourMatrix_designated_iff, realize_robinsonS, robFour_evalBin_imp]
  exact robFour_other_axioms_valid.1 (v p) (v q) (v r)

/-- Robinson axiom `peirce` is valid in `robinsonFourMatrix`. -/
theorem robinsonFourMatrix_valid_peirce {P : Type*} (p q : P) :
    robinsonFourMatrix.setFmlaRel P ∅ (robinsonPeirce p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFourMatrix_designated_iff, realize_robinsonPeirce, robFour_evalBin_imp]
  exact robFour_other_axioms_valid.2.1 (v p) (v q)

/-- Robinson axiom `andelimr` is valid in `robinsonFourMatrix`. -/
theorem robinsonFourMatrix_valid_andElimR {P : Type*} (p q : P) :
    robinsonFourMatrix.setFmlaRel P ∅ (robinsonAndElimR p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFourMatrix_designated_iff, realize_robinsonAndElimR,
    robFour_evalBin_imp, robFour_evalBin_and]
  exact robFour_other_axioms_valid.2.2.1 (v p) (v q)

/-- Robinson axiom `andeliml` is valid in `robinsonFourMatrix`. -/
theorem robinsonFourMatrix_valid_andElimL {P : Type*} (p q : P) :
    robinsonFourMatrix.setFmlaRel P ∅ (robinsonAndElimL p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFourMatrix_designated_iff, realize_robinsonAndElimL,
    robFour_evalBin_imp, robFour_evalBin_and]
  exact robFour_other_axioms_valid.2.2.2.1 (v p) (v q)

/-- Robinson axiom `andintro` is valid in `robinsonFourMatrix`. -/
theorem robinsonFourMatrix_valid_andIntro {P : Type*} (p q : P) :
    robinsonFourMatrix.setFmlaRel P ∅ (robinsonAndIntro p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFourMatrix_designated_iff, realize_robinsonAndIntro,
    robFour_evalBin_imp, robFour_evalBin_and]
  exact robFour_other_axioms_valid.2.2.2.2.1 (v p) (v q)

/-- Robinson axiom `orintror` is valid in `robinsonFourMatrix`. -/
theorem robinsonFourMatrix_valid_orIntroR {P : Type*} (p q : P) :
    robinsonFourMatrix.setFmlaRel P ∅ (robinsonOrIntroR p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFourMatrix_designated_iff, realize_robinsonOrIntroR,
    robFour_evalBin_imp, robFour_evalBin_or]
  exact robFour_other_axioms_valid.2.2.2.2.2.1 (v p) (v q)

/-- Robinson axiom `orintrol` is valid in `robinsonFourMatrix`. -/
theorem robinsonFourMatrix_valid_orIntroL {P : Type*} (p q : P) :
    robinsonFourMatrix.setFmlaRel P ∅ (robinsonOrIntroL p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFourMatrix_designated_iff, realize_robinsonOrIntroL,
    robFour_evalBin_imp, robFour_evalBin_or]
  exact robFour_other_axioms_valid.2.2.2.2.2.2.1 (v p) (v q)

/-- Robinson axiom `orelim` is valid in `robinsonFourMatrix`. -/
theorem robinsonFourMatrix_valid_orElim {P : Type*} (p q r : P) :
    robinsonFourMatrix.setFmlaRel P ∅ (robinsonOrElim p q r) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFourMatrix_designated_iff, realize_robinsonOrElim,
    robFour_evalBin_imp, robFour_evalBin_or]
  exact robFour_other_axioms_valid.2.2.2.2.2.2.2.1 (v p) (v q) (v r)

/-- Robinson's commuted form of `orelim` (Footnote 2) is valid in `robinsonFourMatrix`. -/
theorem robinsonFourMatrix_valid_orElimComm {P : Type*} (p q r : P) :
    robinsonFourMatrix.setFmlaRel P ∅ (robinsonOrElimComm p q r) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFourMatrix_designated_iff, realize_robinsonOrElimComm,
    robFour_evalBin_imp, robFour_evalBin_or]
  exact robFour_other_axioms_valid.2.2.2.2.2.2.2.2.1 (v p) (v q) (v r)

/-- Robinson axiom `contrap` is valid in `robinsonFourMatrix`. -/
theorem robinsonFourMatrix_valid_contraP {P : Type*} (p q : P) :
    robinsonFourMatrix.setFmlaRel P ∅ (robinsonContraP p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFourMatrix_designated_iff, realize_robinsonContraP,
    robFour_evalBin_imp, robFour_evalUnary_neg]
  exact robFour_other_axioms_valid.2.2.2.2.2.2.2.2.2.1 (v p) (v q)

/-- Robinson axiom `notelim` is valid in `robinsonFourMatrix`. -/
theorem robinsonFourMatrix_valid_notElim {P : Type*} (p q : P) :
    robinsonFourMatrix.setFmlaRel P ∅ (robinsonNotElim p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFourMatrix_designated_iff, realize_robinsonNotElim,
    robFour_evalBin_imp, robFour_evalUnary_neg]
  exact robFour_other_axioms_valid.2.2.2.2.2.2.2.2.2.2.1 (v p) (v q)

/-- Robinson axiom `falseelim` is valid in `robinsonFourMatrix`. -/
theorem robinsonFourMatrix_valid_falseElim {P : Type*} (p : P) :
    robinsonFourMatrix.setFmlaRel P ∅ (robinsonFalseElim p) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_robinsonFourMatrix_designated_iff, realize_robinsonFalseElim,
    robFour_evalBin_imp, robFour_evalNull_bot]
  exact robFour_other_axioms_valid.2.2.2.2.2.2.2.2.2.2.2 (v p)

/-- Counterexample valuation `[p ← 2, q ← 1]` falsifying `(K)` in `robinsonFourMatrix`. -/
def robinsonFourCounterVal : Fin 2 → Fin 4
  | 0 => 2
  | 1 => 1

/-- Under `[p ← 2, q ← 1]`, `(K)` evaluates to `3 : Fin 4`. -/
theorem robinsonK_four_counterexample_eval :
    (robinsonK (0 : Fin 2) 1).realize robinsonFourCounterVal = 3 := by
  simp only [realize_robinsonK, robFour_evalBin_imp]
  decide

/-- Under `[p ← 2, q ← 1]`, `(K)` does not take a designated value in `robinsonFourMatrix`. -/
theorem robinsonK_four_counterexample_not_designated :
    (robinsonK (0 : Fin 2) 1).realize robinsonFourCounterVal ∉ robinsonFourMatrix.designated := by
  rw [robinsonK_four_counterexample_eval, mem_robinsonFourMatrix_designated_iff]
  decide

/-- For any two distinct variables `p, q`, `(K)` is not valid in `robinsonFourMatrix`. -/
theorem robinsonK_not_valid_robinsonFourMatrix {P : Type*} {p q : P} (hpq : p ≠ q) :
    ¬ robinsonFourMatrix.setFmlaRel P ∅ (robinsonK p q) := by
  classical
  intro hrel
  rw [LogicalMatrix.setFmlaRel_iff] at hrel
  let v : P → Fin 4 := fun x ↦ if x = p then 2 else if x = q then 1 else 0
  have hvp : v p = 2 := by simp only [v, ↓reduceIte]
  have hvq : v q = 1 := by simp only [v, hpq.symm, ↓reduceIte]
  have hv := hrel v fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)
  simp only [mem_robinsonFourMatrix_designated_iff, realize_robinsonK, robFour_evalBin_imp,
    hvp, hvq] at hv
  exact hv rfl

/-- Robinson's calculus with `(K)` removed is sound for `robinsonFourMatrix`. -/
theorem robinsonCalculus_erase_K_soundFor_four {P : Type*} {p q r : P} (hpq : p ≠ q) :
    ((robinsonCalculus p q r).erase (axiomRule (robinsonK p q))).SoundForMatrix
      robinsonFourMatrix := by
  refine robinsonCalculus_soundForMatrix_of_subset robinsonFourMatrix
    robinsonFourMatrix_isNormal hpq
    (by rw [robinsonCalculus_def]; exact Set.sdiff_subset)
    (fun hmem ↦ False.elim (hmem.2 rfl))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_S p q r))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_peirce p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_andElimR p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_andElimL p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_andIntro p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_orIntroR p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_orIntroL p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_orElim p q r))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_contraP p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_notElim p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_falseElim p))

/-- Robinson's commuted-`orelim` calculus with `(K)` removed is sound for `robinsonFourMatrix`. -/
theorem robinsonCalculusComm_erase_K_soundFor_four {P : Type*} {p q r : P} (hpq : p ≠ q) :
    ((robinsonCalculusComm p q r).erase (axiomRule (robinsonK p q))).SoundForMatrix
      robinsonFourMatrix := by
  refine robinsonCalculusComm_soundForMatrix_of_subset robinsonFourMatrix
    robinsonFourMatrix_isNormal hpq
    Set.sdiff_subset
    (fun hmem ↦ False.elim (hmem.2 rfl))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_S p q r))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_peirce p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_andElimR p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_andElimL p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_andIntro p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_orIntroR p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_orIntroL p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_orElimComm p q r))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_contraP p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_notElim p q))
    (fun _ ↦ valid_empty_forall _ _ (robinsonFourMatrix_valid_falseElim p))

/-- Independence of `(K)`: `(K)` is not provable in Robinson's Hilbert calculus from the
remaining 11 axioms and modus ponens. -/
theorem not_provable_robinsonK_without_K {P : Type*} {p q r : P} (hpq : p ≠ q) :
    ¬ SetFmlaProvable
        ((robinsonCalculus p q r).erase (axiomRule (robinsonK p q)))
        ∅
        (robinsonK p q) := by
  intro hprov
  have hrel := SetFmlaCalculus.sound (robinsonCalculus_erase_K_soundFor_four hpq) hprov
  exact robinsonK_not_valid_robinsonFourMatrix hpq hrel

/-- Independence of `(K)` in Robinson's commuted-`orelim` Hilbert calculus (Footnote 2). -/
theorem not_provable_robinsonK_comm_without_K {P : Type*} {p q r : P} (hpq : p ≠ q) :
    ¬ SetFmlaProvable
        ((robinsonCalculusComm p q r).erase (axiomRule (robinsonK p q)))
        ∅
        (robinsonK p q) := by
  intro hprov
  have hrel := SetFmlaCalculus.sound (robinsonCalculusComm_erase_K_soundFor_four hpq) hprov
  exact robinsonK_not_valid_robinsonFourMatrix hpq hrel

/-- Existence of a normal four-valued logic (Tarskian `SetFmlaRelation` over `Fin 4` with
designated truth values `{0, 1, 2}`) satisfying modus ponens and all of Robinson's axioms except
`(K)`. -/
theorem exists_normal_fourValued_logic_without_K {P : Type*} [Nontrivial P] :
    ∃ (S : robinsonLanguage.Structure (Fin 4)) (M : @LogicalMatrix robinsonLanguage (Fin 4) S _),
      @IsNormalMatrix robinsonLanguage robImpSchema (Fin 4) S _ M ∧
      M.designated = {0, 1, 2} ∧
      @IsSetFmlaLogic robinsonLanguage P
        (@LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P) ∧
      (∀ φ ψ : robinsonLanguage.Term P,
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P {φ, robImp φ ψ} ψ) ∧
      (∀ p q r : P,
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P ∅ (robinsonS p q r) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P ∅ (robinsonPeirce p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P ∅ (robinsonAndElimR p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P ∅ (robinsonAndElimL p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P ∅ (robinsonAndIntro p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P ∅ (robinsonOrIntroR p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P ∅ (robinsonOrIntroL p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P ∅ (robinsonOrElim p q r) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P ∅ (robinsonOrElimComm p q r) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P ∅ (robinsonContraP p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P ∅ (robinsonNotElim p q) ∧
        @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P ∅ (robinsonFalseElim p)) ∧
      (∀ p q : P, p ≠ q →
        ¬ @LogicalMatrix.setFmlaRel robinsonLanguage (Fin 4) S _ M P ∅ (robinsonK p q)) := by
  refine ⟨instRobFourStructure, robinsonFourMatrix, robinsonFourMatrix_isNormal, rfl,
    LogicalMatrix.isSetFmlaLogic_setFmlaRel robinsonFourMatrix, ?_, ?_, ?_⟩
  · intro φ ψ
    simpa only [robImpSchema_applyBin] using robinsonFourMatrix_mp_sound φ ψ
  · intro p q r
    exact ⟨robinsonFourMatrix_valid_S p q r, robinsonFourMatrix_valid_peirce p q,
      robinsonFourMatrix_valid_andElimR p q, robinsonFourMatrix_valid_andElimL p q,
      robinsonFourMatrix_valid_andIntro p q, robinsonFourMatrix_valid_orIntroR p q,
      robinsonFourMatrix_valid_orIntroL p q, robinsonFourMatrix_valid_orElim p q r,
      robinsonFourMatrix_valid_orElimComm p q r, robinsonFourMatrix_valid_contraP p q,
      robinsonFourMatrix_valid_notElim p q, robinsonFourMatrix_valid_falseElim p⟩
  · intro p q hpq
    exact robinsonK_not_valid_robinsonFourMatrix hpq

end FourValuedIndependenceOfK

end Papers.arxiv_2109_14745
