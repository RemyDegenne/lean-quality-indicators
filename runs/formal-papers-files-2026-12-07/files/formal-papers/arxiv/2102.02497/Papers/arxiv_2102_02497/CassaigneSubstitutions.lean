module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "A Rauzy fractal unbounded
   in all directions of the plane", arXiv:2102.02497v2 (arXiv:2102.02497),
   https://arxiv.org/abs/2102.02497, DOI: https://doi.org/10.5802/crmath.162. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_02497.Accessibility
public import Papers.arxiv_2102_02497.Substitutions

/-!
# Cassaigne Substitutions, C-adic Words, and C-adic Imbalance Accessibility

This module formalizes the Cassaigne substitutions `c₁, c₂`, their `GL_3(ℤ)` invertibility,
primitive C-adic directive sequences and C-adic words, and full `ℤ^3` abelianized factor-difference
realizability from Mélodie Andrieu, *"A Rauzy fractal unbounded in all directions of the plane"*
(`arXiv:2102.02497v2`, `Arxiv_Rauzy_fractalv2.tex`, Introduction,
lines 180–187 and 225–230), under standard Lean axioms.

## Main declarations

- **Cassaigne substitutions and `GL_3(ℤ)` invertibility**: `cassaigneSub1`, `cassaigneSub2`,
  `cAdicSet`, `evalSub_cassaigneSub1_twice`, `evalSub_cassaigneSub2_twice`, `cSub1Inv`, `cSub2Inv`,
  `exists_mul_eq_one_of_forall_mem_cAdicSet`.
- **Primitive C-adic directive sequences and C-adic words**: `IsCAdicDirectiveSeq`,
  `posCAdicBlock`, `existsUnique_standardCAdicWord_of_isCAdicDirectiveSeq`,
  `standardCAdicWordOfDirective`, `IsStandardCAdicWord`, `IsCAdicWord`, `periodicCAdicDirective`,
  `evalSubList_singleton_mem_oneSidedWordFactors_standardCAdicWordOfDirective`.
- **Full `ℤ^3` C-adic imbalance accessibility**: `CAdicRealizable`, `cAdicRealizable_all`,
  `cAdic_lemma_families`, `cAdic_lemma_prefix`.

## Source correspondence

- `Arxiv_Rauzy_fractalv2.tex` (``,
  ``, lines 180–187 and 225–230): Cassaigne–Selmer C-adic words and full `ℤ^3`
  factor-difference realizability.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_02497


/-! ### 1. Cassaigne Substitutions and `GL_3(ℤ)` Invertibility -/

section CassaigneSubstitutions

/-- First Cassaigne substitution `c₁` on `Fin 3` (`0 ↦ [0]`, `1 ↦ [0, 2]`, `2 ↦ [1]`). -/
def cassaigneSub1 : Fin 3 → List (Fin 3) | 0 => [0] | 1 => [0, 2] | 2 => [1]

/-- Second Cassaigne substitution `c₂` on `Fin 3` (`0 ↦ [1]`, `1 ↦ [0, 2]`, `2 ↦ [2]`). -/
def cassaigneSub2 : Fin 3 → List (Fin 3) | 0 => [1] | 1 => [0, 2] | 2 => [2]

/-- The set `{c₁, c₂}` of Cassaigne substitutions on `Fin 3`. -/
def cAdicSet : Set (Fin 3 → List (Fin 3)) := {cassaigneSub1, cassaigneSub2}

theorem cassaigneSub1_def : cassaigneSub1 =
    fun a : Fin 3 ↦ match a with | 0 => [0] | 1 => [0, 2] | 2 => [1] := by
  funext a; fin_cases a <;> rfl

theorem cassaigneSub2_def : cassaigneSub2 =
    fun a : Fin 3 ↦ match a with | 0 => [1] | 1 => [0, 2] | 2 => [2] := by
  funext a; fin_cases a <;> rfl

theorem cAdicSet_def :
    cAdicSet = ({cassaigneSub1, cassaigneSub2} : Set (Fin 3 → List (Fin 3))) := rfl

@[simp, grind =] theorem cassaigneSub1_zero : cassaigneSub1 0 = [0] := rfl
@[simp, grind =] theorem cassaigneSub1_one : cassaigneSub1 1 = [0, 2] := rfl
@[simp, grind =] theorem cassaigneSub1_two : cassaigneSub1 2 = [1] := rfl
@[simp, grind =] theorem cassaigneSub2_zero : cassaigneSub2 0 = [1] := rfl
@[simp, grind =] theorem cassaigneSub2_one : cassaigneSub2 1 = [0, 2] := rfl
@[simp, grind =] theorem cassaigneSub2_two : cassaigneSub2 2 = [2] := rfl
@[simp, grind =] theorem mem_cAdicSet_iff {σ : Fin 3 → List (Fin 3)} :
    σ ∈ cAdicSet ↔ σ = cassaigneSub1 ∨ σ = cassaigneSub2 := Iff.rfl

/-- `cassaigneSub1` belongs to `cAdicSet`. -/
theorem cassaigneSub1_mem_cAdicSet : cassaigneSub1 ∈ cAdicSet := Or.inl rfl
/-- `cassaigneSub2` belongs to `cAdicSet`. -/
theorem cassaigneSub2_mem_cAdicSet : cassaigneSub2 ∈ cAdicSet := Or.inr rfl
/-- `cassaigneSub1` is non-erasing. -/
theorem cassaigneSub1_ne_nil (a : Fin 3) : cassaigneSub1 a ≠ [] := by fin_cases a <;> simp
/-- `cassaigneSub2` is non-erasing. -/
theorem cassaigneSub2_ne_nil (a : Fin 3) : cassaigneSub2 a ≠ [] := by fin_cases a <;> simp

/-- Every substitution in `cAdicSet` is non-erasing. -/
theorem ne_nil_of_mem_cAdicSet {σ : Fin 3 → List (Fin 3)} (hσ : σ ∈ cAdicSet) (a : Fin 3) :
    σ a ≠ [] :=
  hσ.elim (fun h ↦ h ▸ cassaigneSub1_ne_nil a) (fun h ↦ h ▸ cassaigneSub2_ne_nil a)

/-- Every finite composition of substitutions from `cAdicSet` is non-erasing on nonempty words. -/
theorem evalSubList_ne_nil_of_forall_mem_cAdicSet {p : List (Fin 3 → List (Fin 3))}
    (hp : ∀ σ ∈ p, σ ∈ cAdicSet) {u : List (Fin 3)} (hu : u ≠ []) : evalSubList p u ≠ [] := by
  induction p with
  | nil => simpa using hu
  | cons σ tl ih =>
    intro heq; rw [evalSubList_cons] at heq
    have hlen := length_le_length_evalSub_of_ne_nil
      (ne_nil_of_mem_cAdicSet (hp σ List.mem_cons_self)) (evalSubList tl u)
    rw [heq, List.length_nil] at hlen
    exact ih (fun τ hτ ↦ hp τ (List.mem_cons_of_mem σ hτ))
      (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))

/-- Every finite composition of substitutions from `cAdicSet` preserves non-decreasing length. -/
theorem length_le_evalSubList_of_forall_mem_cAdicSet {p : List (Fin 3 → List (Fin 3))}
    (hp : ∀ σ ∈ p, σ ∈ cAdicSet) (u : List (Fin 3)) : u.length ≤ (evalSubList p u).length := by
  induction p with
  | nil => simp
  | cons σ tl ih =>
    rw [evalSubList_cons]
    exact (ih fun τ hτ ↦ hp τ (List.mem_cons_of_mem σ hτ)).trans
      (length_le_length_evalSub_of_ne_nil (ne_nil_of_mem_cAdicSet (hp σ List.mem_cons_self)) _)

/-- Applying `cassaigneSub1` twice equals the Arnoux–Rauzy substitution `arSub 0`. -/
theorem evalSub_cassaigneSub1_twice (u : List (Fin 3)) :
    evalSub cassaigneSub1 (evalSub cassaigneSub1 u) = evalSub (arSub 0) u := by
  induction u with
  | nil => simp
  | cons a tl ih =>
    rw [evalSub_cons, evalSub_append, ih, evalSub_cons]; congr 1; fin_cases a <;> simp [evalSub_def]

/-- Applying `cassaigneSub2` twice equals the twin Arnoux–Rauzy substitution `arTwinSub 2`. -/
theorem evalSub_cassaigneSub2_twice (u : List (Fin 3)) :
    evalSub cassaigneSub2 (evalSub cassaigneSub2 u) = evalSub (arTwinSub 2) u := by
  induction u with
  | nil => simp
  | cons a tl ih =>
    rw [evalSub_cons, evalSub_append, ih, evalSub_cons]; congr 1; fin_cases a <;> simp [evalSub_def]

/-- Explicit integer inverse of `incidenceMatrix cassaigneSub1`. -/
def cSub1Inv : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun r c ↦ match r, c with
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1
  | 2, 0 => -1 | 2, 1 => 1 | 2, 2 => 0

/-- Explicit integer inverse of `incidenceMatrix cassaigneSub2`. -/
def cSub2Inv : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun r c ↦ match r, c with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => -1 | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

theorem cSub1Inv_def : cSub1Inv = Matrix.of (fun r c : Fin 3 ↦ match r, c with
    | 0, 0 => (1 : ℤ) | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => -1 | 2, 1 => 1 | 2, 2 => 0) := rfl

theorem cSub2Inv_def : cSub2Inv = Matrix.of (fun r c : Fin 3 ↦ match r, c with
    | 0, 0 => (0 : ℤ) | 0, 1 => 1 | 0, 2 => -1 | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1) := rfl

/-- Right-inverse identity `M_{c₁} * cSub1Inv = 1`. -/
theorem incidenceMatrix_cassaigneSub1_mul_inv : incidenceMatrix cassaigneSub1 * cSub1Inv = 1 := by
  ext r c; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases c <;> simp [cSub1Inv]

/-- Left-inverse identity `cSub1Inv * M_{c₁} = 1`. -/
theorem inv_mul_incidenceMatrix_cassaigneSub1 : cSub1Inv * incidenceMatrix cassaigneSub1 = 1 := by
  ext r c; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases c <;> simp [cSub1Inv]

/-- Right-inverse identity `M_{c₂} * cSub2Inv = 1`. -/
theorem incidenceMatrix_cassaigneSub2_mul_inv : incidenceMatrix cassaigneSub2 * cSub2Inv = 1 := by
  ext r c; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases c <;> simp [cSub2Inv]

/-- Left-inverse identity `cSub2Inv * M_{c₂} = 1`. -/
theorem inv_mul_incidenceMatrix_cassaigneSub2 : cSub2Inv * incidenceMatrix cassaigneSub2 = 1 := by
  ext r c; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases c <;> simp [cSub2Inv]

/-- For every finite sequence `p` of Cassaigne substitutions, `incidenceMatrixList p` is
invertible over `ℤ`. -/
theorem exists_mul_eq_one_of_forall_mem_cAdicSet {p : List (Fin 3 → List (Fin 3))}
    (hp : ∀ σ ∈ p, σ ∈ cAdicSet) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℤ,
      incidenceMatrixList p * M = 1 ∧ M * incidenceMatrixList p = 1 := by
  induction p with
  | nil => exact ⟨1, mul_one 1, one_mul 1⟩
  | cons σ tl ih =>
    obtain ⟨M_tl, hR, hL⟩ := ih fun τ hτ ↦ hp τ (List.mem_cons_of_mem σ hτ)
    rcases hp σ List.mem_cons_self with rfl | rfl
    · exact ⟨cSub1Inv * M_tl,
        by rw [incidenceMatrixList_cons, mul_assoc, ← mul_assoc (incidenceMatrix cassaigneSub1),
          incidenceMatrix_cassaigneSub1_mul_inv, one_mul, hR],
        by rw [incidenceMatrixList_cons, mul_assoc, ← mul_assoc M_tl, hL, one_mul,
          inv_mul_incidenceMatrix_cassaigneSub1]⟩
    · exact ⟨cSub2Inv * M_tl,
        by rw [incidenceMatrixList_cons, mul_assoc, ← mul_assoc (incidenceMatrix cassaigneSub2),
          incidenceMatrix_cassaigneSub2_mul_inv, one_mul, hR],
        by rw [incidenceMatrixList_cons, mul_assoc, ← mul_assoc M_tl, hL, one_mul,
          inv_mul_incidenceMatrix_cassaigneSub2]⟩

end CassaigneSubstitutions

/-! ### 2. Primitive C-adic Directive Sequences and C-adic Words -/

section CAdicDirectiveSequences

/-- A C-adic directive sequence `s : ℕ → (Fin 3 → List (Fin 3))` is a sequence in `cAdicSet`
such that every starting index `m` admits a finite slice `infSlice s m (n - m)` (`n > m`) whose
incidence matrix is strictly positive in every entry. -/
def IsCAdicDirectiveSeq (s : ℕ → (Fin 3 → List (Fin 3))) : Prop :=
  (∀ n : ℕ, s n ∈ cAdicSet) ∧
  ∀ m : ℕ, ∃ n > m, ∀ i j : Fin 3, 0 < incidenceMatrixList (List.infSlice s m (n - m)) i j

theorem isCAdicDirectiveSeq_def (s : ℕ → (Fin 3 → List (Fin 3))) :
    IsCAdicDirectiveSeq s = ((∀ n : ℕ, s n ∈ cAdicSet) ∧
      ∀ m : ℕ, ∃ n > m, ∀ i j : Fin 3,
        0 < incidenceMatrixList (List.infSlice s m (n - m)) i j) := rfl

@[simp, grind =]
theorem isCAdicDirectiveSeq_iff {s : ℕ → (Fin 3 → List (Fin 3))} :
    IsCAdicDirectiveSeq s ↔ (∀ n : ℕ, s n ∈ cAdicSet) ∧
      ∀ m : ℕ, ∃ n > m, ∀ i j : Fin 3,
        0 < incidenceMatrixList (List.infSlice s m (n - m)) i j := Iff.rfl

/-- Five-step strictly positive Cassaigne substitution block `[c₁, c₂, c₁, c₂, c₁]`. -/
def posCAdicBlock : List (Fin 3 → List (Fin 3)) :=
  [cassaigneSub1, cassaigneSub2, cassaigneSub1, cassaigneSub2, cassaigneSub1]

theorem posCAdicBlock_def : posCAdicBlock =
    [cassaigneSub1, cassaigneSub2, cassaigneSub1, cassaigneSub2, cassaigneSub1] := rfl
@[simp, grind =] theorem length_posCAdicBlock : posCAdicBlock.length = 5 := rfl

/-- Every substitution occurring in `posCAdicBlock` belongs to `cAdicSet`. -/
theorem mem_cAdicSet_of_mem_posCAdicBlock {σ : Fin 3 → List (Fin 3)} (h : σ ∈ posCAdicBlock) :
    σ ∈ cAdicSet := by
  simp only [posCAdicBlock, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

@[simp] theorem evalSubList_posCAdicBlock_zero : evalSubList posCAdicBlock [0] = [0, 2, 1] := by
  simp [posCAdicBlock, evalSub_def]
@[simp] theorem evalSubList_posCAdicBlock_one :
    evalSubList posCAdicBlock [1] = [0, 2, 1, 0, 1] := by simp [posCAdicBlock, evalSub_def]
@[simp] theorem evalSubList_posCAdicBlock_two :
    evalSubList posCAdicBlock [2] = [0, 2, 0, 1] := by simp [posCAdicBlock, evalSub_def]

/-- Entry `(i, j)` of `incidenceMatrixList p` equals the count of `j` in `evalSubList p [i]`. -/
theorem incidenceMatrixList_singleton_entry (p : List (Fin 3 → List (Fin 3))) (i j : Fin 3) :
    incidenceMatrixList p i j = ((evalSubList p [i]).count j : ℤ) := by
  have hab := congrFun (abelianize_evalSubList p [i]) j
  rw [abelianize_apply] at hab; rw [hab, abelianize_singleton]
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- Every entry of `incidenceMatrixList posCAdicBlock` lies in `{1, 2}`. -/
theorem incidenceMatrixList_posCAdicBlock_bounds (i j : Fin 3) :
    1 ≤ incidenceMatrixList posCAdicBlock i j ∧ incidenceMatrixList posCAdicBlock i j ≤ 2 := by
  rw [incidenceMatrixList_singleton_entry]; fin_cases i <;> fin_cases j <;> simp

private lemma evalSubList_replicate_c2_two (k : ℕ) :
    evalSubList (List.replicate k cassaigneSub2) [2] = [2] := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih, evalSub_def]

private lemma evalSubList_replicate_c2_one (k : ℕ) :
    ∃ b : Fin 3, (b = 0 ∨ b = 1) ∧ ∃ t : List (Fin 3), (∀ x ∈ t, x = 2) ∧
      evalSubList (List.replicate k cassaigneSub2) [1] = b :: t := by
  induction k with
  | zero => exact ⟨1, Or.inr rfl, [], fun _ hx ↦ by simp at hx, by simp⟩
  | succ k ih =>
    rcases ih with ⟨b, hb, t, ht, heq⟩
    rw [List.replicate_succ, evalSubList_cons, heq, evalSub_cons]
    have htail : ∀ x ∈ evalSub cassaigneSub2 t, x = 2 := fun x hx ↦ by
      rw [evalSub_def, List.mem_flatMap] at hx; rcases hx with ⟨y, hy, hxy⟩
      rw [ht y hy, cassaigneSub2_two, List.mem_singleton] at hxy; exact hxy
    rcases hb with rfl | rfl
    · exact ⟨1, Or.inr rfl, evalSub cassaigneSub2 t, htail, by simp⟩
    · exact ⟨0, Or.inl rfl, 2 :: evalSub cassaigneSub2 t, fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'; exacts [rfl, htail x hx'], by simp⟩

private lemma not_both_zero_one_mem_replicate_c2_one (k : ℕ) :
    ¬ (0 ∈ evalSubList (List.replicate k cassaigneSub2) [1] ∧
       1 ∈ evalSubList (List.replicate k cassaigneSub2) [1]) := by
  rintro ⟨h0, h1⟩; obtain ⟨b, _, t, ht, heq⟩ := evalSubList_replicate_c2_one k; rw [heq] at h0 h1
  rcases List.mem_cons.mp h0 with rfl | h0t
  · rcases List.mem_cons.mp h1 with hb1 | h1t
    · exact absurd hb1 (by decide)
    · exact absurd (ht 1 h1t) (by decide)
  · exact absurd (ht 0 h0t) (by decide)

private lemma replicate_c2_of_not_mem_c1 {p : List (Fin 3 → List (Fin 3))}
    (hp : ∀ σ ∈ p, σ ∈ cAdicSet) (hc1 : cassaigneSub1 ∉ p) :
    p = List.replicate p.length cassaigneSub2 := by
  induction p with
  | nil => rfl
  | cons σ tl ih =>
    have hσ : σ = cassaigneSub2 :=
      (hp σ List.mem_cons_self).elim (fun h ↦ absurd (h ▸ List.mem_cons_self) hc1) id
    rw [hσ, List.length_cons, List.replicate_succ]; congr 1
    exact ih (fun τ hτ ↦ hp τ (List.mem_cons_of_mem σ hτ))
      (fun hm ↦ hc1 (List.mem_cons_of_mem σ hm))

private lemma two_le_count_c1_of_pos {q : List (Fin 3 → List (Fin 3))}
    (hq : ∀ σ ∈ q, σ ∈ cAdicSet) (hpos : ∀ i j : Fin 3, 0 < incidenceMatrixList q i j) :
    ∃ q₁ q₂ : List (Fin 3 → List (Fin 3)), q = q₁ ++ cassaigneSub1 :: q₂ ∧ cassaigneSub1 ∈ q₂ := by
  have hmem0 : 0 ∈ evalSubList q [2] := List.count_pos_iff.mp
    (by have := hpos 2 0; rw [incidenceMatrixList_singleton_entry] at this; omega)
  have hmem1 : 1 ∈ evalSubList q [2] := List.count_pos_iff.mp
    (by have := hpos 2 1; rw [incidenceMatrixList_singleton_entry] at this; omega)
  have hc1_mem : cassaigneSub1 ∈ q := by
    by_contra hnot; rw [replicate_c2_of_not_mem_c1 hq hnot, evalSubList_replicate_c2_two] at hmem0
    simp at hmem0
  obtain ⟨q₁, q₂, hq_eq⟩ := List.append_of_mem hc1_mem
  have hmem_rest : cassaigneSub1 ∈ q₁ ∨ cassaigneSub1 ∈ q₂ := by
    by_contra hnone; push Not at hnone
    have hq₁ := replicate_c2_of_not_mem_c1 (fun τ hτ ↦ hq τ (by rw [hq_eq]; simp [hτ])) hnone.1
    have hq₂ := replicate_c2_of_not_mem_c1 (fun τ hτ ↦ hq τ (by rw [hq_eq]; simp [hτ])) hnone.2
    rw [show q = q₁ ++ ([cassaigneSub1] ++ q₂) from by rw [hq_eq]; rfl, ← List.append_assoc,
      evalSubList_append, evalSubList_append, hq₂, evalSubList_replicate_c2_two, evalSubList_cons,
      evalSubList_nil, evalSub_singleton, cassaigneSub1_two, hq₁] at hmem0 hmem1
    exact not_both_zero_one_mem_replicate_c2_one q₁.length ⟨hmem0, hmem1⟩
  rcases hmem_rest with hq₁_mem | hq₂_mem
  · obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hq₁_mem
    exact ⟨r₁, r₂ ++ cassaigneSub1 :: q₂, by rw [hq_eq]; simp [List.append_assoc], by simp⟩
  · exact ⟨q₁, q₂, hq_eq, hq₂_mem⟩

private lemma head_evalSub_c1_in01 {w : List (Fin 3)} (hw : w ≠ []) :
    ∃ h t, evalSub cassaigneSub1 w = h :: t ∧ (h = 0 ∨ h = 1) := by
  rcases w with _ | ⟨a, tl⟩
  · exact absurd rfl hw
  · fin_cases a
    · exact ⟨0, evalSub cassaigneSub1 tl, by simp, Or.inl rfl⟩
    · exact ⟨0, 2 :: evalSub cassaigneSub1 tl, by simp, Or.inl rfl⟩
    · exact ⟨1, evalSub cassaigneSub1 tl, by simp, Or.inr rfl⟩

private lemma head_evalSubList_in01_of_mem_c1 {r : List (Fin 3 → List (Fin 3))}
    (hr : ∀ σ ∈ r, σ ∈ cAdicSet) (hc1 : cassaigneSub1 ∈ r) {w : List (Fin 3)} (hw : w ≠ []) :
    ∃ h t, evalSubList r w = h :: t ∧ (h = 0 ∨ h = 1) := by
  induction r with
  | nil => exact absurd hc1 List.not_mem_nil
  | cons σ tl ih =>
    have htl := fun τ hτ ↦ hr τ (List.mem_cons_of_mem σ hτ)
    rw [evalSubList_cons]; rcases hr σ List.mem_cons_self with rfl | rfl
    · exact head_evalSub_c1_in01 (evalSubList_ne_nil_of_forall_mem_cAdicSet htl hw)
    · have hmem : cassaigneSub1 ∈ tl := by
        rcases List.mem_cons.mp hc1 with h | h
        · exfalso; have h0 := congrFun h 0; simp at h0
        · exact h
      rcases ih htl hmem with ⟨h, t, heq, rfl | rfl⟩
      · exact ⟨1, evalSub cassaigneSub2 t, by simp [heq], Or.inr rfl⟩
      · exact ⟨0, 2 :: evalSub cassaigneSub2 t, by simp [heq], Or.inl rfl⟩

private lemma shared_head_and_length_of_pos {q : List (Fin 3 → List (Fin 3))}
    (hq : ∀ σ ∈ q, σ ∈ cAdicSet) (hpos : ∀ i j : Fin 3, 0 < incidenceMatrixList q i j) :
    (∃ h : Fin 3, ∀ a : Fin 3, ∃ t : List (Fin 3), evalSubList q [a] = h :: t) ∧
    ∀ a : Fin 3, 3 ≤ (evalSubList q [a]).length := by
  obtain ⟨q₁, q₂, hq_eq, hc1_q₂⟩ := two_le_count_c1_of_pos hq hpos
  have hq₁ : ∀ σ ∈ q₁, σ ∈ cAdicSet := fun τ hτ ↦ hq τ (by rw [hq_eq]; simp [hτ])
  have hq₂ : ∀ σ ∈ q₂, σ ∈ cAdicSet := fun τ hτ ↦ hq τ (by rw [hq_eq]; simp [hτ])
  rcases List.exists_cons_of_ne_nil
      (evalSubList_ne_nil_of_forall_mem_cAdicSet hq₁ (u := [0]) (by simp)) with ⟨h₀, t₀, hp0⟩
  refine ⟨⟨h₀, fun a ↦ ?_⟩, fun a ↦ ?_⟩
  · rcases head_evalSubList_in01_of_mem_c1 hq₂ hc1_q₂ (by simp : ([a] : List (Fin 3)) ≠ [])
      with ⟨h₁, t_mid, hmid, h01⟩
    obtain ⟨t₁, ht₁⟩ : ∃ t₁, evalSub cassaigneSub1 (evalSubList q₂ [a]) = 0 :: t₁ := by
      rcases h01 with rfl | rfl
      · exact ⟨evalSub cassaigneSub1 t_mid, by simp [hmid]⟩
      · exact ⟨2 :: evalSub cassaigneSub1 t_mid, by simp [hmid]⟩
    rw [show q = q₁ ++ ([cassaigneSub1] ++ q₂) from by rw [hq_eq]; rfl, ← List.append_assoc,
      evalSubList_append, evalSubList_append, evalSubList_cons, evalSubList_nil, ht₁,
      ← List.singleton_append, evalSubList_word_append, hp0]
    exact ⟨t₀ ++ evalSubList q₁ t₁, by simp⟩
  · have hlen := sum_abelianize_eq_length (evalSubList q [a])
    have h1 : ∀ j : Fin 3, (1 : ℤ) ≤ abelianize (evalSubList q [a]) j := fun j ↦ by
      rw [abelianize_apply, ← incidenceMatrixList_singleton_entry]; exact hpos a j
    have hsum3 : (3 : ℤ) ≤ ∑ j : Fin 3, abelianize (evalSubList q [a]) j := by
      rw [Fin.sum_univ_three]; linarith [h1 0, h1 1, h1 2]
    omega

private lemma isPrefix_getElem_cadic {l₁ l₂ : List (Fin 3)} (h : l₁ <+: l₂) {k : ℕ}
    (hk : k < l₁.length) : l₁[k] = l₂[k]'(Nat.lt_of_lt_of_le hk h.length_le) := by
  rcases h with ⟨t, rfl⟩; exact (List.getElem_append_left hk).symm

private lemma evalSubList_infPrefix_isPrefix_of_pos_slice
    {s : ℕ → (Fin 3 → List (Fin 3))} (hs : ∀ n, s n ∈ cAdicSet)
    {m₁ m₂ n : ℕ} (hm : m₁ < m₂) (hn : m₂ ≤ n) {h : Fin 3}
    (hh : ∀ a : Fin 3, ∃ t : List (Fin 3),
      evalSubList (List.infSlice s m₁ (m₂ - m₁)) [a] = h :: t) (a : Fin 3) :
    evalSubList (List.infPrefix s m₁) [h] <+: evalSubList (List.infPrefix s n) [a] := by
  have hslice_mem : ∀ σ ∈ List.infSlice s m₂ (n - m₂), σ ∈ cAdicSet := fun σ hσ ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_infSlice.mp hσ; exact hs _
  rcases List.exists_cons_of_ne_nil
      (evalSubList_ne_nil_of_forall_mem_cAdicSet hslice_mem (u := [a]) (by simp)) with ⟨b, _, hbu⟩
  obtain ⟨t_b, htb⟩ := hh b; have hcons : h :: t_b = [h] ++ t_b := rfl
  conv_rhs => rw [show n = m₁ + (m₂ - m₁) + (n - m₂) from by omega, List.infPrefix_add,
    List.infPrefix_add, show m₁ + (m₂ - m₁) = m₂ from Nat.add_sub_of_le hm.le,
    evalSubList_append, evalSubList_append, hbu, ← List.singleton_append,
    evalSubList_word_append, htb, hcons, List.append_assoc, evalSubList_word_append]
  exact List.prefix_append _ _

/-- For every C-adic directive sequence `s`, there exists a unique standard C-adic infinite word
`w₀ : ℕ → Fin 3` such that `evalSubList (List.infPrefix s n) [a]` converges to `w₀` for every
starting letter `a : Fin 3`. -/
theorem existsUnique_standardCAdicWord_of_isCAdicDirectiveSeq
    {s : ℕ → (Fin 3 → List (Fin 3))} (hs : IsCAdicDirectiveSeq s) :
    ∃! w₀ : ℕ → Fin 3,
      ∀ a : Fin 3, TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w₀ := by
  classical
  let step : ℕ → ℕ := fun m ↦ Nat.find (hs.2 m)
  have hstep_gt : ∀ m : ℕ, m < step m := fun m ↦ (Nat.find_spec (hs.2 m)).1
  have hstep_pos : ∀ (m : ℕ) (i j : Fin 3),
      0 < incidenceMatrixList (List.infSlice s m (step m - m)) i j :=
    fun m ↦ (Nat.find_spec (hs.2 m)).2
  let m : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ step prev)
  have hm_lt : ∀ k : ℕ, m k < m (k + 1) := fun k ↦ hstep_gt (m k)
  have hpos_info : ∀ k : ℕ,
      (∃ h : Fin 3, ∀ a : Fin 3, ∃ t : List (Fin 3),
        evalSubList (List.infSlice s (m k) (m (k + 1) - m k)) [a] = h :: t) ∧
      ∀ a : Fin 3, 3 ≤ (evalSubList (List.infSlice s (m k) (m (k + 1) - m k)) [a]).length :=
    fun k ↦ shared_head_and_length_of_pos
      (fun σ hσ ↦ by obtain ⟨_, _, rfl⟩ := List.mem_infSlice.mp hσ; exact hs.1 _) (hstep_pos (m k))
  let h : ℕ → Fin 3 := fun k ↦ Classical.choose (hpos_info k).1
  have hh_spec : ∀ k (a : Fin 3), ∃ t : List (Fin 3),
      evalSubList (List.infSlice s (m k) (m (k + 1) - m k)) [a] = h k :: t :=
    fun k ↦ Classical.choose_spec (hpos_info k).1
  let P : ℕ → List (Fin 3) := fun k ↦ evalSubList (List.infPrefix s (m k)) [h k]
  have hpref_all : ∀ k n : ℕ, m (k + 1) ≤ n → ∀ a : Fin 3,
      P k <+: evalSubList (List.infPrefix s n) [a] := fun k n hn a ↦
    evalSubList_infPrefix_isPrefix_of_pos_slice hs.1 (hm_lt k) hn (hh_spec k) a
  have hP_chain : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → P k₁ <+: P k₂ := fun {k₁ k₂} hle ↦ by
    induction k₂, hle using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ k₂ _ ih => exact ih.trans (hpref_all k₂ (m (k₂ + 1)) le_rfl (h (k₂ + 1)))
  have hP_len_step : ∀ k : ℕ, (P k).length + 2 ≤ (P (k + 1)).length := fun k ↦ by
    obtain ⟨t, ht⟩ := hh_spec k (h (k + 1))
    have ht_len : 2 ≤ t.length := by
      have h3 := (hpos_info k).2 (h (k + 1)); rw [ht, List.length_cons] at h3; omega
    have hlen_t := length_le_evalSubList_of_forall_mem_cAdicSet (p := List.infPrefix s (m k))
      (fun σ hσ ↦ by obtain ⟨_, _, rfl⟩ := List.mem_infPrefix.mp hσ; exact hs.1 _) t
    dsimp only [P]; conv_rhs => rw [(Nat.add_sub_of_le (hm_lt k).le).symm, List.infPrefix_add,
      evalSubList_append, ht, ← List.singleton_append, evalSubList_word_append]
    rw [List.length_append]; omega
  have hP_len_ge : ∀ k : ℕ, 2 * k < (P k).length := fun k ↦ by
    induction k with | zero => simp [P, m] | succ k ih => have := hP_len_step k; omega
  let w₀ : ℕ → Fin 3 := fun i ↦ (P (i + 1))[i]'(by have := hP_len_ge (i + 1); omega)
  have hw₀_pref : ∀ k : ℕ, List.infPrefix w₀ (P k).length = P k := fun k ↦ by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_; rw [List.getElem_infPrefix]
    rcases le_total k (i + 1) with hle | hle
    · exact (isPrefix_getElem_cadic (hP_chain hle) hi₂).symm
    · exact isPrefix_getElem_cadic (hP_chain hle) (by have := hP_len_ge (i + 1); omega)
  have htend_a : ∀ a : Fin 3,
      TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w₀ := fun a ↦
    tendstoFiniteWords_of_forall_infPrefix_isPrefix fun k ↦
      (Filter.eventually_ge_atTop (m (k + 1))).mono fun n hn ↦ by
        have hk_pref : List.infPrefix w₀ k <+: P k := by
          rw [← hw₀_pref k]; exact List.infPrefix_prefix_of_le (by have := hP_len_ge k; omega)
        exact hk_pref.trans (hpref_all k n hn a)
  exact ⟨w₀, htend_a, fun w' hw' ↦ (hw' 0).unique (htend_a 0)⟩

/-- The standard C-adic right-infinite word directed by `s : ℕ → (Fin 3 → List (Fin 3))`. -/
noncomputable def standardCAdicWordOfDirective
    (s : ℕ → (Fin 3 → List (Fin 3))) : ℕ → Fin 3 := by
  classical
  exact if h : ∃ w₀ : ℕ → Fin 3,
      ∀ a : Fin 3, TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w₀
    then Classical.choose h else fun _ ↦ 0

/-- For any C-adic directive sequence `s`, `evalSubList (List.infPrefix s n) [a]` converges to
`standardCAdicWordOfDirective s` for every letter `a : Fin 3`. -/
theorem tendstoFiniteWords_standardCAdicWordOfDirective
    {s : ℕ → (Fin 3 → List (Fin 3))} (hs : IsCAdicDirectiveSeq s) (a : Fin 3) :
    TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a])
      (standardCAdicWordOfDirective s) := by
  classical
  obtain ⟨w₀, hw₀, _⟩ := existsUnique_standardCAdicWord_of_isCAdicDirectiveSeq hs
  have hex : ∃ w : ℕ → Fin 3,
      ∀ b : Fin 3, TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [b]) w := ⟨w₀, hw₀⟩
  unfold standardCAdicWordOfDirective; simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex a

/-- Uniqueness characterization of `standardCAdicWordOfDirective s`. -/
theorem eq_standardCAdicWordOfDirective_of_tendstoFiniteWords
    {s : ℕ → (Fin 3 → List (Fin 3))} (hs : IsCAdicDirectiveSeq s) {a : Fin 3} {w : ℕ → Fin 3}
    (hw : TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w) :
    w = standardCAdicWordOfDirective s :=
  hw.unique (tendstoFiniteWords_standardCAdicWordOfDirective hs a)

/-- A right-infinite word `w₀ : ℕ → Fin 3` is a standard C-adic word if it is the limit word of
some C-adic directive sequence `s`. -/
def IsStandardCAdicWord (w₀ : ℕ → Fin 3) : Prop :=
  ∃ s : ℕ → (Fin 3 → List (Fin 3)), IsCAdicDirectiveSeq s ∧
    ∀ a : Fin 3, TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w₀

theorem isStandardCAdicWord_def (w₀ : ℕ → Fin 3) : IsStandardCAdicWord w₀ =
    ∃ s : ℕ → (Fin 3 → List (Fin 3)), IsCAdicDirectiveSeq s ∧
      ∀ a : Fin 3, TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w₀ := rfl

@[simp, grind =]
theorem isStandardCAdicWord_iff {w₀ : ℕ → Fin 3} : IsStandardCAdicWord w₀ ↔
    ∃ s : ℕ → (Fin 3 → List (Fin 3)), IsCAdicDirectiveSeq s ∧
      ∀ a : Fin 3, TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w₀ := Iff.rfl

/-- Every C-adic directive sequence `s` generates a standard C-adic word
`standardCAdicWordOfDirective s`. -/
theorem isStandardCAdicWord_standardCAdicWordOfDirective
    {s : ℕ → (Fin 3 → List (Fin 3))} (hs : IsCAdicDirectiveSeq s) :
    IsStandardCAdicWord (standardCAdicWordOfDirective s) :=
  ⟨s, hs, tendstoFiniteWords_standardCAdicWordOfDirective hs⟩

/-- A right-infinite word `w : ℕ → Fin 3` is a C-adic word if it has the same set of finite
factors as some standard C-adic word `w₀`. -/
def IsCAdicWord (w : ℕ → Fin 3) : Prop :=
  ∃ w₀ : ℕ → Fin 3, IsStandardCAdicWord w₀ ∧
    InfiniteWord.oneSidedWordFactors w = InfiniteWord.oneSidedWordFactors w₀

theorem isCAdicWord_def (w : ℕ → Fin 3) : IsCAdicWord w =
    ∃ w₀ : ℕ → Fin 3, IsStandardCAdicWord w₀ ∧
      InfiniteWord.oneSidedWordFactors w = InfiniteWord.oneSidedWordFactors w₀ := rfl

@[simp, grind =]
theorem isCAdicWord_iff {w : ℕ → Fin 3} : IsCAdicWord w ↔
    ∃ w₀ : ℕ → Fin 3, IsStandardCAdicWord w₀ ∧
      InfiniteWord.oneSidedWordFactors w = InfiniteWord.oneSidedWordFactors w₀ := Iff.rfl

/-- Every standard C-adic word is a C-adic word. -/
theorem IsStandardCAdicWord.isCAdicWord {w₀ : ℕ → Fin 3} (hw₀ : IsStandardCAdicWord w₀) :
    IsCAdicWord w₀ := ⟨w₀, hw₀, rfl⟩

/-- Periodic C-adic directive sequence repeating the 5-step positive block `posCAdicBlock`. -/
def periodicCAdicDirective (n : ℕ) : Fin 3 → List (Fin 3) :=
  posCAdicBlock[n % 5]'(Nat.mod_lt n (by decide))

theorem periodicCAdicDirective_def (n : ℕ) :
    periodicCAdicDirective n = posCAdicBlock[n % 5]'(Nat.mod_lt n (by decide)) := rfl

private lemma infSlice_periodicCAdicDirective_five_mul (k : ℕ) :
    List.infSlice periodicCAdicDirective (5 * k) 5 = posCAdicBlock := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  rw [List.length_infSlice] at hj₁; rw [List.getElem_infSlice, periodicCAdicDirective_def]
  simp [show (5 * k + j) % 5 = j from by omega]

/-- Any sequence in `cAdicSet` containing `posCAdicBlock` starting at arbitrarily large indices is
a valid C-adic directive sequence. -/
theorem isCAdicDirectiveSeq_of_infinitely_many_posCAdicBlock
    {s : ℕ → (Fin 3 → List (Fin 3))} (hs_mem : ∀ n : ℕ, s n ∈ cAdicSet)
    (hs_pos : ∀ m : ℕ, ∃ k ≥ m, List.infSlice s k 5 = posCAdicBlock) :
    IsCAdicDirectiveSeq s := by
  refine ⟨hs_mem, fun m ↦ ?_⟩; obtain ⟨k, hkm, hk_eq⟩ := hs_pos m
  refine ⟨k + 5, by omega, fun i j ↦ ?_⟩
  rw [show k + 5 - m = (k - m) + 5 from by omega, List.infSlice_add,
    show m + (k - m) = k from by omega, hk_eq, incidenceMatrixList_append, Matrix.mul_apply]
  have hmem_pref : ∀ σ ∈ List.infSlice s m (k - m), σ ∈ cAdicSet := fun σ hσ ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_infSlice.mp hσ; exact hs_mem _
  have hrow_nonneg : ∀ r c : Fin 3,
      0 ≤ incidenceMatrixList (List.infSlice s m (k - m)) r c := fun r c ↦ by
    rw [incidenceMatrixList_singleton_entry]; exact Int.natCast_nonneg _
  have hr₀ : ∃ r₀ : Fin 3, 0 < incidenceMatrixList (List.infSlice s m (k - m)) r₀ j := by
    by_contra hzero; push Not at hzero
    have hcol : ∀ r : Fin 3, incidenceMatrixList (List.infSlice s m (k - m)) r j = 0 := fun r ↦
      le_antisymm (hzero r) (hrow_nonneg r j)
    obtain ⟨M_inv, _, hL⟩ := exists_mul_eq_one_of_forall_mem_cAdicSet hmem_pref
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M j j) hL
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp_rw [hcol, mul_zero, Finset.sum_const_zero] at h1; omega
  obtain ⟨r₀, hr₀_pos⟩ := hr₀
  exact lt_of_lt_of_le
    (mul_pos (by linarith [(incidenceMatrixList_posCAdicBlock_bounds i r₀).1]) hr₀_pos)
    (Finset.single_le_sum (fun r _ ↦ mul_nonneg
      (by linarith [(incidenceMatrixList_posCAdicBlock_bounds i r).1]) (hrow_nonneg r j))
      (Finset.mem_univ r₀))

/-- `periodicCAdicDirective` is a valid C-adic directive sequence. -/
theorem isCAdicDirectiveSeq_periodicCAdicDirective : IsCAdicDirectiveSeq periodicCAdicDirective :=
  isCAdicDirectiveSeq_of_infinitely_many_posCAdicBlock
    (fun n ↦ mem_cAdicSet_of_mem_posCAdicBlock (List.getElem_mem (Nat.mod_lt n (by decide))))
    fun m ↦ ⟨5 * m, by omega, infSlice_periodicCAdicDirective_five_mul m⟩

/-- Non-vacuity witness: `standardCAdicWordOfDirective periodicCAdicDirective` is a C-adic word. -/
theorem isCAdicWord_periodic : IsCAdicWord (standardCAdicWordOfDirective periodicCAdicDirective) :=
  (isStandardCAdicWord_standardCAdicWordOfDirective
    isCAdicDirectiveSeq_periodicCAdicDirective).isCAdicWord

/-- Every substituted single-letter block `evalSubList (List.infPrefix s m) [a]` occurs as a finite
factor of `standardCAdicWordOfDirective s`. -/
theorem evalSubList_singleton_mem_oneSidedWordFactors_standardCAdicWordOfDirective
    {s : ℕ → (Fin 3 → List (Fin 3))} (hs : IsCAdicDirectiveSeq s) (m : ℕ) (a : Fin 3) :
    evalSubList (List.infPrefix s m) [a] ∈
      InfiniteWord.oneSidedWordFactors (standardCAdicWordOfDirective s) := by
  obtain ⟨n, hnm, hpos⟩ := hs.2 m
  have hmem0 : a ∈ evalSubList (List.infSlice s m (n - m)) [0] := List.count_pos_iff.mp
    (by have hp := hpos 0 a; rw [incidenceMatrixList_singleton_entry] at hp; omega)
  obtain ⟨u₁, u₂, hu⟩ := List.append_of_mem hmem0
  have hinfix : evalSubList (List.infPrefix s m) [a] <:+: evalSubList (List.infPrefix s n) [0] := by
    conv_rhs => rw [(Nat.add_sub_of_le hnm.le).symm, List.infPrefix_add, evalSubList_append, hu]
    exact IsInfix.evalSubList ⟨u₁, u₂, by simp⟩ (List.infPrefix s m)
  obtain ⟨k, hk⟩ := hs.2 n; obtain ⟨k₂, hk₂_gt, hk₂_pos⟩ := hs.2 k
  obtain ⟨h_k, hh_k⟩ := (shared_head_and_length_of_pos
    (fun σ hσ ↦ by obtain ⟨_, _, rfl⟩ := List.mem_infSlice.mp hσ; exact hs.1 _) hk₂_pos).1
  let pref := evalSubList (List.infPrefix s k) [h_k]
  have hw_pref : pref <+: List.infPrefix (standardCAdicWordOfDirective s) pref.length := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendstoFiniteWords_iff_forall_infPrefix_isPrefix.mp
        (tendstoFiniteWords_standardCAdicWordOfDirective hs 0)) pref.length)
    rcases hN (max N k₂) (le_max_left _ _) with ⟨r₁, hr₁⟩
    rcases evalSubList_infPrefix_isPrefix_of_pos_slice hs.1 hk₂_gt (le_max_right N k₂) hh_k 0
      with ⟨r₂, hr₂⟩
    have htake1 := congrArg (List.take pref.length) (hr₁.trans hr₂.symm)
    rw [List.take_left' (List.length_infPrefix _ _), List.take_left] at htake1; rw [htake1]
  have hinfix_k : evalSubList (List.infPrefix s n) [0] <:+: pref := by
    have hmem_h : 0 ∈ evalSubList (List.infSlice s n (k - n)) [h_k] := List.count_pos_iff.mp
      (by have hp := hk.2 h_k 0; rw [incidenceMatrixList_singleton_entry] at hp; omega)
    obtain ⟨v₁, v₂, hv⟩ := List.append_of_mem hmem_h; dsimp only [pref]
    rw [(Nat.add_sub_of_le hk.1.le).symm, List.infPrefix_add, evalSubList_append, hv]
    exact IsInfix.evalSubList ⟨v₁, v₂, by simp⟩ (List.infPrefix s n)
  exact mem_oneSidedWordFactors_of_infix (hinfix.trans (hinfix_k.trans hw_pref.isInfix))
    (infPrefix_mem_oneSidedWordFactors (standardCAdicWordOfDirective s) pref.length)

end CAdicDirectiveSequences

/-! ### 3. Full `ℤ^3` Imbalance Accessibility via Cassaigne Substitutions -/

section CAdicImbalance

/-- Buffered factor realizability: `x : Fin 3 → ℤ` is C-adic realizable if for every buffer
length `k : ℕ`, there exist a finite C-adic sequence `s` and two decompositions
`p₁ ++ u ++ q₁ = evalSubList s [0]` and `p₂ ++ v ++ q₂ = evalSubList s [0]` whose buffers and
factors all have length at least `k` and satisfy `abelianize u - abelianize v = x`. -/
def CAdicRealizable (x : Fin 3 → ℤ) : Prop :=
  ∀ k : ℕ, ∃ s : List (Fin 3 → List (Fin 3)), (∀ σ ∈ s, σ ∈ cAdicSet) ∧
    ∃ p₁ q₁ p₂ q₂ u v : List (Fin 3), k ≤ u.length ∧ k ≤ v.length ∧
      k ≤ p₁.length ∧ k ≤ q₁.length ∧ k ≤ p₂.length ∧ k ≤ q₂.length ∧
      p₁ ++ u ++ q₁ = evalSubList s [0] ∧ p₂ ++ v ++ q₂ = evalSubList s [0] ∧
      abelianize u - abelianize v = x

theorem cAdicRealizable_def (x : Fin 3 → ℤ) : CAdicRealizable x =
    (∀ k : ℕ, ∃ s : List (Fin 3 → List (Fin 3)), (∀ σ ∈ s, σ ∈ cAdicSet) ∧
      ∃ p₁ q₁ p₂ q₂ u v : List (Fin 3), k ≤ u.length ∧ k ≤ v.length ∧
        k ≤ p₁.length ∧ k ≤ q₁.length ∧ k ≤ p₂.length ∧ k ≤ q₂.length ∧
        p₁ ++ u ++ q₁ = evalSubList s [0] ∧ p₂ ++ v ++ q₂ = evalSubList s [0] ∧
        abelianize u - abelianize v = x) := rfl

/-- Negation symmetry of `CAdicRealizable`. -/
theorem cAdicRealizable_neg {x : Fin 3 → ℤ} (hx : CAdicRealizable x) : CAdicRealizable (-x) := by
  intro k; obtain ⟨s, hs, p₁, q₁, p₂, q₂, u, v, hu, hv, hp₁, hq₁, hp₂, hq₂, hW₁, hW₂, hdiff⟩ := hx k
  exact ⟨s, hs, p₂, q₂, p₁, q₁, v, u, hv, hu, hp₂, hq₂, hp₁, hq₁, hW₂, hW₁, by rw [← hdiff]; abel⟩

private lemma exists_cAdic_length_ge (n : ℕ) :
    ∃ s : List (Fin 3 → List (Fin 3)), (∀ σ ∈ s, σ ∈ cAdicSet) ∧
      n ≤ (evalSubList s [0]).length := by
  induction n with
  | zero => exact ⟨[], fun _ h ↦ by simp at h, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, hlen⟩ := ih
    refine ⟨s ++ posCAdicBlock, fun σ hσ ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hσ with h | h
      · exact hs σ h
      · exact mem_cAdicSet_of_mem_posCAdicBlock h
    · rw [evalSubList_append, evalSubList_posCAdicBlock_zero,
        show ([0, 2, 1] : List (Fin 3)) = [0] ++ [2] ++ [1] from rfl,
        evalSubList_word_append, evalSubList_word_append]
      have h1 : 1 ≤ (evalSubList s [1]).length :=
        List.length_pos_of_ne_nil (evalSubList_ne_nil_of_forall_mem_cAdicSet hs (by simp))
      simp only [List.length_append]; omega

/-- Base case: `0 : Fin 3 → ℤ` is C-adic realizable. -/
theorem cAdicRealizable_zero : CAdicRealizable 0 := by
  intro k; obtain ⟨s, hs, hlen⟩ := exists_cAdic_length_ge (3 * k); set W := evalSubList s [0]
  have hkW : k ≤ W.length := by omega
  let p := W.take k; let u := (W.drop k).take k; let q := W.drop (2 * k)
  have hsplit : p ++ u ++ q = W := by
    have hdrop2 : q = (W.drop k).drop k := by simp only [q, List.drop_drop]; congr 1; omega
    rw [List.append_assoc, hdrop2, List.take_append_drop, List.take_append_drop]
  exact ⟨s, hs, p, q, p, q, u, u,
    by rw [List.length_take_of_le (by rw [List.length_drop]; omega)],
    by rw [List.length_take_of_le (by rw [List.length_drop]; omega)],
    by rw [List.length_take_of_le hkW], by rw [List.length_drop]; omega,
    by rw [List.length_take_of_le hkW], by rw [List.length_drop]; omega,
    hsplit, hsplit, sub_self _⟩

/-- Closure of `CAdicRealizable` under any single substitution `σ ∈ cAdicSet`. -/
theorem cAdicRealizable_of_mem_cAdicSet {σ : Fin 3 → List (Fin 3)} (hσ : σ ∈ cAdicSet)
    {x : Fin 3 → ℤ} (hx : CAdicRealizable x) :
    CAdicRealizable (Matrix.vecMul x (incidenceMatrix σ)) := by
  intro k; obtain ⟨s, hs, p₁, q₁, p₂, q₂, u, v, hu, hv, hp₁, hq₁, hp₂, hq₂, hW₁, hW₂, hdiff⟩ := hx k
  have hle := length_le_length_evalSub_of_ne_nil (ne_nil_of_mem_cAdicSet hσ)
  exact ⟨σ :: s, fun τ hτ ↦ by rcases List.mem_cons.mp hτ with rfl | hτ'; exacts [hσ, hs τ hτ'],
    evalSub σ p₁, evalSub σ q₁, evalSub σ p₂, evalSub σ q₂, evalSub σ u, evalSub σ v,
    hu.trans (hle u), hv.trans (hle v), hp₁.trans (hle p₁), hq₁.trans (hle q₁),
    hp₂.trans (hle p₂), hq₂.trans (hle q₂),
    by rw [evalSubList_cons, ← hW₁, evalSub_append, evalSub_append],
    by rw [evalSubList_cons, ← hW₂, evalSub_append, evalSub_append],
    by rw [abelianize_evalSub, abelianize_evalSub, ← Matrix.sub_vecMul, hdiff]⟩

private lemma vecMul_cassaigneSub1 (x : Fin 3 → ℤ) :
    Matrix.vecMul x (incidenceMatrix cassaigneSub1) = ![x 0 + x 1, x 2, x 1] := by
  ext j; rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]; fin_cases j <;> simp

private lemma vecMul_cassaigneSub2 (x : Fin 3 → ℤ) :
    Matrix.vecMul x (incidenceMatrix cassaigneSub2) = ![x 1, x 0, x 1 + x 2] := by
  ext j; rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]; fin_cases j <;> simp

/-- Closure of `CAdicRealizable` under `g₁(x, y, z) = ![x + y, z, y]` (from `cassaigneSub1`). -/
theorem cAdicRealizable_g1 {x : Fin 3 → ℤ} (hx : CAdicRealizable x) :
    CAdicRealizable ![x 0 + x 1, x 2, x 1] :=
  vecMul_cassaigneSub1 x ▸ cAdicRealizable_of_mem_cAdicSet cassaigneSub1_mem_cAdicSet hx

/-- Closure of `CAdicRealizable` under `g₂(x, y, z) = ![y, x, y + z]` (from `cassaigneSub2`). -/
theorem cAdicRealizable_g2 {x : Fin 3 → ℤ} (hx : CAdicRealizable x) :
    CAdicRealizable ![x 1, x 0, x 1 + x 2] :=
  vecMul_cassaigneSub2 x ▸ cAdicRealizable_of_mem_cAdicSet cassaigneSub2_mem_cAdicSet hx

private lemma evalSub_arTwinSub_two_last {w : List (Fin 3)} (hw : w ≠ []) :
    ∃ t : List (Fin 3), evalSub (arTwinSub 2) w = t ++ [2] := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a tl ih =>
    by_cases htl : tl = []
    · subst htl; rw [evalSub_cons, evalSub_nil, List.append_nil]
      fin_cases a
      · exact ⟨[0], by simp⟩
      · exact ⟨[1], by simp⟩
      · exact ⟨[], by simp⟩
    · obtain ⟨t, ht⟩ := ih htl
      rw [evalSub_cons, ht, ← List.append_assoc]; exact ⟨arTwinSub 2 a ++ t, rfl⟩

private lemma shift_left_zero_unit {k : ℕ} {W p u q : List (Fin 3)}
    (hp : k + 1 ≤ p.length) (hu : k + 1 ≤ u.length) (hq : k + 1 ≤ q.length)
    (hW : p ++ u ++ q = W) (hu_head : ∃ t, u = 0 :: t) (hq_head : ∃ t, q = 0 :: t)
    {d : ℤ} (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    ∃ p' u' q' : List (Fin 3), k ≤ p'.length ∧ k ≤ u'.length ∧ k ≤ q'.length ∧
      p' ++ u' ++ q' = W ∧ abelianize u' = abelianize u + d • Pi.single 0 1 := by
  rcases hd with rfl | rfl | rfl
  · obtain ⟨tu, rfl⟩ := hu_head
    exact ⟨p ++ [0], tu, q, by simp; omega, by simp at hu; omega, by omega,
      by rw [← hW]; simp [List.append_assoc], by rw [abelianize_cons]; ext j; fin_cases j <;> simp⟩
  · exact ⟨p, u, q, by omega, by omega, by omega, hW, by simp⟩
  · obtain ⟨rq, rfl⟩ := hq_head
    exact ⟨p, u ++ [0], rq, by omega, by simp; omega, by simp at hq; omega,
      by rw [← hW]; simp [List.append_assoc],
      by rw [abelianize_append, abelianize_singleton]; ext j; fin_cases j <;> simp⟩

private lemma shift_right_two_unit {k : ℕ} {W p u q : List (Fin 3)}
    (hp : k + 1 ≤ p.length) (hu : k + 1 ≤ u.length) (hq : k + 1 ≤ q.length)
    (hW : p ++ u ++ q = W) (hp_last : ∃ t, p = t ++ [2]) (hu_last : ∃ t, u = t ++ [2])
    {d : ℤ} (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    ∃ p' u' q' : List (Fin 3), k ≤ p'.length ∧ k ≤ u'.length ∧ k ≤ q'.length ∧
      p' ++ u' ++ q' = W ∧ abelianize u' = abelianize u + d • Pi.single 2 1 := by
  rcases hd with rfl | rfl | rfl
  · obtain ⟨tu, rfl⟩ := hu_last
    exact ⟨p, tu, 2 :: q, by omega, by simp at hu; omega, by simp; omega,
      by rw [← hW]; simp [List.append_assoc],
      by rw [abelianize_append, abelianize_singleton]; ext j; fin_cases j <;> simp⟩
  · exact ⟨p, u, q, by omega, by omega, by omega, hW, by simp⟩
  · obtain ⟨lp, rfl⟩ := hp_last
    exact ⟨lp, 2 :: u, q, by simp at hp; omega, by simp; omega, by omega,
      by rw [← hW]; simp [List.append_assoc],
      by rw [abelianize_cons]; ext j; fin_cases j <;> simp [Int.add_comm]⟩

private lemma split_allowedOffset {δ : ℤ} (hδ : δ ∈ allowedOffsets) :
    ∃ d₁ d₂ : ℤ, (d₁ = -1 ∨ d₁ = 0 ∨ d₁ = 1) ∧ (d₂ = -1 ∨ d₂ = 0 ∨ d₂ = 1) ∧ δ = d₁ - d₂ := by
  rw [mem_allowedOffsets] at hδ; rcases hδ with rfl | rfl | rfl | rfl | rfl
  · exact ⟨-1, 1, Or.inl rfl, Or.inr (Or.inr rfl), by norm_num⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inr (Or.inl rfl), by norm_num⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), by norm_num⟩
  · exact ⟨1, 0, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by norm_num⟩
  · exact ⟨1, -1, Or.inr (Or.inr rfl), Or.inl rfl, by norm_num⟩

private lemma cons_twice_mem_cAdicSet {σ : Fin 3 → List (Fin 3)} (hσ : σ ∈ cAdicSet)
    {s : List (Fin 3 → List (Fin 3))} (hs : ∀ τ ∈ s, τ ∈ cAdicSet) :
    ∀ τ ∈ σ :: σ :: s, τ ∈ cAdicSet := fun τ hτ ↦
  (List.mem_cons.mp hτ).elim (fun h ↦ h ▸ hσ)
    (fun h1 ↦ (List.mem_cons.mp h1).elim (fun h ↦ h ▸ hσ) (hs τ))

private lemma cAdicRealizable_of_quad_sub {σ g : Fin 3 → List (Fin 3)} (hσ : σ ∈ cAdicSet)
    (hg_ne : ∀ a : Fin 3, g a ≠ [])
    (hg_eq : ∀ u : List (Fin 3), evalSub σ (evalSub σ u) = evalSub g u)
    (i : Fin 3) (hmat : ∀ x : Fin 3 → ℤ, Matrix.vecMul x (incidenceMatrix g) = tauMap i 0 x)
    (hshift : ∀ {k : ℕ} {W p u q : List (Fin 3)} {d : ℤ},
      k + 1 ≤ p.length → k + 1 ≤ u.length → k + 1 ≤ q.length → p ++ u ++ q = W →
      (∃ a, p = evalSub g a ∧ k + 1 ≤ a.length) → (∃ a, u = evalSub g a ∧ k + 1 ≤ a.length) →
      (∃ a, q = evalSub g a ∧ k + 1 ≤ a.length) → d = -1 ∨ d = 0 ∨ d = 1 →
      ∃ p' u' q' : List (Fin 3), k ≤ p'.length ∧ k ≤ u'.length ∧ k ≤ q'.length ∧
        p' ++ u' ++ q' = W ∧ abelianize u' = abelianize u + d • Pi.single i 1)
    {δ : ℤ} (hδ : δ ∈ allowedOffsets) {x : Fin 3 → ℤ} (hx : CAdicRealizable x) :
    CAdicRealizable (tauMap i δ x) := by
  intro k; obtain ⟨d₁, d₂, hd₁, hd₂, hδ_eq⟩ := split_allowedOffset hδ
  obtain ⟨s, hs, p₁, q₁, p₂, q₂, u, v, hu, hv, hp₁, hq₁, hp₂, hq₂, hW₁, hW₂, hdiff⟩ := hx (k + 1)
  have hlen : ∀ l : List (Fin 3), k + 1 ≤ l.length → k + 1 ≤ (evalSub g l).length :=
    fun l hl ↦ hl.trans (length_le_length_evalSub_of_ne_nil hg_ne l)
  have hW_ar₁ : evalSub g p₁ ++ evalSub g u ++ evalSub g q₁ = evalSubList (σ :: σ :: s) [0] := by
    rw [evalSubList_cons, evalSubList_cons, hg_eq, ← hW₁, evalSub_append, evalSub_append]
  have hW_ar₂ : evalSub g p₂ ++ evalSub g v ++ evalSub g q₂ = evalSubList (σ :: σ :: s) [0] := by
    rw [evalSubList_cons, evalSubList_cons, hg_eq, ← hW₂, evalSub_append, evalSub_append]
  obtain ⟨p₁', u', q₁', hp₁', hu', hq₁', hW₁', hdiff_u'⟩ := hshift (hlen p₁ hp₁) (hlen u hu)
    (hlen q₁ hq₁) hW_ar₁ ⟨p₁, rfl, hp₁⟩ ⟨u, rfl, hu⟩ ⟨q₁, rfl, hq₁⟩ hd₁
  obtain ⟨p₂', v', q₂', hp₂', hv', hq₂', hW₂', hdiff_v'⟩ := hshift (hlen p₂ hp₂) (hlen v hv)
    (hlen q₂ hq₂) hW_ar₂ ⟨p₂, rfl, hp₂⟩ ⟨v, rfl, hv⟩ ⟨q₂, rfl, hq₂⟩ hd₂
  refine ⟨σ :: σ :: s, cons_twice_mem_cAdicSet hσ hs, p₁', q₁', p₂', q₂', u', v',
    hu', hv', hp₁', hq₁', hp₂', hq₂', hW₁', hW₂', ?_⟩
  rw [hdiff_u', hdiff_v']
  have hab_sub : abelianize (evalSub g u) - abelianize (evalSub g v) = tauMap i 0 x := by
    rw [abelianize_evalSub, abelianize_evalSub, ← Matrix.sub_vecMul, hdiff, hmat]
  have hcomb : (abelianize (evalSub g u) + d₁ • Pi.single i 1) -
      (abelianize (evalSub g v) + d₂ • Pi.single i 1) =
      (abelianize (evalSub g u) - abelianize (evalSub g v)) +
      (d₁ - d₂) • Pi.single i 1 := by ext j; simp; ring
  rw [hcomb, hab_sub, ← hδ_eq]; ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Closure of `CAdicRealizable` under `tauMap 0 δ` for `δ ∈ allowedOffsets`, via
`c₁ ∘ c₁ = arSub 0`. -/
theorem cAdicRealizable_tauMap_zero {δ : ℤ} (hδ : δ ∈ allowedOffsets)
    {x : Fin 3 → ℤ} (hx : CAdicRealizable x) :
    CAdicRealizable (tauMap 0 δ x) := by
  refine cAdicRealizable_of_quad_sub (g := arSub 0) cassaigneSub1_mem_cAdicSet (arSub_ne_nil 0)
    evalSub_cassaigneSub1_twice 0 (fun z ↦ ?_) (fun hp hu hq hW _ hu' hq' hd ↦ by
      rcases hu' with ⟨au, rfl, hau⟩; rcases hq' with ⟨aq, rfl, haq⟩
      exact shift_left_zero_unit hp hu hq hW
        (head_evalSub_arSub 0 (List.ne_nil_of_length_pos (by omega)))
        (head_evalSub_arSub 0 (List.ne_nil_of_length_pos (by omega))) hd) hδ hx
  ext j; rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  fin_cases j <;> simp [Fin.sum_univ_three]

/-- Closure of `CAdicRealizable` under `tauMap 2 δ` for `δ ∈ allowedOffsets`, via
`c₂ ∘ c₂ = arTwinSub 2`. -/
theorem cAdicRealizable_tauMap_two {δ : ℤ} (hδ : δ ∈ allowedOffsets)
    {x : Fin 3 → ℤ} (hx : CAdicRealizable x) :
    CAdicRealizable (tauMap 2 δ x) := by
  refine cAdicRealizable_of_quad_sub (g := arTwinSub 2) cassaigneSub2_mem_cAdicSet
    (fun a ↦ by rw [arTwinSub_def]; split_ifs <;> simp) evalSub_cassaigneSub2_twice 2
    (fun z ↦ ?_) (fun hp hu hq hW hp' hu' _ hd ↦ by
      rcases hp' with ⟨ap, rfl, hap⟩; rcases hu' with ⟨au, rfl, hau⟩
      exact shift_right_two_unit hp hu hq hW
        (evalSub_arTwinSub_two_last (List.ne_nil_of_length_pos (by omega)))
        (evalSub_arTwinSub_two_last (List.ne_nil_of_length_pos (by omega))) hd) hδ hx
  ext j; rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  fin_cases j <;> simp [Fin.sum_univ_three]

private lemma cAdic_cast_vec3 {P : (Fin 3 → ℤ) → Prop} {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (h : P ![a₁, b₁, c₁]) (h₀ : a₁ = a₂) (h₁ : b₁ = b₂) (h₂ : c₁ = c₂) : P ![a₂, b₂, c₂] := by
  subst h₀ h₁ h₂; exact h

private lemma iterate_tauMap_zero (δ d x₁ x₂ u : ℤ) (k : ℕ) (hsum : x₁ + x₂ + δ = d) :
    (tauMap 0 δ)^[k] ![u, x₁, x₂] = ![u + k * d, x₁, x₂] := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show tauMap 0 δ ![u, x₁, x₂] = ![u + d, x₁, x₂] from by
      ext j; fin_cases j <;> simp [Fin.sum_univ_three]; omega, ih (u + d)]
    exact cAdic_cast_vec3 (P := fun v ↦ v = ![u + ↑(k + 1) * d, x₁, x₂]) rfl
      (by push_cast; ring) rfl rfl

private lemma iterate_tauMap_two (δ d x₀ x₁ z : ℤ) (k : ℕ) (hsum : x₀ + x₁ + δ = d) :
    (tauMap 2 δ)^[k] ![x₀, x₁, z] = ![x₀, x₁, z + k * d] := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show tauMap 2 δ ![x₀, x₁, z] = ![x₀, x₁, z + d] from by
      ext j; fin_cases j <;> simp [Fin.sum_univ_three]; omega, ih (z + d)]
    exact cAdic_cast_vec3 (P := fun v ↦ v = ![x₀, x₁, z + ↑(k + 1) * d]) rfl rfl rfl
      (by push_cast; ring)

private lemma cAdicRealizable_iterate_tauMap {i : Fin 3} {δ : ℤ}
    (hstep : ∀ u : Fin 3 → ℤ, CAdicRealizable u → CAdicRealizable (tauMap i δ u))
    (k : ℕ) {x : Fin 3 → ℤ} (hx : CAdicRealizable x) :
    CAdicRealizable ((tauMap i δ)^[k] x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih

/-- Anchor vectors `![(a : ℤ), -(a : ℤ), -(a : ℤ)]` are C-adic realizable for all `a : ℕ`. -/
theorem cAdicRealizable_anchor (a : ℕ) : CAdicRealizable ![(a : ℤ), -(a : ℤ), -(a : ℤ)] := by
  induction a with
  | zero =>
    rw [show (![((0 : ℕ) : ℤ), -((0 : ℕ) : ℤ), -((0 : ℕ) : ℤ)] : Fin 3 → ℤ) = 0 from by
      ext j; fin_cases j <;> rfl]
    exact cAdicRealizable_zero
  | succ a ih =>
    rcases a with _ | a
    · have h1 := cAdicRealizable_tauMap_zero (by simp : (-1 : ℤ) ∈ allowedOffsets)
        cAdicRealizable_zero
      rw [show tauMap 0 (-1) 0 = ![-1, 0, 0] from by ext j; fin_cases j <;> simp] at h1
      have h3 := cAdicRealizable_tauMap_zero (by simp : (2 : ℤ) ∈ allowedOffsets)
        (show CAdicRealizable ![0, -1, 0] from by simpa using cAdicRealizable_g2 h1)
      rw [show tauMap 0 2 ![0, -1, 0] = ![1, -1, 0] from by
        ext j; fin_cases j <;> simp [Fin.sum_univ_three]] at h3
      have h4 := cAdicRealizable_tauMap_two (by simp : (-1 : ℤ) ∈ allowedOffsets) h3
      rwa [show tauMap 2 (-1) ![1, -1, 0] = ![1, -1, -1] from by
        ext j; fin_cases j <;> simp [Fin.sum_univ_three]] at h4
    · set A : ℤ := ((a + 1 : ℕ) : ℤ)
      have h_g2 : CAdicRealizable ![-A, A, -2 * A] :=
        cAdic_cast_vec3 (cAdicRealizable_g2 ih) (by simp [A]) (by simp [A]) (by simp [A]; ring)
      have h_t2 := cAdicRealizable_iterate_tauMap
        (fun _ hw ↦ cAdicRealizable_tauMap_two (by simp : (1 : ℤ) ∈ allowedOffsets) hw) a h_g2
      rw [iterate_tauMap_two 1 1 (-A) A (-2 * A) a (by ring)] at h_t2
      have ht2' : CAdicRealizable ![-A, A, -A - 1] :=
        cAdic_cast_vec3 h_t2 rfl rfl (by simp [A]; ring)
      have h_g1 : CAdicRealizable ![0, -A - 1, A] :=
        cAdic_cast_vec3 (cAdicRealizable_g1 ht2') (by simp) (by simp) (by simp)
      have h_t0 := cAdicRealizable_iterate_tauMap
        (fun _ hw ↦ cAdicRealizable_tauMap_zero (by simp : (2 : ℤ) ∈ allowedOffsets) hw)
        (a + 2) h_g1
      rw [iterate_tauMap_zero 2 1 (-A - 1) A 0 (a + 2) (by ring)] at h_t0
      have ht0' : CAdicRealizable ![A + 1, -A - 1, A] :=
        cAdic_cast_vec3 h_t0 (by simp [A]; ring) rfl rfl
      have h_t2b := cAdicRealizable_iterate_tauMap
        (fun _ hw ↦ cAdicRealizable_tauMap_two (by simp : (-1 : ℤ) ∈ allowedOffsets) hw)
        (2 * a + 3) ht0'
      rw [iterate_tauMap_two (-1) (-1) (A + 1) (-A - 1) A (2 * a + 3) (by ring)] at h_t2b
      exact cAdic_cast_vec3 h_t2b (by simp [A]) (by simp [A]; ring) (by simp [A]; ring)

private lemma cAdicRealizable_line_zero_neg (a z : ℤ) : CAdicRealizable ![-a, a, z] := by
  have hbase : ∀ (n : ℕ) (w : ℤ), CAdicRealizable ![(n : ℤ), -(n : ℤ), w] := fun n w ↦
    shift_coord_two (fun _ hw ↦ cAdicRealizable_tauMap_two (by simp : (1 : ℤ) ∈ allowedOffsets) hw)
      (fun _ hw ↦ cAdicRealizable_tauMap_two (by simp : (-1 : ℤ) ∈ allowedOffsets) hw)
      n (-(n : ℤ)) w (cAdicRealizable_anchor n)
  by_cases ha : 0 ≤ a
  · have hn := cAdicRealizable_neg (hbase a.toNat (-z))
    rwa [show (-![(a.toNat : ℤ), -(a.toNat : ℤ), -z] : Fin 3 → ℤ) = ![-a, a, z] from by
      ext j; fin_cases j <;> simp [Int.toNat_of_nonneg ha]] at hn
  · have hn := hbase (-a).toNat z
    rwa [show (![((-a).toNat : ℤ), -((-a).toNat : ℤ), z] : Fin 3 → ℤ) = ![-a, a, z] from by
      ext j; fin_cases j <;> simp [Int.toNat_of_nonneg (by omega : 0 ≤ -a)]] at hn

private lemma cAdicRealizable_line_x_a_neg (a x : ℤ) : CAdicRealizable ![x, a, -a] := by
  have h0 := cAdicRealizable_line_zero_neg a (-a)
  by_cases hx : -a ≤ x
  · have h := cAdicRealizable_iterate_tauMap
      (fun _ hw ↦ cAdicRealizable_tauMap_zero (by simp : (1 : ℤ) ∈ allowedOffsets) hw)
      (x - (-a)).toNat h0
    rw [iterate_tauMap_zero 1 1 a (-a) (-a) (x - (-a)).toNat (by ring)] at h
    exact cAdic_cast_vec3 h (by omega) rfl rfl
  · have h := cAdicRealizable_iterate_tauMap
      (fun _ hw ↦ cAdicRealizable_tauMap_zero (by simp : (-1 : ℤ) ∈ allowedOffsets) hw)
      (-a - x).toNat h0
    rw [iterate_tauMap_zero (-1) (-1) a (-a) (-a) (-a - x).toNat (by ring)] at h
    exact cAdic_cast_vec3 h (by omega) rfl rfl

private lemma cAdicRealizable_cone_mid {u v w : ℤ} (hu : |u| ≤ |v|) (hw : |w| ≤ |v|) :
    CAdicRealizable ![u, v, w] := by
  let σ := Equiv.swap (0 : Fin 3) 1
  let Q : (Fin 3 → ℤ) → Prop := fun z ↦ CAdicRealizable (z ∘ σ)
  have hQ₁ : ∀ z, Q z → Q (tauMap 1 0 z) := fun z hz ↦ by
    dsimp [Q]; rw [show tauMap 1 0 z ∘ σ = tauMap 0 0 (z ∘ σ) from by
      simpa [σ] using tauMap_comp_perm σ 0 0 z]
    exact cAdicRealizable_tauMap_zero (by simp : (0 : ℤ) ∈ allowedOffsets) hz
  have hQ₂ : ∀ z, Q z → Q (tauMap 2 0 z) := fun z hz ↦ by
    dsimp [Q]; rw [show tauMap 2 0 z ∘ σ = tauMap 2 0 (z ∘ σ) from by
      have h2 : σ 2 = 2 := by decide
      simpa [σ, h2] using tauMap_comp_perm σ 2 0 z]
    exact cAdicRealizable_tauMap_two (by simp : (0 : ℤ) ∈ allowedOffsets) hz
  have hQb : ∀ b : ℤ, Q ![v, b, -v] := fun b ↦ by
    dsimp [Q]
    rw [show (![v, b, -v] : Fin 3 → ℤ) ∘ σ = ![b, v, -v] from by ext j; fin_cases j <;> rfl]
    exact cAdicRealizable_line_x_a_neg v b
  have hQc : ∀ c : ℤ, Q ![v, -v, c] := fun c ↦ by
    dsimp [Q]
    rw [show (![v, -v, c] : Fin 3 → ℤ) ∘ σ = ![-v, v, c] from by ext j; fin_cases j <;> rfl]
    exact cAdicRealizable_line_zero_neg v c
  have hres := closure_tauMap_zero_all_signs hQ₁ hQ₂ v hQb hQc hu hw
  dsimp [Q] at hres
  rwa [show (![v, u, w] : Fin 3 → ℤ) ∘ σ = ![u, v, w] from by ext j; fin_cases j <;> rfl] at hres

private lemma cAdicRealizable_tau0_zero {x : Fin 3 → ℤ} (hx : CAdicRealizable x) :
    CAdicRealizable ![x 0 + x 1 + x 2, x 1, x 2] := by
  have h := cAdicRealizable_tauMap_zero (by simp : (0 : ℤ) ∈ allowedOffsets) hx
  rwa [show tauMap 0 0 x = ![x 0 + x 1 + x 2, x 1, x 2] from by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three]] at h

private lemma cAdicRealizable_tau2_zero {x : Fin 3 → ℤ} (hx : CAdicRealizable x) :
    CAdicRealizable ![x 0, x 1, x 0 + x 1 + x 2] := by
  have h := cAdicRealizable_tauMap_two (by simp : (0 : ℤ) ∈ allowedOffsets) hx
  rwa [show tauMap 2 0 x = ![x 0, x 1, x 0 + x 1 + x 2] from by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three]] at h

private lemma cAdicRealizable_of_nonneg_two (a b c : ℤ) (hc : 0 ≤ c) :
    CAdicRealizable ![a, b, c] := by
  have nonneg_cone : ∀ {u v w : ℤ}, 0 ≤ v → -v ≤ u → u ≤ v → -v ≤ w → w ≤ v →
      CAdicRealizable ![u, v, w] := fun {u v w} hv hu₁ hu₂ hw₁ hw₂ ↦
    cAdicRealizable_cone_mid (by rw [abs_le, abs_of_nonneg hv]; exact ⟨hu₁, hu₂⟩)
      (by rw [abs_le, abs_of_nonneg hv]; exact ⟨hw₁, hw₂⟩)
  have nonpos_cone : ∀ {u v w : ℤ}, v ≤ 0 → v ≤ u → u ≤ -v → v ≤ w → w ≤ -v →
      CAdicRealizable ![u, v, w] := fun {u v w} hv hu₁ hu₂ hw₁ hw₂ ↦
    cAdicRealizable_cone_mid (by rw [abs_le, abs_of_nonpos hv]; exact ⟨by linarith, hu₂⟩)
      (by rw [abs_le, abs_of_nonpos hv]; exact ⟨by linarith, hw₂⟩)
  by_cases hb : 0 ≤ b
  · by_cases h1 : 2 * a ≤ 3 * b + 6 * c ∧ 2 * a ≤ 4 * b + 5 * c
    · exact cAdic_cast_vec3 (cAdicRealizable_tau0_zero (cAdicRealizable_tau0_zero
        (cAdicRealizable_g2 (cAdicRealizable_g1 (nonneg_cone (u := a - b - 3 * c)
          (v := -a + 2 * b + 3 * c) (w := a - 2 * b - 2 * c) (by omega) (by omega) (by omega)
          (by omega) (by omega)))))) (by simp; ring) (by simp; ring) (by simp; ring)
    · exact cAdic_cast_vec3 (cAdicRealizable_tau2_zero (cAdicRealizable_g1
        (cAdicRealizable_tau0_zero (cAdicRealizable_g2 (nonneg_cone (u := -a - b + c)
          (v := 3 * a + b - 2 * c) (w := -3 * a + 2 * c) (by omega) (by omega) (by omega)
          (by omega) (by omega)))))) (by simp; ring) (by simp) (by simp; ring)
  · by_cases h2 : 2 * a ≤ c
    · exact cAdic_cast_vec3 (cAdicRealizable_tau2_zero (cAdicRealizable_g1
        (cAdicRealizable_tau0_zero (cAdicRealizable_g2 (nonpos_cone (u := -a - b + c)
          (v := 3 * a + b - 2 * c) (w := -3 * a + 2 * c) (by omega) (by omega) (by omega)
          (by omega) (by omega)))))) (by simp; ring) (by simp) (by simp; ring)
    · by_cases h3 : c ≤ a
      · exact cAdic_cast_vec3 (cAdicRealizable_g1 (cAdicRealizable_g2 (cAdicRealizable_g1
          (cAdicRealizable_g2 (nonneg_cone (u := -a + b + c) (v := a - b) (w := b - c)
            (by omega) (by omega) (by omega) (by omega) (by omega))))))
          (by simp; ring) (by simp) (by simp; ring)
      · exact cAdic_cast_vec3 (cAdicRealizable_g1 (cAdicRealizable_tau2_zero
          (cAdicRealizable_tau2_zero (cAdicRealizable_g1 (nonpos_cone (u := 3 * a - b - c)
            (v := -2 * a + b) (w := c) (by omega) (by omega) (by omega) (by omega) (by omega))))))
          (by simp; ring) (by simp; ring) (by simp)

/-- Every integer vector `x : Fin 3 → ℤ` is C-adic realizable. -/
theorem cAdicRealizable_all (x : Fin 3 → ℤ) : CAdicRealizable x := by
  rw [show x = ![x 0, x 1, x 2] from by ext j; fin_cases j <;> rfl]
  by_cases hc : 0 ≤ x 2
  · exact cAdicRealizable_of_nonneg_two (x 0) (x 1) (x 2) hc
  · have hneg := cAdicRealizable_neg (cAdicRealizable_of_nonneg_two (-x 0) (-x 1) (-x 2) (by omega))
    rwa [show (-![-x 0, -x 1, -x 2] : Fin 3 → ℤ) = ![x 0, x 1, x 2] from by
      ext j; fin_cases j <;> simp] at hneg

/-- C-adic analogue of `lemma:families`: every integer vector `x : Fin 3 → ℤ` occurs as the
difference `abelianize u - abelianize v` of two factors of `evalSubList s [0]` for some finite
sequence `s` of Cassaigne substitutions. -/
theorem cAdic_lemma_families (x : Fin 3 → ℤ) :
    ∃ s : List (Fin 3 → List (Fin 3)), (∀ σ ∈ s, σ ∈ cAdicSet) ∧
      ∃ u v : List (Fin 3), u <:+: evalSubList s [0] ∧ v <:+: evalSubList s [0] ∧
        abelianize u - abelianize v = x := by
  obtain ⟨s, hs, p₁, q₁, p₂, q₂, u, v, _, _, _, _, _, _, hW₁, hW₂, hdiff⟩ := cAdicRealizable_all x 0
  exact ⟨s, hs, u, v, ⟨p₁, q₁, hW₁⟩, ⟨p₂, q₂, hW₂⟩, hdiff⟩

/-- C-adic analogue of `lemma:prefix`: after any finite sequence `p` of Cassaigne substitutions,
every `x : Fin 3 → ℤ` occurs as `abelianize u - abelianize v` for two factors `u, v` of
`evalSubList (p ++ s) [0]`. -/
theorem cAdic_lemma_prefix {p : List (Fin 3 → List (Fin 3))}
    (hp : ∀ σ ∈ p, σ ∈ cAdicSet) (x : Fin 3 → ℤ) :
    ∃ s : List (Fin 3 → List (Fin 3)), (∀ σ ∈ s, σ ∈ cAdicSet) ∧
      ∃ u v : List (Fin 3), u <:+: evalSubList (p ++ s) [0] ∧ v <:+: evalSubList (p ++ s) [0] ∧
        abelianize u - abelianize v = x := by
  obtain ⟨M_inv, _, hL⟩ := exists_mul_eq_one_of_forall_mem_cAdicSet hp
  obtain ⟨s, hs, u₀, v₀, hu₀, hv₀, hdiff⟩ := cAdic_lemma_families (Matrix.vecMul x M_inv)
  exact ⟨s, hs, evalSubList p u₀, evalSubList p v₀,
    by rw [evalSubList_append]; exact IsInfix.evalSubList hu₀ p,
    by rw [evalSubList_append]; exact IsInfix.evalSubList hv₀ p,
    by rw [abelianize_evalSubList, abelianize_evalSubList, ← Matrix.sub_vecMul, hdiff,
      Matrix.vecMul_vecMul, hL, Matrix.vecMul_one]⟩

end CAdicImbalance


end Papers.arxiv_2102_02497
end
