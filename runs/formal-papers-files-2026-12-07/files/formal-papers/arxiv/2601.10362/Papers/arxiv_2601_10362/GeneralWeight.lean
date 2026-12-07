module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Vlad-Florin Dragoi,
   "Generalized Weight Structure of Polar Codes: Selected Template Polynomials",
   arXiv:2601.10362 (v1), https://arxiv.org/abs/2601.10362. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.DecreasingMonomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.InformationTheory.Hamming

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Weight Formula, Dyadic Decomposition, and Disjoint $k$-Sum Templates

This module formalizes the parity inclusion-exclusion formula for the Hamming weight of sums of
binary vectors (Appendix A), the general factored-polynomial weight formula and dyadic
decomposition (Section III), and the closed-form weight and dyadic properties of disjoint $k$-sum
monomial templates (Section IV, Disjoint $k$-sums) from `arXiv:2601.10362v1`.

## Main declarations

* `hammingNorm_sum_eq_pie`, `hammingNorm_matrixRowSum_eq_pie`: parity
  inclusion-exclusion formula for the Hamming weight of a sum of binary rows.
* `unionDeg`, `unionDeg_def`, `unionDeg_empty`,
  `unionDeg_singleton`, `unionDeg_le_card`: union degree $u_{\mathcal{S}}$ of a
  subset of residual monomials.
* `maxResidualDeg`, `maxResidualDeg_def`, `card_le_maxResidualDeg`,
  `maxResidualDeg_le_maxUnionDeg`: maximum degree $a_{\max}$ of a family of residual
  monomials.
* `normalizedWeight`, `normalizedWeight_def`,
  `hammingNorm_eq_mul_normalizedWeight`, `normalizedWeight_monomialEval`: normalized Hamming
  weight $\Sigma(P) = \mathrm{wt}(P) / 2^{m - r}$.
* `sigmaKernel`, `sigmaKernel_def`: inclusion-exclusion kernel sum $\Sigma(F)$.
* `factoredPolyEval`, `factoredPolyEval_def`, `factoredPolyEval_apply`,
  `factoredPolyEval_eq_monomialEval_mul`: evaluation of a factored Boolean polynomial
  $P(x) = h(x) \sum_{i=1}^q f_i(x)$ and bridge to `InformationTheory.monomialEval`.
* `hammingNorm_factoredPolyEval`, `normalizedWeight_factoredPolyEval`,
  `hammingNorm_factoredPolyEval_maxResidualDeg`,
  `normalizedWeight_factoredPolyEval_maxResidualDeg`: general weight formula
  $\mathrm{wt}(P) = 2^{m - r} \Sigma(F)$ and $\Sigma(P) = \Sigma(F)$.
* `maxUnionDeg`, `maxUnionDeg_def`, `unionDeg_le_maxUnionDeg`,
  `dyadicNumerator`, `dyadicNumerator_def`, `coe_dyadicNumerator_eq`,
  `sigmaKernel_eq_dyadicNumerator_div`, `sigmaKernel_eq_dyadic_sum`,
  `sigmaKernel_nonneg`, `dyadicNumerator_nonneg`,
  `exists_dyadic_expansion_sigmaKernel`: dyadic decomposition
  $\Sigma(F) = N / 2^{U - a_{\max}}$ with nonnegativity and binary expansion.
* `disjointKSumNormalizedWeight`, `disjointKSumNormalizedWeight_def`,
  `unionDeg_eq_card_mul_of_pairwise_disjoint`,
  `mul_le_of_pairwise_disjoint`,
  `sigmaKernel_eq_disjointKSumNormalizedWeight`,
  `normalizedWeight_factoredPolyEval_empty_of_pairwise_disjoint`,
  `hammingNorm_factoredPolyEval_empty_of_pairwise_disjoint`,
  `two_mul_hammingNorm_factoredPolyEval_empty_of_pairwise_disjoint`,
  `two_mul_hammingNorm_factoredPolyEval_empty_nat`: closed-form normalized and
  unnormalized Hamming weight of disjoint $k$-sums of degree-$r$ monomials.
* `disjointKSumNormalizedWeight_three_three`,
  `disjointKSumNormalizedWeight_three_three_eq`,
  `disjointKSumNormalizedWeight_one`,
  `disjointKSumNormalizedWeight_two`,
  `disjointKSumNormalizedWeight_two_eq_one_add_sum`,
  `disjointKSumNormalizedWeight_two_lt_two`,
  `disjointKSumNormalizedWeight_deg_two`,
  `disjointKSumNormalizedWeight_deg_two_eq_one_add_sum`,
  `disjointKSumNormalizedWeight_deg_two_lt_two`,
  `disjointKSumNormalizedWeight_mono_left`,
  `two_lt_disjointKSumNormalizedWeight`,
  `five_halves_lt_disjointKSumNormalizedWeight`,
  `disjointKSumNormalizedWeight_mem_Ico_iff`,
  `disjointKSumNormalizedWeight_mem_Ico_iff_all`,
  `disjointKSumNormalizedWeight_lt_two_iff`,
  `hammingNorm_disjointThreeCubics_of_pairwise_disjoint`,
  `hammingNorm_disjointThreeCubics_of_nine_le`,
  `hammingNorm_disjointThreeCubics_eq`,
  `hammingNorm_disjointTwoQuadratics_eq`: dyadic structure, regime classification,
  and concrete benchmark checks for disjoint $k$-sums.

## Source correspondence

* Appendix A, Lemma 7 (`\label{lem:pie}`, Equation (15) `\label{eq:pie_codeword}`) ->
  `hammingNorm_sum_eq_pie`, `hammingNorm_matrixRowSum_eq_pie`.
* Section III, Equations (3)–(6) and Proposition 1 ->
  `unionDeg`, `maxResidualDeg`, `normalizedWeight`, `normalizedWeight_monomialEval`,
  `sigmaKernel`, `factoredPolyEval`, `factoredPolyEval_eq_monomialEval_mul`,
  `hammingNorm_factoredPolyEval`, `normalizedWeight_factoredPolyEval`,
  `hammingNorm_factoredPolyEval_maxResidualDeg`,
  `normalizedWeight_factoredPolyEval_maxResidualDeg`.
* Section III, Lemma 1 -> `maxUnionDeg`,
  `dyadicNumerator`, `coe_dyadicNumerator_eq`,
  `sigmaKernel_eq_dyadicNumerator_div`, `sigmaKernel_eq_dyadic_sum`,
  `sigmaKernel_nonneg`, `dyadicNumerator_nonneg`,
  `exists_dyadic_expansion_sigmaKernel`.
* Section IV, Lemma 2 (`\label{lem:disjoint-k}`, Equations (7)–(9)
  `\label{eq:disjoint-k}`) ->
  `disjointKSumNormalizedWeight`,
  `sigmaKernel_eq_disjointKSumNormalizedWeight`,
  `normalizedWeight_factoredPolyEval_empty_of_pairwise_disjoint`,
  `hammingNorm_factoredPolyEval_empty_of_pairwise_disjoint`,
  `two_mul_hammingNorm_factoredPolyEval_empty_of_pairwise_disjoint`,
  `two_mul_hammingNorm_factoredPolyEval_empty_nat`.
* Section IV, Remark 1 and Example 1 ->
  `disjointKSumNormalizedWeight_three_three`,
  `disjointKSumNormalizedWeight_three_three_eq`,
  `disjointKSumNormalizedWeight_one`,
  `disjointKSumNormalizedWeight_two`,
  `disjointKSumNormalizedWeight_two_eq_one_add_sum`,
  `disjointKSumNormalizedWeight_two_lt_two`,
  `disjointKSumNormalizedWeight_deg_two`,
  `disjointKSumNormalizedWeight_deg_two_eq_one_add_sum`,
  `disjointKSumNormalizedWeight_deg_two_lt_two`,
  `two_lt_disjointKSumNormalizedWeight`,
  `five_halves_lt_disjointKSumNormalizedWeight`,
  `disjointKSumNormalizedWeight_mem_Ico_iff`,
  `disjointKSumNormalizedWeight_mem_Ico_iff_all`,
  `disjointKSumNormalizedWeight_lt_two_iff`,
  `hammingNorm_disjointThreeCubics_of_pairwise_disjoint`,
  `hammingNorm_disjointThreeCubics_of_nine_le`,
  `hammingNorm_disjointThreeCubics_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10362

open Finset Function
open scoped BigOperators

open InformationTheory TauCeti

/-! ### 1. Parity inclusion-exclusion for Hamming weight over $\mathbb{F}_2$ -/

section ParityInclusionExclusion

private lemma zmod_two_ne_zero_iff_eq_one : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by
  decide

private lemma zmod_two_add_indicator :
    ∀ x y : ZMod 2,
      (if x + y ≠ 0 then (1 : ℤ) else 0) =
        (if x = 1 then 1 else 0) + (if y ≠ 0 then 1 else 0) -
          2 * (if x = 1 then 1 else 0) * (if y ≠ 0 then 1 else 0) := by
  decide

private lemma powerset_insert_erase_empty {ι : Type*} [DecidableEq ι] {a : ι} {J : Finset ι}
    (ha : a ∉ J) :
    (insert a J).powerset.erase ∅ =
      insert {a} ((J.powerset.erase ∅) ∪ (J.powerset.erase ∅).image (insert a)) := by
  ext S
  simp only [mem_erase, mem_powerset, mem_insert, mem_union, mem_image]
  constructor
  · rintro ⟨hS0, hSJ⟩
    by_cases haS : a ∈ S
    · by_cases hS_eq : S = {a}
      · exact Or.inl hS_eq
      · right
        right
        refine ⟨S.erase a, ⟨?_, ?_⟩, insert_erase haS⟩
        · intro h_empty
          apply hS_eq
          ext x
          simp only [mem_singleton]
          constructor
          · intro hx
            by_contra hxa
            have : x ∈ S.erase a := mem_erase.mpr ⟨hxa, hx⟩
            rw [h_empty] at this
            exact notMem_empty x this
          · rintro rfl
            exact haS
        · intro x hx
          have hx' := mem_erase.mp hx
          rcases mem_insert.mp (hSJ hx'.2) with rfl | hxJ
          · exact (hx'.1 rfl).elim
          · exact hxJ
    · right
      left
      refine ⟨hS0, fun x hx ↦ ?_⟩
      rcases mem_insert.mp (hSJ hx) with rfl | hxJ
      · exact (haS hx).elim
      · exact hxJ
  · rintro (rfl | ⟨hS0, hSJ⟩ | ⟨T, ⟨hT0, hTJ⟩, rfl⟩)
    · exact ⟨singleton_ne_empty a, singleton_subset_iff.mpr (mem_insert_self a J)⟩
    · exact ⟨hS0, Subset.trans hSJ (subset_insert a J)⟩
    · exact ⟨insert_ne_empty a T, insert_subset_insert a hTJ⟩

private lemma zmod_two_sum_indicator_eq_pie {ι : Type*} [DecidableEq ι]
    (v : ι → ZMod 2) (J : Finset ι) :
    (if ∑ j ∈ J, v j ≠ 0 then (1 : ℤ) else 0) =
      ∑ S ∈ J.powerset.erase ∅,
        (-2 : ℤ) ^ (S.card - 1) * (if ∀ j ∈ S, v j = 1 then 1 else 0) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [sum_insert ha, zmod_two_add_indicator, ih, powerset_insert_erase_empty ha]
    have ha_not_mem_left : {a} ∉ J.powerset.erase ∅ := by
      simp only [mem_erase, mem_powerset, not_and]
      intro _ hsub
      exact ha (hsub (mem_singleton_self a))
    have ha_not_mem_right : {a} ∉ (J.powerset.erase ∅).image (insert a) := by
      simp only [mem_image, mem_erase, mem_powerset]
      rintro ⟨T, ⟨hT0, hTJ⟩, hTa⟩
      apply hT0
      ext x
      simp only [notMem_empty, iff_false]
      intro hx
      have hxa : x = a := by
        have : x ∈ insert a T := mem_insert_of_mem hx
        rw [hTa, mem_singleton] at this
        exact this
      exact ha (hTJ (hxa ▸ hx))
    have ha_not_mem :
        {a} ∉ (J.powerset.erase ∅) ∪ (J.powerset.erase ∅).image (insert a) := by
      simp only [mem_union, not_or]
      exact ⟨ha_not_mem_left, ha_not_mem_right⟩
    have hdisj :
        Disjoint (J.powerset.erase ∅) ((J.powerset.erase ∅).image (insert a)) := by
      rw [disjoint_left]
      intro S hS hSimg
      simp only [mem_erase, mem_powerset] at hS
      simp only [mem_image, mem_erase, mem_powerset] at hSimg
      rcases hSimg with ⟨T, _, rfl⟩
      exact ha (hS.2 (mem_insert_self a T))
    rw [sum_insert ha_not_mem, sum_union hdisj]
    have h_singleton :
        (-2 : ℤ) ^ (({a} : Finset ι).card - 1) *
            (if ∀ j ∈ ({a} : Finset ι), v j = 1 then 1 else 0) =
          if v a = 1 then 1 else 0 := by
      simp
    have h_image :
        ∑ S ∈ (J.powerset.erase ∅).image (insert a),
            (-2 : ℤ) ^ (S.card - 1) * (if ∀ j ∈ S, v j = 1 then 1 else 0) =
          -2 * (if v a = 1 then 1 else 0) *
            ∑ S ∈ J.powerset.erase ∅,
              (-2 : ℤ) ^ (S.card - 1) * (if ∀ j ∈ S, v j = 1 then 1 else 0) := by
      rw [sum_image, mul_sum]
      · refine sum_congr rfl fun S hS ↦ ?_
        simp only [mem_erase, mem_powerset] at hS
        have haS : a ∉ S := fun haS ↦ ha (hS.2 haS)
        have hS_pos : 1 ≤ S.card :=
          Nat.succ_le_of_lt (nonempty_iff_ne_empty.mpr hS.1).card_pos
        have hcard : (insert a S).card - 1 = (S.card - 1) + 1 := by
          rw [card_insert_of_notMem haS]
          omega
        rw [hcard, pow_succ']
        have hcond :
            (if ∀ j ∈ insert a S, v j = 1 then (1 : ℤ) else 0) =
              (if v a = 1 then 1 else 0) * (if ∀ j ∈ S, v j = 1 then 1 else 0) := by
          simp only [forall_mem_insert]
          by_cases hva : v a = 1 <;> by_cases hvS : ∀ j ∈ S, v j = 1 <;> simp [hva, hvS]
        rw [hcond]
        ring
      · intro S hS T hT hST
        simp only [coe_erase, coe_powerset, Set.mem_sdiff, Set.mem_preimage,
          Set.mem_powerset_iff, Set.mem_singleton_iff] at hS hT
        have haS : a ∉ S := fun haS ↦ ha (hS.1 haS)
        have haT : a ∉ T := fun haT ↦ ha (hT.1 haT)
        have := congr_arg (fun U : Finset ι ↦ U.erase a) hST
        simpa [erase_insert haS, erase_insert haT] using this
    rw [h_singleton, h_image]
    ring

/-- The parity inclusion-exclusion formula for the Hamming weight of a sum of binary vectors
`g j : α → ZMod 2` over an index finset `J`. -/
theorem hammingNorm_sum_eq_pie {ι α : Type*} [Fintype α] [DecidableEq ι]
    (g : ι → α → ZMod 2) (J : Finset ι) :
    (hammingNorm (∑ j ∈ J, g j) : ℤ) =
      ∑ S ∈ J.powerset.erase ∅,
        (-2 : ℤ) ^ (S.card - 1) *
          ((Finset.univ.filter (fun x : α ↦ ∀ j ∈ S, g j x = 1)).card : ℤ) := by
  have hlhs :
      (hammingNorm (∑ j ∈ J, g j) : ℤ) =
        ∑ x : α, if ∑ j ∈ J, g j x ≠ 0 then (1 : ℤ) else 0 := by
    simp only [hammingNorm, card_filter, Nat.cast_sum, Finset.sum_apply]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h : ∑ j ∈ J, g j x ≠ 0 <;> simp [h]
  rw [hlhs]
  simp_rw [zmod_two_sum_indicator_eq_pie (fun j ↦ g j _) J]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← mul_sum]
  congr 1
  simp only [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : ∀ j ∈ S, g j x = 1 <;> simp [h]

/-- Specialization of `hammingNorm_sum_eq_pie` to the sum of a subset `J` of rows of a
$k \times n$ generator matrix `G` over `ZMod 2`, expressed in terms of support intersections. -/
theorem hammingNorm_matrixRowSum_eq_pie {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (J : Finset (Fin k)) :
    (hammingNorm (∑ j ∈ J, G j) : ℤ) =
      ∑ S ∈ J.powerset.erase ∅,
        (-2 : ℤ) ^ (S.card - 1) * ((⋂ j ∈ S, Function.support (G j)).ncard : ℤ) := by
  rw [hammingNorm_sum_eq_pie (fun j ↦ G j) J]
  refine sum_congr rfl fun S _ ↦ ?_
  congr 2
  have hset :
      (⋂ j ∈ S, Function.support (G j)) =
        ↑(Finset.univ.filter (fun x : Fin n ↦ ∀ j ∈ S, G j x = 1)) := by
    ext x
    simp [Function.mem_support, zmod_two_ne_zero_iff_eq_one]
  rw [hset, Set.ncard_coe_finset]
  convert rfl

end ParityInclusionExclusion

/-! ### 2. Factored polynomials, union degree, general weight formula, and dyadic decomposition -/

section GeneralWeightFormula

/-- The union degree $u_{\mathcal{S}} = \lvert \bigcup_{i \in \mathcal{S}} \mathrm{ind}(f_i)\rvert$
of a subset $\mathcal{S}$ of residual monomials
$f : \mathrm{Fin}\, q \to \mathrm{Finset}(\mathrm{Fin}\, m)$. -/
def unionDeg {m q : ℕ} (f : Fin q → Finset (Fin m)) (S : Finset (Fin q)) : ℕ :=
  (S.biUnion f).card

/-- Definitional formula for `unionDeg`. -/
theorem unionDeg_def {m q : ℕ} (f : Fin q → Finset (Fin m)) (S : Finset (Fin q)) :
    unionDeg f S = (S.biUnion f).card := by
  rfl

@[simp, grind =]
theorem unionDeg_empty {m q : ℕ} (f : Fin q → Finset (Fin m)) :
    unionDeg f ∅ = 0 := by
  simp [unionDeg]

@[simp, grind =]
theorem unionDeg_singleton {m q : ℕ} (f : Fin q → Finset (Fin m)) (i : Fin q) :
    unionDeg f {i} = (f i).card := by
  simp [unionDeg]

/-- Every union degree in $m$ Boolean variables is at most $m$. -/
theorem unionDeg_le_card {m q : ℕ} (f : Fin q → Finset (Fin m)) (S : Finset (Fin q)) :
    unionDeg f S ≤ m := by
  simpa [unionDeg] using card_le_univ (S.biUnion f)

/-- Maximum degree $a_{\max} = \max_i \deg(f_i)$ of a family of residual monomials. -/
def maxResidualDeg {m q : ℕ} (f : Fin q → Finset (Fin m)) : ℕ :=
  Finset.univ.sup (fun i : Fin q ↦ (f i).card)

/-- Definitional formula for `maxResidualDeg`. -/
theorem maxResidualDeg_def {m q : ℕ} (f : Fin q → Finset (Fin m)) :
    maxResidualDeg f = Finset.univ.sup (fun i : Fin q ↦ (f i).card) := by
  rfl

/-- Each residual monomial degree is bounded by `maxResidualDeg`. -/
theorem card_le_maxResidualDeg {m q : ℕ} (f : Fin q → Finset (Fin m)) (i : Fin q) :
    (f i).card ≤ maxResidualDeg f := by
  rw [maxResidualDeg_def]
  exact le_sup (f := fun i : Fin q ↦ (f i).card) (mem_univ i)

/-- The normalized Hamming weight $\Sigma(P) = \mathrm{wt}(P) / 2^{m - r}$ of a Boolean function
$P : (\mathrm{Fin}\, m \to \mathbb{F}_2) \to \mathbb{F}_2$ with respect to ambient degree $r$. -/
def normalizedWeight {m : ℕ} (r : ℕ) (P : (Fin m → ZMod 2) → ZMod 2) : ℚ :=
  (hammingNorm P : ℚ) / (2 : ℚ) ^ ((m : ℤ) - (r : ℤ))

/-- Definitional formula for `normalizedWeight`. -/
theorem normalizedWeight_def {m : ℕ} (r : ℕ) (P : (Fin m → ZMod 2) → ZMod 2) :
    normalizedWeight r P = (hammingNorm P : ℚ) / (2 : ℚ) ^ ((m : ℤ) - (r : ℤ)) := by
  rfl

/-- Reconstructs the Hamming weight $\mathrm{wt}(P) = 2^{m - r} \Sigma(P)$ from the normalized
weight. -/
theorem hammingNorm_eq_mul_normalizedWeight {m : ℕ} (r : ℕ)
    (P : (Fin m → ZMod 2) → ZMod 2) :
    (hammingNorm P : ℚ) = (2 : ℚ) ^ ((m : ℤ) - (r : ℤ)) * normalizedWeight r P := by
  rw [normalizedWeight_def, mul_div_cancel₀ _ (zpow_ne_zero _ two_ne_zero)]

/-- Every binary square-free monomial `InformationTheory.monomialEval A` has normalized weight
`1` with respect to its own degree `A.card`. -/
theorem normalizedWeight_monomialEval {m : ℕ} (A : Finset (Fin m)) :
    normalizedWeight A.card (monomialEval A) = 1 := by
  rw [normalizedWeight_def, hammingNorm_monomialEval]
  have hle : A.card ≤ m := by simpa using card_le_univ A
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℚ) (m - A.card)]
  have h_exp : ((m - A.card : ℕ) : ℤ) = (m : ℤ) - (A.card : ℤ) := by omega
  rw [h_exp, div_self (zpow_ne_zero _ two_ne_zero)]

/-- The inclusion-exclusion normalized weight kernel
$\Sigma(F) = \sum_{\varnothing \neq \mathcal{S} \subseteq \{1, \dots, q\}}
(-2)^{\lvert\mathcal{S}\rvert - 1} 2^{a_{\max} - u_{\mathcal{S}}}$. -/
def sigmaKernel {m q : ℕ} (aMax : ℕ) (f : Fin q → Finset (Fin m)) : ℚ :=
  ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.erase ∅,
    (-2 : ℚ) ^ (S.card - 1) * (2 : ℚ) ^ ((aMax : ℤ) - (unionDeg f S : ℤ))

/-- Definitional formula for `sigmaKernel`. -/
theorem sigmaKernel_def {m q : ℕ} (aMax : ℕ) (f : Fin q → Finset (Fin m)) :
    sigmaKernel aMax f =
      ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.erase ∅,
        (-2 : ℚ) ^ (S.card - 1) * (2 : ℚ) ^ ((aMax : ℤ) - (unionDeg f S : ℤ)) := by
  rfl

/-- Evaluation of the factored Boolean polynomial
$P(x) = \bigl(\prod_{j \in h} x_j\bigr) \sum_{i=1}^q \prod_{j \in f_i} x_j$ on
$x \in \mathbb{F}_2^m$. -/
def factoredPolyEval {m q : ℕ} (h : Finset (Fin m)) (f : Fin q → Finset (Fin m))
    (x : Fin m → ZMod 2) : ZMod 2 :=
  (∏ j ∈ h, x j) * ∑ i : Fin q, ∏ j ∈ f i, x j

/-- Definitional formula for `factoredPolyEval`. -/
theorem factoredPolyEval_def {m q : ℕ} (h : Finset (Fin m)) (f : Fin q → Finset (Fin m)) :
    factoredPolyEval h f =
      fun x : Fin m → ZMod 2 ↦ (∏ j ∈ h, x j) * ∑ i : Fin q, ∏ j ∈ f i, x j := by
  rfl

@[simp, grind =]
theorem factoredPolyEval_apply {m q : ℕ} (h : Finset (Fin m)) (f : Fin q → Finset (Fin m))
    (x : Fin m → ZMod 2) :
    factoredPolyEval h f x = (∏ j ∈ h, x j) * ∑ i : Fin q, ∏ j ∈ f i, x j := by
  rfl

/-- Connects `factoredPolyEval` with canonical `InformationTheory.monomialEval`:
`factoredPolyEval h f = monomialEval h * ∑ i : Fin q, monomialEval (f i)`. -/
theorem factoredPolyEval_eq_monomialEval_mul {m q : ℕ} (h : Finset (Fin m))
    (f : Fin q → Finset (Fin m)) :
    factoredPolyEval h f = monomialEval h * ∑ i : Fin q, monomialEval (f i) := by
  ext x
  simp [factoredPolyEval_apply, monomialEval_apply]

private lemma zmod_two_mul_eq_one_iff : ∀ u v : ZMod 2, u * v = 1 ↔ u = 1 ∧ v = 1 := by
  decide

private lemma zmod_two_prod_eq_one_iff {m : ℕ} (A : Finset (Fin m)) (x : Fin m → ZMod 2) :
    ∏ j ∈ A, x j = 1 ↔ ∀ j ∈ A, x j = 1 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [prod_insert ha, zmod_two_mul_eq_one_iff, ih, forall_mem_insert]

private lemma card_filter_forall_eq_one {m : ℕ} (A : Finset (Fin m)) :
    (Finset.univ.filter (fun x : Fin m → ZMod 2 ↦ ∀ j ∈ A, x j = 1)).card =
      2 ^ (m - A.card) := by
  have h_eq :
      Finset.univ.filter (fun x : Fin m → ZMod 2 ↦ ∀ j ∈ A, x j = 1) =
        Fintype.piFinset (fun j : Fin m ↦
          if j ∈ A then ({1} : Finset (ZMod 2)) else Finset.univ) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun j ↦ ?_
    by_cases hj : j ∈ A <;> simp [hj]
  rw [h_eq, Fintype.card_piFinset]
  have h_card :
      (∏ j : Fin m,
          (if j ∈ A then ({1} : Finset (ZMod 2)) else Finset.univ).card) =
        ∏ j : Fin m, if j ∈ A then 1 else 2 := by
    refine prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ A <;> simp [hj]
  rw [h_card, prod_ite, prod_const_one, one_mul, prod_const]
  have h_compl : (Finset.univ.filter (fun j : Fin m ↦ j ∉ A)) = Aᶜ := by
    ext j
    simp
  rw [h_compl, card_compl, Fintype.card_fin]

/-- General Hamming weight formula for a factored Boolean polynomial
$P(x) = h(x) \sum_{i=1}^q f_i(x)$ where the head monomial $h$ is variable-disjoint from each
residual monomial $f_i$ and $\deg(h) + a_{\max} = r$:
$\mathrm{wt}(P) = 2^{m - r} \Sigma(F)$. -/
theorem hammingNorm_factoredPolyEval {m q r aMax : ℕ} (h : Finset (Fin m))
    (f : Fin q → Finset (Fin m)) (hdisj : ∀ i : Fin q, Disjoint h (f i))
    (hdeg : h.card + aMax = r) :
    (hammingNorm (factoredPolyEval h f) : ℚ) =
      (2 : ℚ) ^ ((m : ℤ) - (r : ℤ)) * sigmaKernel aMax f := by
  let g : Fin q → (Fin m → ZMod 2) → ZMod 2 :=
    fun i x ↦ (∏ j ∈ h, x j) * (∏ j ∈ f i, x j)
  have h_sum : factoredPolyEval h f = ∑ i ∈ (Finset.univ : Finset (Fin q)), g i := by
    ext x
    simp [factoredPolyEval, g, mul_sum]
  have h_pie := congr_arg (Int.cast : ℤ → ℚ) (hammingNorm_sum_eq_pie g Finset.univ)
  rw [← h_sum] at h_pie
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_ofNat] at h_pie
  rw [h_pie, sigmaKernel_def, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  have hS_ne : S ≠ ∅ := (mem_erase.mp hS).1
  obtain ⟨i₀, hi₀⟩ := nonempty_iff_ne_empty.mpr hS_ne
  have h_card :
      ∀ [inst : DecidablePred (fun x : Fin m → ZMod 2 ↦ ∀ j ∈ S, g j x = 1)],
        (@Finset.filter _ (fun x : Fin m → ZMod 2 ↦ ∀ j ∈ S, g j x = 1) inst
            Finset.univ).card =
          2 ^ (m - (h ∪ S.biUnion f).card) := by
    intro inst
    rw [← card_filter_forall_eq_one (h ∪ S.biUnion f)]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, g, zmod_two_mul_eq_one_iff,
      zmod_two_prod_eq_one_iff, mem_union, mem_biUnion]
    constructor
    · intro hx j hj
      rcases hj with hjh | ⟨i, hiS, hjf⟩
      · exact (hx i₀ hi₀).1 j hjh
      · exact (hx i hiS).2 j hjf
    · intro hx i hiS
      exact ⟨fun j hj ↦ hx j (Or.inl hj), fun j hj ↦ hx j (Or.inr ⟨i, hiS, hj⟩)⟩
  trans (-2 : ℚ) ^ (S.card - 1) * ((2 ^ (m - (h ∪ S.biUnion f).card) : ℕ) : ℚ)
  · congr 2
    convert @h_card _
  have h_disj_union : Disjoint h (S.biUnion f) := by
    rw [disjoint_left]
    intro j hj hju
    rcases mem_biUnion.mp hju with ⟨i, _, hji⟩
    exact (disjoint_left.mp (hdisj i)) hj hji
  have h_card_union : (h ∪ S.biUnion f).card = h.card + unionDeg f S := by
    rw [card_union_of_disjoint h_disj_union, unionDeg_def]
  have h_le_m : h.card + unionDeg f S ≤ m := by
    rw [← h_card_union]
    simpa using card_le_univ (h ∪ S.biUnion f)
  rw [h_card_union, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℚ)]
  have h_exp :
      ((m - (h.card + unionDeg f S) : ℕ) : ℤ) =
        ((m : ℤ) - (r : ℤ)) + ((aMax : ℤ) - (unionDeg f S : ℤ)) := by
    omega
  rw [h_exp, zpow_add₀ two_ne_zero]
  ring

/-- Normalized weight formula $\Sigma(P) = \Sigma(F)$ for a factored Boolean polynomial
$P(x) = h(x) \sum_{i=1}^q f_i(x)$ with head $h$ disjoint from each residual monomial $f_i$
and $\deg(h) + a_{\max} = r$. -/
theorem normalizedWeight_factoredPolyEval {m q r aMax : ℕ} (h : Finset (Fin m))
    (f : Fin q → Finset (Fin m)) (hdisj : ∀ i : Fin q, Disjoint h (f i))
    (hdeg : h.card + aMax = r) :
    normalizedWeight r (factoredPolyEval h f) = sigmaKernel aMax f := by
  rw [normalizedWeight_def, hammingNorm_factoredPolyEval h f hdisj hdeg,
    mul_div_cancel_left₀ _ (zpow_ne_zero _ two_ne_zero)]

/-- Explicit $a_{\max} = \max_i \deg(f_i)$ specialization of Proposition 1 for the Hamming
weight $\mathrm{wt}(P) = 2^{m - r} \Sigma(F)$. -/
theorem hammingNorm_factoredPolyEval_maxResidualDeg {m q r : ℕ} (h : Finset (Fin m))
    (f : Fin q → Finset (Fin m)) (hdisj : ∀ i : Fin q, Disjoint h (f i))
    (hdeg : h.card + maxResidualDeg f = r) :
    (hammingNorm (factoredPolyEval h f) : ℚ) =
      (2 : ℚ) ^ ((m : ℤ) - (r : ℤ)) * sigmaKernel (maxResidualDeg f) f :=
  hammingNorm_factoredPolyEval h f hdisj hdeg

/-- Explicit $a_{\max} = \max_i \deg(f_i)$ specialization of Proposition 1 for the normalized
weight $\Sigma(P) = \Sigma(F)$. -/
theorem normalizedWeight_factoredPolyEval_maxResidualDeg {m q r : ℕ} (h : Finset (Fin m))
    (f : Fin q → Finset (Fin m)) (hdisj : ∀ i : Fin q, Disjoint h (f i))
    (hdeg : h.card + maxResidualDeg f = r) :
    normalizedWeight r (factoredPolyEval h f) = sigmaKernel (maxResidualDeg f) f :=
  normalizedWeight_factoredPolyEval h f hdisj hdeg

/-- Maximum union degree $U = \max_{\varnothing \neq \mathcal{S} \subseteq \{1, \dots, q\}}
u_{\mathcal{S}}$ of a family of residual monomials. -/
def maxUnionDeg {m q : ℕ} (f : Fin q → Finset (Fin m)) : ℕ :=
  ((Finset.univ : Finset (Fin q)).powerset.erase ∅).sup (unionDeg f)

/-- Definitional formula for `maxUnionDeg`. -/
theorem maxUnionDeg_def {m q : ℕ} (f : Fin q → Finset (Fin m)) :
    maxUnionDeg f = ((Finset.univ : Finset (Fin q)).powerset.erase ∅).sup (unionDeg f) := by
  rfl

/-- For every nonempty subset $\mathcal{S}$, the union degree $u_{\mathcal{S}}$ is at most
`maxUnionDeg`. -/
theorem unionDeg_le_maxUnionDeg {m q : ℕ} (f : Fin q → Finset (Fin m)) {S : Finset (Fin q)}
    (hS : S ≠ ∅) :
    unionDeg f S ≤ maxUnionDeg f := by
  rw [maxUnionDeg_def]
  exact le_sup (mem_erase.mpr ⟨hS, mem_powerset.mpr (subset_univ S)⟩)

/-- The maximum residual degree $a_{\max}$ is at most the maximum union degree $U$. -/
theorem maxResidualDeg_le_maxUnionDeg {m q : ℕ} (f : Fin q → Finset (Fin m)) :
    maxResidualDeg f ≤ maxUnionDeg f := by
  rw [maxResidualDeg_def]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← unionDeg_singleton f i]
  exact unionDeg_le_maxUnionDeg f (singleton_ne_empty i)

/-- The integer dyadic numerator
$N = \sum_{\varnothing \neq \mathcal{S} \subseteq \{1, \dots, q\}}
(-1)^{\lvert\mathcal{S}\rvert - 1} 2^{U - u_{\mathcal{S}} + \lvert\mathcal{S}\rvert - 1}$
associated with a residual monomial family $f$. -/
def dyadicNumerator {m q : ℕ} (f : Fin q → Finset (Fin m)) : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.erase ∅,
    (-1 : ℤ) ^ (S.card - 1) * (2 : ℤ) ^ (maxUnionDeg f - unionDeg f S + S.card - 1)

/-- Definitional formula for `dyadicNumerator`. -/
theorem dyadicNumerator_def {m q : ℕ} (f : Fin q → Finset (Fin m)) :
    dyadicNumerator f =
      ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.erase ∅,
        (-1 : ℤ) ^ (S.card - 1) * (2 : ℤ) ^ (maxUnionDeg f - unionDeg f S + S.card - 1) := by
  rfl

/-- The dyadic numerator satisfies $N = 2^{U - a_{\max}} \Sigma(F)$ in $\mathbb{Q}$. -/
theorem coe_dyadicNumerator_eq {m q : ℕ} (aMax : ℕ) (f : Fin q → Finset (Fin m)) :
    (dyadicNumerator f : ℚ) =
      (2 : ℚ) ^ ((maxUnionDeg f : ℤ) - (aMax : ℤ)) * sigmaKernel aMax f := by
  rw [dyadicNumerator_def, sigmaKernel_def, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  have hS_ne : S ≠ ∅ := (mem_erase.mp hS).1
  have hS_pos : 1 ≤ S.card := Nat.succ_le_of_lt (nonempty_iff_ne_empty.mpr hS_ne).card_pos
  have hu_le : unionDeg f S ≤ maxUnionDeg f := unionDeg_le_maxUnionDeg f hS_ne
  push_cast
  have h_neg_two :
      (-2 : ℚ) ^ (S.card - 1) = (-1 : ℚ) ^ (S.card - 1) * (2 : ℚ) ^ (S.card - 1) := by
    have : (-2 : ℚ) = (-1 : ℚ) * 2 := by norm_num
    rw [this, mul_pow]
  rw [h_neg_two]
  have h_reassoc :
      (2 : ℚ) ^ ((maxUnionDeg f : ℤ) - (aMax : ℤ)) *
          ((-1 : ℚ) ^ (S.card - 1) * (2 : ℚ) ^ (S.card - 1) *
            (2 : ℚ) ^ ((aMax : ℤ) - (unionDeg f S : ℤ))) =
        (-1 : ℚ) ^ (S.card - 1) *
          ((2 : ℚ) ^ ((maxUnionDeg f : ℤ) - (aMax : ℤ)) * (2 : ℚ) ^ (S.card - 1) *
            (2 : ℚ) ^ ((aMax : ℤ) - (unionDeg f S : ℤ))) := by
    ring
  rw [h_reassoc]
  congr 1
  rw [← zpow_natCast (2 : ℚ) (maxUnionDeg f - unionDeg f S + S.card - 1),
    ← zpow_natCast (2 : ℚ) (S.card - 1), ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
  congr 1
  omega

/-- Dyadic rational representation $\Sigma(F) = N / 2^{U - a_{\max}}$ of the kernel weight
$\Sigma(F)$. -/
theorem sigmaKernel_eq_dyadicNumerator_div {m q : ℕ} (aMax : ℕ) (f : Fin q → Finset (Fin m)) :
    sigmaKernel aMax f =
      (dyadicNumerator f : ℚ) / (2 : ℚ) ^ ((maxUnionDeg f : ℤ) - (aMax : ℤ)) := by
  rw [coe_dyadicNumerator_eq aMax f, mul_div_cancel_left₀ _ (zpow_ne_zero _ two_ne_zero)]

/-- Binary-expansion dyadic sum decomposition of $\Sigma(F)$: if the integer numerator $N$ has
expansion $N = \sum_{j = j_{\min}}^{j_{\max}} b_j 2^j$, then
$\Sigma(F) = \sum_{j = j_{\min}}^{j_{\max}} b_j 2^{j - (U - a_{\max})}$. -/
theorem sigmaKernel_eq_dyadic_sum {m q : ℕ} (aMax : ℕ) (f : Fin q → Finset (Fin m))
    {jMin jMax : ℕ} {b : ℕ → ℕ}
    (hb : dyadicNumerator f = ∑ j ∈ Finset.Icc jMin jMax, (b j : ℤ) * (2 : ℤ) ^ j) :
    sigmaKernel aMax f =
      ∑ j ∈ Finset.Icc jMin jMax,
        (b j : ℚ) * (2 : ℚ) ^ ((j : ℤ) - ((maxUnionDeg f : ℤ) - (aMax : ℤ))) := by
  rw [sigmaKernel_eq_dyadicNumerator_div aMax f, hb]
  push_cast
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, ← div_eq_mul_inv, ← zpow_natCast (2 : ℚ) j, ← zpow_sub₀ two_ne_zero]

/-- The normalized weight kernel $\Sigma(F)$ is nonnegative for every residual monomial family
`f`. -/
theorem sigmaKernel_nonneg {m q : ℕ} (aMax : ℕ) (f : Fin q → Finset (Fin m)) :
    0 ≤ sigmaKernel aMax f := by
  have h_eq := normalizedWeight_factoredPolyEval (h := (∅ : Finset (Fin m))) f
    (fun _ ↦ disjoint_empty_left _) (by simp : (∅ : Finset (Fin m)).card + aMax = aMax)
  rw [← h_eq, normalizedWeight_def]
  exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (zpow_pos two_pos _))

/-- The integer dyadic numerator $N$ in Lemma 1 is nonnegative. -/
theorem dyadicNumerator_nonneg {m q : ℕ} (f : Fin q → Finset (Fin m)) :
    0 ≤ dyadicNumerator f := by
  have hq : (0 : ℚ) ≤ (dyadicNumerator f : ℚ) := by
    rw [coe_dyadicNumerator_eq 0 f]
    exact mul_nonneg (le_of_lt (zpow_pos two_pos _)) (sigmaKernel_nonneg 0 f)
  exact_mod_cast hq

private lemma nat_eq_sum_binary_digits (n : ℕ) :
    ∀ N : ℕ, n ≤ N → n = ∑ j ∈ Finset.Icc 0 N, ((n / 2 ^ j) % 2) * 2 ^ j := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N hN
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hN_pos : 1 ≤ N := Nat.succ_le_of_lt (lt_of_lt_of_le hn hN)
      have h_split :
          Finset.Icc 0 N = insert 0 ((Finset.Icc 0 (N - 1)).image (· + 1)) := by
        ext j
        simp only [mem_Icc, mem_insert, mem_image]
        constructor
        · rintro ⟨_, hjN⟩
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact Or.inl rfl
          · right
            exact ⟨j - 1, ⟨Nat.zero_le _, by omega⟩, by omega⟩
        · rintro (rfl | ⟨i, ⟨_, hiN⟩, rfl⟩)
          · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
          · exact ⟨Nat.zero_le _, by omega⟩
      have h0_not_mem : 0 ∉ (Finset.Icc 0 (N - 1)).image (· + 1) := by
        simp
      rw [h_split, sum_insert h0_not_mem, sum_image]
      · have h_ih := ih (n / 2) (Nat.div_lt_self hn (by norm_num)) (N - 1) (by omega)
        have h_tail :
            (∑ i ∈ Finset.Icc 0 (N - 1), (n / 2 ^ (i + 1) % 2) * 2 ^ (i + 1)) =
              2 * (n / 2) := by
          calc
            (∑ i ∈ Finset.Icc 0 (N - 1), (n / 2 ^ (i + 1) % 2) * 2 ^ (i + 1))
              = ∑ i ∈ Finset.Icc 0 (N - 1), 2 * (((n / 2) / 2 ^ i % 2) * 2 ^ i) := by
                refine sum_congr rfl fun i _ ↦ ?_
                rw [pow_succ', ← Nat.div_div_eq_div_mul]
                ring
            _ = 2 * ∑ i ∈ Finset.Icc 0 (N - 1), ((n / 2) / 2 ^ i % 2) * 2 ^ i := by
                rw [← mul_sum]
            _ = 2 * (n / 2) := by rw [← h_ih]
        rw [pow_zero, Nat.div_one, mul_one, h_tail]
        omega
      · intro a _ b _ hab
        exact Nat.add_right_cancel hab

/-- Lemma 1 (`\label{lem:dyadic}`, existence of genuine `{0, 1}` binary expansion): there exist
indices `jMin ≤ jMax` and binary digits `b : ℕ → ℕ` taking values in `{0, 1}` such that
$N = \sum_{j = j_{\min}}^{j_{\max}} b_j 2^j$ and
$\Sigma(F) = \sum_{j = j_{\min}}^{j_{\max}} b_j 2^{j - (U - a_{\max})}$. -/
theorem exists_dyadic_expansion_sigmaKernel {m q : ℕ} (f : Fin q → Finset (Fin m)) :
    ∃ (jMin jMax : ℕ) (b : ℕ → ℕ),
      (∀ j, b j = 0 ∨ b j = 1) ∧
      dyadicNumerator f = ∑ j ∈ Finset.Icc jMin jMax, (b j : ℤ) * (2 : ℤ) ^ j ∧
      sigmaKernel (maxResidualDeg f) f =
        ∑ j ∈ Finset.Icc jMin jMax,
          (b j : ℚ) * (2 : ℚ) ^ ((j : ℤ) - ((maxUnionDeg f - maxResidualDeg f : ℕ) : ℤ)) := by
  let n : ℕ := (dyadicNumerator f).toNat
  let b : ℕ → ℕ := fun j ↦ (n / 2 ^ j) % 2
  have hb_bits : ∀ j, b j = 0 ∨ b j = 1 := fun j ↦ Nat.mod_two_eq_zero_or_one (n / 2 ^ j)
  have hn_nonneg : 0 ≤ dyadicNumerator f := dyadicNumerator_nonneg f
  have hn_cast : (n : ℤ) = dyadicNumerator f := Int.toNat_of_nonneg hn_nonneg
  have hb_int : dyadicNumerator f = ∑ j ∈ Finset.Icc 0 n, (b j : ℤ) * (2 : ℤ) ^ j := by
    have hnat : n = ∑ j ∈ Finset.Icc 0 n, b j * 2 ^ j := nat_eq_sum_binary_digits n n le_rfl
    have hcast := congr_arg (Nat.cast : ℕ → ℤ) hnat
    push_cast at hcast
    exact hn_cast.symm.trans hcast
  have hsigma := sigmaKernel_eq_dyadic_sum (maxResidualDeg f) f hb_int
  have h_le : maxResidualDeg f ≤ maxUnionDeg f := maxResidualDeg_le_maxUnionDeg f
  have h_sub :
      ((maxUnionDeg f - maxResidualDeg f : ℕ) : ℤ) =
        (maxUnionDeg f : ℤ) - (maxResidualDeg f : ℤ) := Int.ofNat_sub h_le
  refine ⟨0, n, b, hb_bits, hb_int, ?_⟩
  simpa only [h_sub] using hsigma

end GeneralWeightFormula

/-! ### 3. Disjoint $k$-sum templates and dyadic regime classification -/

section DisjointKSums

/-- Closed-form normalized weight $\Sigma_k(r) = 2^{r - 1} \bigl(1 - (1 - 2^{1 - r})^k\bigr)$ of a
sum of $k$ variable-disjoint monomials of degree $r$. -/
def disjointKSumNormalizedWeight (k r : ℕ) : ℚ :=
  (2 : ℚ) ^ ((r : ℤ) - 1) * (1 - (1 - (2 : ℚ) ^ (1 - (r : ℤ))) ^ k)

/-- Definitional formula for `disjointKSumNormalizedWeight`. -/
theorem disjointKSumNormalizedWeight_def (k r : ℕ) :
    disjointKSumNormalizedWeight k r =
      (2 : ℚ) ^ ((r : ℤ) - 1) * (1 - (1 - (2 : ℚ) ^ (1 - (r : ℤ))) ^ k) := by
  rfl

/-- For a family of pairwise disjoint degree-$r$ monomials, the union degree of any subset
$\mathcal{S}$ is $u_{\mathcal{S}} = \lvert\mathcal{S}\rvert r$. -/
theorem unionDeg_eq_card_mul_of_pairwise_disjoint {m k r : ℕ} {f : Fin k → Finset (Fin m)}
    (hdeg : ∀ i : Fin k, (f i).card = r)
    (hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j))) (S : Finset (Fin k)) :
    unionDeg f S = S.card * r := by
  rw [unionDeg_def, card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
  simp [hdeg]

/-- If $k$ pairwise disjoint monomials of degree $r$ exist in $m$ variables, then $k r \le m$. -/
theorem mul_le_of_pairwise_disjoint {m k r : ℕ} {f : Fin k → Finset (Fin m)}
    (hdeg : ∀ i : Fin k, (f i).card = r)
    (hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j))) :
    k * r ≤ m := by
  have h := unionDeg_le_card f Finset.univ
  rwa [unionDeg_eq_card_mul_of_pairwise_disjoint hdeg hdisj Finset.univ, card_univ,
    Fintype.card_fin] at h

private lemma sum_powerset_pow_card {ι : Type*} (A : Finset ι) (c : ℚ) :
    ∑ S ∈ A.powerset, c ^ S.card = (1 + c) ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    have hdisj : Disjoint A.powerset (A.powerset.image (insert a)) := by
      rw [disjoint_left]
      intro S hS hSimg
      rw [mem_powerset] at hS
      rcases mem_image.mp hSimg with ⟨T, _, rfl⟩
      exact ha (hS (mem_insert_self a T))
    rw [powerset_insert, sum_union hdisj, sum_image]
    · have h_img :
          ∑ S ∈ A.powerset, c ^ (insert a S).card =
            c * ∑ S ∈ A.powerset, c ^ S.card := by
        rw [mul_sum]
        refine sum_congr rfl fun S hS ↦ ?_
        have haS : a ∉ S := fun haS ↦ ha (mem_powerset.mp hS haS)
        rw [card_insert_of_notMem haS, pow_succ']
      rw [h_img, ih, card_insert_of_notMem ha, pow_succ']
      ring
    · intro S hS T hT hST
      simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff] at hS hT
      have haS : a ∉ S := fun haS ↦ ha (hS haS)
      have haT : a ∉ T := fun haT ↦ ha (hT haT)
      have := congr_arg (fun U : Finset ι ↦ U.erase a) hST
      simpa [erase_insert haS, erase_insert haT] using this

private lemma sum_powerset_erase_empty_pow_card {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (c : ℚ) :
    ∑ S ∈ A.powerset.erase ∅, c ^ S.card = (1 + c) ^ A.card - 1 := by
  have h := sum_erase_add A.powerset (f := fun S ↦ c ^ S.card) (empty_mem_powerset A)
  rw [sum_powerset_pow_card, card_empty, pow_zero] at h
  linarith

private lemma disjoint_term_eq (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (-2 : ℚ) ^ (n - 1) * (2 : ℚ) ^ ((r : ℤ) - (n * r : ℤ)) =
      -(2 : ℚ) ^ ((r : ℤ) - 1) * (-(2 : ℚ) ^ (1 - (r : ℤ))) ^ n := by
  have h1 : (-(2 : ℚ) ^ (1 - (r : ℤ))) = (-2 : ℚ) * (2 : ℚ) ^ (-(r : ℤ)) := by
    have : (1 : ℤ) - (r : ℤ) = 1 + -(r : ℤ) := by ring
    rw [this, zpow_add₀ two_ne_zero, zpow_one]
    ring
  have hn_eq : n = (n - 1) + 1 := by omega
  conv_rhs => rw [hn_eq, pow_succ, h1]
  rw [mul_pow, ← zpow_natCast ((2 : ℚ) ^ (-(r : ℤ))) (n - 1), ← zpow_mul]
  have h2 :
      -(2 : ℚ) ^ ((r : ℤ) - 1) *
          ((-2 : ℚ) ^ (n - 1) * (2 : ℚ) ^ (-(r : ℤ) * ((n - 1 : ℕ) : ℤ)) *
            (-2 * (2 : ℚ) ^ (-(r : ℤ)))) =
        (-2 : ℚ) ^ (n - 1) *
          ((2 : ℚ) ^ ((r : ℤ) - 1) * (2 : ℚ) ^ (1 : ℤ) *
            ((2 : ℚ) ^ (-(r : ℤ) * ((n - 1 : ℕ) : ℤ)) * (2 : ℚ) ^ (-(r : ℤ)))) := by
    rw [zpow_one]
    ring
  rw [h2, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
  congr 2
  rw [Nat.cast_sub hn]
  push_cast
  ring

/-- The kernel normalized weight $\Sigma(F)$ of $k$ pairwise disjoint monomials of degree $r$ equals
$\Sigma_k(r) = 2^{r - 1} \bigl(1 - (1 - 2^{1 - r})^k\bigr)$. -/
theorem sigmaKernel_eq_disjointKSumNormalizedWeight {m k r : ℕ}
    (f : Fin k → Finset (Fin m)) (hdeg : ∀ i : Fin k, (f i).card = r)
    (hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j))) :
    sigmaKernel r f = disjointKSumNormalizedWeight k r := by
  rw [sigmaKernel_def, disjointKSumNormalizedWeight_def]
  have h_sum :
      (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
          (-2 : ℚ) ^ (S.card - 1) * (2 : ℚ) ^ ((r : ℤ) - (unionDeg f S : ℤ))) =
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
          -(2 : ℚ) ^ ((r : ℤ) - 1) * (-(2 : ℚ) ^ (1 - (r : ℤ))) ^ S.card := by
    refine sum_congr rfl fun S hS ↦ ?_
    have hS_ne : S ≠ ∅ := (mem_erase.mp hS).1
    have hS_pos : 1 ≤ S.card := Nat.succ_le_of_lt (nonempty_iff_ne_empty.mpr hS_ne).card_pos
    rw [unionDeg_eq_card_mul_of_pairwise_disjoint hdeg hdisj S, Nat.cast_mul,
      disjoint_term_eq r hS_pos]
  rw [h_sum, ← mul_sum, sum_powerset_erase_empty_pow_card, card_univ, Fintype.card_fin]
  ring

/-- Normalized weight formula $\Sigma(P) = 2^{r - 1} \bigl(1 - (1 - 2^{1 - r})^k\bigr)$ for a
disjoint $k$-sum polynomial $P(x) = \sum_{i=1}^k f_i(x)$ of degree-$r$ monomials. -/
theorem normalizedWeight_factoredPolyEval_empty_of_pairwise_disjoint {m k r : ℕ}
    (f : Fin k → Finset (Fin m)) (hdeg : ∀ i : Fin k, (f i).card = r)
    (hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j))) :
    normalizedWeight r (factoredPolyEval ∅ f) = disjointKSumNormalizedWeight k r := by
  rw [normalizedWeight_factoredPolyEval (aMax := r) ∅ f (fun _ ↦ disjoint_empty_left _) (by simp),
    sigmaKernel_eq_disjointKSumNormalizedWeight f hdeg hdisj]

/-- Closed-form Hamming weight $\mathrm{wt}(P) = 2^{m - k r - 1} \bigl(2^{k r} - (2^r - 2)^k\bigr)$
for a disjoint $k$-sum polynomial $P(x) = \sum_{i=1}^k f_i(x)$ of degree-$r$ monomials. -/
theorem hammingNorm_factoredPolyEval_empty_of_pairwise_disjoint {m k r : ℕ}
    (f : Fin k → Finset (Fin m)) (hdeg : ∀ i : Fin k, (f i).card = r)
    (hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j))) :
    (hammingNorm (factoredPolyEval ∅ f) : ℚ) =
      (2 : ℚ) ^ ((m : ℤ) - (k * r : ℤ) - 1) * ((2 : ℚ) ^ (k * r) - ((2 : ℚ) ^ r - 2) ^ k) := by
  rw [hammingNorm_eq_mul_normalizedWeight r (factoredPolyEval ∅ f),
    normalizedWeight_factoredPolyEval_empty_of_pairwise_disjoint f hdeg hdisj,
    disjointKSumNormalizedWeight_def]
  have h_sub : (1 : ℚ) - (2 : ℚ) ^ (1 - (r : ℤ)) = ((2 : ℚ) ^ r - 2) / (2 : ℚ) ^ r := by
    have hr_ne : (2 : ℚ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
    rw [sub_div, div_self hr_ne, sub_right_inj, zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]
  rw [h_sub, div_pow, ← pow_mul, mul_comm r k]
  have h_zpow :
      (2 : ℚ) ^ ((m : ℤ) - (r : ℤ)) * (2 : ℚ) ^ ((r : ℤ) - 1) =
        (2 : ℚ) ^ ((m : ℤ) - (k * r : ℤ) - 1) * (2 : ℚ) ^ (k * r) := by
    rw [← zpow_natCast (2 : ℚ) (k * r), ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    congr 1
    push_cast
    ring
  have h_reassoc :
      (2 : ℚ) ^ ((m : ℤ) - (r : ℤ)) *
          ((2 : ℚ) ^ ((r : ℤ) - 1) *
            (1 - ((2 : ℚ) ^ r - 2) ^ k / (2 : ℚ) ^ (k * r))) =
        ((2 : ℚ) ^ ((m : ℤ) - (r : ℤ)) * (2 : ℚ) ^ ((r : ℤ) - 1)) *
          (1 - ((2 : ℚ) ^ r - 2) ^ k / (2 : ℚ) ^ (k * r)) := by
    ring
  rw [h_reassoc, h_zpow, mul_assoc, mul_sub, mul_one,
    mul_div_cancel₀ _ (pow_ne_zero (k * r) two_ne_zero)]

/-- Integer formulation $2\,\mathrm{wt}(P) = 2^{m - k r} \bigl(2^{k r} - (2^r - 2)^k\bigr)$ of the
Hamming weight of a disjoint $k$-sum polynomial of degree-$r$ monomials. -/
theorem two_mul_hammingNorm_factoredPolyEval_empty_of_pairwise_disjoint {m k r : ℕ}
    (f : Fin k → Finset (Fin m)) (hdeg : ∀ i : Fin k, (f i).card = r)
    (hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j))) :
    2 * (hammingNorm (factoredPolyEval ∅ f) : ℤ) =
      (2 : ℤ) ^ (m - k * r) * ((2 : ℤ) ^ (k * r) - ((2 : ℤ) ^ r - 2) ^ k) := by
  have hle : k * r ≤ m := mul_le_of_pairwise_disjoint hdeg hdisj
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [hammingNorm_factoredPolyEval_empty_of_pairwise_disjoint f hdeg hdisj]
  have h_pow :
      (2 : ℚ) * (2 : ℚ) ^ ((m : ℤ) - (k * r : ℤ) - 1) = (2 : ℚ) ^ (m - k * r) := by
    rw [← zpow_one_add₀ two_ne_zero, ← zpow_natCast (2 : ℚ) (m - k * r)]
    congr 1
    omega
  calc
    (2 : ℚ) *
        ((2 : ℚ) ^ ((m : ℤ) - ((k : ℤ) * (r : ℤ)) - 1) *
          ((2 : ℚ) ^ (k * r) - ((2 : ℚ) ^ r - 2) ^ k))
      = ((2 : ℚ) * (2 : ℚ) ^ ((m : ℤ) - (k * r : ℤ) - 1)) *
          ((2 : ℚ) ^ (k * r) - ((2 : ℚ) ^ r - 2) ^ k) := by
        ring
    _ = (2 : ℚ) ^ (m - k * r) * ((2 : ℚ) ^ (k * r) - ((2 : ℚ) ^ r - 2) ^ k) := by
        rw [h_pow]

/-- Natural-number formulation
$2\,\mathrm{wt}(P) = 2^{m - k r} \bigl(2^{k r} - (2^r - 2)^k\bigr)$ for $1 \le r$. -/
theorem two_mul_hammingNorm_factoredPolyEval_empty_nat {m k r : ℕ} (hr : 1 ≤ r)
    (f : Fin k → Finset (Fin m)) (hdeg : ∀ i : Fin k, (f i).card = r)
    (hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j))) :
    2 * hammingNorm (factoredPolyEval ∅ f) =
      2 ^ (m - k * r) * (2 ^ (k * r) - (2 ^ r - 2) ^ k) := by
  have h2r : 2 ≤ 2 ^ r := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hle : (2 ^ r - 2) ^ k ≤ 2 ^ (k * r) := by
    rw [mul_comm k r, pow_mul]
    exact Nat.pow_le_pow_left (Nat.sub_le _ 2) k
  apply Nat.cast_injective (R := ℤ)
  have h_int := two_mul_hammingNorm_factoredPolyEval_empty_of_pairwise_disjoint f hdeg hdisj
  push_cast [hle, h2r]
  exact h_int

/-- For $k = 3$ and $r = 3$, the disjoint $3$-sum normalized weight has dyadic expansion
$\Sigma_3(3) = 2 + 1 / 4 + 1 / 16$. -/
theorem disjointKSumNormalizedWeight_three_three :
    disjointKSumNormalizedWeight 3 3 = 2 + 1 / 4 + 1 / 16 := by
  norm_num [disjointKSumNormalizedWeight]

/-- For $k = 3$ and $r = 3$, the disjoint $3$-sum normalized weight equals $37 / 16$. -/
theorem disjointKSumNormalizedWeight_three_three_eq :
    disjointKSumNormalizedWeight 3 3 = 37 / 16 := by
  norm_num [disjointKSumNormalizedWeight]

/-- For a single monomial ($k = 1$), the normalized weight is $\Sigma_1(r) = 1$. -/
@[simp]
theorem disjointKSumNormalizedWeight_one {r : ℕ} :
    disjointKSumNormalizedWeight 1 r = 1 := by
  rw [disjointKSumNormalizedWeight_def, pow_one, sub_sub_cancel, ← zpow_add₀ two_ne_zero]
  simp

/-- For $k = 2$ disjoint monomials of degree $r$, the normalized weight simplifies to
$\Sigma_2(r) = 2 - 2^{1 - r}$. -/
theorem disjointKSumNormalizedWeight_two {r : ℕ} :
    disjointKSumNormalizedWeight 2 r = 2 - (2 : ℚ) ^ (1 - (r : ℤ)) := by
  rw [disjointKSumNormalizedWeight_def]
  have h_expand :
      (2 : ℚ) ^ ((r : ℤ) - 1) * (1 - (1 - (2 : ℚ) ^ (1 - (r : ℤ))) ^ 2) =
        2 * ((2 : ℚ) ^ ((r : ℤ) - 1) * (2 : ℚ) ^ (1 - (r : ℤ))) -
          ((2 : ℚ) ^ ((r : ℤ) - 1) * (2 : ℚ) ^ (1 - (r : ℤ))) * (2 : ℚ) ^ (1 - (r : ℤ)) := by
    ring
  have h_inv : (2 : ℚ) ^ ((r : ℤ) - 1) * (2 : ℚ) ^ (1 - (r : ℤ)) = 1 := by
    rw [← zpow_add₀ two_ne_zero]
    simp
  rw [h_expand, h_inv]
  ring

private lemma two_sub_zpow_eq_one_add_sum {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℚ) - (2 : ℚ) ^ (1 - (n : ℤ)) =
      1 + ∑ j ∈ Finset.Ico 1 n, (1 : ℚ) / (2 : ℚ) ^ j := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Nat.Ico_succ_right_eq_insert_Ico hm, sum_insert right_notMem_Ico, ← add_assoc,
      add_right_comm 1, ← ih]
    have h_step :
        (2 : ℚ) ^ (1 - (m : ℤ)) =
          (1 : ℚ) / (2 : ℚ) ^ m + (2 : ℚ) ^ (1 - ((m + 1 : ℕ) : ℤ)) := by
      have hm1 : (1 : ℚ) / (2 : ℚ) ^ m = (2 : ℚ) ^ (-(m : ℤ)) := by
        rw [one_div, zpow_neg, zpow_natCast]
      have hm2 : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by
        push_cast
        ring
      have hm3 : (1 : ℤ) - (m : ℤ) = -(m : ℤ) + 1 := by ring
      rw [hm1, hm2, hm3, zpow_add₀ two_ne_zero, zpow_one]
      ring
    linarith

/-- For $k = 2$ and $r \ge 1$, the normalized weight has the dyadic expansion
$\Sigma_2(r) = 1 + \sum_{j=1}^{r-1} 1 / 2^j$. -/
theorem disjointKSumNormalizedWeight_two_eq_one_add_sum {r : ℕ} (hr : 1 ≤ r) :
    disjointKSumNormalizedWeight 2 r =
      1 + ∑ j ∈ Finset.Ico 1 r, (1 : ℚ) / (2 : ℚ) ^ j := by
  rw [disjointKSumNormalizedWeight_two, two_sub_zpow_eq_one_add_sum hr]

/-- For $k = 2$ disjoint monomials of any degree $r$, the normalized weight satisfies
$\Sigma_2(r) < 2$. -/
theorem disjointKSumNormalizedWeight_two_lt_two {r : ℕ} :
    disjointKSumNormalizedWeight 2 r < 2 := by
  rw [disjointKSumNormalizedWeight_two]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (1 - (r : ℤ)) := zpow_pos two_pos _
  linarith

/-- For degree $r = 2$, the disjoint $k$-sum normalized weight simplifies to
$\Sigma_k(2) = 2 - 2^{1 - k}$. -/
theorem disjointKSumNormalizedWeight_deg_two {k : ℕ} :
    disjointKSumNormalizedWeight k 2 = 2 - (2 : ℚ) ^ (1 - (k : ℤ)) := by
  rw [disjointKSumNormalizedWeight_def]
  have h1 : (2 : ℚ) ^ (((2 : ℕ) : ℤ) - 1) = 2 := by norm_num
  have h2 : (1 : ℚ) - (2 : ℚ) ^ (1 - ((2 : ℕ) : ℤ)) = (2 : ℚ) ^ (-1 : ℤ) := by norm_num
  rw [h1, h2, ← zpow_natCast ((2 : ℚ) ^ (-1 : ℤ)) k, ← zpow_mul, mul_sub, mul_one,
    ← zpow_one_add₀ two_ne_zero]
  congr 2
  ring

/-- For degree $r = 2$ and $k \ge 1$, the normalized weight has the dyadic expansion
$\Sigma_k(2) = 1 + \sum_{j=1}^{k-1} 1 / 2^j$. -/
theorem disjointKSumNormalizedWeight_deg_two_eq_one_add_sum {k : ℕ} (hk : 1 ≤ k) :
    disjointKSumNormalizedWeight k 2 =
      1 + ∑ j ∈ Finset.Ico 1 k, (1 : ℚ) / (2 : ℚ) ^ j := by
  rw [disjointKSumNormalizedWeight_deg_two, two_sub_zpow_eq_one_add_sum hk]

/-- For degree $r = 2$, every disjoint $k$-sum has normalized weight $\Sigma_k(2) < 2$. -/
theorem disjointKSumNormalizedWeight_deg_two_lt_two {k : ℕ} :
    disjointKSumNormalizedWeight k 2 < 2 := by
  rw [disjointKSumNormalizedWeight_deg_two]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (1 - (k : ℤ)) := zpow_pos two_pos _
  linarith

/-- For fixed degree $r \ge 1$, the disjoint $k$-sum normalized weight $\Sigma_k(r)$ is monotone
nondecreasing in the number of summands $k$. -/
theorem disjointKSumNormalizedWeight_mono_left {k₁ k₂ r : ℕ} (hk : k₁ ≤ k₂) (hr : 1 ≤ r) :
    disjointKSumNormalizedWeight k₁ r ≤ disjointKSumNormalizedWeight k₂ r := by
  rw [disjointKSumNormalizedWeight_def, disjointKSumNormalizedWeight_def]
  have h_pos : (0 : ℚ) ≤ (2 : ℚ) ^ ((r : ℤ) - 1) := le_of_lt (zpow_pos two_pos _)
  have hu_pos : (0 : ℚ) < (2 : ℚ) ^ (1 - (r : ℤ)) := zpow_pos two_pos _
  have hu_le : (2 : ℚ) ^ (1 - (r : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hpow :
      (1 - (2 : ℚ) ^ (1 - (r : ℤ))) ^ k₂ ≤ (1 - (2 : ℚ) ^ (1 - (r : ℤ))) ^ k₁ :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hk
  exact mul_le_mul_of_nonneg_left (by linarith) h_pos

private lemma disjointKSumNormalizedWeight_three_eq (r : ℕ) :
    disjointKSumNormalizedWeight 3 r =
      3 - 3 * (2 : ℚ) ^ (1 - (r : ℤ)) + ((2 : ℚ) ^ (1 - (r : ℤ))) ^ 2 := by
  rw [disjointKSumNormalizedWeight_def]
  have h_inv : (2 : ℚ) ^ ((r : ℤ) - 1) * (2 : ℚ) ^ (1 - (r : ℤ)) = 1 := by
    rw [← zpow_add₀ two_ne_zero]
    simp
  calc
    (2 : ℚ) ^ ((r : ℤ) - 1) * (1 - (1 - (2 : ℚ) ^ (1 - (r : ℤ))) ^ 3)
      = ((2 : ℚ) ^ ((r : ℤ) - 1) * (2 : ℚ) ^ (1 - (r : ℤ))) *
          (3 - 3 * (2 : ℚ) ^ (1 - (r : ℤ)) + ((2 : ℚ) ^ (1 - (r : ℤ))) ^ 2) := by
        ring
    _ = 3 - 3 * (2 : ℚ) ^ (1 - (r : ℤ)) + ((2 : ℚ) ^ (1 - (r : ℤ))) ^ 2 := by
        rw [h_inv, one_mul]

/-- For $k \ge 3$ and $r \ge 3$ with $(k, r) \neq (3, 3)$, the normalized weight of a disjoint
$k$-sum satisfies $\Sigma_k(r) > 5 / 2$. -/
theorem five_halves_lt_disjointKSumNormalizedWeight {k r : ℕ} (hk : 3 ≤ k) (hr : 3 ≤ r)
    (hne : (k, r) ≠ (3, 3)) :
    (5 : ℚ) / 2 < disjointKSumNormalizedWeight k r := by
  rcases eq_or_lt_of_le hr with rfl | hr4
  · have hk4 : 4 ≤ k := by
      by_contra hlt
      have hk3 : k = 3 := by omega
      exact hne (Prod.ext hk3 rfl)
    have h43 : (5 : ℚ) / 2 < disjointKSumNormalizedWeight 4 3 := by
      norm_num [disjointKSumNormalizedWeight]
    exact lt_of_lt_of_le h43 (disjointKSumNormalizedWeight_mono_left hk4 (by omega))
  · have h3r : (5 : ℚ) / 2 < disjointKSumNormalizedWeight 3 r := by
      rw [disjointKSumNormalizedWeight_three_eq]
      have hu_pos : (0 : ℚ) < (2 : ℚ) ^ (1 - (r : ℤ)) := zpow_pos two_pos _
      have hu_sq_pos : (0 : ℚ) < ((2 : ℚ) ^ (1 - (r : ℤ))) ^ 2 := sq_pos_of_pos hu_pos
      have hu_le : (2 : ℚ) ^ (1 - (r : ℤ)) ≤ 1 / 8 := by
        have h_exp : (1 : ℤ) - (r : ℤ) ≤ -3 := by omega
        calc
          (2 : ℚ) ^ (1 - (r : ℤ)) ≤ (2 : ℚ) ^ (-3 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) h_exp
          _ = 1 / 8 := by norm_num
      linarith
    exact lt_of_lt_of_le h3r (disjointKSumNormalizedWeight_mono_left hk (by omega))

/-- For $k \ge 3$ and $r \ge 3$, every disjoint $k$-sum has normalized weight $\Sigma_k(r) > 2$. -/
theorem two_lt_disjointKSumNormalizedWeight {k r : ℕ} (hk : 3 ≤ k) (hr : 3 ≤ r) :
    2 < disjointKSumNormalizedWeight k r := by
  by_cases h : (k, r) = (3, 3)
  · rcases Prod.mk.injEq k r 3 3 |>.mp h with ⟨rfl, rfl⟩
    rw [disjointKSumNormalizedWeight_three_three_eq]
    norm_num
  · have h52 := five_halves_lt_disjointKSumNormalizedWeight hk hr h
    linarith

/-- Among all parameters $k \ge 1$ and $r \ge 1$, the disjoint $k$-sum normalized weight
$\Sigma_k(r)$ lies in the dyadic interval $[2, 5 / 2)$ if and only if $k = 3$ and $r = 3$. -/
theorem disjointKSumNormalizedWeight_mem_Ico_iff {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (2 ≤ disjointKSumNormalizedWeight k r ∧ disjointKSumNormalizedWeight k r < 5 / 2) ↔
      k = 3 ∧ r = 3 := by
  constructor
  · rintro ⟨hge, hlt⟩
    have hk3 : 3 ≤ k := by
      by_contra hlt_k
      have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl
      · rw [disjointKSumNormalizedWeight_one] at hge
        norm_num at hge
      · have := disjointKSumNormalizedWeight_two_lt_two (r := r)
        linarith
    have hr3 : 3 ≤ r := by
      by_contra hlt_r
      have : r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl
      · have hk_ne : k ≠ 0 := by omega
        simp [disjointKSumNormalizedWeight, zero_pow hk_ne] at hge
      · have := disjointKSumNormalizedWeight_deg_two_lt_two (k := k)
        linarith
    by_contra hne
    have hne_prod : (k, r) ≠ (3, 3) := by
      intro hprod
      rcases Prod.mk.injEq k r 3 3 |>.mp hprod with ⟨rfl, rfl⟩
      exact hne ⟨rfl, rfl⟩
    have hgt := five_halves_lt_disjointKSumNormalizedWeight hk3 hr3 hne_prod
    linarith
  · rintro ⟨rfl, rfl⟩
    rw [disjointKSumNormalizedWeight_three_three_eq]
    norm_num

/-- Unconstrained classification of the dyadic interval $[2, 5 / 2)$ for all $k, r \in \mathbb{N}$:
$\Sigma_k(r) \in [2, 5 / 2)$ if and only if $k = 3$ and $r = 3$. -/
theorem disjointKSumNormalizedWeight_mem_Ico_iff_all (k r : ℕ) :
    (2 ≤ disjointKSumNormalizedWeight k r ∧ disjointKSumNormalizedWeight k r < 5 / 2) ↔
      k = 3 ∧ r = 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [disjointKSumNormalizedWeight_def]
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · constructor
      · rintro ⟨hge, _⟩
        exfalso
        have h0 : disjointKSumNormalizedWeight k 0 ≤ 1 := by
          rw [disjointKSumNormalizedWeight_def]
          have hpow : (-1 : ℚ) ≤ (-1 : ℚ) ^ k := by
            rcases Nat.even_or_odd k with hk_even | hk_odd
            · rw [hk_even.neg_one_pow]
              norm_num
            · rw [hk_odd.neg_one_pow]
          have hval : (1 : ℚ) - (2 : ℚ) ^ (1 - ((0 : ℕ) : ℤ)) = -1 := by norm_num
          have hhalf : (2 : ℚ) ^ (((0 : ℕ) : ℤ) - 1) = 1 / 2 := by norm_num
          rw [hval, hhalf]
          linarith
        linarith
      · rintro ⟨_, hr0⟩
        omega
    · exact disjointKSumNormalizedWeight_mem_Ico_iff hk hr

/-- For all $k \ge 1$ and $r \ge 1$, the disjoint $k$-sum normalized weight satisfies
$\Sigma_k(r) < 2$ if and only if $k \in \{1, 2\}$ or $r \in \{1, 2\}$. -/
theorem disjointKSumNormalizedWeight_lt_two_iff {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    disjointKSumNormalizedWeight k r < 2 ↔ k = 1 ∨ k = 2 ∨ r = 1 ∨ r = 2 := by
  constructor
  · intro hlt
    by_contra hnot
    have hk3 : 3 ≤ k := by omega
    have hr3 : 3 ≤ r := by omega
    have hgt := two_lt_disjointKSumNormalizedWeight hk3 hr3
    linarith
  · rintro (rfl | rfl | rfl | rfl)
    · rw [disjointKSumNormalizedWeight_one]
      norm_num
    · exact disjointKSumNormalizedWeight_two_lt_two
    · have hk_ne : k ≠ 0 := by omega
      rw [disjointKSumNormalizedWeight_def]
      norm_num [zero_pow hk_ne]
    · exact disjointKSumNormalizedWeight_deg_two_lt_two

/-- Example 1 (`arXiv:2601.10362v1`, general disjoint cubic family): any three pairwise disjoint
cubic monomials $f_0, f_1, f_2$ in $m$ variables satisfy $\Sigma(P) = 37 / 16$ and
$16 \, \mathrm{wt}(P) = 37 \cdot 2^{m - 3}$. -/
theorem hammingNorm_disjointThreeCubics_of_pairwise_disjoint {m : ℕ}
    (f : Fin 3 → Finset (Fin m)) (hdeg : ∀ i : Fin 3, (f i).card = 3)
    (hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j))) :
    normalizedWeight 3 (factoredPolyEval ∅ f) = 37 / 16 ∧
      16 * hammingNorm (factoredPolyEval ∅ f) = 37 * 2 ^ (m - 3) := by
  have hnorm : normalizedWeight 3 (factoredPolyEval ∅ f) = 37 / 16 := by
    rw [normalizedWeight_factoredPolyEval_empty_of_pairwise_disjoint f hdeg hdisj,
      disjointKSumNormalizedWeight_three_three_eq]
  refine ⟨hnorm, ?_⟩
  have hm9 : 9 ≤ m := by simpa using mul_le_of_pairwise_disjoint hdeg hdisj
  apply Nat.cast_injective (R := ℚ)
  have hwt := hammingNorm_eq_mul_normalizedWeight 3 (factoredPolyEval ∅ f)
  rw [hnorm] at hwt
  have hexp : ((m : ℤ) - ((3 : ℕ) : ℤ)) = ((m - 3 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast] at hwt
  push_cast
  rw [hwt]
  ring

/-- Example 1 (`arXiv:2601.10362v1`, arbitrary $m \ge 9$): three pairwise disjoint cubic monomials
$X_0 X_1 X_2 + X_3 X_4 X_5 + X_6 X_7 X_8$ in $m \ge 9$ variables satisfy
$\Sigma(P) = 37 / 16$ and $16 \, \mathrm{wt}(P) = 37 \cdot 2^{m - 3}$. -/
theorem hammingNorm_disjointThreeCubics_of_nine_le {m : ℕ} (hm : 9 ≤ m) :
    let f : Fin 3 → Finset (Fin m) :=
      ![{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩},
        {⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩},
        {⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩}]
    normalizedWeight 3 (factoredPolyEval ∅ f) = 37 / 16 ∧
      16 * hammingNorm (factoredPolyEval ∅ f) = 37 * 2 ^ (m - 3) := by
  intro f
  have hdeg : ∀ i : Fin 3, (f i).card = 3 := by
    intro i
    fin_cases i <;>
    · dsimp [f]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [Fin.ext_iff]
  have hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, disjoint_left, Fin.ext_iff] <;> omega
  exact hammingNorm_disjointThreeCubics_of_pairwise_disjoint f hdeg hdisj

/-- Example 1 (`arXiv:2601.10362v1`): three pairwise disjoint cubic monomials
$X_0 X_1 X_2 + X_3 X_4 X_5 + X_6 X_7 X_8$ in $m = 9$ variables have normalized weight $37 / 16$
and Hamming weight $148 = (37 / 16) \cdot 2^{9 - 3}$. -/
theorem hammingNorm_disjointThreeCubics_eq :
    let f : Fin 3 → Finset (Fin 9) := ![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}]
    normalizedWeight 3 (factoredPolyEval ∅ f) = 37 / 16 ∧
      hammingNorm (factoredPolyEval ∅ f) = 148 := by
  intro f
  have hdeg : ∀ i : Fin 3, (f i).card = 3 := by
    intro i
    fin_cases i <;> decide
  have hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  refine ⟨?_, ?_⟩
  · rw [normalizedWeight_factoredPolyEval_empty_of_pairwise_disjoint f hdeg hdisj,
      disjointKSumNormalizedWeight_three_three_eq]
  · have hnat := two_mul_hammingNorm_factoredPolyEval_empty_nat (by norm_num) f hdeg hdisj
    norm_num at hnat
    omega

/-- Small-domain benchmark check ($m = 4$): direct enumeration of $x_0 x_1 + x_2 x_3$ on
$(\mathrm{Fin}\, 4 \to \mathbb{F}_2)$ gives Hamming weight $6 = \frac{3}{2} \cdot 2^{4 - 2}$. -/
theorem hammingNorm_disjointTwoQuadratics_eq :
    let f : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
    hammingNorm (factoredPolyEval ∅ f) = 6 ∧
      normalizedWeight 2 (factoredPolyEval ∅ f) = 3 / 2 := by
  intro f
  have hdeg : ∀ i : Fin 2, (f i).card = 2 := by
    intro i
    fin_cases i <;> decide
  have hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hwt : hammingNorm (factoredPolyEval ∅ f) = 6 := by
    have hnat := two_mul_hammingNorm_factoredPolyEval_empty_nat (by norm_num) f hdeg hdisj
    norm_num at hnat
    omega
  refine ⟨hwt, ?_⟩
  rw [normalizedWeight_factoredPolyEval_empty_of_pairwise_disjoint f hdeg hdisj]
  norm_num [disjointKSumNormalizedWeight]

end DisjointKSums

end Papers.arxiv_2601_10362
