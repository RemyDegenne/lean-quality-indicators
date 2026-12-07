module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Anderson Pinheiro, Marcelo Firer,
   "Classification of poset-block spaces admitting MacWilliams-type identity", arXiv:1202.6409
   (v1), https://arxiv.org/abs/1202.6409, DOI: https://doi.org/10.1109/TIT.2012.2210192.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1202_6409.Necessary
public import Papers.arxiv_1202_6409.Sufficient
public import TauCeti.InformationTheory.Coding.Krawtchouk

import Mathlib.Algebra.Polynomial.Roots

/-!
# Classification and Dual Weight Distribution for Poset-Block Codes

Formalization of the complete MacWilliams classification and Section 2.3 (relationship between
weight distributions) of Pinheiro and Firer (2012), *Classification of poset-block spaces
admitting MacWilliams-type identity* (`arXiv:1202.6409v1`):

1. **Main classification**: `classification_iff`, combining `necessary_cond` and
   `sufficient_cond`.
2. **Krawtchouk bridge**: polynomial generating-function identity `krawtchouk_generating_poly`
   and complex specialization `krawtchouk_eval_complex` for `TauCeti.krawtchouk`.
3. **Dual weight polynomial identity (Lemma 11, `lema1j`)**: `krawtchoukWeightSum`, `lema1j`, and
   `lema1j_of_admitsMacWilliams`.
4. **Main weight distribution theorem and specializations**:
   `natCard_subcodeLevel_eq_sum_weightDistribution`, `dualWeightPoly_decomposition`,
   `natCard_mul_weightDistribution_euclideanDual`, `weightDistribution_euclideanDual`,
   `weightDistribution_euclideanDual_of_admitsMacWilliams`,
   `weightDistribution_euclideanDual_unitBlock`, and
   `weightDistribution_euclideanDual_discreteOrder`.

All results are proved under standard Lean axioms.

## Source correspondence

* `bare_jrnl.tex`, Section 2 (Theorems 1–2) and Section 2.3 (`L587-664`: Eq. (18), Lemma 11,
  Eq. (19), Eq. (24), Theorem 3, unit-block remark, and antichain remark).
-/

public section

namespace Papers.arxiv_1202_6409

open Finset Order PosetBlock

/-! ### 1. Main Classification Theorem -/

/-- A poset-block space `(ι, P, π)` with strictly positive block lengths admits a
MacWilliams-type identity over a finite field `F` if and only if `P` is hierarchical and blocks
at each level of `P` have equal dimensions. -/
theorem classification_iff (F : Type*) [Field F] [Finite F] {ι : Type*} [Fintype ι]
    {P : PartialOrder ι} {π : ι → ℕ} (hπ : ∀ j, 0 < π j) :
    AdmitsMacWilliamsIdentity F P π ↔ IsHierarchical P ∧ EqualLevelDims P π :=
  ⟨necessary_cond F hπ, fun ⟨hP, hπeq⟩ ↦ sufficient_cond F hP hπeq⟩

/-! ### 2. Krawtchouk Generating Function Bridge -/

private lemma sum_range_succ_eq_zero_add_Icc {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 n, f k := by
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Finset.mem_Icc] at hk; omega⟩) (fun _ _ ↦ rfl)
  rw [Finset.mem_range] at hk
  rw [Finset.mem_Icc]
  omega

/-- Finite polynomial generating-function identity for `TauCeti.krawtchouk` when `j ≤ n`. -/
theorem krawtchouk_generating_poly (q n j : ℕ) (hj : j ≤ n) :
    (1 + ((q : Polynomial ℤ) - 1) * Polynomial.X) ^ (n - j) * (1 - Polynomial.X) ^ j =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (TauCeti.krawtchouk q n k j) * Polynomial.X ^ k := by
  ext k
  rw [TauCeti.coeff_krawtchouk_generating, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk
    exact TauCeti.krawtchouk_eq_zero_of_lt q n k j hj hk

/-- Complex evaluation of the Krawtchouk generating function for `j ≤ n`. -/
theorem krawtchouk_eval_complex (q n j : ℕ) (hj : j ≤ n) (x : ℂ) :
    (1 + ((q : ℂ) - 1) * x) ^ (n - j) * (1 - x) ^ j =
      ∑ k ∈ Finset.range (n + 1), (TauCeti.krawtchouk q n k j : ℂ) * x ^ k := by
  have h := congrArg
    (fun p : Polynomial ℤ ↦ Polynomial.eval x (Polynomial.map (Int.castRingHom ℂ) p))
    (krawtchouk_generating_poly q n j hj)
  simpa [Polynomial.map_sum, Polynomial.eval_finsetSum] using h

/-! ### 3. Krawtchouk Weight Sum and Dual Weight Polynomial Identity (Lemma 11, `lema1j`) -/

/-- The Krawtchouk-weighted level-`i` codeword count sum
`∑ j ∈ Icc 1 m_i, A_{r_i + j}(C) * K_k^{(q^{d_i})}(j)` for a linear poset-block code `C`. -/
noncomputable def krawtchoukWeightSum {ι F : Type*} [Fintype ι] [Field F]
    (P : PartialOrder ι) (π : ι → ℕ) (C : TauCeti.LinearCode F ((j : ι) × Fin (π j)))
    (i k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 (levelCard P i),
    (posetBlockWeightDistribution P π (C : Set (((j : ι) × Fin (π j)) → F))
        (prefixLevelCard P (i - 1) + j) : ℤ) *
      TauCeti.krawtchouk ((Nat.card F) ^ commonBlockDim P π i) (levelCard P i) k j

/-- Definitional unfolding of `krawtchoukWeightSum`. -/
theorem krawtchoukWeightSum_def {ι F : Type*} [Fintype ι] [Field F]
    (P : PartialOrder ι) (π : ι → ℕ) (C : TauCeti.LinearCode F ((j : ι) × Fin (π j)))
    (i k : ℕ) :
    krawtchoukWeightSum P π C i k =
      ∑ j ∈ Finset.Icc 1 (levelCard P i),
        (posetBlockWeightDistribution P π (C : Set (((j : ι) × Fin (π j)) → F))
            (prefixLevelCard P (i - 1) + j) : ℤ) *
          TauCeti.krawtchouk ((Nat.card F) ^ commonBlockDim P π i) (levelCard P i) k j := by
  rfl

private lemma krawtchoukWeightSum_zero {ι F : Type*} [Fintype ι] {P : PartialOrder ι}
    (hP : IsHierarchical P) (π : ι → ℕ) [Field F] [Finite F]
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) {i : ℕ} (hi1 : 1 ≤ i) :
    krawtchoukWeightSum P π C i 0 =
      (Nat.card (subcodeLevel P π C i) : ℤ) - (Nat.card (subcodeLevel P π C (i - 1)) : ℤ) := by
  rw [krawtchoukWeightSum_def]
  simp_rw [TauCeti.krawtchouk_zero, mul_one]
  have heval :
      (levelWeightEnumerator P π C i).eval (1 : ℤ) =
        ∑ j ∈ Finset.Icc 1 (levelCard P i),
          (posetBlockWeightDistribution P π (C : Set (((j : ι) × Fin (π j)) → F))
            (prefixLevelCard P (i - 1) + j) : ℤ) := by
    rw [levelWeightEnumerator_def, ite_eq_right_iff.mpr (by omega), Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hci := natCard_subcodeLevel_eq_sum_eval_one hP π C i
  have hprev := natCard_subcodeLevel_eq_sum_eval_one hP π C (i - 1)
  rw [Nat.sub_add_cancel hi1] at hprev
  rw [Finset.sum_range_succ] at hci
  rw [← heval]
  omega

/-- Polynomial identity expressing `|C| * W_{C⊥,(dualOrder P,π)}(x)` in terms of
`krawtchoukWeightSum` and the subcode cardinalities `|C_{i-1}|` when `P` is hierarchical and
`π` has equal block dimensions at each level. -/
theorem lema1j {ι F : Type*} [Fintype ι] {P : PartialOrder ι} (hP : IsHierarchical P)
    {π : ι → ℕ} (hπ : EqualLevelDims P π) [Field F] [Finite F]
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) :
    (Nat.card C : Polynomial ℤ) *
        posetBlockWeightPolynomial (PosetBlock.dualOrder P) π
          (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F)) =
      (Nat.card C : Polynomial ℤ) +
        ∑ i ∈ Finset.Icc 1 (posetHeight P),
          Polynomial.C ((Nat.card F : ℤ) ^ suffixLevelDim P π i) *
            Polynomial.X ^ suffixLevelCard P i *
            ∑ k ∈ Finset.Icc 1 (levelCard P i),
              Polynomial.C (krawtchoukWeightSum P π C i k +
                ((levelCard P i).choose k : ℤ) *
                  ((Nat.card F : ℤ) ^ commonBlockDim P π i - 1) ^ k *
                  (Nat.card (subcodeLevel P π C (i - 1)) : ℤ)) *
                Polynomial.X ^ k := by
  classical
  let pL : Polynomial ℂ := Polynomial.map (Int.castRingHom ℂ)
    ((Nat.card C : Polynomial ℤ) *
      posetBlockWeightPolynomial (PosetBlock.dualOrder P) π
        (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F)))
  let pR : Polynomial ℂ := Polynomial.map (Int.castRingHom ℂ)
    ((Nat.card C : Polynomial ℤ) +
      ∑ i ∈ Finset.Icc 1 (posetHeight P),
        Polynomial.C ((Nat.card F : ℤ) ^ suffixLevelDim P π i) *
          Polynomial.X ^ suffixLevelCard P i *
          ∑ k ∈ Finset.Icc 1 (levelCard P i),
            Polynomial.C (krawtchoukWeightSum P π C i k +
              ((levelCard P i).choose k : ℤ) *
                ((Nat.card F : ℤ) ^ commonBlockDim P π i - 1) ^ k *
                (Nat.card (subcodeLevel P π C (i - 1)) : ℤ)) *
              Polynomial.X ^ k)
  let bad : Finset ℂ :=
    {0, 1} ∪ (Finset.Icc 1 (posetHeight P)).image
      fun i ↦ -(1 : ℂ) / ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1)
  obtain ⟨χ, _, hχ⟩ := exists_nontrivial_unitNormAddChar F
  have heval : ∀ x ∈ (bad : Set ℂ)ᶜ, Polynomial.eval x pL = Polynomial.eval x pR := by
    intro x hx
    rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image] at hx
    have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl (Or.inl h))
    have hx1 : x ≠ 1 := fun h ↦ hx (Or.inl (Or.inr h))
    have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have hxγ : ∀ i ∈ Finset.Icc 1 (posetHeight P),
        1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x ≠ 0 := by
      intro i hi heq
      have hmul : ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x = -1 :=
        eq_neg_of_add_eq_zero_right heq
      have hγ0 : (Nat.card F : ℂ) ^ commonBlockDim P π i - 1 ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hmul
        norm_num at hmul
      apply hx
      exact Or.inr ⟨i, hi, (div_eq_iff hγ0).mpr (by rw [mul_comm]; exact hmul.symm)⟩
    have hC0 : (Nat.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hdual :
        Polynomial.eval x pL =
          ∑ u ∈ (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
            hadamardTransform χ (dualWeightFactor P π x (fun _ ↦ 1)) u := by
      have hsum := sum_dual_dualWeightFactor hP π C x (fun _ ↦ (1 : ℂ))
      rw [leveledWeightEnumerator_ones] at hsum
      rw [discretePoissonSummation hχ C (dualWeightFactor P π x (fun _ ↦ 1))] at hsum
      have hmul :
          (Nat.card C : ℂ) *
              Polynomial.eval x (Polynomial.map (Int.castRingHom ℂ)
                (posetBlockWeightPolynomial (PosetBlock.dualOrder P) π
                  (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F)))) =
            ∑ u ∈ (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
              hadamardTransform χ (dualWeightFactor P π x (fun _ ↦ 1)) u := by
        rw [← hsum, mul_inv_cancel_left₀ hC0]
      simpa [pL] using hmul
    rw [hdual, sum_hadamardTransform_dualWeightFactor hP hπ hχ C hx0 hx1 hxγ (fun _ ↦ 1)]
    have hterm1 :
        (x / (1 - x)) ^ Fintype.card ι *
            ∑ i ∈ Finset.Icc 1 (posetHeight P),
              macWilliamsCoeffA P π F x i * 1 *
                Polynomial.eval (qTransformRatio P π F x i)
                  (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i)) =
          ∑ i ∈ Finset.Icc 1 (posetHeight P),
            (Nat.card F : ℂ) ^ suffixLevelDim P π i * x ^ suffixLevelCard P i *
              ((Nat.card (subcodeLevel P π C i) : ℂ) -
                (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) +
                ∑ k ∈ Finset.Icc 1 (levelCard P i),
                  (krawtchoukWeightSum P π C i k : ℂ) * x ^ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hγ := hxγ i hi
      let q_i : ℕ := (Nat.card F) ^ commonBlockDim P π i
      let m_i : ℕ := levelCard P i
      let r_i : ℕ := prefixLevelCard P (i - 1)
      let s_i : ℕ := suffixLevelCard P i
      let s_prev : ℕ := suffixLevelCard P (i - 1)
      let b_i : ℕ := suffixLevelDim P π i
      have hs_prev : s_prev = s_i + m_i := by
        have hs := suffixLevelCard_sub_succ P (i - 1)
        rwa [Nat.sub_add_cancel hi1] at hs
      have hm_eq : Fintype.card ι = s_i + m_i + r_i := by
        have hm := suffixLevelCard_add_prefixLevelCard P (i - 1)
        change s_prev + r_i = Fintype.card ι at hm
        omega
      have hm_sub : Fintype.card ι - s_i = r_i + m_i := by omega
      have hLW :
          Polynomial.eval (qTransformRatio P π F x i)
              (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i)) =
            ∑ j ∈ Finset.Icc 1 m_i,
              (posetBlockWeightDistribution P π
                  (C : Set (((j : ι) × Fin (π j)) → F)) (r_i + j) : ℂ) *
                qTransformRatio P π F x i ^ (r_i + j) := by
        rw [levelWeightEnumerator_def, ite_eq_right_iff.mpr (by omega),
          Polynomial.map_sum, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [r_i]
      rw [hLW, Finset.mul_sum, Finset.mul_sum]
      have hfactor :
          ∑ j ∈ Finset.Icc 1 m_i,
              (x / (1 - x)) ^ Fintype.card ι *
                (macWilliamsCoeffA P π F x i * 1 *
                  ((posetBlockWeightDistribution P π
                      (C : Set (((j : ι) × Fin (π j)) → F)) (r_i + j) : ℂ) *
                    qTransformRatio P π F x i ^ (r_i + j))) =
            ∑ j ∈ Finset.Icc 1 m_i,
              (Nat.card F : ℂ) ^ b_i * x ^ s_i *
                ((posetBlockWeightDistribution P π
                    (C : Set (((j : ι) × Fin (π j)) → F)) (r_i + j) : ℂ) *
                  ((1 + ((q_i : ℂ) - 1) * x) ^ (m_i - j) * (1 - x) ^ j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m_i := (Finset.mem_Icc.mp hj).2
        have hpow_eq :
            (x / (1 - x)) ^ Fintype.card ι *
                (macWilliamsCoeffA P π F x i * qTransformRatio P π F x i ^ (r_i + j)) =
              (Nat.card F : ℂ) ^ b_i * x ^ s_i *
                ((1 + ((q_i : ℂ) - 1) * x) ^ (m_i - j) * (1 - x) ^ j) := by
          have hs_prev' : suffixLevelCard P (i - 1) = s_i + m_i := hs_prev
          have hm_sub' : Fintype.card ι - suffixLevelCard P i = r_i + m_i := hm_sub
          rw [macWilliamsCoeffA_def, qTransformRatio_def, hm_sub', hm_eq, hs_prev']
          change (x / (1 - x)) ^ (s_i + m_i + r_i) *
              ((Nat.card F : ℂ) ^ b_i *
                ((1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) / x) ^ (r_i + m_i) *
                (1 - x) ^ (s_i + m_i) *
                ((1 - x) / (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x)) ^
                  (r_i + j)) =
            (Nat.card F : ℂ) ^ b_i * x ^ s_i *
              ((1 + ((q_i : ℂ) - 1) * x) ^ (m_i - j) * (1 - x) ^ j)
          have hq_eq : (q_i : ℂ) = (Nat.card F : ℂ) ^ commonBlockDim P π i := by
            simp [q_i]
          have hpow_x : x ^ (s_i + m_i + r_i) / x ^ (r_i + m_i) = x ^ s_i := by
            rw [div_eq_iff (pow_ne_zero _ hx0), ← pow_add,
              show s_i + m_i + r_i = s_i + (r_i + m_i) by omega]
          have hpow_1mx :
              (1 - x) ^ (s_i + m_i) * (1 - x) ^ (r_i + j) / (1 - x) ^ (s_i + m_i + r_i) =
                (1 - x) ^ j := by
            rw [div_eq_iff (pow_ne_zero _ h1mx), ← pow_add, ← pow_add,
              show s_i + m_i + (r_i + j) = j + (s_i + m_i + r_i) by omega]
          have hpow_g :
              (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^ (r_i + m_i) /
                  (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^ (r_i + j) =
                (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^ (m_i - j) := by
            rw [div_eq_iff (pow_ne_zero _ hγ), ← pow_add,
              show r_i + m_i = m_i - j + (r_i + j) by omega]
          simp only [div_pow]
          calc
            x ^ (s_i + m_i + r_i) / (1 - x) ^ (s_i + m_i + r_i) *
                ((Nat.card F : ℂ) ^ b_i *
                  ((1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^ (r_i + m_i) /
                    x ^ (r_i + m_i)) *
                  (1 - x) ^ (s_i + m_i) *
                  ((1 - x) ^ (r_i + j) /
                    (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^ (r_i + j)))
                = (Nat.card F : ℂ) ^ b_i *
                    (x ^ (s_i + m_i + r_i) / x ^ (r_i + m_i)) *
                    ((1 - x) ^ (s_i + m_i) * (1 - x) ^ (r_i + j) /
                      (1 - x) ^ (s_i + m_i + r_i)) *
                    ((1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^ (r_i + m_i) /
                      (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^ (r_i + j)) := by
                  ring
            _ = _ := by rw [hpow_x, hpow_1mx, hpow_g, hq_eq]; ring
        calc
          (x / (1 - x)) ^ Fintype.card ι *
              (macWilliamsCoeffA P π F x i * 1 *
                ((posetBlockWeightDistribution P π
                    (C : Set (((j : ι) × Fin (π j)) → F)) (r_i + j) : ℂ) *
                  qTransformRatio P π F x i ^ (r_i + j)))
              = (posetBlockWeightDistribution P π
                    (C : Set (((j : ι) × Fin (π j)) → F)) (r_i + j) : ℂ) *
                  ((x / (1 - x)) ^ Fintype.card ι *
                    (macWilliamsCoeffA P π F x i * qTransformRatio P π F x i ^ (r_i + j))) := by
                ring
          _ = (posetBlockWeightDistribution P π
                  (C : Set (((j : ι) × Fin (π j)) → F)) (r_i + j) : ℂ) *
                ((Nat.card F : ℂ) ^ b_i * x ^ s_i *
                  ((1 + ((q_i : ℂ) - 1) * x) ^ (m_i - j) * (1 - x) ^ j)) := by
                rw [hpow_eq]
          _ = _ := by ring
      rw [hfactor, ← Finset.mul_sum]
      have hkraw :
          ∑ j ∈ Finset.Icc 1 m_i,
              (posetBlockWeightDistribution P π
                  (C : Set (((j : ι) × Fin (π j)) → F)) (r_i + j) : ℂ) *
                ((1 + ((q_i : ℂ) - 1) * x) ^ (m_i - j) * (1 - x) ^ j) =
            (Nat.card (subcodeLevel P π C i) : ℂ) -
              (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) +
              ∑ k ∈ Finset.Icc 1 m_i, (krawtchoukWeightSum P π C i k : ℂ) * x ^ k := by
        have hexp :
            ∑ j ∈ Finset.Icc 1 m_i,
                (posetBlockWeightDistribution P π
                    (C : Set (((j : ι) × Fin (π j)) → F)) (r_i + j) : ℂ) *
                  ((1 + ((q_i : ℂ) - 1) * x) ^ (m_i - j) * (1 - x) ^ j) =
              ∑ j ∈ Finset.Icc 1 m_i,
                ∑ k ∈ Finset.range (m_i + 1),
                  (posetBlockWeightDistribution P π
                      (C : Set (((j : ι) × Fin (π j)) → F)) (r_i + j) : ℂ) *
                    (TauCeti.krawtchouk q_i m_i k j : ℂ) * x ^ k := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [krawtchouk_eval_complex q_i m_i j (Finset.mem_Icc.mp hj).2 x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hexp, Finset.sum_comm]
        have hswap :
            ∑ k ∈ Finset.range (m_i + 1),
                ∑ j ∈ Finset.Icc 1 m_i,
                  (posetBlockWeightDistribution P π
                      (C : Set (((j : ι) × Fin (π j)) → F)) (r_i + j) : ℂ) *
                    (TauCeti.krawtchouk q_i m_i k j : ℂ) * x ^ k =
              ∑ k ∈ Finset.range (m_i + 1), (krawtchoukWeightSum P π C i k : ℂ) * x ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_mul, krawtchoukWeightSum_def]
          simp [q_i, m_i, r_i]
        rw [hswap, sum_range_succ_eq_zero_add_Icc, pow_zero, mul_one]
        have hk0 := congrArg (Int.cast (R := ℂ)) (krawtchoukWeightSum_zero hP π C hi1)
        simp only [Int.cast_sub, Int.cast_natCast] at hk0
        rw [hk0]
      rw [hkraw]
    have hterm2 :
        (∑ i ∈ Finset.Icc 1 (posetHeight P),
            1 * macWilliamsCoeffC P π F x i * (Nat.card (subcodeLevel P π C (i - 1)) : ℂ)) -
          (∑ i ∈ Finset.Icc 1 (posetHeight P),
            1 * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
              (Nat.card (subcodeLevel P π C i) : ℂ)) =
          ∑ i ∈ Finset.Icc 1 (posetHeight P),
            (Nat.card F : ℂ) ^ suffixLevelDim P π i * x ^ suffixLevelCard P i *
              ((Nat.card (subcodeLevel P π C (i - 1)) : ℂ) -
                (Nat.card (subcodeLevel P π C i) : ℂ) +
                ∑ k ∈ Finset.Icc 1 (levelCard P i),
                  ((levelCard P i).choose k : ℂ) *
                    ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) ^ k *
                    (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) * x ^ k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hγ := hxγ i hi
      let m_i : ℕ := levelCard P i
      let γ : ℂ := (Nat.card F : ℂ) ^ commonBlockDim P π i - 1
      have hdivQ : (1 - x) / qTransformRatio P π F x i = 1 + γ * x := by
        rw [qTransformRatio_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ h1mx]
      have hbin :
          (1 + γ * x) ^ m_i =
            1 + ∑ k ∈ Finset.Icc 1 m_i, (m_i.choose k : ℂ) * γ ^ k * x ^ k := by
        rw [add_comm 1 (γ * x), add_pow]
        simp only [one_pow, mul_one]
        rw [sum_range_succ_eq_zero_add_Icc]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
      rw [macWilliamsCoeffC_def, hdivQ, hbin]
      dsimp only [m_i, γ]
      set A : ℂ := x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i
      set S : ℂ := ∑ k ∈ Finset.Icc 1 (levelCard P i),
        ((levelCard P i).choose k : ℂ) *
          ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) ^ k * x ^ k
      have hsum_s :
          A * S * (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) =
            (Nat.card F : ℂ) ^ suffixLevelDim P π i * x ^ suffixLevelCard P i *
              ∑ k ∈ Finset.Icc 1 (levelCard P i),
                ((levelCard P i).choose k : ℂ) *
                  ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) ^ k *
                  (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) * x ^ k := by
        dsimp only [A, S]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      calc
        1 * (A * (1 + S)) * (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) -
            1 * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
              (Nat.card (subcodeLevel P π C i) : ℂ)
            = (Nat.card F : ℂ) ^ suffixLevelDim P π i * x ^ suffixLevelCard P i *
                ((Nat.card (subcodeLevel P π C (i - 1)) : ℂ) -
                  (Nat.card (subcodeLevel P π C i) : ℂ)) +
              A * S * (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) := by
                dsimp only [A]; ring
        _ = _ := by rw [hsum_s, ← mul_add]
    have hcombine :
        (Nat.card C : ℂ) * 1 +
            ∑ i ∈ Finset.Icc 1 (posetHeight P),
              (Nat.card F : ℂ) ^ suffixLevelDim P π i * x ^ suffixLevelCard P i *
                ((Nat.card (subcodeLevel P π C i) : ℂ) -
                  (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) +
                  ∑ k ∈ Finset.Icc 1 (levelCard P i),
                    (krawtchoukWeightSum P π C i k : ℂ) * x ^ k) +
            ∑ i ∈ Finset.Icc 1 (posetHeight P),
              (Nat.card F : ℂ) ^ suffixLevelDim P π i * x ^ suffixLevelCard P i *
                ((Nat.card (subcodeLevel P π C (i - 1)) : ℂ) -
                  (Nat.card (subcodeLevel P π C i) : ℂ) +
                  ∑ k ∈ Finset.Icc 1 (levelCard P i),
                    ((levelCard P i).choose k : ℂ) *
                      ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) ^ k *
                      (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) * x ^ k) =
          Polynomial.eval x pR := by
      rw [add_assoc, ← Finset.sum_add_distrib]
      have hsum :
          ∑ i ∈ Finset.Icc 1 (posetHeight P),
              ((Nat.card F : ℂ) ^ suffixLevelDim P π i * x ^ suffixLevelCard P i *
                  ((Nat.card (subcodeLevel P π C i) : ℂ) -
                    (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) +
                    ∑ k ∈ Finset.Icc 1 (levelCard P i),
                      (krawtchoukWeightSum P π C i k : ℂ) * x ^ k) +
                (Nat.card F : ℂ) ^ suffixLevelDim P π i * x ^ suffixLevelCard P i *
                  ((Nat.card (subcodeLevel P π C (i - 1)) : ℂ) -
                    (Nat.card (subcodeLevel P π C i) : ℂ) +
                    ∑ k ∈ Finset.Icc 1 (levelCard P i),
                      ((levelCard P i).choose k : ℂ) *
                        ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) ^ k *
                        (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) * x ^ k)) =
            ∑ i ∈ Finset.Icc 1 (posetHeight P),
              (Nat.card F : ℂ) ^ suffixLevelDim P π i * x ^ suffixLevelCard P i *
                ∑ k ∈ Finset.Icc 1 (levelCard P i),
                  ((krawtchoukWeightSum P π C i k : ℂ) +
                    ((levelCard P i).choose k : ℂ) *
                      ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) ^ k *
                      (Nat.card (subcodeLevel P π C (i - 1)) : ℂ)) * x ^ k := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc
          _ = (Nat.card F : ℂ) ^ suffixLevelDim P π i * x ^ suffixLevelCard P i *
                ((∑ k ∈ Finset.Icc 1 (levelCard P i),
                    (krawtchoukWeightSum P π C i k : ℂ) * x ^ k) +
                  ∑ k ∈ Finset.Icc 1 (levelCard P i),
                    ((levelCard P i).choose k : ℂ) *
                      ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) ^ k *
                      (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) * x ^ k) := by ring
          _ = _ := by
                rw [← Finset.sum_add_distrib]
                congr 1
                refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum]
      simp [pR, Polynomial.map_sum, Polynomial.eval_finsetSum]
    calc
      (Nat.card C : ℂ) * 1 +
          (x / (1 - x)) ^ Fintype.card ι *
            ∑ i ∈ Finset.Icc 1 (posetHeight P),
              macWilliamsCoeffA P π F x i * 1 *
                Polynomial.eval (qTransformRatio P π F x i)
                  (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i)) +
          ∑ i ∈ Finset.Icc 1 (posetHeight P),
            1 * macWilliamsCoeffC P π F x i * (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) -
          ∑ i ∈ Finset.Icc 1 (posetHeight P),
            1 * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
              (Nat.card (subcodeLevel P π C i) : ℂ)
          = (Nat.card C : ℂ) * 1 +
              (x / (1 - x)) ^ Fintype.card ι *
                ∑ i ∈ Finset.Icc 1 (posetHeight P),
                  macWilliamsCoeffA P π F x i * 1 *
                    Polynomial.eval (qTransformRatio P π F x i)
                      (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i)) +
              ((∑ i ∈ Finset.Icc 1 (posetHeight P),
                  1 * macWilliamsCoeffC P π F x i *
                    (Nat.card (subcodeLevel P π C (i - 1)) : ℂ)) -
                ∑ i ∈ Finset.Icc 1 (posetHeight P),
                  1 * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
                    (Nat.card (subcodeLevel P π C i) : ℂ)) := by ring
      _ = _ := by rw [hterm1, hterm2, hcombine]
  have hinf : Set.Infinite {x : ℂ | Polynomial.eval x pL = Polynomial.eval x pR} :=
    bad.finite_toSet.infinite_compl.mono heval
  have hp_eq : pL = pR := Polynomial.eq_of_infinite_eval_eq pL pR hinf
  exact Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hp_eq

/-- Dual weight polynomial identity (Lemma 11, Eq. (19)) deduced from
`AdmitsMacWilliamsIdentity`. -/
theorem lema1j_of_admitsMacWilliams {ι F : Type*} [Fintype ι] {P : PartialOrder ι}
    {π : ι → ℕ} (hπ : ∀ j, 0 < π j) [Field F] [Finite F]
    (hMW : AdmitsMacWilliamsIdentity F P π)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) :
    (Nat.card C : Polynomial ℤ) *
        posetBlockWeightPolynomial (PosetBlock.dualOrder P) π
          (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F)) =
      (Nat.card C : Polynomial ℤ) +
        ∑ i ∈ Finset.Icc 1 (posetHeight P),
          Polynomial.C ((Nat.card F : ℤ) ^ suffixLevelDim P π i) *
            Polynomial.X ^ suffixLevelCard P i *
            ∑ k ∈ Finset.Icc 1 (levelCard P i),
              Polynomial.C (krawtchoukWeightSum P π C i k +
                ((levelCard P i).choose k : ℤ) *
                  ((Nat.card F : ℤ) ^ commonBlockDim P π i - 1) ^ k *
                  (Nat.card (subcodeLevel P π C (i - 1)) : ℤ)) *
                Polynomial.X ^ k :=
  let ⟨hP, hπeq⟩ := necessary_cond F hπ hMW
  lema1j hP hπeq C

/-! ### 4. Main Dual Weight Distribution Theorem and Specializations -/

private lemma sum_Icc_prefixLevelCard {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (P : PartialOrder ι) (n : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (levelCard P i),
        f (prefixLevelCard P (i - 1) + j) =
      ∑ w ∈ Finset.Icc 1 (prefixLevelCard P n), f w := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    have hpart : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hpart, Finset.sum_insert hnot, ih]
    have htop :
        ∑ j ∈ Finset.Icc 1 (levelCard P (n + 1)), f (prefixLevelCard P n + j) =
          ∑ w ∈ Finset.Ioc (prefixLevelCard P n) (prefixLevelCard P (n + 1)), f w := by
      refine Finset.sum_bij (fun j _ ↦ prefixLevelCard P n + j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ by omega) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hj
        rw [Finset.mem_Ioc, prefixLevelCard_succ]
        omega
      · rw [Finset.mem_Ioc, prefixLevelCard_succ] at hw
        exact ⟨w - prefixLevelCard P n, Finset.mem_Icc.mpr (by omega), by omega⟩
    have hle : prefixLevelCard P n ≤ prefixLevelCard P (n + 1) :=
      prefixLevelCard_mono P (Nat.le_succ n)
    have hunion :
        Finset.Icc 1 (prefixLevelCard P (n + 1)) =
          Finset.Ioc (prefixLevelCard P n) (prefixLevelCard P (n + 1)) ∪
            Finset.Icc 1 (prefixLevelCard P n) := by
      ext w
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj :
        Disjoint (Finset.Ioc (prefixLevelCard P n) (prefixLevelCard P (n + 1)))
          (Finset.Icc 1 (prefixLevelCard P n)) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        rw [Finset.mem_Ioc] at hw1
        rw [Finset.mem_Icc] at hw2
        omega
    rw [Nat.add_sub_cancel, htop, hunion, Finset.sum_union hdisj]

/-- The cardinality of the level-`i` subcode equals the cumulative weight distribution up to
`prefixLevelCard P i`. -/
theorem natCard_subcodeLevel_eq_sum_weightDistribution {ι F : Type*} [Fintype ι]
    {P : PartialOrder ι} (hP : IsHierarchical P) (π : ι → ℕ) [Field F] [Finite F]
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (i : ℕ) :
    (Nat.card (subcodeLevel P π C i) : ℤ) =
      ∑ j ∈ Finset.range (prefixLevelCard P i + 1),
        (posetBlockWeightDistribution P π (C : Set (((j : ι) × Fin (π j)) → F)) j : ℤ) := by
  rw [natCard_subcodeLevel_eq_sum_eval_one hP π C i, sum_range_succ_eq_zero_add_Icc,
    levelWeightEnumerator_zero, Polynomial.eval_one,
    sum_range_succ_eq_zero_add_Icc (prefixLevelCard P i),
    posetBlockWeightDistribution_zero P π C.zero_mem, Nat.cast_one]
  congr 1
  have hlevel :
      ∀ k ∈ Finset.Icc 1 i,
        (levelWeightEnumerator P π C k).eval (1 : ℤ) =
          ∑ j ∈ Finset.Icc 1 (levelCard P k),
            (posetBlockWeightDistribution P π (C : Set (((j : ι) × Fin (π j)) → F))
              (prefixLevelCard P (k - 1) + j) : ℤ) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [levelWeightEnumerator_def, ite_eq_right_iff.mpr (by omega), Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [Finset.sum_congr rfl hlevel]
  exact sum_Icc_prefixLevelCard P i
    (fun w ↦ (posetBlockWeightDistribution P π (C : Set (((j : ι) × Fin (π j)) → F)) w : ℤ))

private lemma sum_Icc_suffixLevelCard {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (P : PartialOrder ι) (n : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (levelCard P i),
        f (suffixLevelCard P i + k) =
      ∑ w ∈ Finset.Ioc (suffixLevelCard P n) (Fintype.card ι), f w := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    have hpart : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hpart, Finset.sum_insert hnot, ih]
    have hs : suffixLevelCard P n = suffixLevelCard P (n + 1) + levelCard P (n + 1) :=
      suffixLevelCard_sub_succ P n
    have htop :
        ∑ k ∈ Finset.Icc 1 (levelCard P (n + 1)), f (suffixLevelCard P (n + 1) + k) =
          ∑ w ∈ Finset.Ioc (suffixLevelCard P (n + 1)) (suffixLevelCard P n), f w := by
      refine Finset.sum_bij (fun k _ ↦ suffixLevelCard P (n + 1) + k) (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ by omega) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hk
        rw [Finset.mem_Ioc, hs]
        omega
      · rw [Finset.mem_Ioc, hs] at hw
        exact ⟨w - suffixLevelCard P (n + 1), Finset.mem_Icc.mpr (by omega), by omega⟩
    have hle1 : suffixLevelCard P (n + 1) ≤ suffixLevelCard P n := by
      rw [hs]; omega
    have hle2 : suffixLevelCard P n ≤ Fintype.card ι := by
      have := suffixLevelCard_add_prefixLevelCard P n; omega
    have hunion :
        Finset.Ioc (suffixLevelCard P (n + 1)) (Fintype.card ι) =
          Finset.Ioc (suffixLevelCard P (n + 1)) (suffixLevelCard P n) ∪
            Finset.Ioc (suffixLevelCard P n) (Fintype.card ι) := by
      ext w
      simp only [Finset.mem_Ioc, Finset.mem_union]
      omega
    have hdisj :
        Disjoint (Finset.Ioc (suffixLevelCard P (n + 1)) (suffixLevelCard P n))
          (Finset.Ioc (suffixLevelCard P n) (Fintype.card ι)) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        rw [Finset.mem_Ioc] at hw1 hw2
        omega
    rw [htop, hunion, Finset.sum_union hdisj]

/-- Level-by-level decomposition of the `(dualOrder P, π)`-weight polynomial of `C⊥`. -/
theorem dualWeightPoly_decomposition {ι F : Type*} [Fintype ι]
    (P : PartialOrder ι) (π : ι → ℕ) [Field F]
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) :
    posetBlockWeightPolynomial (PosetBlock.dualOrder P) π
        (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F)) =
      1 + ∑ i ∈ Finset.Icc 1 (posetHeight P),
        Polynomial.X ^ suffixLevelCard P i *
          ∑ k ∈ Finset.Icc 1 (levelCard P i),
            Polynomial.C (posetBlockWeightDistribution (PosetBlock.dualOrder P) π
              (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F))
              (suffixLevelCard P i + k) : ℤ) * Polynomial.X ^ k := by
  rw [posetBlockWeightPolynomial_def, sum_range_succ_eq_zero_add_Icc,
    posetBlockWeightDistribution_zero _ _ (Submodule.euclideanDual C).zero_mem]
  simp only [Nat.cast_one, Polynomial.monomial_zero_left, map_one]
  congr 1
  have hrhs :
      ∑ i ∈ Finset.Icc 1 (posetHeight P),
          Polynomial.X ^ suffixLevelCard P i *
            ∑ k ∈ Finset.Icc 1 (levelCard P i),
              Polynomial.C (posetBlockWeightDistribution (PosetBlock.dualOrder P) π
                (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F))
                (suffixLevelCard P i + k) : ℤ) * Polynomial.X ^ k =
        ∑ i ∈ Finset.Icc 1 (posetHeight P), ∑ k ∈ Finset.Icc 1 (levelCard P i),
          Polynomial.monomial (suffixLevelCard P i + k)
            (posetBlockWeightDistribution (PosetBlock.dualOrder P) π
              (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F))
              (suffixLevelCard P i + k) : ℤ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_add]
    ring
  have hsum := sum_Icc_suffixLevelCard P (posetHeight P)
    (fun w ↦ Polynomial.monomial w (posetBlockWeightDistribution (PosetBlock.dualOrder P) π
      (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F)) w : ℤ))
  rw [hrhs, hsum, suffixLevelCard_posetHeight]
  refine Finset.sum_congr (by ext w; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega)
    fun _ _ ↦ rfl

private lemma coeff_suffixSum_eq {ι : Type*} [Fintype ι] (P : PartialOrder ι)
    (c₀ : ℤ) (f : ℕ → ℕ → ℤ) {i k : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ posetHeight P)
    (hk1 : 1 ≤ k) (hkm : k ≤ levelCard P i) :
    (Polynomial.C c₀ +
      ∑ i' ∈ Finset.Icc 1 (posetHeight P),
        Polynomial.X ^ suffixLevelCard P i' *
          ∑ k' ∈ Finset.Icc 1 (levelCard P i'),
            Polynomial.C (f i' k') * Polynomial.X ^ k').coeff (suffixLevelCard P i + k) =
      f i k := by
  have hc0 : (Polynomial.C c₀).coeff (suffixLevelCard P i + k) = 0 := by
    rw [Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega)]
  have hexp :
      ∑ i' ∈ Finset.Icc 1 (posetHeight P),
          Polynomial.X ^ suffixLevelCard P i' *
            ∑ k' ∈ Finset.Icc 1 (levelCard P i'),
              Polynomial.C (f i' k') * Polynomial.X ^ k' =
        ∑ i' ∈ Finset.Icc 1 (posetHeight P), ∑ k' ∈ Finset.Icc 1 (levelCard P i'),
          Polynomial.C (f i' k') * Polynomial.X ^ (suffixLevelCard P i' + k') := by
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ by rw [pow_add]; ring
  rw [Polynomial.coeff_add, hc0, zero_add, hexp, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have huniq :
      ∀ i' ∈ Finset.Icc 1 (posetHeight P), ∀ k' ∈ Finset.Icc 1 (levelCard P i'),
        (suffixLevelCard P i + k = suffixLevelCard P i' + k' ↔ i' = i ∧ k' = k) := by
    intro i' hi' k' hk'
    rw [Finset.mem_Icc] at hi' hk'
    refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
    have hlt_aux : ∀ {a b ka kb : ℕ}, 1 ≤ a → a < b → 1 ≤ ka → kb ≤ levelCard P b →
        suffixLevelCard P b + kb < suffixLevelCard P a + ka := by
      intro a b ka kb ha hab hka hkb
      have hsub : suffixLevelCard P b + levelCard P b = suffixLevelCard P (b - 1) := by
        have hs := suffixLevelCard_sub_succ P (b - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hs
        exact hs.symm
      have hmono : suffixLevelCard P (b - 1) ≤ suffixLevelCard P a := by
        rw [suffixLevelCard_def, suffixLevelCard_def]
        have hpm := prefixLevelCard_mono P (show a ≤ b - 1 by omega)
        omega
      omega
    by_cases heq : i' = i
    · subst heq; exact ⟨rfl, by omega⟩
    · rcases lt_or_gt_of_ne heq with hlt | hlt
      · have := hlt_aux hi'.1 hlt hk'.1 hkm
        omega
      · have := hlt_aux hi1 hlt hk1 hk'.2
        omega
  have hinner :
      ∀ i' ∈ Finset.Icc 1 (posetHeight P),
        ∑ k' ∈ Finset.Icc 1 (levelCard P i'),
            (if suffixLevelCard P i + k = suffixLevelCard P i' + k' then f i' k' else 0) =
          if i' = i then f i k else 0 := by
    intro i' hi'
    split_ifs with heq
    · subst heq
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hne
        simp [hne.symm]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨hk1, hkm⟩) hnot
    · refine Finset.sum_eq_zero fun k' hk' ↦ ?_
      rw [ite_eq_right_iff]
      intro h
      exact absurd ((huniq i' hi' k' hk').mp h).1 heq
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [hi1, hit]

/-- Integer division-free form of the dual weight distribution theorem for hierarchical
poset-block spaces with equal block dimensions at each level. -/
theorem natCard_mul_weightDistribution_euclideanDual {ι F : Type*} [Fintype ι]
    {P : PartialOrder ι} (hP : IsHierarchical P) {π : ι → ℕ} (hπ : EqualLevelDims P π)
    [Field F] [Finite F] (C : TauCeti.LinearCode F ((j : ι) × Fin (π j)))
    {i k : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ posetHeight P) (hk1 : 1 ≤ k) (hkm : k ≤ levelCard P i) :
    (Nat.card C : ℤ) *
        (posetBlockWeightDistribution (PosetBlock.dualOrder P) π
          (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F))
          (suffixLevelCard P i + k) : ℤ) =
      (Nat.card F : ℤ) ^ suffixLevelDim P π i * krawtchoukWeightSum P π C i k +
        (Nat.card F : ℤ) ^ suffixLevelDim P π i *
          ((levelCard P i).choose k : ℤ) *
            ((Nat.card F : ℤ) ^ commonBlockDim P π i - 1) ^ k *
              ∑ j ∈ Finset.range (prefixLevelCard P (i - 1) + 1),
                (posetBlockWeightDistribution P π
                  (C : Set (((j : ι) × Fin (π j)) → F)) j : ℤ) := by
  have h1j := lema1j hP hπ C
  rw [dualWeightPoly_decomposition P π C, mul_add, mul_one, Finset.mul_sum] at h1j
  have hL :
      (Nat.card C : Polynomial ℤ) +
          ∑ i' ∈ Finset.Icc 1 (posetHeight P),
            (Nat.card C : Polynomial ℤ) *
              (Polynomial.X ^ suffixLevelCard P i' *
                ∑ k' ∈ Finset.Icc 1 (levelCard P i'),
                  Polynomial.C (posetBlockWeightDistribution (PosetBlock.dualOrder P) π
                    (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F))
                    (suffixLevelCard P i' + k') : ℤ) * Polynomial.X ^ k') =
        Polynomial.C (Nat.card C : ℤ) +
          ∑ i' ∈ Finset.Icc 1 (posetHeight P),
            Polynomial.X ^ suffixLevelCard P i' *
              ∑ k' ∈ Finset.Icc 1 (levelCard P i'),
                Polynomial.C ((Nat.card C : ℤ) *
                  (posetBlockWeightDistribution (PosetBlock.dualOrder P) π
                    (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F))
                    (suffixLevelCard P i' + k') : ℤ)) * Polynomial.X ^ k' := by
    rw [show (Nat.card C : Polynomial ℤ) = Polynomial.C (Nat.card C : ℤ) by simp]
    congr 1
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [← mul_assoc, ← Polynomial.C_mul]
  have hR :
      (Nat.card C : Polynomial ℤ) +
          ∑ i' ∈ Finset.Icc 1 (posetHeight P),
            Polynomial.C ((Nat.card F : ℤ) ^ suffixLevelDim P π i') *
              Polynomial.X ^ suffixLevelCard P i' *
              ∑ k' ∈ Finset.Icc 1 (levelCard P i'),
                Polynomial.C (krawtchoukWeightSum P π C i' k' +
                  ((levelCard P i').choose k' : ℤ) *
                    ((Nat.card F : ℤ) ^ commonBlockDim P π i' - 1) ^ k' *
                    (Nat.card (subcodeLevel P π C (i' - 1)) : ℤ)) *
                  Polynomial.X ^ k' =
        Polynomial.C (Nat.card C : ℤ) +
          ∑ i' ∈ Finset.Icc 1 (posetHeight P),
            Polynomial.X ^ suffixLevelCard P i' *
              ∑ k' ∈ Finset.Icc 1 (levelCard P i'),
                Polynomial.C ((Nat.card F : ℤ) ^ suffixLevelDim P π i' *
                  (krawtchoukWeightSum P π C i' k' +
                    ((levelCard P i').choose k' : ℤ) *
                      ((Nat.card F : ℤ) ^ commonBlockDim P π i' - 1) ^ k' *
                      (Nat.card (subcodeLevel P π C (i' - 1)) : ℤ))) *
                  Polynomial.X ^ k' := by
    rw [show (Nat.card C : Polynomial ℤ) = Polynomial.C (Nat.card C : ℤ) by simp]
    congr 1
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [mul_comm (Polynomial.C ((Nat.card F : ℤ) ^ suffixLevelDim P π i')) _, mul_assoc,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [← mul_assoc, ← Polynomial.C_mul]
  rw [hL, hR] at h1j
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff (suffixLevelCard P i + k)) h1j
  rw [coeff_suffixSum_eq P _ _ hi1 hit hk1 hkm,
    coeff_suffixSum_eq P _ _ hi1 hit hk1 hkm] at hcoeff
  rw [hcoeff, natCard_subcodeLevel_eq_sum_weightDistribution hP π C (i - 1)]
  ring

/-- Dual weight distribution of a linear poset-block code in a hierarchical poset-block space
with equal block dimensions at each level, expressed in terms of the primal weight distribution
and Krawtchouk polynomials. -/
theorem weightDistribution_euclideanDual {ι F : Type*} [Fintype ι] {P : PartialOrder ι}
    (hP : IsHierarchical P) {π : ι → ℕ} (hπ : EqualLevelDims P π) [Field F] [Finite F]
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j)))
    {i k : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ posetHeight P) (hk1 : 1 ≤ k) (hkm : k ≤ levelCard P i) :
    (posetBlockWeightDistribution (PosetBlock.dualOrder P) π
        (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F))
        (suffixLevelCard P i + k) : ℚ) =
      ((Nat.card F : ℚ) ^ suffixLevelDim P π i / (Nat.card C : ℚ)) *
          (krawtchoukWeightSum P π C i k : ℚ) +
        ((Nat.card F : ℚ) ^ suffixLevelDim P π i / (Nat.card C : ℚ)) *
          ((levelCard P i).choose k : ℚ) *
            ((Nat.card F : ℚ) ^ commonBlockDim P π i - 1) ^ k *
              ∑ j ∈ Finset.range (prefixLevelCard P (i - 1) + 1),
                (posetBlockWeightDistribution P π
                  (C : Set (((j : ι) × Fin (π j)) → F)) j : ℚ) := by
  have hC0 : (Nat.card C : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := C)).ne'
  have hq :
      (Nat.card C : ℚ) *
          (posetBlockWeightDistribution (PosetBlock.dualOrder P) π
            (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F))
            (suffixLevelCard P i + k) : ℚ) =
        (Nat.card F : ℚ) ^ suffixLevelDim P π i * (krawtchoukWeightSum P π C i k : ℚ) +
          (Nat.card F : ℚ) ^ suffixLevelDim P π i *
            ((levelCard P i).choose k : ℚ) *
              ((Nat.card F : ℚ) ^ commonBlockDim P π i - 1) ^ k *
                ∑ j ∈ Finset.range (prefixLevelCard P (i - 1) + 1),
                  (posetBlockWeightDistribution P π
                    (C : Set (((j : ι) × Fin (π j)) → F)) j : ℚ) := by
    exact_mod_cast natCard_mul_weightDistribution_euclideanDual hP hπ C hi1 hit hk1 hkm
  apply mul_left_cancel₀ hC0
  rw [hq]
  field_simp [hC0]

/-- Dual weight distribution formula deduced directly from `AdmitsMacWilliamsIdentity`. -/
theorem weightDistribution_euclideanDual_of_admitsMacWilliams {ι F : Type*} [Fintype ι]
    {P : PartialOrder ι} {π : ι → ℕ} (hπ : ∀ j, 0 < π j) [Field F] [Finite F]
    (hMW : AdmitsMacWilliamsIdentity F P π)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j)))
    {i k : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ posetHeight P) (hk1 : 1 ≤ k) (hkm : k ≤ levelCard P i) :
    (posetBlockWeightDistribution (PosetBlock.dualOrder P) π
        (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F))
        (suffixLevelCard P i + k) : ℚ) =
      ((Nat.card F : ℚ) ^ suffixLevelDim P π i / (Nat.card C : ℚ)) *
          (krawtchoukWeightSum P π C i k : ℚ) +
        ((Nat.card F : ℚ) ^ suffixLevelDim P π i / (Nat.card C : ℚ)) *
          ((levelCard P i).choose k : ℚ) *
            ((Nat.card F : ℚ) ^ commonBlockDim P π i - 1) ^ k *
              ∑ j ∈ Finset.range (prefixLevelCard P (i - 1) + 1),
                (posetBlockWeightDistribution P π
                  (C : Set (((j : ι) × Fin (π j)) → F)) j : ℚ) :=
  let ⟨hP, hπeq⟩ := necessary_cond F hπ hMW
  weightDistribution_euclideanDual hP hπeq C hi1 hit hk1 hkm

/-- Specialization of `weightDistribution_euclideanDual` to trivial unit blocks (`π = fun _ ↦ 1`),
where `commonBlockDim = 1` and `suffixLevelDim = suffixLevelCard`. -/
theorem weightDistribution_euclideanDual_unitBlock {ι F : Type*} [Fintype ι]
    {P : PartialOrder ι} (hP : IsHierarchical P) [Field F] [Finite F]
    (C : TauCeti.LinearCode F ((_ : ι) × Fin 1))
    {i k : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ posetHeight P) (hk1 : 1 ≤ k) (hkm : k ≤ levelCard P i) :
    (posetBlockWeightDistribution (PosetBlock.dualOrder P) (fun _ ↦ 1)
        (Submodule.euclideanDual C : Set (((_ : ι) × Fin 1) → F))
        (suffixLevelCard P i + k) : ℚ) =
      ((Nat.card F : ℚ) ^ suffixLevelCard P i / (Nat.card C : ℚ)) *
          (∑ j ∈ Finset.Icc 1 (levelCard P i),
            (posetBlockWeightDistribution P (fun _ ↦ 1)
              (C : Set (((_ : ι) × Fin 1) → F)) (prefixLevelCard P (i - 1) + j) : ℚ) *
              (TauCeti.krawtchouk (Nat.card F) (levelCard P i) k j : ℚ)) +
        ((Nat.card F : ℚ) ^ suffixLevelCard P i / (Nat.card C : ℚ)) *
          ((levelCard P i).choose k : ℚ) * ((Nat.card F : ℚ) - 1) ^ k *
            ∑ j ∈ Finset.range (prefixLevelCard P (i - 1) + 1),
              (posetBlockWeightDistribution P (fun _ ↦ 1)
                (C : Set (((_ : ι) × Fin 1) → F)) j : ℚ) := by
  have hπ : EqualLevelDims P (fun _ ↦ 1) := (equalLevelDims_def P _).mpr fun _ _ _ _ _ ↦ rfl
  obtain ⟨j₀, hj₀⟩ := posetLevel_nonempty P hi1 hit
  have hd : commonBlockDim P (fun _ ↦ 1) i = 1 := (commonBlockDim_eq hπ hj₀).symm
  have hsuf : suffixLevelDim P (fun _ ↦ 1) i = suffixLevelCard P i := by
    rw [suffixLevelDim_eq_sum_Ioc, suffixLevelCard_eq_sum_Ioc]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [levelDim_eq_mul_commonBlockDim (d := fun _ ↦ 1) (fun _ _ ↦ rfl), mul_one]
  have hres := weightDistribution_euclideanDual hP hπ C hi1 hit hk1 hkm
  rw [hd, hsuf, pow_one] at hres
  have hksum :
      (krawtchoukWeightSum P (fun _ ↦ 1) C i k : ℚ) =
        ∑ j ∈ Finset.Icc 1 (levelCard P i),
          (posetBlockWeightDistribution P (fun _ ↦ 1)
            (C : Set (((_ : ι) × Fin 1) → F)) (prefixLevelCard P (i - 1) + j) : ℚ) *
            (TauCeti.krawtchouk (Nat.card F) (levelCard P i) k j : ℚ) := by
    rw [krawtchoukWeightSum_def, hd, pow_one]
    push_cast
    rfl
  rwa [hksum] at hres

/-- Specialization of `weightDistribution_euclideanDual` to the discrete (antichain) partial
order on `ι` with equal block dimensions. -/
theorem weightDistribution_euclideanDual_discreteOrder {ι F : Type*} [Fintype ι] [Nonempty ι]
    {π : ι → ℕ} (hπ : EqualLevelDims (PosetCode.discreteOrder ι) π) [Field F] [Finite F]
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ Fintype.card ι) :
    (posetBlockWeightDistribution (PosetCode.discreteOrder ι) π
        (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F)) k : ℚ) =
      (Nat.card C : ℚ)⁻¹ *
        ∑ j ∈ Finset.range (Fintype.card ι + 1),
          (posetBlockWeightDistribution (PosetCode.discreteOrder ι) π
            (C : Set (((j : ι) × Fin (π j)) → F)) j : ℚ) *
            (TauCeti.krawtchouk ((Nat.card F) ^ commonBlockDim (PosetCode.discreteOrder ι) π 1)
              (Fintype.card ι) k j : ℚ) := by
  let P := PosetCode.discreteOrder ι
  have hP : IsHierarchical P := isHierarchical_discreteOrder ι
  have hrank : ∀ x : ι, posetRank P x = 1 := fun x ↦ by
    rw [posetRank_def]
    have h0 : @Order.strictPointHeight ι P inferInstance x = 0 :=
      (@Order.strictPointHeight_eq_zero_iff_isMin ι P inferInstance x).mpr fun z hzx ↦
        (PosetCode.discreteOrder_le_iff x z).mpr
          ((PosetCode.discreteOrder_le_iff z x).mp hzx).symm
    rw [h0]
  have hht : posetHeight P = 1 := by
    rw [posetHeight_eq_sup_posetRank, show posetRank P = fun _ ↦ 1 from funext hrank]
    exact Finset.sup_const Finset.univ_nonempty 1
  have hlevel1 : posetLevel P 1 = Finset.univ := by
    ext x
    simp [hrank x]
  have hm1 : levelCard P 1 = Fintype.card ι := by
    rw [levelCard_def, hlevel1, Finset.card_univ]
  have hsuf_card : suffixLevelCard P 1 = 0 := by
    rw [← hht, suffixLevelCard_posetHeight]
  have hsuf_dim : suffixLevelDim P π 1 = 0 := by
    rw [← hht, suffixLevelDim_posetHeight]
  have hres := weightDistribution_euclideanDual hP hπ C le_rfl (hht ▸ le_rfl) hk1 (hm1 ▸ hkm)
  rw [PosetBlock.dualOrder_discreteOrder, hsuf_card, hsuf_dim, hm1, zero_add, pow_zero,
    Nat.sub_self, prefixLevelCard_zero, zero_add, Finset.range_one, Finset.sum_singleton,
    one_div, posetBlockWeightDistribution_zero P π C.zero_mem, Nat.cast_one, mul_one] at hres
  have hksum :
      (krawtchoukWeightSum P π C 1 k : ℚ) =
        ∑ j ∈ Finset.Icc 1 (Fintype.card ι),
          (posetBlockWeightDistribution P π
            (C : Set (((j : ι) × Fin (π j)) → F)) j : ℚ) *
            (TauCeti.krawtchouk ((Nat.card F) ^ commonBlockDim P π 1)
              (Fintype.card ι) k j : ℚ) := by
    rw [krawtchoukWeightSum_def, hm1, Nat.sub_self, prefixLevelCard_zero]
    simp
  have hk0 :
      (TauCeti.krawtchouk ((Nat.card F) ^ commonBlockDim P π 1) (Fintype.card ι) k 0 : ℚ) =
        ((Fintype.card ι).choose k : ℚ) *
          ((Nat.card F : ℚ) ^ commonBlockDim P π 1 - 1) ^ k := by
    have hpoly :
        TauCeti.krawtchouk ((Nat.card F) ^ commonBlockDim P π 1) (Fintype.card ι) k 0 =
          ((Fintype.card ι).choose k : ℤ) *
            ((Nat.card F : ℤ) ^ commonBlockDim P π 1 - 1) ^ k := by
      rw [TauCeti.krawtchouk_def, Finset.sum_eq_single 0]
      · simp [mul_comm]
      · intro a _ ha0
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ha0)]
        simp
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
    exact_mod_cast hpoly
  rw [hres, hksum, sum_range_succ_eq_zero_add_Icc,
    posetBlockWeightDistribution_zero P π C.zero_mem, Nat.cast_one, one_mul, hk0]
  ring

end Papers.arxiv_1202_6409
