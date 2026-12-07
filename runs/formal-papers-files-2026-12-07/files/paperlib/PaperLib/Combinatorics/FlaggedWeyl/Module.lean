module

public import PaperLib.Combinatorics.FlaggedWeyl.UpperTriangularMinor
public import Mathlib.LinearAlgebra.Trace

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Flagged Weyl Modules, Torus Trace Characters, and Attainment Criteria

Flagged Weyl module $\mathcal{M}_D$ of an $n \times n$ grid diagram $D$ over a field $K$, its
torus weight-space decomposition, genuine `LinearMap.trace` character and dual character,
dual-character polynomial, bounding inequalities, attainment criteria, and specializations.

## Main declarations

- **Row-weight grading & torus action**: `FlaggedWeyl.monomialRowWeight`,
  `FlaggedWeyl.torusRowScale`,
  `FlaggedWeyl.monomialRowWeight_eq_of_mem_support_upperTriangularMinorDet`,
  `FlaggedWeyl.monomialRowWeight_eq_of_mem_support_diagramMinorProd`,
  `FlaggedWeyl.finsuppProd_diagramRowWeight`, `FlaggedWeyl.torusRowScale_upperTriangularMinorDet`,
  `FlaggedWeyl.torusRowScale_diagramMinorProd`,
  `FlaggedWeyl.torusRowScale_diagramMinorProd_eq_finsuppProd`,
  `FlaggedWeyl.torusRowScale_inv_upperTriangularMinorDet`,
  `FlaggedWeyl.torusRowScale_inv_diagramMinorProd`.
- **Flagged Weyl module & weight spaces**: `FlaggedWeyl.flaggedWeylModule`,
  `FlaggedWeyl.instModuleFiniteFlaggedWeylModule`, `FlaggedWeyl.flaggedWeylWeightSpace`,
  `FlaggedWeyl.instModuleFiniteFlaggedWeylWeightSpace`,
  `FlaggedWeyl.flaggedWeylWeightSpace_le_flaggedWeylModule`, `FlaggedWeyl.weightFilterLinearMap`,
  `FlaggedWeyl.weightFilterLinearMap_diagramMinorProd`,
  `FlaggedWeyl.iSupIndep_flaggedWeylWeightSpace`,
  `FlaggedWeyl.biSup_flaggedWeylWeightSpace_eq_flaggedWeylModule`,
  `FlaggedWeyl.flaggedWeylModuleEquivPi`, `FlaggedWeyl.finrank_flaggedWeylModule_eq_sum`.
- **Torus endomorphisms, trace characters & dual-character bounds**:
  `FlaggedWeyl.flaggedWeylWeightTorusEndo`, `FlaggedWeyl.flaggedWeylTorusEndo`,
  `FlaggedWeyl.flaggedWeylCharTrace`, `FlaggedWeyl.flaggedWeylDualCharTrace`,
  `FlaggedWeyl.flaggedWeylDualChar`, `FlaggedWeyl.coeff_flaggedWeylDualChar`,
  `FlaggedWeyl.mem_support_flaggedWeylDualChar_iff`,
  `FlaggedWeyl.flaggedWeylDualCharTrace_eq_aeval_flaggedWeylDualChar`,
  `FlaggedWeyl.flaggedWeylCharTrace_eq_aeval_inv_flaggedWeylDualChar`,
  `FlaggedWeyl.minPoly_coeffLe_flaggedWeylDualChar`,
  `FlaggedWeyl.flaggedWeylDualChar_coeffLe_maxPoly`,
  `FlaggedWeyl.flaggedWeylDualChar_eq_minPoly_iff`,
  `FlaggedWeyl.flaggedWeylDualChar_eq_minPoly_iff_forall_finrank_le_one`,
  `FlaggedWeyl.linearIndependent_diagramMinorProd_iff_forall_weight`,
  `FlaggedWeyl.flaggedWeylDualChar_eq_maxPoly_iff_forall_finrank`,
  `FlaggedWeyl.flaggedWeylDualChar_eq_maxPoly_iff`,
  `FlaggedWeyl.flaggedWeylDualChar_ne_maxPoly_of_patternConfig`,
  `FlaggedWeyl.flaggedWeylDualChar_eq_maxPoly_of_pairwise_disjoint_reducedColumn`,
  `FlaggedWeyl.flaggedWeylDualChar_rotheDiagram_revPerm`,
  `FlaggedWeyl.flaggedWeylDualChar_skylineGrid_of_antitone`,
  `FlaggedWeyl.flaggedWeylDualChar_fullSkylineGrid_of_antitone`.
-/

@[expose] public section

namespace FlaggedWeyl

/-! ### Section 1: Row-Weight Grading and Diagonal Torus Action -/

section TorusRowAction

/-- The row-weight exponent vector of a monomial `m : (Fin n × Fin n) →₀ ℕ` in the variables
`y_{i,j}`, summing exponents along each row `i : Fin n`. -/
noncomputable def monomialRowWeight {n : ℕ} (m : (Fin n × Fin n) →₀ ℕ) : Fin n →₀ ℕ :=
  m.mapDomain Prod.fst

theorem monomialRowWeight_def {n : ℕ} (m : (Fin n × Fin n) →₀ ℕ) :
    monomialRowWeight m = m.mapDomain Prod.fst := rfl

@[simp, grind =]
theorem monomialRowWeight_apply {n : ℕ} (m : (Fin n × Fin n) →₀ ℕ) (i : Fin n) :
    monomialRowWeight m i = ∑ j : Fin n, m (i, j) := by
  classical
  rw [monomialRowWeight_def, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_prod_type]
  refine (Finset.sum_eq_single i (fun a _ hai ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hai])
    (fun h ↦ absurd (Finset.mem_univ i) h)).trans ?_
  simp

@[simp]
theorem monomialRowWeight_add {n : ℕ} (m₁ m₂ : (Fin n × Fin n) →₀ ℕ) :
    monomialRowWeight (m₁ + m₂) = monomialRowWeight m₁ + monomialRowWeight m₂ :=
  Finsupp.mapDomain_add

@[simp]
theorem monomialRowWeight_zero {n : ℕ} : monomialRowWeight (0 : (Fin n × Fin n) →₀ ℕ) = 0 :=
  Finsupp.mapDomain_zero

@[simp]
theorem monomialRowWeight_single {n : ℕ} (p : Fin n × Fin n) (k : ℕ) :
    monomialRowWeight (Finsupp.single p k) = Finsupp.single p.1 k :=
  Finsupp.mapDomain_single

/-- The diagonal row-scaling $R$-algebra endomorphism of `MvPolynomial (Fin n × Fin n) R` sending
each variable `X (i, j)` to `C (x i) * X (i, j)`. -/
noncomputable def torusRowScale (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → R) :
    MvPolynomial (Fin n × Fin n) R →ₐ[R] MvPolynomial (Fin n × Fin n) R :=
  MvPolynomial.aeval fun p ↦ MvPolynomial.C (x p.1) * MvPolynomial.X p

theorem torusRowScale_def (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → R) :
    torusRowScale R x = MvPolynomial.aeval fun p ↦ MvPolynomial.C (x p.1) * MvPolynomial.X p := rfl

@[simp, grind =]
theorem torusRowScale_X (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → R) (p : Fin n × Fin n) :
    torusRowScale R x (MvPolynomial.X p) = MvPolynomial.C (x p.1) * MvPolynomial.X p := by
  simp [torusRowScale_def]

theorem torusRowScale_C (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → R) (r : R) :
    torusRowScale R x (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [torusRowScale_def]

/-- Action of `torusRowScale R x` on a single monomial: it scales by
`(monomialRowWeight m).prod fun i e ↦ x i ^ e`. -/
theorem torusRowScale_monomial (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → R)
    (m : (Fin n × Fin n) →₀ ℕ) (r : R) :
    torusRowScale R x (MvPolynomial.monomial m r) =
      MvPolynomial.C ((monomialRowWeight m).prod fun i e ↦ x i ^ e) *
        MvPolynomial.monomial m r := by
  rw [torusRowScale_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : m.prod (fun p e ↦ (MvPolynomial.C (x p.1) * MvPolynomial.X p) ^ e) =
      MvPolynomial.C ((monomialRowWeight m).prod fun i e ↦ x i ^ e) *
        (m.prod fun p e ↦ (MvPolynomial.X p : MvPolynomial (Fin n × Fin n) R) ^ e) := by
    have hpow : m.prod (fun p e ↦ (MvPolynomial.C (x p.1) * MvPolynomial.X p) ^ e) =
        m.prod (fun p e ↦ (MvPolynomial.C (x p.1) : MvPolynomial (Fin n × Fin n) R) ^ e *
          (MvPolynomial.X p) ^ e) :=
      Finsupp.prod_congr fun p _ ↦ mul_pow (MvPolynomial.C (x p.1)) (MvPolynomial.X p) (m p)
    have hCpow : m.prod (fun p e ↦ (MvPolynomial.C (x p.1) : MvPolynomial (Fin n × Fin n) R) ^ e) =
        m.prod (fun p e ↦ MvPolynomial.C (x p.1 ^ e)) :=
      Finsupp.prod_congr fun p _ ↦ (map_pow MvPolynomial.C (x p.1) (m p)).symm
    rw [hpow, Finsupp.prod_mul]; congr 1
    rw [hCpow, ← map_finsuppProd (MvPolynomial.C : R →+* MvPolynomial (Fin n × Fin n) R)]; congr 1
    rw [monomialRowWeight_def, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _)
      (fun _ _ _ ↦ pow_add _ _ _)]
  rw [hprod, ← mul_assoc, mul_comm (MvPolynomial.C r), mul_assoc, ← MvPolynomial.monomial_eq]

/-- Every monomial in the support of `upperTriangularMinorDet R C D` has row weight
`∑ i ∈ C, Finsupp.single i 1`. -/
theorem monomialRowWeight_eq_of_mem_support_upperTriangularMinorDet {R : Type*} [CommRing R]
    {n : ℕ} {C D : Finset (Fin n)} {m : (Fin n × Fin n) →₀ ℕ}
    (hm : m ∈ (upperTriangularMinorDet R C D).support) :
    monomialRowWeight m = ∑ i ∈ C, Finsupp.single i 1 := by
  classical
  ext i; rw [monomialRowWeight_apply, sum_row_of_mem_support_upperTriangularMinorDet hm i]
  have hs : (∑ a ∈ C, Finsupp.single a (1 : ℕ)) i = ∑ a ∈ C, Finsupp.single a (1 : ℕ) i :=
    map_sum (Finsupp.lapply i : (Fin n →₀ ℕ) →ₗ[ℕ] ℕ) _ C
  rw [hs]; simp_rw [Finsupp.single_apply]; exact (Finset.sum_ite_eq' C i (fun _ ↦ (1 : ℕ))).symm

/-- Every monomial in the support of `diagramMinorProd R D C` has row weight `diagramRowWeight C`.
-/
theorem monomialRowWeight_eq_of_mem_support_diagramMinorProd {R : Type*} [CommRing R] {n : ℕ}
    {D C : GridDiagram n} {m : (Fin n × Fin n) →₀ ℕ}
    (hm : m ∈ (diagramMinorProd R D C).support) :
    monomialRowWeight m = diagramRowWeight C := by
  classical
  rw [diagramMinorProd_def] at hm; rw [diagramRowWeight_eq_sum_single]
  have hind : ∀ (s : Finset (Fin n)) {p : (Fin n × Fin n) →₀ ℕ},
      p ∈ (∏ j ∈ s, upperTriangularMinorDet R (C j) (D j)).support →
      monomialRowWeight p = ∑ j ∈ s, ∑ i ∈ C j, Finsupp.single i 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      intro p hp; rw [Finset.prod_empty, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hp
      rw [of_not_not fun hne ↦ hp (ite_eq_right (Ne.symm hne)), monomialRowWeight_zero,
        Finset.sum_empty]
    | insert a t hat ih =>
      intro p hp; rw [Finset.prod_insert hat] at hp
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hp)
      rw [Finset.sum_insert hat, monomialRowWeight_add,
        monomialRowWeight_eq_of_mem_support_upperTriangularMinorDet hu, ih hv]
  exact hind Finset.univ hm

private lemma torusRowScale_eq_C_prod_mul_of_mem_support {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) {f : MvPolynomial (Fin n × Fin n) R} {α : Fin n →₀ ℕ}
    (hf : ∀ m ∈ f.support, monomialRowWeight m = α) :
    torusRowScale R x f = MvPolynomial.C (α.prod fun i e ↦ x i ^ e) * f := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Finset.sum_congr rfl fun m hm ↦ by rw [torusRowScale_monomial, hf m hm],
    ← Finset.mul_sum, ← f.as_sum]

private lemma finsuppProd_sum_single {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R)
    (C : Finset (Fin n)) :
    (∑ i ∈ C, Finsupp.single i (1 : ℕ)).prod (fun i e ↦ x i ^ e) = ∏ i ∈ C, x i := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has,
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), ih]
    congr 1; rw [Finsupp.prod_single_index (h := fun i e ↦ x i ^ e) (pow_zero _), pow_one]

/-- Product identity connecting `(diagramRowWeight C).prod` to `∏ j, ∏ i ∈ C j, x i`. -/
theorem finsuppProd_diagramRowWeight (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → R)
    (C : GridDiagram n) :
    (diagramRowWeight C).prod (fun i e ↦ x i ^ e) = ∏ j : Fin n, ∏ i ∈ C j, x i := by
  rw [diagramRowWeight_eq_sum_single]
  have hsum : ∀ (s : Finset (Fin n)),
      (∑ j ∈ s, ∑ i ∈ C j, Finsupp.single i (1 : ℕ)).prod (fun i e ↦ x i ^ e) =
        ∏ j ∈ s, ∏ i ∈ C j, x i := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.prod_insert hat,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        finsuppProd_sum_single, ih]
  exact hsum Finset.univ

/-- Under `torusRowScale R x`, each upper-triangular minor `upperTriangularMinorDet R C D` scales
by `∏ i ∈ C, x i`. -/
theorem torusRowScale_upperTriangularMinorDet (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → R)
    (C D : Finset (Fin n)) :
    torusRowScale R x (upperTriangularMinorDet R C D) =
      MvPolynomial.C (∏ i ∈ C, x i) * upperTriangularMinorDet R C D := by
  rw [← finsuppProd_sum_single x C]
  exact torusRowScale_eq_C_prod_mul_of_mem_support x fun _ hm ↦
    monomialRowWeight_eq_of_mem_support_upperTriangularMinorDet hm

/-- Under `torusRowScale R x`, each column-minor product `diagramMinorProd R D C` scales by
`∏ j, ∏ i ∈ C j, x i`. -/
theorem torusRowScale_diagramMinorProd (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → R)
    (D C : GridDiagram n) :
    torusRowScale R x (diagramMinorProd R D C) =
      MvPolynomial.C (∏ j : Fin n, ∏ i ∈ C j, x i) * diagramMinorProd R D C := by
  rw [diagramMinorProd_def, map_prod]
  simp_rw [torusRowScale_upperTriangularMinorDet R x]
  rw [Finset.prod_mul_distrib, ← map_prod]

/-- `Finsupp.prod` form of `torusRowScale_diagramMinorProd`. -/
theorem torusRowScale_diagramMinorProd_eq_finsuppProd (R : Type*) [CommRing R] {n : ℕ}
    (x : Fin n → R) (D C : GridDiagram n) :
    torusRowScale R x (diagramMinorProd R D C) =
      MvPolynomial.C ((diagramRowWeight C).prod fun i e ↦ x i ^ e) * diagramMinorProd R D C := by
  rw [torusRowScale_diagramMinorProd, finsuppProd_diagramRowWeight]

/-- Right Borel torus action $f(X^{-1} Y)$ on a single minor determinant over a field `K`. -/
theorem torusRowScale_inv_upperTriangularMinorDet (K : Type*) [Field K] {n : ℕ} (x : Fin n → K)
    (C D : Finset (Fin n)) :
    torusRowScale K (fun i ↦ (x i)⁻¹) (upperTriangularMinorDet K C D) =
      MvPolynomial.C (∏ i ∈ C, (x i)⁻¹) * upperTriangularMinorDet K C D :=
  torusRowScale_upperTriangularMinorDet K (fun i ↦ (x i)⁻¹) C D

/-- Right Borel torus action $f(X^{-1} Y)$ on `diagramMinorProd K D C` over a field `K`:
`diagramMinorProd K D C` is an eigenvector with eigenvalue `∏ j, ∏ i ∈ C j, (x i)⁻¹`. -/
theorem torusRowScale_inv_diagramMinorProd (K : Type*) [Field K] {n : ℕ} (x : Fin n → K)
    (D C : GridDiagram n) :
    torusRowScale K (fun i ↦ (x i)⁻¹) (diagramMinorProd K D C) =
      MvPolynomial.C (∏ j : Fin n, ∏ i ∈ C j, (x i)⁻¹) * diagramMinorProd K D C :=
  torusRowScale_diagramMinorProd K (fun i ↦ (x i)⁻¹) D C

end TorusRowAction

/-! ### Section 2: Flagged Weyl Module and Weight-Space Decomposition -/

section FlaggedWeylModuleDef

variable (K : Type*) [Field K] {n : ℕ}

/-- The **flagged Weyl module** $\mathcal{M}_D$ of an $n \times n$ grid diagram `D` over a field
`K`, defined as the $K$-linear span of `{diagramMinorProd K D C | C ≤ D}` inside
`MvPolynomial (Fin n × Fin n) K`. -/
noncomputable def flaggedWeylModule (D : GridDiagram n) :
    Submodule K (MvPolynomial (Fin n × Fin n) K) :=
  Submodule.span K (diagramMinorProd K D '' (galeSubdiagrams D : Set (GridDiagram n)))

theorem flaggedWeylModule_def (D : GridDiagram n) :
    flaggedWeylModule K D =
      Submodule.span K (diagramMinorProd K D '' (galeSubdiagrams D : Set (GridDiagram n))) := rfl

/-- The flagged Weyl module `flaggedWeylModule K D` is finite-dimensional over `K`. -/
instance instModuleFiniteFlaggedWeylModule (D : GridDiagram n) :
    Module.Finite K (flaggedWeylModule K D) :=
  Module.Finite.span_of_finite K ((galeSubdiagrams D).finite_toSet.image _)

/-- The **torus weight space** $\mathcal{M}_{D,\alpha}$ of row weight `α : Fin n →₀ ℕ`, spanned by
`diagramMinorProd K D C` with `C ≤ D` and `diagramRowWeight C = α`. -/
noncomputable def flaggedWeylWeightSpace (D : GridDiagram n) (α : Fin n →₀ ℕ) :
    Submodule K (MvPolynomial (Fin n × Fin n) K) :=
  Submodule.span K (diagramMinorProd K D ''
    {C ∈ (galeSubdiagrams D : Set (GridDiagram n)) | diagramRowWeight C = α})

theorem flaggedWeylWeightSpace_def (D : GridDiagram n) (α : Fin n →₀ ℕ) :
    flaggedWeylWeightSpace K D α = Submodule.span K (diagramMinorProd K D ''
      {C ∈ (galeSubdiagrams D : Set (GridDiagram n)) | diagramRowWeight C = α}) := rfl

/-- Every weight space `flaggedWeylWeightSpace K D α` is finite-dimensional over `K`. -/
instance instModuleFiniteFlaggedWeylWeightSpace (D : GridDiagram n) (α : Fin n →₀ ℕ) :
    Module.Finite K (flaggedWeylWeightSpace K D α) :=
  Module.Finite.span_of_finite K
    (((galeSubdiagrams D).finite_toSet.sep fun C ↦ diagramRowWeight C = α).image _)

/-- Every weight space `flaggedWeylWeightSpace K D α` is a submodule of `flaggedWeylModule K D`. -/
theorem flaggedWeylWeightSpace_le_flaggedWeylModule (D : GridDiagram n) (α : Fin n →₀ ℕ) :
    flaggedWeylWeightSpace K D α ≤ flaggedWeylModule K D :=
  Submodule.span_mono (Set.image_mono fun _ h ↦ h.1)

/-- The `K`-linear projection onto the row-weight-`α` homogeneous component of
`MvPolynomial (Fin n × Fin n) K`, built directly on `MvPolynomial.weightedHomogeneousComponent`. -/
noncomputable def weightFilterLinearMap (α : Fin n →₀ ℕ) :
    MvPolynomial (Fin n × Fin n) K →ₗ[K] MvPolynomial (Fin n × Fin n) K :=
  MvPolynomial.weightedHomogeneousComponent (fun p : Fin n × Fin n ↦ Finsupp.single p.1 1) α

theorem weightFilterLinearMap_def (α : Fin n →₀ ℕ) :
    weightFilterLinearMap K α =
      MvPolynomial.weightedHomogeneousComponent (fun p : Fin n × Fin n ↦ Finsupp.single p.1 1) α :=
  rfl

private lemma weight_single_fst_eq_monomialRowWeight (m : (Fin n × Fin n) →₀ ℕ) :
    Finsupp.weight (fun p : Fin n × Fin n ↦ Finsupp.single p.1 (1 : ℕ)) m =
      monomialRowWeight m := by
  classical
  rw [Finsupp.weight_apply, monomialRowWeight_def, Finsupp.mapDomain]
  exact Finsupp.sum_congr fun p _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Coefficient formula for `weightFilterLinearMap K α`. -/
theorem coeff_weightFilterLinearMap (α : Fin n →₀ ℕ) (f : MvPolynomial (Fin n × Fin n) K)
    (m : (Fin n × Fin n) →₀ ℕ) :
    (weightFilterLinearMap K α f).coeff m =
      if monomialRowWeight m = α then f.coeff m else 0 := by
  classical
  rw [weightFilterLinearMap_def, MvPolynomial.coeff_weightedHomogeneousComponent,
    weight_single_fst_eq_monomialRowWeight]

/-- Action of `weightFilterLinearMap K α` on a polynomial whose support lies in row weight `β`. -/
theorem weightFilterLinearMap_eq_ite_of_mem_support {α β : Fin n →₀ ℕ}
    {f : MvPolynomial (Fin n × Fin n) K} (hf : ∀ m ∈ f.support, monomialRowWeight m = β) :
    weightFilterLinearMap K α f = if β = α then f else 0 := by
  ext m; rw [coeff_weightFilterLinearMap]
  by_cases hm : m ∈ f.support
  · rw [hf m hm]; split_ifs <;> simp
  · have hz : f.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    split_ifs <;> simp [hz]

/-- `weightFilterLinearMap K α` fixes `diagramMinorProd K D C` when `diagramRowWeight C = α` and
annihilates it otherwise. -/
theorem weightFilterLinearMap_diagramMinorProd (D C : GridDiagram n) (α : Fin n →₀ ℕ) :
    weightFilterLinearMap K α (diagramMinorProd K D C) =
      if diagramRowWeight C = α then diagramMinorProd K D C else 0 :=
  weightFilterLinearMap_eq_ite_of_mem_support K fun _ hm ↦
    monomialRowWeight_eq_of_mem_support_diagramMinorProd hm

/-- Every vector in `flaggedWeylWeightSpace K D β` is fixed by `weightFilterLinearMap K β` and
annihilated by `weightFilterLinearMap K α` for `α ≠ β`. -/
theorem weightFilterLinearMap_of_mem_flaggedWeylWeightSpace {D : GridDiagram n} {α β : Fin n →₀ ℕ}
    {f : MvPolynomial (Fin n × Fin n) K} (hf : f ∈ flaggedWeylWeightSpace K D β) :
    weightFilterLinearMap K α f = if β = α then f else 0 := by
  refine Submodule.span_induction
    (p := fun g _ ↦ weightFilterLinearMap K α g = if β = α then g else 0) ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy]; split_ifs <;> simp)
    (fun c x _ hx ↦ by rw [map_smul, hx]; split_ifs <;> simp) hf
  rintro _ ⟨C, ⟨_, rfl⟩, rfl⟩; exact weightFilterLinearMap_diagramMinorProd K D C α

/-- Every monomial in the support of any element of `flaggedWeylWeightSpace K D α` has row weight
`α`. -/
theorem monomialRowWeight_eq_of_mem_flaggedWeylWeightSpace {D : GridDiagram n} {α : Fin n →₀ ℕ}
    {f : MvPolynomial (Fin n × Fin n) K} (hf : f ∈ flaggedWeylWeightSpace K D α)
    {m : (Fin n × Fin n) →₀ ℕ} (hm : m ∈ f.support) :
    monomialRowWeight m = α := by
  have hfix := weightFilterLinearMap_of_mem_flaggedWeylWeightSpace K (α := α) hf
  rw [ite_eq_left rfl] at hfix
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n × Fin n) K ↦ p.coeff m) hfix
  rw [coeff_weightFilterLinearMap] at hcoeff
  by_contra hne; rw [ite_eq_right hne] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hm hcoeff.symm

/-- The weight spaces `flaggedWeylWeightSpace K D α` indexed by the active weights
`α ∈ (galeSubdiagrams D).image diagramRowWeight` are mutually independent. -/
theorem iSupIndep_flaggedWeylWeightSpace (D : GridDiagram n) :
    iSupIndep (fun α : (galeSubdiagrams D).image diagramRowWeight ↦
      flaggedWeylWeightSpace K D α.1) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum α hα
  have hproj := congrArg (weightFilterLinearMap K α.1) hsum
  rw [map_sum, map_zero] at hproj
  have hterm : ∀ β ∈ s, weightFilterLinearMap K α.1 (f β) = if β = α then f β else 0 :=
    fun β hβ ↦ by
      rw [weightFilterLinearMap_of_mem_flaggedWeylWeightSpace K (hf β hβ)]
      by_cases hβα : β = α
      · subst hβα; simp
      · rw [ite_eq_right fun h ↦ hβα (Subtype.ext h), ite_eq_right hβα]
  rwa [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s α, ite_eq_left hα] at hproj

/-- The flagged Weyl module `flaggedWeylModule K D` equals the supremum of its active weight spaces
`flaggedWeylWeightSpace K D α`. -/
theorem biSup_flaggedWeylWeightSpace_eq_flaggedWeylModule (D : GridDiagram n) :
    ⨆ α ∈ (galeSubdiagrams D).image diagramRowWeight, flaggedWeylWeightSpace K D α =
      flaggedWeylModule K D := by
  classical
  refine le_antisymm (iSup₂_le fun α _ ↦ flaggedWeylWeightSpace_le_flaggedWeylModule K D α) ?_
  rw [flaggedWeylModule_def, Submodule.span_le]
  rintro _ ⟨C, hC, rfl⟩
  exact SetLike.mem_coe.mpr <| Submodule.mem_iSup_of_mem (diagramRowWeight C) <|
    Submodule.mem_iSup_of_mem (Finset.mem_image_of_mem diagramRowWeight (Finset.mem_coe.mp hC)) <|
    Submodule.subset_span ⟨C, ⟨hC, rfl⟩, rfl⟩

/-- Canonical `K`-linear equivalence decomposing `flaggedWeylModule K D` as the external direct
product of its active weight spaces `flaggedWeylWeightSpace K D α`. -/
noncomputable def flaggedWeylModuleEquivPi (D : GridDiagram n) :
    (∀ α : (galeSubdiagrams D).image diagramRowWeight, flaggedWeylWeightSpace K D α.1) ≃ₗ[K]
      flaggedWeylModule K D := by
  classical
  let toFun :
      (∀ α : (galeSubdiagrams D).image diagramRowWeight, flaggedWeylWeightSpace K D α.1) →ₗ[K]
        flaggedWeylModule K D :=
    { toFun := fun v ↦
        ⟨∑ α : (galeSubdiagrams D).image diagramRowWeight, (v α : MvPolynomial (Fin n × Fin n) K),
          Submodule.sum_mem _ fun α _ ↦
            flaggedWeylWeightSpace_le_flaggedWeylModule K D α.1 (v α).2⟩
      map_add' := fun _ _ ↦ Subtype.ext Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ Subtype.ext Finset.smul_sum.symm }
  have hinj : Function.Injective toFun := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (iSupIndep_flaggedWeylWeightSpace K D) Finset.univ (fun α ↦ (v α : MvPolynomial _ K))
      (fun α _ ↦ (v α).2) (congrArg Subtype.val hv)
    exact funext fun α ↦ Subtype.ext (hind α (Finset.mem_univ α))
  have hsurj : Function.Surjective toFun := fun ⟨f, hf⟩ ↦ by
    have hf' : f ∈ ⨆ α : (galeSubdiagrams D).image diagramRowWeight,
        flaggedWeylWeightSpace K D α.1 := by
      rwa [← biSup_flaggedWeylWeightSpace_eq_flaggedWeylModule K D, iSup_subtype'] at hf
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hf'
    obtain ⟨g, hg_mem, hgf⟩ := hf'
    refine ⟨fun α ↦ ⟨g α, hg_mem α⟩, Subtype.ext ?_⟩
    change ∑ α : (galeSubdiagrams D).image diagramRowWeight, (g α : MvPolynomial _ K) = f
    simpa only [Finsupp.sum_fintype g (fun _ xi ↦ xi) (fun _ ↦ rfl)] using hgf
  exact LinearEquiv.ofBijective toFun ⟨hinj, hsurj⟩

/-- Evaluation of `flaggedWeylModuleEquivPi K D` as the ambient sum of weight components. -/
@[simp]
theorem flaggedWeylModuleEquivPi_apply_val (D : GridDiagram n)
    (v : ∀ α : (galeSubdiagrams D).image diagramRowWeight, flaggedWeylWeightSpace K D α.1) :
    (flaggedWeylModuleEquivPi K D v : MvPolynomial (Fin n × Fin n) K) =
      ∑ α : (galeSubdiagrams D).image diagramRowWeight, (v α : MvPolynomial (Fin n × Fin n) K) :=
  rfl

/-- Dimension decomposition of `flaggedWeylModule K D` as the sum of dimensions of its weight
spaces. -/
theorem finrank_flaggedWeylModule_eq_sum (D : GridDiagram n) :
    Module.finrank K (flaggedWeylModule K D) =
      ∑ α ∈ (galeSubdiagrams D).image diagramRowWeight,
        Module.finrank K (flaggedWeylWeightSpace K D α) := by
  classical
  rw [← (flaggedWeylModuleEquivPi K D).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort ((galeSubdiagrams D).image diagramRowWeight)
    (fun α ↦ Module.finrank K (flaggedWeylWeightSpace K D α))

end FlaggedWeylModuleDef

/-! ### Section 3: Torus Endomorphisms and Genuine `LinearMap.trace` Characters -/

section TorusTraceCharacters

variable (K : Type*) [Field K] {n : ℕ}

/-- Every weight space `flaggedWeylWeightSpace K D α` is invariant under `torusRowScale K x`, which
acts on it by scalar multiplication by `α.prod fun i e ↦ x i ^ e`. -/
theorem torusRowScale_eq_smul_of_mem_flaggedWeylWeightSpace (D : GridDiagram n) (α : Fin n →₀ ℕ)
    (x : Fin n → K) {f : MvPolynomial (Fin n × Fin n) K}
    (hf : f ∈ flaggedWeylWeightSpace K D α) :
    torusRowScale K x f = (α.prod fun i e ↦ x i ^ e) • f := by
  rw [torusRowScale_eq_C_prod_mul_of_mem_support x fun _ hm ↦
    monomialRowWeight_eq_of_mem_flaggedWeylWeightSpace K hf hm, MvPolynomial.smul_eq_C_mul]

/-- The diagonal torus endomorphism on a single weight space `flaggedWeylWeightSpace K D α`,
restricted from `torusRowScale K x`. -/
noncomputable def flaggedWeylWeightTorusEndo (D : GridDiagram n) (α : Fin n →₀ ℕ)
    (x : Fin n → K) : Module.End K (flaggedWeylWeightSpace K D α) :=
  (torusRowScale K x).toLinearMap.restrict fun f hf ↦ by
    rw [AlgHom.toLinearMap_apply, torusRowScale_eq_smul_of_mem_flaggedWeylWeightSpace K D α x hf]
    exact Submodule.smul_mem _ _ hf

theorem flaggedWeylWeightTorusEndo_def (D : GridDiagram n) (α : Fin n →₀ ℕ) (x : Fin n → K) :
    flaggedWeylWeightTorusEndo K D α x =
      (torusRowScale K x).toLinearMap.restrict (fun f hf ↦ by
        rw [AlgHom.toLinearMap_apply,
          torusRowScale_eq_smul_of_mem_flaggedWeylWeightSpace K D α x hf]
        exact Submodule.smul_mem _ _ hf) := rfl

/-- On `flaggedWeylWeightSpace K D α`, `flaggedWeylWeightTorusEndo K D α x` is the scalar operator
`(α.prod fun i e ↦ x i ^ e) • id`. -/
theorem flaggedWeylWeightTorusEndo_eq_smul_id (D : GridDiagram n) (α : Fin n →₀ ℕ)
    (x : Fin n → K) :
    flaggedWeylWeightTorusEndo K D α x =
      (α.prod fun i e ↦ x i ^ e) •
        (LinearMap.id : Module.End K (flaggedWeylWeightSpace K D α)) :=
  LinearMap.ext fun ⟨_, hf⟩ ↦ Subtype.ext
    (torusRowScale_eq_smul_of_mem_flaggedWeylWeightSpace K D α x hf)

/-- `flaggedWeylModule K D` is invariant under `torusRowScale K x`. -/
theorem torusRowScale_mem_flaggedWeylModule (D : GridDiagram n) (x : Fin n → K)
    {f : MvPolynomial (Fin n × Fin n) K} (hf : f ∈ flaggedWeylModule K D) :
    torusRowScale K x f ∈ flaggedWeylModule K D := by
  refine Submodule.span_induction (p := fun g _ ↦ torusRowScale K x g ∈ flaggedWeylModule K D)
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun _ _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ hu) hf
  rintro _ ⟨C, hC, rfl⟩
  rw [torusRowScale_diagramMinorProd, ← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, hC, rfl⟩)

/-- The diagonal torus endomorphism on `flaggedWeylModule K D`, restricted from
`torusRowScale K x`. -/
noncomputable def flaggedWeylTorusEndo (D : GridDiagram n) (x : Fin n → K) :
    Module.End K (flaggedWeylModule K D) :=
  (torusRowScale K x).toLinearMap.restrict fun _ hf ↦
    torusRowScale_mem_flaggedWeylModule K D x hf

theorem flaggedWeylTorusEndo_def (D : GridDiagram n) (x : Fin n → K) :
    flaggedWeylTorusEndo K D x =
      (torusRowScale K x).toLinearMap.restrict (fun _ hf ↦
        torusRowScale_mem_flaggedWeylModule K D x hf) := rfl

@[simp]
theorem flaggedWeylTorusEndo_apply_val (D : GridDiagram n) (x : Fin n → K)
    (v : flaggedWeylModule K D) :
    (flaggedWeylTorusEndo K D x v : MvPolynomial (Fin n × Fin n) K) =
      torusRowScale K x (v : MvPolynomial (Fin n × Fin n) K) := rfl

/-- The **character** of `flaggedWeylModule K D` evaluated at `x : Fin n → K`, defined via
`LinearMap.trace` of the right Borel torus action $f(Y) \cdot X = f(X^{-1} Y)$. -/
noncomputable def flaggedWeylCharTrace (D : GridDiagram n) (x : Fin n → K) : K :=
  LinearMap.trace K (flaggedWeylModule K D) (flaggedWeylTorusEndo K D fun i ↦ (x i)⁻¹)

theorem flaggedWeylCharTrace_def (D : GridDiagram n) (x : Fin n → K) :
    flaggedWeylCharTrace K D x =
      LinearMap.trace K (flaggedWeylModule K D) (flaggedWeylTorusEndo K D fun i ↦ (x i)⁻¹) := rfl

/-- The **dual character** of `flaggedWeylModule K D` evaluated at `x : Fin n → K`, defined via
`LinearMap.trace` of the dual-representation operator `Module.Dual.transpose` on
`Module.Dual K (flaggedWeylModule K D)`. -/
noncomputable def flaggedWeylDualCharTrace (D : GridDiagram n) (x : Fin n → K) : K :=
  LinearMap.trace K (Module.Dual K (flaggedWeylModule K D))
    (Module.Dual.transpose (R := K) (flaggedWeylTorusEndo K D x))

theorem flaggedWeylDualCharTrace_def (D : GridDiagram n) (x : Fin n → K) :
    flaggedWeylDualCharTrace K D x =
      LinearMap.trace K (Module.Dual K (flaggedWeylModule K D))
        (Module.Dual.transpose (R := K) (flaggedWeylTorusEndo K D x)) := rfl

/-- By `LinearMap.trace_transpose'`, the dual character trace equals the trace of
`flaggedWeylTorusEndo K D x` on `flaggedWeylModule K D`. -/
theorem flaggedWeylDualCharTrace_eq_trace_flaggedWeylTorusEndo (D : GridDiagram n)
    (x : Fin n → K) :
    flaggedWeylDualCharTrace K D x =
      LinearMap.trace K (flaggedWeylModule K D) (flaggedWeylTorusEndo K D x) :=
  LinearMap.trace_transpose' (flaggedWeylTorusEndo K D x)

/-- Reciprocity over any field `K` between dual character trace and character trace:
$\mathrm{Char}^*(\mathcal{M}_D)(x) = \mathrm{Char}(\mathcal{M}_D)(x^{-1})$. -/
theorem flaggedWeylDualCharTrace_eq_flaggedWeylCharTrace_inv (D : GridDiagram n) (x : Fin n → K) :
    flaggedWeylDualCharTrace K D x = flaggedWeylCharTrace K D (fun i ↦ (x i)⁻¹) := by
  rw [flaggedWeylDualCharTrace_eq_trace_flaggedWeylTorusEndo, flaggedWeylCharTrace_def]
  simp_rw [inv_inv]

/-- Inverse reciprocity: $\mathrm{Char}(\mathcal{M}_D)(x) = \mathrm{Char}^*(\mathcal{M}_D)(x^{-1})$.
-/
theorem flaggedWeylCharTrace_eq_flaggedWeylDualCharTrace_inv (D : GridDiagram n) (x : Fin n → K) :
    flaggedWeylCharTrace K D x = flaggedWeylDualCharTrace K D (fun i ↦ (x i)⁻¹) := by
  rw [flaggedWeylDualCharTrace_eq_trace_flaggedWeylTorusEndo, flaggedWeylCharTrace_def]

private lemma trace_pi_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    (T : ∀ i, Module.End K (V i)) :
    LinearMap.trace K (∀ i, V i)
        (∑ i : ι, (LinearMap.single K V i).comp ((T i).comp (LinearMap.proj i))) =
      ∑ i : ι, LinearMap.trace K (V i) (T i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hps : (LinearMap.proj i : (∀ j, V j) →ₗ[K] V i).comp (LinearMap.single K V i) =
      LinearMap.id := LinearMap.ext fun _ ↦ by simp
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, hps, LinearMap.comp_id]

/-- Explicit weight-space sum formula for the trace of `flaggedWeylTorusEndo K D x`. -/
theorem trace_flaggedWeylTorusEndo_eq_sum (D : GridDiagram n) (x : Fin n → K) :
    LinearMap.trace K (flaggedWeylModule K D) (flaggedWeylTorusEndo K D x) =
      ∑ α ∈ (galeSubdiagrams D).image diagramRowWeight,
        (Module.finrank K (flaggedWeylWeightSpace K D α) : K) * (α.prod fun i e ↦ x i ^ e) := by
  classical
  let e := flaggedWeylModuleEquivPi K D
  let V : (galeSubdiagrams D).image diagramRowWeight → Type _ :=
    fun α ↦ flaggedWeylWeightSpace K D α.1
  let diagOp : Module.End K (∀ α, V α) :=
    ∑ α : (galeSubdiagrams D).image diagramRowWeight,
      (LinearMap.single K V α).comp ((flaggedWeylWeightTorusEndo K D α.1 x).comp (LinearMap.proj α))
  have hconj : e.conj diagOp = flaggedWeylTorusEndo K D x := LinearMap.ext fun w ↦ by
    obtain ⟨v, rfl⟩ := e.surjective w; apply Subtype.ext
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, flaggedWeylTorusEndo_apply_val,
      flaggedWeylModuleEquivPi_apply_val, flaggedWeylModuleEquivPi_apply_val, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [diagOp, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.single_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single α (fun β _ hβα ↦ by simp [Pi.single_eq_of_ne hβα.symm])
      (fun h ↦ absurd (Finset.mem_univ α) h), Pi.single_eq_same]; rfl
  rw [← hconj, LinearMap.trace_conj', trace_pi_diag K V]
  refine (Finset.sum_coe_sort ((galeSubdiagrams D).image diagramRowWeight)
    (fun α ↦ LinearMap.trace K (flaggedWeylWeightSpace K D α)
      (flaggedWeylWeightTorusEndo K D α x))).trans (Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [flaggedWeylWeightTorusEndo_eq_smul_id, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]

end TorusTraceCharacters

/-! ### Section 4: Dual-Character Polynomial, Bounds, and Attainment Criteria -/

section DualCharAndAttainment

variable (K : Type*) [Field K] {n : ℕ}

/-- The **dual-character polynomial** $\mathrm{Char}^*(\mathcal{M}_D)(x) \in \mathbb{Z}[x_0, \dots,
x_{n-1}]$, whose coefficient at $x^\alpha$ is `Module.finrank K (flaggedWeylWeightSpace K D α)`. -/
noncomputable def flaggedWeylDualChar (D : GridDiagram n) : MvPolynomial (Fin n) ℤ :=
  ∑ α ∈ (galeSubdiagrams D).image diagramRowWeight,
    MvPolynomial.monomial α (Module.finrank K (flaggedWeylWeightSpace K D α) : ℤ)

theorem flaggedWeylDualChar_def (D : GridDiagram n) :
    flaggedWeylDualChar K D =
      ∑ α ∈ (galeSubdiagrams D).image diagramRowWeight,
        MvPolynomial.monomial α (Module.finrank K (flaggedWeylWeightSpace K D α) : ℤ) := rfl

/-- If `α` is not the row weight of any Gale subdiagram `C ≤ D`, then `flaggedWeylWeightSpace K D α`
is trivial (`⊥`). -/
theorem flaggedWeylWeightSpace_eq_bot_of_notMem_image (D : GridDiagram n) {α : Fin n →₀ ℕ}
    (hα : α ∉ (galeSubdiagrams D).image diagramRowWeight) :
    flaggedWeylWeightSpace K D α = ⊥ := by
  rw [flaggedWeylWeightSpace_def, Submodule.span_eq_bot]
  rintro _ ⟨C, ⟨hC, rfl⟩, rfl⟩
  exact absurd (Finset.mem_image_of_mem diagramRowWeight (Finset.mem_coe.mp hC)) hα

/-- Coefficient formula for `flaggedWeylDualChar K D`: the coefficient of $x^\alpha$ equals
`(Module.finrank K (flaggedWeylWeightSpace K D α) : ℤ)` for every exponent vector `α`. -/
@[simp]
theorem coeff_flaggedWeylDualChar (D : GridDiagram n) (α : Fin n →₀ ℕ) :
    (flaggedWeylDualChar K D).coeff α = (Module.finrank K (flaggedWeylWeightSpace K D α) : ℤ) := by
  classical
  rw [flaggedWeylDualChar_def, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]; rw [Finset.sum_ite_eq']
  split_ifs with hα
  · rfl
  · rw [flaggedWeylWeightSpace_eq_bot_of_notMem_image K D hα, finrank_bot, Nat.cast_zero]

/-- Monomial support of `flaggedWeylDualChar K D`: `α` lies in the support iff there exists a Gale
subdiagram `C ≤ D` with `diagramRowWeight C = α`. -/
theorem mem_support_flaggedWeylDualChar_iff (D : GridDiagram n) (α : Fin n →₀ ℕ) :
    α ∈ (flaggedWeylDualChar K D).support ↔
      ∃ C : GridDiagram n, C.Le D ∧ diagramRowWeight C = α := by
  rw [MvPolynomial.mem_support_iff, coeff_flaggedWeylDualChar, Nat.cast_ne_zero]
  constructor
  · intro hne; by_contra hnot
    have hα : α ∉ (galeSubdiagrams D).image diagramRowWeight := fun hmem ↦ by
      obtain ⟨C, hC, hwt⟩ := Finset.mem_image.mp hmem
      exact hnot ⟨C, mem_galeSubdiagrams_iff.mp hC, hwt⟩
    rw [flaggedWeylWeightSpace_eq_bot_of_notMem_image K D hα, finrank_bot] at hne; exact hne rfl
  · rintro ⟨C, hCD, hwt⟩
    have hmem : diagramMinorProd K D C ∈ flaggedWeylWeightSpace K D α :=
      Submodule.subset_span ⟨C, ⟨Finset.mem_coe.mpr (mem_galeSubdiagrams_iff.mpr hCD), hwt⟩, rfl⟩
    have hnz : diagramMinorProd K D C ≠ 0 := (diagramMinorProd_ne_zero_iff K D C).mpr hCD
    exact (Module.finrank_pos_iff.mpr
      ⟨⟨⟨diagramMinorProd K D C, hmem⟩, 0, fun h ↦ hnz (congrArg Subtype.val h)⟩⟩).ne'

/-- Trace bridge: the dual character trace $\mathrm{Char}^*(\mathcal{M}_D)(x)$ equals the
evaluation of `flaggedWeylDualChar K D` at `x : Fin n → K`. -/
theorem flaggedWeylDualCharTrace_eq_aeval_flaggedWeylDualChar (D : GridDiagram n) (x : Fin n → K) :
    flaggedWeylDualCharTrace K D x = MvPolynomial.aeval x (flaggedWeylDualChar K D) := by
  rw [flaggedWeylDualCharTrace_eq_trace_flaggedWeylTorusEndo, trace_flaggedWeylTorusEndo_eq_sum,
    flaggedWeylDualChar_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [MvPolynomial.aeval_monomial]; simp only [eq_intCast, Int.cast_natCast]

/-- Trace bridge: the character trace $\mathrm{Char}(\mathcal{M}_D)(x)$ equals the evaluation of
`flaggedWeylDualChar K D` at $x^{-1} = (x_0^{-1}, \dots, x_{n-1}^{-1})$. -/
theorem flaggedWeylCharTrace_eq_aeval_inv_flaggedWeylDualChar (D : GridDiagram n) (x : Fin n → K) :
    flaggedWeylCharTrace K D x =
      MvPolynomial.aeval (fun i ↦ (x i)⁻¹) (flaggedWeylDualChar K D) := by
  rw [flaggedWeylCharTrace_eq_flaggedWeylDualCharTrace_inv,
    flaggedWeylDualCharTrace_eq_aeval_flaggedWeylDualChar]

/-- Upper bound on the dimension of each weight space `flaggedWeylWeightSpace K D α` by the fiber
cardinality `((galeSubdiagrams D).filter (fun C ↦ diagramRowWeight C = α)).card`. -/
theorem finrank_flaggedWeylWeightSpace_le_card (D : GridDiagram n) (α : Fin n →₀ ℕ) :
    Module.finrank K (flaggedWeylWeightSpace K D α) ≤
      ((galeSubdiagrams D).filter fun C ↦ diagramRowWeight C = α).card := by
  classical
  let s : Finset (GridDiagram n) := (galeSubdiagrams D).filter fun C ↦ diagramRowWeight C = α
  have hspan : flaggedWeylWeightSpace K D α =
      Submodule.span K (Set.range fun C : s ↦ diagramMinorProd K D C.1) := by
    rw [flaggedWeylWeightSpace_def]; congr 1; ext f; simp [s]
  rw [hspan]
  exact (finrank_range_le_card (fun C : s ↦ diagramMinorProd K D C.1)).trans_eq (Fintype.card_coe s)

/-- Coefficientwise lower bound:
$\mathrm{Min}_D(x) \le_{\mathrm{coeff}} \mathrm{Char}^*(\mathcal{M}_D)(x)$. -/
theorem minPoly_coeffLe_flaggedWeylDualChar (D : GridDiagram n) :
    (minPoly D).CoeffLe (flaggedWeylDualChar K D) := fun α ↦ by
  rw [coeff_minPoly, coeff_flaggedWeylDualChar]
  split_ifs with hex
  · have hsupp := (mem_support_flaggedWeylDualChar_iff K D α).mpr hex
    rw [MvPolynomial.mem_support_iff, coeff_flaggedWeylDualChar, Nat.cast_ne_zero] at hsupp
    exact_mod_cast Nat.pos_of_ne_zero hsupp
  · exact Nat.cast_nonneg _

/-- Coefficientwise upper bound:
$\mathrm{Char}^*(\mathcal{M}_D)(x) \le_{\mathrm{coeff}} \mathrm{Max}_D(x)$. -/
theorem flaggedWeylDualChar_coeffLe_maxPoly (D : GridDiagram n) :
    (flaggedWeylDualChar K D).CoeffLe (maxPoly D) := fun α ↦ by
  rw [coeff_flaggedWeylDualChar, coeff_maxPoly]
  exact_mod_cast finrank_flaggedWeylWeightSpace_le_card K D α

/-- Lower-bound attainment criterion: $\mathrm{Char}^*(\mathcal{M}_D) = \mathrm{Min}_D$ iff every
active weight space in the support has dimension `1`. -/
theorem flaggedWeylDualChar_eq_minPoly_iff (D : GridDiagram n) :
    flaggedWeylDualChar K D = minPoly D ↔
      ∀ α, α ∈ (flaggedWeylDualChar K D).support →
        Module.finrank K (flaggedWeylWeightSpace K D α) = 1 := by
  refine ⟨fun heq α hα ↦ ?_, fun hdim ↦ ?_⟩
  · have hcoeff : (flaggedWeylDualChar K D).coeff α = (minPoly D).coeff α := by rw [heq]
    rw [coeff_flaggedWeylDualChar, coeff_minPoly,
      ite_eq_left ((mem_support_flaggedWeylDualChar_iff K D α).mp hα)] at hcoeff
    exact_mod_cast hcoeff
  · ext α; rw [coeff_flaggedWeylDualChar, coeff_minPoly]
    split_ifs with hex
    · exact_mod_cast hdim α ((mem_support_flaggedWeylDualChar_iff K D α).mpr hex)
    · have hnot : α ∉ (galeSubdiagrams D).image diagramRowWeight := fun hmem ↦ by
        obtain ⟨C, hC, hwt⟩ := Finset.mem_image.mp hmem
        exact hex ⟨C, mem_galeSubdiagrams_iff.mp hC, hwt⟩
      rw [flaggedWeylWeightSpace_eq_bot_of_notMem_image K D hnot, finrank_bot, Nat.cast_zero]

/-- Equivalent lower-bound attainment criterion: $\mathrm{Char}^*(\mathcal{M}_D) = \mathrm{Min}_D$
iff every weight space has dimension at most `1`. -/
theorem flaggedWeylDualChar_eq_minPoly_iff_forall_finrank_le_one (D : GridDiagram n) :
    flaggedWeylDualChar K D = minPoly D ↔
      ∀ α, Module.finrank K (flaggedWeylWeightSpace K D α) ≤ 1 := by
  rw [flaggedWeylDualChar_eq_minPoly_iff]
  refine ⟨fun h α ↦ ?_, fun h α hα ↦ ?_⟩
  · by_cases hα : α ∈ (flaggedWeylDualChar K D).support
    · exact (h α hα).le
    · rw [MvPolynomial.notMem_support_iff, coeff_flaggedWeylDualChar, Nat.cast_eq_zero] at hα
      omega
  · rw [MvPolynomial.mem_support_iff, coeff_flaggedWeylDualChar, Nat.cast_ne_zero] at hα
    have hle := h α; omega

/-- Global linear independence of `{diagramMinorProd K D C | C ≤ D}` holds iff the weight-`α`
fiber `{diagramMinorProd K D C | C ≤ D, diagramRowWeight C = α}` is linearly independent for every
weight `α`. -/
theorem linearIndependent_diagramMinorProd_iff_forall_weight (D : GridDiagram n) :
    LinearIndependent K (fun C : {C : GridDiagram n // C.Le D} ↦ diagramMinorProd K D C.1) ↔
      ∀ α : Fin n →₀ ℕ,
        LinearIndependent K
          (fun C : {C : GridDiagram n // C.Le D ∧ diagramRowWeight C = α} ↦
            diagramMinorProd K D C.1) := by
  classical
  constructor
  · intro hli α
    let ι : {C : GridDiagram n // C.Le D ∧ diagramRowWeight C = α} →
        {C : GridDiagram n // C.Le D} := fun C ↦ ⟨C.1, C.2.1⟩
    exact hli.comp ι fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : {C : GridDiagram n // C.Le D} → GridDiagram n) h)
  · intro hall; rw [Fintype.linearIndependent_iff]; intro c hsum C₀
    let α := diagramRowWeight C₀.1
    have hproj := congrArg (weightFilterLinearMap K α) hsum
    rw [map_sum, map_zero] at hproj
    simp_rw [map_smul, weightFilterLinearMap_diagramMinorProd] at hproj
    have hite : ∀ C : {C : GridDiagram n // C.Le D},
        c C • (if diagramRowWeight C.1 = α then diagramMinorProd K D C.1 else 0) =
          if diagramRowWeight C.1 = α then c C • diagramMinorProd K D C.1 else 0 := fun _ ↦ by
      split_ifs <;> simp
    simp_rw [hite] at hproj; rw [← Finset.sum_filter] at hproj
    let c' : {C : GridDiagram n // C.Le D ∧ diagramRowWeight C = α} → K := fun C ↦ c ⟨C.1, C.2.1⟩
    have hsum' : ∑ C : {C : GridDiagram n // C.Le D ∧ diagramRowWeight C = α},
        c' C • diagramMinorProd K D C.1 = 0 := by
      rw [← hproj]
      exact Finset.sum_bij (fun C _ ↦ (⟨C.1, C.2.1⟩ : {C : GridDiagram n // C.Le D}))
        (fun C _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2.2⟩)
        (fun _ _ _ _ h ↦
          Subtype.ext (congrArg (Subtype.val : {C : GridDiagram n // C.Le D} → GridDiagram n) h))
        (fun C hC ↦ ⟨⟨C.1, C.2, (Finset.mem_filter.mp hC).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    exact Fintype.linearIndependent_iff.mp (hall α) c' hsum' ⟨C₀.1, C₀.2, rfl⟩

/-- Upper-bound attainment criterion by weight-space dimensions:
$\mathrm{Char}^*(\mathcal{M}_D) = \mathrm{Max}_D$ iff every weight space has dimension equal to the
number of Gale subdiagrams of that weight. -/
theorem flaggedWeylDualChar_eq_maxPoly_iff_forall_finrank (D : GridDiagram n) :
    flaggedWeylDualChar K D = maxPoly D ↔ ∀ α : Fin n →₀ ℕ,
      Module.finrank K (flaggedWeylWeightSpace K D α) =
        ((galeSubdiagrams D).filter fun C ↦ diagramRowWeight C = α).card := by
  refine ⟨fun heq α ↦ ?_, fun hall ↦ MvPolynomial.ext _ _ fun α ↦ ?_⟩
  · have hcoeff : (flaggedWeylDualChar K D).coeff α = (maxPoly D).coeff α := by rw [heq]
    rw [coeff_flaggedWeylDualChar, coeff_maxPoly] at hcoeff; exact_mod_cast hcoeff
  · rw [coeff_flaggedWeylDualChar, coeff_maxPoly]; exact_mod_cast hall α

/-- Upper-bound attainment criterion by global linear independence:
$\mathrm{Char}^*(\mathcal{M}_D) = \mathrm{Max}_D$ iff `{diagramMinorProd K D C | C ≤ D}` is
linearly independent over `K`. -/
theorem flaggedWeylDualChar_eq_maxPoly_iff (D : GridDiagram n) :
    flaggedWeylDualChar K D = maxPoly D ↔
      LinearIndependent K (fun C : {C : GridDiagram n // C.Le D} ↦ diagramMinorProd K D C.1) := by
  classical
  rw [flaggedWeylDualChar_eq_maxPoly_iff_forall_finrank,
    linearIndependent_diagramMinorProd_iff_forall_weight]
  refine forall_congr' fun α ↦ ?_
  let s : Finset (GridDiagram n) := (galeSubdiagrams D).filter fun C ↦ diagramRowWeight C = α
  let e : {C : GridDiagram n // C.Le D ∧ diagramRowWeight C = α} ≃ s :=
    { toFun := fun C ↦ ⟨C.1, Finset.mem_filter.mpr ⟨mem_galeSubdiagrams_iff.mpr C.2.1, C.2.2⟩⟩
      invFun := fun C ↦ ⟨C.1, mem_galeSubdiagrams_iff.mp (Finset.mem_filter.mp C.2).1,
        (Finset.mem_filter.mp C.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hspan : flaggedWeylWeightSpace K D α =
      Submodule.span K (Set.range fun C : {C : GridDiagram n // C.Le D ∧ diagramRowWeight C = α} ↦
        diagramMinorProd K D C.1) := by rw [flaggedWeylWeightSpace_def]; congr 1; ext f; simp
  have hcard : Fintype.card {C : GridDiagram n // C.Le D ∧ diagramRowWeight C = α} = s.card := by
    rw [Fintype.card_congr e, Fintype.card_coe]
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← hspan, hcard, eq_comm]

end DualCharAndAttainment

/-! ### Section 5: Pattern Dependence, Disjoint Reduced Columns, and Specializations -/

section CorollariesAndSpecializations

variable (K : Type*) [Field K] {n : ℕ}

/-- Any pattern configuration in `D` forces strict inequality
$\mathrm{Char}^*(\mathcal{M}_D) \ne \mathrm{Max}_D$. -/
theorem flaggedWeylDualChar_ne_maxPoly_of_patternConfig {D : GridDiagram n}
    {i₀ k₀ j₀ l₀ : Fin n} (hi : i₀ < k₀) (hj : j₀ ≠ l₀) (hi₀ : i₀ ∉ D j₀)
    (hIoc : Finset.Ioc i₀ k₀ ⊆ D j₀) (hk₀ : k₀ ∈ D l₀)
    (hl₀ : ∀ x ∈ D l₀, i₀ ≤ x → x ≤ k₀ → x = k₀) :
    flaggedWeylDualChar K D ≠ maxPoly D :=
  (flaggedWeylDualChar_eq_maxPoly_iff K D).not.mpr
    (not_linearIndependent_diagramMinorProd_of_patternConfig K hi hj hi₀ hIoc hk₀ hl₀)

/-- Pairwise disjointness of reduced columns guarantees upper-bound attainment
$\mathrm{Char}^*(\mathcal{M}_D) = \mathrm{Max}_D$. -/
theorem flaggedWeylDualChar_eq_maxPoly_of_pairwise_disjoint_reducedColumn {D : GridDiagram n}
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (reducedColumn (D j₁)) (reducedColumn (D j₂))) :
    flaggedWeylDualChar K D = maxPoly D :=
  (flaggedWeylDualChar_eq_maxPoly_iff K D).mpr
    (linearIndependent_diagramMinorProd_of_pairwise_disjoint_reducedColumn K hdisj)

private lemma flaggedWeylDualChar_of_galeSubdiagrams_eq_singleton {D : GridDiagram n}
    (hD : galeSubdiagrams D = {D}) : flaggedWeylDualChar K D = diagramMonomial D := by
  have hmin : minPoly D = diagramMonomial D := by
    rw [minPoly_def, hD, Finset.image_singleton, Finset.sum_singleton,
      diagramMonomial_eq_monomial_diagramRowWeight]
  have hmax : maxPoly D = diagramMonomial D := by rw [maxPoly_def, hD, Finset.sum_singleton]
  exact (hmax ▸ flaggedWeylDualChar_coeffLe_maxPoly K D).antisymm
    (hmin ▸ minPoly_coeffLe_flaggedWeylDualChar K D)

private lemma monomial_one_eq_prod_X_pow {m : ℕ} (w : Fin m →₀ ℕ) :
    (MvPolynomial.monomial w (1 : ℤ)) = ∏ i : Fin m, MvPolynomial.X i ^ w i := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

/-- Dual character of the flagged Weyl module for the Rothe diagram of the longest permutation
`Fin.revPerm`: $\mathrm{Char}^*(\mathcal{M}_{D(w_0)})(x) = \prod_{i} x_i^{n - 1 - i}$. -/
theorem flaggedWeylDualChar_rotheDiagram_revPerm (n : ℕ) :
    flaggedWeylDualChar K (rotheDiagram (Fin.revPerm : Equiv.Perm (Fin n))) =
      ∏ i : Fin n, MvPolynomial.X i ^ (n - 1 - i.val) := by
  rw [flaggedWeylDualChar_of_galeSubdiagrams_eq_singleton K
      (galeSubdiagrams_rotheDiagram_revPerm n),
    diagramMonomial_eq_monomial_diagramRowWeight, monomial_one_eq_prod_X_pow]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [diagramRowWeight_rotheDiagram_revPerm_apply]

/-- Dual character of the flagged Weyl module for `skylineGrid α` when `α` is weakly decreasing
(a partition): it equals `diagramMonomial (skylineGrid α)`. -/
theorem flaggedWeylDualChar_skylineGrid_of_antitone {α : Fin n → ℕ} (hα : Antitone α) :
    flaggedWeylDualChar K (skylineGrid α) = diagramMonomial (skylineGrid α) :=
  flaggedWeylDualChar_of_galeSubdiagrams_eq_singleton K (galeSubdiagrams_skylineGrid_of_antitone hα)

/-- Dual character of the flagged Weyl module for the un-truncated `fullSkylineGrid α` when `α` is
weakly decreasing (a partition):
$\mathrm{Char}^*(\mathcal{M}_{\widetilde{S}(\alpha)})(x) = \prod_{i=0}^{n-1} x_i^{\alpha_i}$. -/
theorem flaggedWeylDualChar_fullSkylineGrid_of_antitone {α : Fin n → ℕ} (hα : Antitone α) :
    flaggedWeylDualChar K (fullSkylineGrid α) =
      ∏ i : Fin n, MvPolynomial.X (Fin.castLE (le_skylineGridSize_left α) i) ^ α i := by
  classical
  rw [flaggedWeylDualChar_of_galeSubdiagrams_eq_singleton K
      (galeSubdiagrams_fullSkylineGrid_of_antitone hα),
    diagramMonomial_fullSkylineGrid, monomial_one_eq_prod_X_pow]
  let f : Fin (skylineGridSize α) → MvPolynomial (Fin (skylineGridSize α)) ℤ :=
    fun j ↦ MvPolynomial.X j ^ padComposition α j
  change ∏ j : Fin (skylineGridSize α), f j = _
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image
      (Fin.castLE (le_skylineGridSize_left α))))]
  · rw [Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective (le_skylineGridSize_left α) h)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [f]
    rw [padComposition_apply_of_lt α (show (Fin.castLE (le_skylineGridSize_left α) i).val < n from
      i.isLt)]; rfl
  · intro j _ hj
    have hge : n ≤ j.val := by_contra fun hlt ↦
      hj (Finset.mem_image.mpr ⟨⟨j.val, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [f, padComposition_apply_of_ge α hge]

end CorollariesAndSpecializations

end FlaggedWeyl
