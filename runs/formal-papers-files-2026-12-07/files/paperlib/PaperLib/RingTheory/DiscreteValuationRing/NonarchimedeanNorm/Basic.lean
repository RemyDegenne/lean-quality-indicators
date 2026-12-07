/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.Basic

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Non-Archimedean Norms, Filtrations, Diagonalization, and Relative Weights

Foundations (under standard Lean axioms) for additive non-Archimedean norms on finite-dimensional
vector spaces over
valued fields `(F, v)` and over the fraction field `K` of a discrete valuation ring `R`:

## Main declarations

- `NonarchimedeanNorm.trivAddVal`, `IsDiscreteValuationRing.dvrAddValInt`,
  `IsDiscreteValuationRing.dvrAddVal`: canonical `WithTop ℤ`- and `WithTop ℝ`-valued additive
  valuations on trivially valued fields and on fraction fields of DVRs.
- `NonarchimedeanNorm`, `NonarchimedeanNorm.trivial`, `NonarchimedeanNorm.ofBasis`: additive
  non-Archimedean norms, trivial norms, and basis-defined diagonal norms.
- `NonarchimedeanNorm.IsVectorSpaceFiltration`, `NonarchimedeanNorm.toFiltration`,
  `NonarchimedeanNorm.ofFiltration`, `NonarchimedeanNorm.toFiltration_ofFiltration`,
  `NonarchimedeanNorm.ofFiltration_toFiltration`: exact bijection between non-Archimedean norms and
  decreasing left-continuous, exhaustive, separated, valuation-compatible `ℝ`-filtrations.
- `NonarchimedeanNorm.Diagonalizes`, `NonarchimedeanNorm.IsDiagonalizable`,
  `NonarchimedeanNorm.IsJointlyDiagonalizable`, `NonarchimedeanNorm.exists_diagonalizes_trivAddVal`:
  basis diagonalization and unconditional diagonalizability over trivially valued fields.
- `NonarchimedeanNorm.relativeWeightMultiset`, `NonarchimedeanNorm.relativeTotalWeight`,
  `NonarchimedeanNorm.relativeMeanWeight`, `NonarchimedeanNorm.relativeMaxWeight`,
  `NonarchimedeanNorm.relativeWeightMultiset_ofBasis_eq`,
  `NonarchimedeanNorm.sum_norm_sub_sum_norm_eq_val_det`,
  `NonarchimedeanNorm.relativeTotalWeight_cocycle`,
  `NonarchimedeanNorm.relativeMeanWeight_cocycle`,
  `NonarchimedeanNorm.relativeMaxWeight_triangle`: basis independence of relative weights,
  determinant change-of-basis formula, cocycle identities, and max-weight triangle inequality.
-/

@[expose] public section

/-! ### Additive valuations on fields and discrete valuation rings -/

namespace NonarchimedeanNorm

/-- The trivial `WithTop ℝ`-valued additive valuation on a field `F`: `0 ↦ ⊤` and `a ≠ 0 ↦ 0`. -/
noncomputable def trivAddVal (F : Type*) [Field F] : AddValuation F (WithTop ℝ) :=
  AddValuation.of (fun a ↦ by classical exact if a = 0 then (⊤ : WithTop ℝ) else 0)
    (by simp) (by simp)
    (fun x y ↦ by classical by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      by_cases hxy : x + y = 0 <;> simp_all)
    (fun x y ↦ by classical by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp [hx, hy, mul_eq_zero])

lemma trivAddVal_def {F : Type*} [Field F] (a : F) :
    trivAddVal F a = by classical exact if a = 0 then (⊤ : WithTop ℝ) else 0 := rfl

lemma trivAddVal_zero {F : Type*} [Field F] : trivAddVal F 0 = ⊤ :=
  (trivAddVal F).map_zero

lemma trivAddVal_one {F : Type*} [Field F] : trivAddVal F 1 = 0 :=
  (trivAddVal F).map_one

@[simp, grind =] lemma trivAddVal_of_ne_zero {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    trivAddVal F a = 0 := by classical simp [trivAddVal_def, ha]

lemma trivAddVal_eq_top_iff {F : Type*} [Field F] {a : F} :
    trivAddVal F a = ⊤ ↔ a = 0 := (trivAddVal F).top_iff

lemma trivAddVal_nonneg {F : Type*} [Field F] (a : F) : (0 : WithTop ℝ) ≤ trivAddVal F a := by
  by_cases ha : a = 0 <;> simp [ha]

end NonarchimedeanNorm

namespace IsDiscreteValuationRing

section DVRAddVal

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma algebraMap_ne_zero_of_ne_zero {r : R} (hr : r ≠ 0) : algebraMap R K r ≠ 0 := by
  simpa [map_eq_zero_iff _ (IsFractionRing.injective R K)] using hr

private lemma zpow_unit_congr_exp {ϖ : R} (hϖ : Irreducible ϖ) {u₁ u₂ : Rˣ} {n₁ n₂ : ℤ}
    (h : u₁ • algebraMap R K ϖ ^ n₁ = u₂ • algebraMap R K ϖ ^ n₂) : n₁ = n₂ := by
  have hϖK := algebraMap_ne_zero_of_ne_zero R K hϖ.ne_zero
  wlog hle : n₁ ≤ n₂ generalizing u₁ u₂ n₁ n₂
  · exact (this h.symm (le_of_not_ge hle)).symm
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
  have h1 := congrArg (· * algebraMap R K ϖ ^ (-n₁)) h
  simp only [Units.smul_def, Algebra.smul_def, mul_assoc, ← zpow_add₀ hϖK, add_neg_cancel,
    zpow_zero, mul_one, ← sub_eq_add_neg, hk, zpow_natCast] at h1
  have := unit_mul_pow_congr_pow hϖ hϖ u₁ u₂ 0 k
    (by simpa using IsFractionRing.injective R K (by rw [map_mul, map_pow]; exact h1))
  omega

/-- Evaluation function of `dvrAddVal`, mapping nonzero `u • ϖ ^ n ↦ n` and `0 ↦ ⊤`. -/
noncomputable def dvrAddValFun (a : K) : WithTop ℝ := by
  classical
  exact if h : a = 0 then ⊤ else
    ((exists_units_eq_smul_zpow_of_irreducible (exists_irreducible R).choose_spec h).choose : ℝ)

private lemma dvrAddValFun_smul_zpow {ϖ : R} (hϖ : Irreducible ϖ) (u : Rˣ) (n : ℤ) :
    dvrAddValFun R K (u • algebraMap R K ϖ ^ n) = (n : ℝ) := by
  classical
  set ϖ₀ := (exists_irreducible R).choose
  have hϖ₀ : Irreducible ϖ₀ := (exists_irreducible R).choose_spec
  obtain ⟨w, hw⟩ := associated_of_irreducible R hϖ₀ hϖ
  have ha : u • algebraMap R K ϖ ^ n ≠ 0 := by
    rw [Units.smul_def, Algebra.smul_def]
    exact mul_ne_zero (algebraMap_ne_zero_of_ne_zero R K u.ne_zero)
      (zpow_ne_zero _ (algebraMap_ne_zero_of_ne_zero R K hϖ.ne_zero))
  simp only [dvrAddValFun, ha, ↓reduceDIte]
  set m : ℤ := (exists_units_eq_smul_zpow_of_irreducible hϖ₀ ha).choose
  obtain ⟨u', hu'⟩ := (exists_units_eq_smul_zpow_of_irreducible hϖ₀ ha).choose_spec
  have hwz : algebraMap R K ((w ^ n : Rˣ) : R) = algebraMap R K (w : R) ^ n := by
    cases n <;> simp [map_pow, map_units_inv]
  have heq : u' • algebraMap R K ϖ₀ ^ m = (u * w ^ n) • algebraMap R K ϖ₀ ^ n := by
    rw [← hu', ← hw, map_mul, mul_zpow, Units.smul_def, Units.smul_def, Algebra.smul_def,
      Algebra.smul_def, Units.val_mul, map_mul, hwz]; ring
  exact congrArg (fun z : ℤ ↦ ((z : ℝ) : WithTop ℝ)) (zpow_unit_congr_exp R K hϖ₀ heq)

/-- Canonical `WithTop ℝ`-valued additive valuation on the fraction field `K` of a DVR `R`,
sending `u * ϖ ^ n ↦ (n : ℝ)` and `0 ↦ ⊤`. -/
noncomputable def dvrAddVal : AddValuation K (WithTop ℝ) :=
  AddValuation.of (dvrAddValFun R K) (by classical simp [dvrAddValFun])
    (by obtain ⟨ϖ, hϖ⟩ := exists_irreducible R; simpa using dvrAddValFun_smul_zpow R K hϖ 1 0)
    (fun a b ↦ by
      by_cases ha : a = 0; · subst ha; classical simp [dvrAddValFun]
      by_cases hb : b = 0; · subst hb; classical simp [dvrAddValFun]
      by_cases hab : a + b = 0; · rw [hab]; classical simp [dvrAddValFun]
      obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
      obtain ⟨n₁, u₁, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hϖ ha
      obtain ⟨n₂, u₂, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hϖ hb
      have hϖK := algebraMap_ne_zero_of_ne_zero R K hϖ.ne_zero
      wlog hle : n₁ ≤ n₂ generalizing n₁ u₁ n₂ u₂
      · rw [min_comm, add_comm]
        exact this n₂ u₂ hb n₁ u₁ ha
          (add_comm (u₁ • algebraMap R K ϖ ^ n₁) (u₂ • algebraMap R K ϖ ^ n₂) ▸ hab)
          (le_of_not_ge hle)
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
      have hsum : u₁ • algebraMap R K ϖ ^ n₁ + u₂ • algebraMap R K ϖ ^ n₂ =
          algebraMap R K ((u₁ : R) + (u₂ : R) * ϖ ^ k) * algebraMap R K ϖ ^ n₁ := by
        rw [show n₂ = (k : ℤ) + n₁ by omega, zpow_add₀ hϖK, zpow_natCast, Units.smul_def,
          Units.smul_def, Algebra.smul_def, Algebra.smul_def, map_add, map_mul, map_pow]; ring
      have hr0 : (u₁ : R) + (u₂ : R) * ϖ ^ k ≠ 0 :=
        fun h0 ↦ hab (by rw [hsum, h0, map_zero, zero_mul])
      obtain ⟨m, u₃, hu₃⟩ := eq_unit_mul_pow_irreducible hr0 hϖ
      have hsum' : u₁ • algebraMap R K ϖ ^ n₁ + u₂ • algebraMap R K ϖ ^ n₂ =
          u₃ • algebraMap R K ϖ ^ ((m : ℤ) + n₁) := by
        rw [hsum, hu₃, map_mul, map_pow, zpow_add₀ hϖK, zpow_natCast, Units.smul_def,
          Algebra.smul_def, mul_assoc]
      rw [hsum', dvrAddValFun_smul_zpow R K hϖ, dvrAddValFun_smul_zpow R K hϖ,
        dvrAddValFun_smul_zpow R K hϖ, ← WithTop.coe_min, WithTop.coe_le_coe]
      exact le_trans (min_le_left _ _) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]))
    (fun a b ↦ by
      by_cases ha : a = 0; · subst ha; classical simp [dvrAddValFun]
      by_cases hb : b = 0; · subst hb; classical simp [dvrAddValFun]
      obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
      obtain ⟨n₁, u₁, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hϖ ha
      obtain ⟨n₂, u₂, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hϖ hb
      have hϖK := algebraMap_ne_zero_of_ne_zero R K hϖ.ne_zero
      have hprod : (u₁ • algebraMap R K ϖ ^ n₁) * (u₂ • algebraMap R K ϖ ^ n₂) =
          (u₁ * u₂) • algebraMap R K ϖ ^ (n₁ + n₂) := by
        rw [Units.smul_def, Units.smul_def, Units.smul_def, Algebra.smul_def, Algebra.smul_def,
          Algebra.smul_def, Units.val_mul, map_mul, zpow_add₀ hϖK]; ring
      rw [hprod, dvrAddValFun_smul_zpow R K hϖ, dvrAddValFun_smul_zpow R K hϖ,
        dvrAddValFun_smul_zpow R K hϖ, ← WithTop.coe_add, WithTop.coe_eq_coe, Int.cast_add])

lemma dvrAddVal_def (a : K) : dvrAddVal R K a = dvrAddValFun R K a := by simp [dvrAddVal]

lemma dvrAddVal_zero : dvrAddVal R K 0 = ⊤ := (dvrAddVal R K).map_zero

lemma dvrAddVal_one : dvrAddVal R K 1 = 0 := (dvrAddVal R K).map_one

lemma dvrAddVal_eq_top_iff {a : K} : dvrAddVal R K a = ⊤ ↔ a = 0 :=
  (dvrAddVal R K).top_iff

lemma dvrAddVal_ne_top_iff {a : K} : dvrAddVal R K a ≠ ⊤ ↔ a ≠ 0 := (dvrAddVal R K).ne_top_iff

lemma dvrAddVal_mul (a b : K) : dvrAddVal R K (a * b) = dvrAddVal R K a + dvrAddVal R K b :=
  (dvrAddVal R K).map_mul a b

lemma dvrAddVal_add_ge (a b : K) :
    min (dvrAddVal R K a) (dvrAddVal R K b) ≤ dvrAddVal R K (a + b) := (dvrAddVal R K).map_add a b

lemma dvrAddVal_zpow_uniformizer {ϖ : R} (hϖ : Irreducible ϖ) (n : ℤ) :
    dvrAddVal R K (algebraMap R K ϖ ^ n) = (n : ℝ) := by
  rw [dvrAddVal_def]; simpa using dvrAddValFun_smul_zpow R K hϖ 1 n

@[simp, grind =] lemma dvrAddVal_uniformizer {ϖ : R} (hϖ : Irreducible ϖ) :
    dvrAddVal R K (algebraMap R K ϖ) = 1 := by simpa using dvrAddVal_zpow_uniformizer R K hϖ 1

lemma dvrAddVal_algebraMap_of_ne_zero {r : R} (hr : r ≠ 0) :
    dvrAddVal R K (algebraMap R K r) = ((addVal R r).toNat : ℝ) := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hr hϖ
  rw [addVal_def' u hϖ n, ENat.toNat_natCast, dvrAddVal_def]
  simpa only [Units.smul_def, Algebra.smul_def, zpow_natCast, Int.cast_natCast, map_mul,
    map_pow] using dvrAddValFun_smul_zpow R K hϖ u (n : ℤ)

lemma dvrAddVal_algebraMap (r : R) :
    dvrAddVal R K (algebraMap R K r) = by
      classical exact if r = 0 then (⊤ : WithTop ℝ) else ((addVal R r).toNat : ℝ) := by
  classical split_ifs with hr; · subst hr; simp
  · exact dvrAddVal_algebraMap_of_ne_zero R K hr

lemma dvrAddVal_inv {a : K} (ha : a ≠ 0) :
    dvrAddVal R K a⁻¹ = (-((dvrAddVal R K a).untopD 0) : ℝ) := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hϖ ha
  have hinv : (u • algebraMap R K ϖ ^ n)⁻¹ = u⁻¹ • algebraMap R K ϖ ^ (-n) := by
    rw [Units.smul_def, Units.smul_def, Algebra.smul_def, Algebra.smul_def, mul_inv, zpow_neg,
      map_units_inv, mul_comm]
  rw [hinv, dvrAddVal_def, dvrAddVal_def, dvrAddValFun_smul_zpow R K hϖ,
    dvrAddValFun_smul_zpow R K hϖ, WithTop.untopD_coe, Int.cast_neg]

lemma dvrAddVal_eq_int_of_ne_zero {a : K} (ha : a ≠ 0) : ∃ n : ℤ, dvrAddVal R K a = (n : ℝ) := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hϖ ha
  exact ⟨n, by rw [dvrAddVal_def]; exact dvrAddValFun_smul_zpow R K hϖ u n⟩

lemma dvrAddVal_nonneg_iff_mem_range (a : K) :
    (0 : WithTop ℝ) ≤ dvrAddVal R K a ↔ a ∈ Set.range (algebraMap R K) := by
  by_cases ha : a = 0; · subst ha; exact ⟨fun _ ↦ ⟨0, map_zero _⟩, fun _ ↦ by simp⟩
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hϖ ha
  rw [dvrAddVal_def, dvrAddValFun_smul_zpow R K hϖ]
  refine ⟨fun hn ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · lift n to ℕ using (by exact_mod_cast WithTop.coe_le_coe.mp hn : (0 : ℤ) ≤ n)
    exact ⟨(u : R) * ϖ ^ n, by simp [Units.smul_def, Algebra.smul_def]⟩
  · have hvr := dvrAddVal_algebraMap_of_ne_zero R K (show r ≠ 0 from fun h0 ↦ ha (by
      rw [← hr, h0, map_zero]))
    rw [hr, dvrAddVal_def, dvrAddValFun_smul_zpow R K hϖ] at hvr
    rw [hvr]; exact WithTop.coe_le_coe.mpr (Nat.cast_nonneg _)

lemma dvrAddVal_pos_iff (r : R) :
    (0 : WithTop ℝ) < dvrAddVal R K (algebraMap R K r) ↔ r ∈ IsLocalRing.maximalIdeal R := by
  by_cases hr : r = 0; · subst hr; simp
  rw [dvrAddVal_algebraMap_of_ne_zero R K hr, ← WithTop.coe_zero, WithTop.coe_lt_coe,
    Nat.cast_pos, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← addVal_eq_zero_iff]
  cases hv : addVal R r with
  | top => exact (hr (addVal_eq_top_iff.mp hv)).elim
  | coe k => simp [Nat.pos_iff_ne_zero]

lemma dvrAddVal_eq_zero_iff_isUnit (r : R) :
    dvrAddVal R K (algebraMap R K r) = 0 ↔ IsUnit r := by
  by_cases hr : r = 0; · subst hr; simp
  rw [dvrAddVal_algebraMap_of_ne_zero R K hr, ← WithTop.coe_zero, WithTop.coe_eq_coe,
    Nat.cast_eq_zero, ← addVal_eq_zero_iff]
  cases hv : addVal R r with
  | top => exact (hr (addVal_eq_top_iff.mp hv)).elim
  | coe k => simp

/-- Evaluation function of `dvrAddValInt`, mapping nonzero `u • ϖ ^ n ↦ n` in `ℤ` and `0 ↦ ⊤`. -/
noncomputable def dvrAddValIntFun (a : K) : WithTop ℤ := by
  classical
  exact if h : a = 0 then ⊤ else
    ((exists_units_eq_smul_zpow_of_irreducible (exists_irreducible R).choose_spec h).choose : ℤ)

private lemma map_intCast_dvrAddValIntFun (a : K) :
    (dvrAddValIntFun R K a).map (Int.cast : ℤ → ℝ) = dvrAddValFun R K a := by
  classical
  by_cases ha : a = 0 <;> simp [dvrAddValIntFun, dvrAddValFun, ha]

private lemma dvrAddValIntFun_smul_zpow {ϖ : R} (hϖ : Irreducible ϖ) (u : Rˣ) (n : ℤ) :
    dvrAddValIntFun R K (u • algebraMap R K ϖ ^ n) = (n : WithTop ℤ) := by
  have h := dvrAddValFun_smul_zpow R K hϖ u n
  rw [← map_intCast_dvrAddValIntFun] at h
  cases hv : dvrAddValIntFun R K (u • algebraMap R K ϖ ^ n) with
  | top => simp [hv] at h
  | coe m =>
    rw [hv, WithTop.map_coe, WithTop.coe_eq_coe, Int.cast_inj] at h
    simp [h]

/-- Canonical `WithTop ℤ`-valued normalized discrete additive valuation on the fraction field `K`
of a DVR `R`, sending `u * ϖ ^ n ↦ n` and `0 ↦ ⊤`. -/
noncomputable def dvrAddValInt : AddValuation K (WithTop ℤ) :=
  AddValuation.of (dvrAddValIntFun R K) (by classical simp [dvrAddValIntFun])
    (by obtain ⟨ϖ, hϖ⟩ := exists_irreducible R; simpa using dvrAddValIntFun_smul_zpow R K hϖ 1 0)
    (fun a b ↦ by
      have h := (dvrAddVal R K).map_add a b
      rw [dvrAddVal_def, dvrAddVal_def, dvrAddVal_def, ← map_intCast_dvrAddValIntFun,
        ← map_intCast_dvrAddValIntFun, ← map_intCast_dvrAddValIntFun] at h
      cases hx : dvrAddValIntFun R K a <;> cases hy : dvrAddValIntFun R K b <;>
        cases hxy : dvrAddValIntFun R K (a + b) <;>
        simp only [hx, hy, hxy, WithTop.map_top, WithTop.map_coe, le_top, top_le_iff,
          WithTop.coe_ne_top, min_top_left, min_top_right, ← WithTop.coe_min, WithTop.coe_le_coe,
          ← Int.cast_min, Int.cast_le] at h ⊢ <;> exact h)
    (fun a b ↦ by
      have h := (dvrAddVal R K).map_mul a b
      rw [dvrAddVal_def, dvrAddVal_def, dvrAddVal_def, ← map_intCast_dvrAddValIntFun,
        ← map_intCast_dvrAddValIntFun, ← map_intCast_dvrAddValIntFun] at h
      cases hx : dvrAddValIntFun R K a <;> cases hy : dvrAddValIntFun R K b <;>
        cases hxy : dvrAddValIntFun R K (a * b) <;>
        simp only [hx, hy, hxy, WithTop.map_top, WithTop.map_coe, WithTop.top_add, WithTop.add_top,
          WithTop.coe_ne_top, WithTop.top_ne_coe, ← WithTop.coe_add, WithTop.coe_eq_coe,
          ← Int.cast_add, Int.cast_inj] at h ⊢; exact h)

lemma dvrAddValInt_def (a : K) : dvrAddValInt R K a = dvrAddValIntFun R K a := rfl

@[grind =] lemma dvrAddValInt_zero : dvrAddValInt R K 0 = ⊤ := (dvrAddValInt R K).map_zero

@[grind =] lemma dvrAddValInt_one : dvrAddValInt R K 1 = 0 := (dvrAddValInt R K).map_one

@[grind =] lemma dvrAddValInt_eq_top_iff {a : K} : dvrAddValInt R K a = ⊤ ↔ a = 0 :=
  (dvrAddValInt R K).top_iff

lemma dvrAddValInt_ne_top_iff {a : K} : dvrAddValInt R K a ≠ ⊤ ↔ a ≠ 0 :=
  (dvrAddValInt R K).ne_top_iff

lemma dvrAddValInt_mul (a b : K) :
    dvrAddValInt R K (a * b) = dvrAddValInt R K a + dvrAddValInt R K b :=
  (dvrAddValInt R K).map_mul a b

lemma dvrAddValInt_add_ge (a b : K) :
    min (dvrAddValInt R K a) (dvrAddValInt R K b) ≤ dvrAddValInt R K (a + b) :=
  (dvrAddValInt R K).map_add a b

/-- `dvrAddVal R K` is obtained from `dvrAddValInt R K` by casting `ℤ → ℝ` on `WithTop`. -/
lemma map_intCast_dvrAddValInt (a : K) :
    (dvrAddValInt R K a).map (Int.cast : ℤ → ℝ) = dvrAddVal R K a :=
  map_intCast_dvrAddValIntFun R K a

@[simp, grind =] lemma dvrAddValInt_zpow_uniformizer {ϖ : R} (hϖ : Irreducible ϖ) (n : ℤ) :
    dvrAddValInt R K (algebraMap R K ϖ ^ n) = (n : WithTop ℤ) := by
  simpa [dvrAddValInt_def] using dvrAddValIntFun_smul_zpow R K hϖ 1 n

@[simp, grind =] lemma dvrAddValInt_uniformizer {ϖ : R} (hϖ : Irreducible ϖ) :
    dvrAddValInt R K (algebraMap R K ϖ) = 1 := by
  simpa using dvrAddValInt_zpow_uniformizer R K hϖ 1

lemma dvrAddValInt_algebraMap (r : R) :
    dvrAddValInt R K (algebraMap R K r) = (addVal R r).map Nat.cast := by
  by_cases hr : r = 0
  · subst hr; simp
  · have h := dvrAddVal_algebraMap_of_ne_zero R K hr
    rw [← map_intCast_dvrAddValInt] at h
    have hfin : addVal R r ≠ ⊤ := mt addVal_eq_top_iff.mp hr
    rw [← ENat.natCast_toNat hfin, ENat.map_natCast]
    cases hv : dvrAddValInt R K (algebraMap R K r) with
    | top => simp [hv] at h
    | coe z =>
      rw [hv, WithTop.map_coe, WithTop.coe_eq_coe] at h
      exact WithTop.coe_eq_coe.mpr (Int.cast_injective (α := ℝ) (by simpa using h))

lemma dvrAddValInt_algebraMap_nonneg (r : R) :
    (0 : WithTop ℤ) ≤ dvrAddValInt R K (algebraMap R K r) := by
  rw [dvrAddValInt_algebraMap]
  cases addVal R r with | top => simp | coe n => simp

lemma dvrAddValInt_inv {a : K} (ha : a ≠ 0) :
    dvrAddValInt R K a⁻¹ = (-(dvrAddValInt R K a).untopD 0 : ℤ) := by
  have h := dvrAddVal_inv R K ha
  rw [← map_intCast_dvrAddValInt, ← map_intCast_dvrAddValInt] at h
  cases hv : dvrAddValInt R K a with
  | top => exact absurd ((dvrAddValInt_eq_top_iff R K).mp hv) ha
  | coe z =>
    cases hvi : dvrAddValInt R K a⁻¹ with
    | top => exact absurd ((dvrAddValInt_eq_top_iff R K).mp hvi) (inv_ne_zero ha)
    | coe zi =>
      rw [hv, hvi, WithTop.map_coe, WithTop.map_coe, WithTop.untopD_coe, WithTop.coe_eq_coe,
        ← Int.cast_neg, Int.cast_inj] at h
      simp [WithTop.untopD_coe, h]

lemma dvrAddValInt_nonneg_iff_mem_range (a : K) :
    (0 : WithTop ℤ) ≤ dvrAddValInt R K a ↔ a ∈ Set.range (algebraMap R K) := by
  rw [← dvrAddVal_nonneg_iff_mem_range R K a, ← map_intCast_dvrAddValInt]
  cases dvrAddValInt R K a with
  | top => simp
  | coe z => simp [← WithTop.coe_zero, WithTop.coe_le_coe]

lemma dvrAddValInt_algebraMap_eq_zero_iff (r : R) :
    dvrAddValInt R K (algebraMap R K r) = 0 ↔ IsUnit r := by
  rw [← dvrAddVal_eq_zero_iff_isUnit R K r, ← map_intCast_dvrAddValInt]
  cases dvrAddValInt R K (algebraMap R K r) with
  | top => simp
  | coe z => simp [← WithTop.coe_zero]

lemma one_le_dvrAddValInt_algebraMap_iff_mem_maximalIdeal (r : R) :
    (1 : WithTop ℤ) ≤ dvrAddValInt R K (algebraMap R K r) ↔ r ∈ IsLocalRing.maximalIdeal R := by
  rw [← dvrAddVal_pos_iff R K r, ← map_intCast_dvrAddValInt]
  cases dvrAddValInt R K (algebraMap R K r) with
  | top => simp
  | coe z =>
    rw [WithTop.map_coe, ← WithTop.coe_one, ← WithTop.coe_zero, WithTop.coe_le_coe,
      WithTop.coe_lt_coe, Int.cast_pos]
    omega

lemma dvrAddValInt_sum_ge_inf {ι : Type*} (s : Finset ι) (f : ι → K) :
    s.inf (fun i ↦ dvrAddValInt R K (f i)) ≤ dvrAddValInt R K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    exact (inf_le_inf_left _ ih).trans (dvrAddValInt_add_ge R K (f a) _)

end DVRAddVal

end IsDiscreteValuationRing

/-! ### Non-Archimedean norms, basis norms, and decreasing filtrations -/

/-- An additive non-Archimedean norm on an `F`-vector space `V` relative to an additive valuation
`v : AddValuation F (WithTop ℝ)`. -/
structure NonarchimedeanNorm {F : Type*} [Field F] (v : AddValuation F (WithTop ℝ))
    (V : Type*) [AddCommGroup V] [Module F V] where
  /-- Underlying map `V → WithTop ℝ`. -/
  toFun : V → WithTop ℝ
  /-- Zero has norm `⊤`. -/
  map_zero' : toFun 0 = ⊤
  /-- Norm is `⊤` iff the vector is zero. -/
  map_eq_top_iff' : ∀ x, toFun x = ⊤ ↔ x = 0
  /-- Valuation compatibility with scalar multiplication. -/
  map_smul' : ∀ (a : F) (x : V), toFun (a • x) = v a + toFun x
  /-- Strong triangle (ultrametric) inequality. -/
  min_le_map_add' : ∀ x y, min (toFun x) (toFun y) ≤ toFun (x + y)

namespace NonarchimedeanNorm

private lemma withTop_le_add_iff {x y z : WithTop ℝ} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤) :
    x ≤ y + z ↔ x.untopD 0 ≤ y.untopD 0 + z.untopD 0 := by
  lift x to ℝ using hx; lift y to ℝ using hy; lift z to ℝ using hz; simp [← WithTop.coe_add]

private lemma withTop_add_le_iff {x y z : WithTop ℝ} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤) :
    x + y ≤ z ↔ x.untopD 0 + y.untopD 0 ≤ z.untopD 0 := by
  lift x to ℝ using hx; lift y to ℝ using hy; lift z to ℝ using hz; simp [← WithTop.coe_add]

private lemma withTop_eq_add_iff {x y z : WithTop ℝ} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤) :
    x = y + z ↔ x.untopD 0 = y.untopD 0 + z.untopD 0 := by
  lift x to ℝ using hx; lift y to ℝ using hy; lift z to ℝ using hz; simp [← WithTop.coe_add]

private lemma withTop_lt_add_iff {x y z : WithTop ℝ} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤) :
    x < y + z ↔ x.untopD 0 < y.untopD 0 + z.untopD 0 := by
  lift x to ℝ using hx; lift y to ℝ using hy; lift z to ℝ using hz; simp [← WithTop.coe_add]

section Basic

variable {F : Type*} [Field F] {v : AddValuation F (WithTop ℝ)}
  {V : Type*} [AddCommGroup V] [Module F V]

instance : FunLike (NonarchimedeanNorm v V) V (WithTop ℝ) where
  coe χ := χ.toFun
  coe_injective _ _ h := by cases ‹NonarchimedeanNorm v V›; cases ‹NonarchimedeanNorm v V›; congr

@[ext] theorem ext {χ₁ χ₂ : NonarchimedeanNorm v V} (h : ∀ x, χ₁ x = χ₂ x) : χ₁ = χ₂ :=
  DFunLike.ext χ₁ χ₂ h

@[simp, grind =] lemma map_zero (χ : NonarchimedeanNorm v V) : χ 0 = ⊤ := χ.map_zero'

@[simp, grind =] lemma map_eq_top_iff (χ : NonarchimedeanNorm v V) {x : V} : χ x = ⊤ ↔ x = 0 :=
  χ.map_eq_top_iff' x

lemma map_ne_top_iff (χ : NonarchimedeanNorm v V) {x : V} : χ x ≠ ⊤ ↔ x ≠ 0 :=
  χ.map_eq_top_iff.not

@[simp, grind =] lemma map_smul (χ : NonarchimedeanNorm v V) (a : F) (x : V) :
    χ (a • x) = v a + χ x := χ.map_smul' a x

lemma min_le_map_add (χ : NonarchimedeanNorm v V) (x y : V) : min (χ x) (χ y) ≤ χ (x + y) :=
  χ.min_le_map_add' x y

@[simp, grind =] lemma map_neg (χ : NonarchimedeanNorm v V) (x : V) : χ (-x) = χ x := by
  rw [show -x = (-1 : F) • x by simp, χ.map_smul, v.map_neg, v.map_one, zero_add]

lemma min_le_map_sub (χ : NonarchimedeanNorm v V) (x y : V) : min (χ x) (χ y) ≤ χ (x - y) := by
  rw [sub_eq_add_neg, ← χ.map_neg y]; exact χ.min_le_map_add x (-y)

lemma le_map_sum {ι : Type*} (χ : NonarchimedeanNorm v V) (s : Finset ι) (f : ι → V)
    {c : WithTop ℝ} (hc : ∀ i ∈ s, c ≤ χ (f i)) : c ≤ χ (∑ i ∈ s, f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (hc a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))) (χ.min_le_map_add _ _)

lemma lt_map_sum {ι : Type*} (χ : NonarchimedeanNorm v V) (s : Finset ι) (f : ι → V)
    {c : WithTop ℝ} (hc_top : c < ⊤) (hc : ∀ i ∈ s, c < χ (f i)) : c < χ (∑ i ∈ s, f i) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using hc_top
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_lt_of_le (lt_min (hc a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))) (χ.min_le_map_add _ _)

lemma map_add_eq_left_of_lt (χ : NonarchimedeanNorm v V) {x y : V} (h : χ x < χ y) :
    χ (x + y) = χ x := by
  refine le_antisymm ?_ (le_trans (le_min le_rfl h.le) (χ.min_le_map_add x y))
  have h1 : min (χ (x + y)) (χ y) ≤ χ x := by
    simpa [add_sub_cancel_right] using χ.min_le_map_sub (x + y) y
  exact (min_le_iff.mp h1).resolve_right (not_le_of_gt h)

lemma map_add_eq_right_of_lt (χ : NonarchimedeanNorm v V) {x y : V} (h : χ y < χ x) :
    χ (x + y) = χ y := by rw [add_comm]; exact χ.map_add_eq_left_of_lt h

end Basic

section TrivialNorm

/-- The trivial norm on an `F`-vector space `V` over `(F, trivAddVal F)`. -/
noncomputable def trivial (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    NonarchimedeanNorm (trivAddVal F) V where
  toFun x := by classical exact if x = 0 then ⊤ else 0
  map_zero' := by simp
  map_eq_top_iff' x := by classical split_ifs with h <;> simp [h]
  map_smul' a x := by classical by_cases ha : a = 0 <;> by_cases hx : x = 0 <;> simp [ha, hx]
  min_le_map_add' x y := by classical by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    by_cases hxy : x + y = 0 <;> simp_all

lemma trivial_def (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (x : V) :
    trivial F V x = by classical exact if x = 0 then (⊤ : WithTop ℝ) else 0 := rfl

@[simp, grind =] lemma trivial_of_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {x : V} (hx : x ≠ 0) : trivial F V x = 0 := by
  classical simp [trivial_def, hx]

end TrivialNorm

section FiniteInf

lemma le_iInf_withTop_iff {ι : Type*} [Finite ι] (f : ι → WithTop ℝ) (c : WithTop ℝ) :
    c ≤ ⨅ i, f i ↔ ∀ i, c ≤ f i := by
  by_cases hne : Nonempty ι
  · exact le_ciInf_iff (Set.Finite.bddBelow (Set.finite_range f))
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

lemma iInf_withTop_le {ι : Type*} [Finite ι] (f : ι → WithTop ℝ) (i : ι) : ⨅ j, f j ≤ f i :=
  ciInf_le (Set.Finite.bddBelow (Set.finite_range f)) i

lemma exists_eq_iInf_withTop {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → WithTop ℝ) :
    ∃ i : ι, f i = ⨅ j, f j := by
  have := Fintype.ofFinite ι
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨i, le_antisymm ((le_iInf_withTop_iff f (f i)).mpr fun j ↦ hi j (Finset.mem_univ j))
    (iInf_withTop_le f i)⟩

lemma iInf_withTop_const_add {ι : Type*} [Finite ι] (a : WithTop ℝ) (f : ι → WithTop ℝ) :
    ⨅ i, (a + f i) = a + ⨅ i, f i := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀, hi₀⟩ := exists_eq_iInf_withTop f
    exact le_antisymm (hi₀ ▸ iInf_withTop_le (fun i ↦ a + f i) i₀)
      ((le_iInf_withTop_iff _ _).mpr fun i ↦ add_le_add_right (iInf_withTop_le f i) a)
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

/-- The diagonalized non-Archimedean norm determined by a finite basis `b` and weights `w`. -/
noncomputable def ofBasis {F : Type*} [Field F] (v : AddValuation F (WithTop ℝ))
    {V ι : Type*} [AddCommGroup V] [Module F V] [Finite ι]
    (b : Module.Basis ι F V) (w : ι → ℝ) : NonarchimedeanNorm v V where
  toFun s := ⨅ i : ι, (v (b.repr s i) + (w i : WithTop ℝ))
  map_zero' := by rw [← top_le_iff, le_iInf_withTop_iff]; intro i; simp
  map_eq_top_iff' s := by
    rw [← top_le_iff, le_iInf_withTop_iff]
    refine ⟨fun h ↦ b.repr.injective ?_, fun h i ↦ by subst h; simp⟩
    ext i; rw [_root_.map_zero, Finsupp.zero_apply]
    rcases WithTop.add_eq_top.mp (top_le_iff.mp (h i)) with hv | ht
    · exact v.top_iff.mp hv
    · exact (WithTop.coe_ne_top ht).elim
  map_smul' a s := by
    simp_rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, v.map_mul,
      add_assoc]
    exact iInf_withTop_const_add (v a) _
  min_le_map_add' x y := by
    rw [le_iInf_withTop_iff]; intro i; rw [_root_.map_add, Finsupp.coe_add, Pi.add_apply]
    rcases v.map_add' (b.repr x i) (b.repr y i) with h | h
    · exact le_trans (le_trans (min_le_left _ _) (iInf_withTop_le _ i)) (add_le_add_left h _)
    · exact le_trans (le_trans (min_le_right _ _) (iInf_withTop_le _ i)) (add_le_add_left h _)

lemma ofBasis_def {F : Type*} [Field F] (v : AddValuation F (WithTop ℝ))
    {V ι : Type*} [AddCommGroup V] [Module F V] [Finite ι]
    (b : Module.Basis ι F V) (w : ι → ℝ) (s : V) :
    ofBasis v b w s = ⨅ i : ι, (v (b.repr s i) + (w i : WithTop ℝ)) := rfl

@[simp, grind =] lemma ofBasis_apply_basis {F : Type*} [Field F] (v : AddValuation F (WithTop ℝ))
    {V ι : Type*} [AddCommGroup V] [Module F V] [Finite ι]
    (b : Module.Basis ι F V) (w : ι → ℝ) (i : ι) :
    ofBasis v b w (b i) = (w i : WithTop ℝ) := by
  classical
  refine le_antisymm (le_trans (iInf_withTop_le _ i) (by simp))
    ((le_iInf_withTop_iff _ _).mpr fun j ↦ ?_)
  by_cases h : j = i; · subst h; simp
  · simp [b.repr_self, Ne.symm h]

end FiniteInf

section Filtration

variable {F : Type*} [Field F] (v : AddValuation F (WithTop ℝ))
  {V : Type*} [AddCommGroup V] [Module F V]

/-- A decreasing `ℝ`-indexed filtration `ℱ : ℝ → AddSubgroup V` compatible with `v`: antitone,
left-continuous, exhaustive, separated, and valuation-compatible under scalar multiplication. -/
def IsVectorSpaceFiltration (ℱ : ℝ → AddSubgroup V) : Prop :=
  Antitone ℱ ∧ (∀ l : ℝ, (⨅ μ : {μ : ℝ // μ < l}, ℱ μ.1) = ℱ l) ∧
  (⨆ l : ℝ, ℱ l) = ⊤ ∧ (⨅ l : ℝ, ℱ l) = ⊥ ∧
  (∀ (a : F) (s : V) (μ l : ℝ), (μ : WithTop ℝ) ≤ v a → s ∈ ℱ l → a • s ∈ ℱ (μ + l))

lemma isVectorSpaceFiltration_def (ℱ : ℝ → AddSubgroup V) :
    IsVectorSpaceFiltration v ℱ =
      (Antitone ℱ ∧ (∀ l : ℝ, (⨅ μ : {μ : ℝ // μ < l}, ℱ μ.1) = ℱ l) ∧
        (⨆ l : ℝ, ℱ l) = ⊤ ∧ (⨅ l : ℝ, ℱ l) = ⊥ ∧
        (∀ (a : F) (s : V) (μ l : ℝ), (μ : WithTop ℝ) ≤ v a → s ∈ ℱ l → a • s ∈ ℱ (μ + l))) :=
  rfl

@[simp, grind =] lemma isVectorSpaceFiltration_iff (ℱ : ℝ → AddSubgroup V) :
    IsVectorSpaceFiltration v ℱ ↔
      Antitone ℱ ∧ (∀ l : ℝ, (⨅ μ : {μ : ℝ // μ < l}, ℱ μ.1) = ℱ l) ∧
      (⨆ l : ℝ, ℱ l) = ⊤ ∧ (⨅ l : ℝ, ℱ l) = ⊥ ∧
      (∀ (a : F) (s : V) (μ l : ℝ), (μ : WithTop ℝ) ≤ v a → s ∈ ℱ l → a • s ∈ ℱ (μ + l)) :=
  Iff.rfl

/-- The decreasing filtration `λ ↦ {s : V | λ ≤ χ s}` attached to a non-Archimedean norm `χ`. -/
def toFiltration {v : AddValuation F (WithTop ℝ)} (χ : NonarchimedeanNorm v V) (l : ℝ) :
    AddSubgroup V where
  carrier := {s : V | (l : WithTop ℝ) ≤ χ s}
  zero_mem' := by simp
  add_mem' hx hy := le_trans (le_min hx hy) (χ.min_le_map_add _ _)
  neg_mem' hx := by simpa [χ.map_neg] using hx

lemma toFiltration_def {v : AddValuation F (WithTop ℝ)} (χ : NonarchimedeanNorm v V) (l : ℝ) :
    (χ.toFiltration l : Set V) = {s : V | (l : WithTop ℝ) ≤ χ s} := rfl

@[simp, grind =] lemma mem_toFiltration_iff {v : AddValuation F (WithTop ℝ)}
    (χ : NonarchimedeanNorm v V) {l : ℝ} {s : V} :
    s ∈ χ.toFiltration l ↔ (l : WithTop ℝ) ≤ χ s := Iff.rfl

/-- The filtration attached to a non-Archimedean norm satisfies `IsVectorSpaceFiltration`. -/
theorem isVectorSpaceFiltration_toFiltration {v : AddValuation F (WithTop ℝ)}
    (χ : NonarchimedeanNorm v V) : IsVectorSpaceFiltration v χ.toFiltration := by
  refine ⟨fun _ _ hle _ hs ↦ le_trans (WithTop.coe_le_coe.mpr hle) hs, fun l ↦ ?_, ?_, ?_,
    fun a s μ l hμ hs ↦ by simpa [mem_toFiltration_iff, χ.map_smul] using add_le_add hμ hs⟩
  · ext s; simp only [AddSubgroup.mem_iInf, mem_toFiltration_iff, Subtype.forall]
    refine ⟨fun h ↦ ?_, fun h μ hμ ↦ le_trans (WithTop.coe_le_coe.mpr hμ.le) h⟩
    cases hs : χ s with
    | top => exact le_top
    | coe r => exact WithTop.coe_le_coe.mpr <| le_of_forall_lt_imp_le_of_dense fun μ hμ ↦
        WithTop.coe_le_coe.mp (hs ▸ h μ hμ)
  · rw [eq_top_iff]; intro s _
    cases hs : χ s with
    | top => exact le_iSup χ.toFiltration 0 (by simp [hs])
    | coe r => exact le_iSup χ.toFiltration r (by simp [hs])
  · rw [eq_bot_iff]; intro s hs
    simp only [AddSubgroup.mem_iInf, mem_toFiltration_iff] at hs
    rw [AddSubgroup.mem_bot]; by_contra hs0
    cases hval : χ s with
    | top => exact hs0 (χ.map_eq_top_iff.mp hval)
    | coe r => have := hs (r + 1); rw [hval, WithTop.coe_le_coe] at this; linarith

private lemma bddAbove_of_isVectorSpaceFiltration {v : AddValuation F (WithTop ℝ)}
    {ℱ : ℝ → AddSubgroup V} (hℱ : IsVectorSpaceFiltration v ℱ) {s : V} (hs : s ≠ 0) :
    BddAbove {l : ℝ | s ∈ ℱ l} := by
  have hnot : ¬ ∀ l : ℝ, s ∈ ℱ l := fun hall ↦
    hs (AddSubgroup.mem_bot.mp (hℱ.2.2.2.1 ▸ AddSubgroup.mem_iInf.mpr hall))
  push Not at hnot; obtain ⟨μ, hμ⟩ := hnot
  exact ⟨μ, fun l hl ↦ le_of_not_gt fun hgt ↦ hμ (hℱ.1 hgt.le hl)⟩

private lemma mem_sSup_of_isVectorSpaceFiltration {v : AddValuation F (WithTop ℝ)}
    {ℱ : ℝ → AddSubgroup V} (hℱ : IsVectorSpaceFiltration v ℱ) {s : V} :
    s ∈ ℱ (sSup {l : ℝ | s ∈ ℱ l}) := by
  have hdir : Directed (· ≤ ·) ℱ :=
    fun a b ↦ ⟨min a b, hℱ.1 (min_le_left _ _), hℱ.1 (min_le_right _ _)⟩
  have hne : {l : ℝ | s ∈ ℱ l}.Nonempty := Set.mem_iUnion.mp <|
    (AddSubgroup.coe_iSup_of_directed hdir).symm ▸ (show s ∈ (⨆ l, ℱ l : AddSubgroup V) by
      rw [hℱ.2.2.1]; trivial)
  rw [← hℱ.2.1, AddSubgroup.mem_iInf]
  rintro ⟨μ, hμ⟩; obtain ⟨l, hl, hlt⟩ := exists_lt_of_lt_csSup hne hμ; exact hℱ.1 hlt.le hl

/-- The non-Archimedean norm recovered from a decreasing valuation-compatible filtration `ℱ`. -/
noncomputable def ofFiltration {v : AddValuation F (WithTop ℝ)} (ℱ : ℝ → AddSubgroup V)
    (hℱ : IsVectorSpaceFiltration v ℱ) : NonarchimedeanNorm v V where
  toFun s := by classical exact if s = 0 then ⊤ else (sSup {l : ℝ | s ∈ ℱ l} : ℝ)
  map_zero' := by simp
  map_eq_top_iff' s := by classical split_ifs with h <;> simp [h]
  map_smul' a s := by
    classical
    by_cases ha : a = 0; · subst ha; simp
    by_cases hs : s = 0; · subst hs; simp
    have has : a • s ≠ 0 := smul_ne_zero ha hs
    simp only [hs, has, ↓reduceIte]
    lift v a to ℝ using v.ne_top_iff.mpr ha with α hα
    lift v a⁻¹ to ℝ using v.ne_top_iff.mpr (inv_ne_zero ha) with β hβ
    have hαβ : α + β = 0 := by
      have h1 : v a + v a⁻¹ = 0 := by rw [← v.map_mul, mul_inv_cancel₀ ha, v.map_one]
      rw [← hα, ← hβ, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at h1; exact h1
    rw [← WithTop.coe_add, WithTop.coe_eq_coe]
    refine le_antisymm ?_ (le_csSup (bddAbove_of_isVectorSpaceFiltration hℱ has)
      (hℱ.2.2.2.2 a s α _ (by rw [hα]) (mem_sSup_of_isVectorSpaceFiltration hℱ)))
    have hback : s ∈ ℱ (β + sSup {l : ℝ | a • s ∈ ℱ l}) := by
      simpa [inv_smul_smul₀ ha] using hℱ.2.2.2.2 a⁻¹ (a • s) β _ (by rw [hβ])
        (mem_sSup_of_isVectorSpaceFiltration hℱ)
    linarith [le_csSup (bddAbove_of_isVectorSpaceFiltration hℱ hs) hback]
  min_le_map_add' x y := by
    classical
    by_cases hx : x = 0; · subst hx; simp
    by_cases hy : y = 0; · subst hy; simp
    by_cases hxy : x + y = 0; · rw [hxy]; simp
    simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_le_coe]
    exact le_csSup (bddAbove_of_isVectorSpaceFiltration hℱ hxy) ((ℱ _).add_mem
      (hℱ.1 (min_le_left _ _) (mem_sSup_of_isVectorSpaceFiltration hℱ))
      (hℱ.1 (min_le_right _ _) (mem_sSup_of_isVectorSpaceFiltration hℱ)))

lemma ofFiltration_def {v : AddValuation F (WithTop ℝ)} (ℱ : ℝ → AddSubgroup V)
    (hℱ : IsVectorSpaceFiltration v ℱ) (s : V) :
    ofFiltration ℱ hℱ s = by
      classical exact if s = 0 then (⊤ : WithTop ℝ) else (sSup {l : ℝ | s ∈ ℱ l} : ℝ) := rfl

/-- Converting a vector-space filtration to a norm and back recovers the filtration. -/
@[simp, grind =] theorem toFiltration_ofFiltration {v : AddValuation F (WithTop ℝ)}
    (ℱ : ℝ → AddSubgroup V) (hℱ : IsVectorSpaceFiltration v ℱ) :
    (ofFiltration ℱ hℱ).toFiltration = ℱ := by
  ext l s; rw [mem_toFiltration_iff, ofFiltration_def]; split_ifs with hs
  · subst hs; simp [(ℱ l).zero_mem]
  · rw [WithTop.coe_le_coe]
    exact ⟨fun hle ↦ hℱ.1 hle (mem_sSup_of_isVectorSpaceFiltration hℱ),
      fun hmem ↦ le_csSup (bddAbove_of_isVectorSpaceFiltration hℱ hs) hmem⟩

/-- Converting a non-Archimedean norm to its filtration and back recovers the norm. -/
@[simp, grind =] theorem ofFiltration_toFiltration {v : AddValuation F (WithTop ℝ)}
    (χ : NonarchimedeanNorm v V) :
    ofFiltration χ.toFiltration (isVectorSpaceFiltration_toFiltration χ) = χ := by
  ext s; rw [ofFiltration_def]; split_ifs with hs; · subst hs; simp
  · cases hval : χ s with
    | top => exact (hs (χ.map_eq_top_iff.mp hval)).elim
    | coe r =>
      rw [WithTop.coe_eq_coe, show {l : ℝ | s ∈ χ.toFiltration l} = Set.Iic r by
        ext l; change (l : WithTop ℝ) ≤ χ s ↔ l ≤ r; rw [hval, WithTop.coe_le_coe], csSup_Iic]

end Filtration

/-! ### Diagonalizing bases and diagonalizability over trivially valued fields -/

section Diagonalization

variable {F : Type*} [Field F] {v : AddValuation F (WithTop ℝ)}
  {V : Type*} [AddCommGroup V] [Module F V]

/-- A basis `b` diagonalizes `χ` if `χ s = ⨅ i, (v (b.repr s i) + χ (b i))` for all `s`. -/
def Diagonalizes (χ : NonarchimedeanNorm v V) {ι : Type*}
    (b : Module.Basis ι F V) : Prop :=
  ∀ s : V, χ s = ⨅ i : ι, (v (b.repr s i) + χ (b i))

lemma diagonalizes_def (χ : NonarchimedeanNorm v V) {ι : Type*}
    (b : Module.Basis ι F V) :
    χ.Diagonalizes b ↔ ∀ s : V, χ s = ⨅ i : ι, (v (b.repr s i) + χ (b i)) := Iff.rfl

@[simp, grind =] lemma diagonalizes_iff (χ : NonarchimedeanNorm v V) {ι : Type*}
    (b : Module.Basis ι F V) :
    χ.Diagonalizes b ↔ ∀ s : V, χ s = ⨅ i : ι, (v (b.repr s i) + χ (b i)) := Iff.rfl

lemma diagonalizes_ofBasis {ι : Type*} [Finite ι] (b : Module.Basis ι F V) (w : ι → ℝ) :
    (ofBasis v b w).Diagonalizes b := fun s ↦ by
  rw [ofBasis_def]; exact iInf_congr fun i ↦ by rw [ofBasis_apply_basis]

lemma eq_of_diagonalizes {χ₁ χ₂ : NonarchimedeanNorm v V} {ι : Type*}
    {b : Module.Basis ι F V} (h₁ : χ₁.Diagonalizes b) (h₂ : χ₂.Diagonalizes b)
    (heq : ∀ i, χ₁ (b i) = χ₂ (b i)) : χ₁ = χ₂ := by ext s; rw [h₁ s, h₂ s]; simp_rw [heq]

lemma diagonalizes_reindex {χ : NonarchimedeanNorm v V} {ι ι' : Type*}
    {b : Module.Basis ι F V} (hχ : χ.Diagonalizes b) (e : ι ≃ ι') :
    χ.Diagonalizes (b.reindex e) := fun s ↦ by
  rw [hχ s]; exact (Equiv.iInf_congr e.symm fun j ↦ by simp [Module.Basis.repr_reindex]).symm

/-- Scaling basis vectors by nonzero scalars preserves diagonalization. -/
theorem diagonalizes_scale {χ : NonarchimedeanNorm v V} {ι : Type*}
    {b : Module.Basis ι F V} (hχ : χ.Diagonalizes b) (c : ι → Fˣ) :
    χ.Diagonalizes (b.unitsSMul c) := fun s ↦ by
  rw [hχ s]; refine iInf_congr fun i ↦ ?_
  have hc : v ((c i : F)⁻¹) + v (c i : F) = 0 := by
    rw [← v.map_mul, inv_mul_cancel₀ (c i).ne_zero, v.map_one]
  rw [Module.Basis.unitsSMul_apply, Module.Basis.repr_unitsSMul, Units.smul_def, Units.smul_def,
    Units.val_inv_eq_inv_val, smul_eq_mul, χ.map_smul, v.map_mul,
    show v ((c i : F)⁻¹) + v (b.repr s i) + (v (c i : F) + χ (b i)) =
      (v ((c i : F)⁻¹) + v (c i : F)) + (v (b.repr s i) + χ (b i)) by ac_rfl, hc, zero_add]

lemma trivial_diagonalizes {ι : Type*} [Finite ι] (b : Module.Basis ι F V) :
    (trivial F V).Diagonalizes b := fun s ↦ by
  by_cases hs : s = 0
  · subst hs; rw [map_zero, eq_comm, ← top_le_iff, le_iInf_withTop_iff]; intro i; simp
  · rw [trivial_of_ne_zero hs]
    refine le_antisymm ((le_iInf_withTop_iff _ _).mpr fun i ↦ by
      rw [trivial_of_ne_zero (b.ne_zero i), add_zero]; exact trivAddVal_nonneg _) ?_
    obtain ⟨i, hi⟩ : ∃ i, b.repr s i ≠ 0 := by
      by_contra hall; push Not at hall; exact hs (b.repr.injective (by ext i; simp [hall i]))
    exact le_trans (iInf_withTop_le _ i) (by simp [hi, b.ne_zero i])

private lemma linearIndependent_of_inj_trivAddVal (χ : NonarchimedeanNorm (trivAddVal F) V)
    {ι : Type*} {f : ι → V} (hne : ∀ i, f i ≠ 0) (hinj : Function.Injective (fun i ↦ χ (f i))) :
    LinearIndependent F f := by
  classical
  rw [linearIndependent_iff']; intro s g hsum; by_contra hall; push Not at hall
  let t := s.filter fun i ↦ g i ≠ 0
  have htne : t.Nonempty := by obtain ⟨i, hi, hg⟩ := hall; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hg⟩⟩
  obtain ⟨i₀, hi₀t, hmin⟩ := Finset.exists_min_image t (fun i ↦ χ (f i)) htne
  have hi₀g : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀t).2
  have hsum_t : ∑ i ∈ t, g i • f i = 0 := by
    rw [← hsum]; exact Finset.sum_subset (Finset.filter_subset _ s) fun i his hi ↦ by
      have : g i = 0 := by by_contra h; exact hi (Finset.mem_filter.mpr ⟨his, h⟩)
      simp [this]
  have hlt : χ (g i₀ • f i₀) < χ (∑ i ∈ t.erase i₀, g i • f i) := by
    refine χ.lt_map_sum _ _
      (by rw [lt_top_iff_ne_top, χ.map_ne_top_iff]; exact smul_ne_zero hi₀g (hne i₀)) fun i hi ↦ ?_
    have hgi : g i ≠ 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
    rw [χ.map_smul, χ.map_smul, trivAddVal_of_ne_zero hi₀g, trivAddVal_of_ne_zero hgi, zero_add,
      zero_add]
    exact lt_of_le_of_ne (hmin i (Finset.mem_erase.mp hi).2)
      (fun heq ↦ (Finset.mem_erase.mp hi).1 (hinj heq.symm))
  have hval := χ.map_add_eq_left_of_lt hlt
  rw [Finset.add_sum_erase t (fun i ↦ g i • f i) hi₀t, hsum_t, χ.map_zero] at hval
  exact smul_ne_zero hi₀g (hne i₀) (χ.map_eq_top_iff.mp hval.symm)

private lemma finite_range_trivAddVal [Module.Finite F V]
    (χ : NonarchimedeanNorm (trivAddVal F) V) :
    {r : WithTop ℝ | ∃ s : V, s ≠ 0 ∧ χ s = r}.Finite := by
  by_contra hinf
  obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank F V + 1)
  choose f hfne hfeq using fun r : S ↦ hSsub r.2
  have hle := (linearIndependent_of_inj_trivAddVal χ hfne fun a b (hab : χ (f a) = χ (f b)) ↦
    Subtype.ext (by rw [← hfeq a, ← hfeq b, hab])).fintype_card_le_finrank
  rw [Fintype.card_coe, hScard] at hle; omega

/-- Every non-Archimedean norm on a finite-dimensional vector space over a trivially valued field
admits a diagonalizing basis. -/
theorem exists_diagonalizes_trivAddVal [Module.Finite F V]
    (χ : NonarchimedeanNorm (trivAddVal F) V) :
    ∃ b : Module.Basis (Fin (Module.finrank F V)) F V, χ.Diagonalizes b := by
  suffices h : ∀ (n : ℕ) (W : Type _) [AddCommGroup W] [Module F W] [Module.Finite F W]
      (_ : Module.finrank F W = n) (ψ : NonarchimedeanNorm (trivAddVal F) W),
      ∃ b : Module.Basis (Fin n) F W, ψ.Diagonalizes b from h _ V rfl χ
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ hdim ψ
    by_cases h0 : n = 0
    · subst h0; have : Subsingleton W := Module.finrank_zero_iff.mp hdim
      exact ⟨Module.Basis.empty W, fun s ↦ by rw [Subsingleton.elim s 0, ψ.map_zero]; simp⟩
    · have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := F) (by omega)
      have hSfin := finite_range_trivAddVal ψ
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
      have hSne : hSfin.toFinset.Nonempty := ⟨ψ w₀, hSfin.mem_toFinset.mpr ⟨w₀, hw₀, rfl⟩⟩
      set m := hSfin.toFinset.min' hSne with hm_def
      obtain ⟨e₀, he₀0, he₀m⟩ := hSfin.mem_toFinset.mp (Finset.min'_mem _ hSne)
      rw [← hm_def] at he₀m
      have hm_ne_top : m ≠ ⊤ := by rw [← he₀m]; exact ψ.map_ne_top_iff.mpr he₀0
      have hm_le : ∀ x : W, m ≤ ψ x := fun x ↦ by
        by_cases hx : x = 0; · subst hx; simp
        · exact Finset.min'_le _ _ (hSfin.mem_toFinset.mpr ⟨x, hx, rfl⟩)
      let W' : Submodule F W :=
        { carrier := {x : W | m < ψ x}
          zero_mem' := by change m < ψ 0; rw [ψ.map_zero, lt_top_iff_ne_top]; exact hm_ne_top
          add_mem' := fun hx hy ↦ lt_of_lt_of_le (lt_min hx hy) (ψ.min_le_map_add _ _)
          smul_mem' := fun c x hx ↦ by
            change m < ψ (c • x); by_cases hc : c = 0
            · subst hc; simp [lt_top_iff_ne_top, hm_ne_top]
            · simpa [ψ.map_smul, trivAddVal_of_ne_zero hc] using hx }
      have hW'_ne : W' ≠ ⊤ := fun ht ↦ by
        have hmem : m < ψ e₀ := (ht.symm ▸ Submodule.mem_top : e₀ ∈ W')
        exact lt_irrefl m (he₀m ▸ hmem)
      let ψW' : NonarchimedeanNorm (trivAddVal F) W' :=
        ⟨fun x ↦ ψ x.1, ψ.map_zero, fun x ↦ by simp [ψ.map_eq_top_iff],
          fun a x ↦ ψ.map_smul a x.1, fun x y ↦ ψ.min_le_map_add x.1 y.1⟩
      obtain ⟨bW', hbW'⟩ :=
        ih (Module.finrank F W') (hdim ▸ Submodule.finrank_lt hW'_ne) W' rfl ψW'
      obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W'
      let bU := Module.finBasis F U; let eqWU := Submodule.prodEquivOfIsCompl W' U hWU
      let bSum := (bW'.prod bU).map eqWU
      have hcard : Fintype.card (Fin (Module.finrank F W') ⊕ Fin (Module.finrank F U)) = n := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
          Submodule.finrank_add_eq_of_isCompl hWU, hdim]
      let eIdx := Fintype.equivFinOfCardEq hcard
      refine ⟨bSum.reindex eIdx, diagonalizes_reindex (fun s ↦ ?_) eIdx⟩
      obtain ⟨⟨w, u⟩, rfl⟩ := eqWU.surjective s
      have hreprL : ∀ i, bSum.repr (eqWU (w, u)) (Sum.inl i) = bW'.repr w i := fun i ↦ by
        simp [bSum, Module.Basis.map_repr, Module.Basis.prod_repr_inl]
      have hreprR : ∀ j, bSum.repr (eqWU (w, u)) (Sum.inr j) = bU.repr u j := fun j ↦ by
        simp [bSum, Module.Basis.map_repr, Module.Basis.prod_repr_inr]
      have hu_val : ∀ x : U, x ≠ 0 → ψ x.1 = m := fun x hx ↦
        le_antisymm (le_of_not_gt fun hlt ↦ hx (Subtype.ext <| (Submodule.mem_bot F).mp <|
          hWU.inf_eq_bot ▸ (⟨hlt, x.2⟩ : x.1 ∈ W' ⊓ U))) (hm_le x.1)
      have hψW' : ∀ x : W', ψW' x = ψ x.1 := fun _ ↦ rfl
      by_cases hu0 : u = 0
      · subst hu0; have heq : eqWU (w, 0) = w.1 := by simp [eqWU]
        rw [heq, ← hψW' w, hbW' w]
        refine le_antisymm ((le_iInf_withTop_iff _ _).mpr fun k ↦ ?_)
          ((le_iInf_withTop_iff _ _).mpr fun i ↦ le_trans (iInf_withTop_le _ (Sum.inl i)) (by
            rw [← heq, hreprL, hψW']; simp [bSum, eqWU]))
        rcases k with i | j
        · rw [← heq, hreprL]; simpa [bSum, eqWU, hψW'] using iInf_withTop_le _ i
        · rw [← heq, hreprR]; simp
      · have hval_s : ψ (eqWU (w, u)) = m := by
          change ψ (w.1 + u.1) = m; rw [ψ.map_add_eq_right_of_lt (hu_val u hu0 ▸ w.2), hu_val u hu0]
        rw [hval_s]
        refine le_antisymm ((le_iInf_withTop_iff _ _).mpr fun k ↦
          le_trans (hm_le (bSum k)) (le_add_of_nonneg_left (trivAddVal_nonneg _))) ?_
        obtain ⟨j, hj⟩ : ∃ j, bU.repr u j ≠ 0 := by
          by_contra hall; push Not at hall; exact hu0 (bU.repr.injective (by ext j; simp [hall j]))
        refine le_trans (iInf_withTop_le _ (Sum.inr j)) ?_
        rw [hreprR, trivAddVal_of_ne_zero hj, zero_add]
        simpa [bSum, eqWU] using (hu_val (bU j) (bU.ne_zero j)).le

end Diagonalization

/-! ### Relative weight multiset, volume cocycle, and max-weight triangle inequality -/

section RelativeWeights

variable {F : Type*} [Field F] {v : AddValuation F (WithTop ℝ)}
  {V : Type*} [AddCommGroup V] [Module F V]

/-- A norm `χ` is diagonalizable if there exists a finite basis diagonalizing `χ`. -/
def IsDiagonalizable (χ : NonarchimedeanNorm v V) : Prop :=
  ∃ b : Module.Basis (Fin (Module.finrank F V)) F V, χ.Diagonalizes b

/-- Definitional characterization of `NonarchimedeanNorm.IsDiagonalizable`. -/
lemma isDiagonalizable_def (χ : NonarchimedeanNorm v V) :
    χ.IsDiagonalizable ↔ ∃ b : Module.Basis (Fin (Module.finrank F V)) F V, χ.Diagonalizes b :=
  Iff.rfl

/-- Explicit `iff` characterization of `NonarchimedeanNorm.IsDiagonalizable`. -/
@[simp, grind =] lemma isDiagonalizable_iff (χ : NonarchimedeanNorm v V) :
    χ.IsDiagonalizable ↔ ∃ b : Module.Basis (Fin (Module.finrank F V)) F V, χ.Diagonalizes b :=
  Iff.rfl

/-- Two norms `χ, χ'` are jointly diagonalizable if a single finite basis diagonalizes both. -/
def IsJointlyDiagonalizable (χ χ' : NonarchimedeanNorm v V) : Prop :=
  ∃ b : Module.Basis (Fin (Module.finrank F V)) F V, χ.Diagonalizes b ∧ χ'.Diagonalizes b

/-- Definitional characterization of `NonarchimedeanNorm.IsJointlyDiagonalizable`. -/
lemma isJointlyDiagonalizable_def (χ χ' : NonarchimedeanNorm v V) :
    IsJointlyDiagonalizable χ χ' ↔
      ∃ b : Module.Basis (Fin (Module.finrank F V)) F V, χ.Diagonalizes b ∧ χ'.Diagonalizes b :=
  Iff.rfl

/-- Explicit `iff` characterization of `NonarchimedeanNorm.IsJointlyDiagonalizable`. -/
@[simp, grind =] lemma isJointlyDiagonalizable_iff (χ χ' : NonarchimedeanNorm v V) :
    IsJointlyDiagonalizable χ χ' ↔
      ∃ b : Module.Basis (Fin (Module.finrank F V)) F V, χ.Diagonalizes b ∧ χ'.Diagonalizes b :=
  Iff.rfl

/-- Relative weight multiset of `χ` against `χ'` with respect to a finite basis `b`. -/
noncomputable def relativeWeightMultisetOfBasis (χ χ' : NonarchimedeanNorm v V)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι F V) : Multiset ℝ :=
  Finset.univ.val.map fun i ↦ (χ (b i)).untopD 0 - (χ' (b i)).untopD 0

lemma relativeWeightMultisetOfBasis_def (χ χ' : NonarchimedeanNorm v V)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι F V) :
    relativeWeightMultisetOfBasis χ χ' b =
      Finset.univ.val.map fun i ↦ (χ (b i)).untopD 0 - (χ' (b i)).untopD 0 := rfl

private lemma multiset_eq_of_card_filter_ge_eq {M₁ M₂ : Multiset ℝ}
    (h : ∀ t : ℝ, (M₁.filter (t ≤ ·)).card = (M₂.filter (t ≤ ·)).card) : M₁ = M₂ := by
  classical
  ext x; let above := (M₁.toFinset ∪ M₂.toFinset).filter (x < ·)
  have hlt_eq : (M₁.filter (x < ·)).card = (M₂.filter (x < ·)).card := by
    by_cases hab : above.Nonempty
    · let t := above.min' hab
      have hxt : x < t := (Finset.mem_filter.mp (Finset.min'_mem above hab)).2
      have hfilt : ∀ M : Multiset ℝ, (∀ y ∈ M, x < y → t ≤ y) →
          M.filter (x < ·) = M.filter (t ≤ ·) := fun M hM ↦
        Multiset.filter_congr fun y hy ↦ ⟨hM y hy, lt_of_lt_of_le hxt⟩
      rw [hfilt M₁ fun y hy hxy ↦ Finset.min'_le _ _ (Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hy), hxy⟩),
          hfilt M₂ fun y hy hxy ↦ Finset.min'_le _ _ (Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hy), hxy⟩), h t]
    · rw [Finset.not_nonempty_iff_eq_empty] at hab
      have hzero : ∀ M : Multiset ℝ, M.toFinset ⊆ M₁.toFinset ∪ M₂.toFinset →
          (M.filter (x < ·)).card = 0 := fun M hsub ↦ by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        exact fun y hy hxy ↦ Finset.notMem_empty y (hab ▸ Finset.mem_filter.mpr
          ⟨hsub (Multiset.mem_toFinset.mpr hy), hxy⟩)
      rw [hzero M₁ Finset.subset_union_left, hzero M₂ Finset.subset_union_right]
  have hcount : ∀ M : Multiset ℝ,
      M.count x + (M.filter (x < ·)).card = (M.filter (x ≤ ·)).card := fun M ↦ by
    rw [Multiset.count_eq_card_filter_eq, ← Multiset.card_add]; congr 1
    have hsplit := (Multiset.filter_add_not (p := (x = ·)) (M.filter (x ≤ ·))).symm
    rw [Multiset.filter_filter, Multiset.filter_filter] at hsplit; rw [hsplit]; congr 1
    · exact Multiset.filter_congr fun y _ ↦ ⟨fun h ↦ ⟨h, le_of_eq h⟩, fun h ↦ h.1⟩
    · exact Multiset.filter_congr fun y _ ↦
        ⟨fun h ↦ ⟨ne_of_lt h, h.le⟩, fun h ↦ lt_of_le_of_ne h.2 h.1⟩
  have h1 := hcount M₁; have h2 := hcount M₂; have h3 := h x; omega

private lemma card_filter_le_of_simultaneous_diag (χ χ' : NonarchimedeanNorm v V)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {b₁ : Module.Basis ι₁ F V} {b₂ : Module.Basis ι₂ F V}
    (h₁ : χ.Diagonalizes b₁) (h₁' : χ'.Diagonalizes b₁)
    (h₂ : χ.Diagonalizes b₂) (h₂' : χ'.Diagonalizes b₂) (t : ℝ) :
    ((relativeWeightMultisetOfBasis χ χ' b₂).filter (t ≤ ·)).card ≤
      ((relativeWeightMultisetOfBasis χ χ' b₁).filter (t ≤ ·)).card := by
  classical
  have : Module.Finite F V := Module.Finite.of_basis b₁
  let w₁ : ι₁ → ℝ := fun i ↦ (χ (b₁ i)).untopD 0 - (χ' (b₁ i)).untopD 0
  let w₂ : ι₂ → ℝ := fun j ↦ (χ (b₂ j)).untopD 0 - (χ' (b₂ j)).untopD 0
  let I : Finset ι₁ := Finset.univ.filter fun i ↦ t ≤ w₁ i
  let J : Finset ι₂ := Finset.univ.filter fun j ↦ t ≤ w₂ j
  let Ic : Finset ι₁ := Iᶜ
  have hc1 : ((relativeWeightMultisetOfBasis χ χ' b₁).filter (t ≤ ·)).card = I.card := by
    simp [relativeWeightMultisetOfBasis, I, w₁, Multiset.filter_map, Finset.card_def,
      Finset.filter_val]
  have hc2 : ((relativeWeightMultisetOfBasis χ χ' b₂).filter (t ≤ ·)).card = J.card := by
    simp [relativeWeightMultisetOfBasis, J, w₂, Multiset.filter_map, Finset.card_def,
      Finset.filter_val]
  rw [hc1, hc2]; by_contra hlt; push Not at hlt
  let W₂ := Submodule.span F (b₂ '' (J : Set ι₂))
  let W₁ := Submodule.span F (b₁ '' (Ic : Set ι₁))
  have hdim₂ : Module.finrank F W₂ = J.card := by
    have hr : b₂ '' (J : Set ι₂) = Set.range (b₂ ∘ (Subtype.val : J → ι₂)) := by ext; simp
    rw [show W₂ = Submodule.span F (Set.range (b₂ ∘ (Subtype.val : J → ι₂))) from by rw [← hr],
      finrank_span_eq_card (b₂.linearIndependent.comp _ Subtype.val_injective), Fintype.card_coe]
  have hdim₁ : Module.finrank F W₁ = Ic.card := by
    have hr : b₁ '' (Ic : Set ι₁) = Set.range (b₁ ∘ (Subtype.val : Ic → ι₁)) := by ext; simp
    rw [show W₁ = Submodule.span F (Set.range (b₁ ∘ (Subtype.val : Ic → ι₁))) from by rw [← hr],
      finrank_span_eq_card (b₁.linearIndependent.comp _ Subtype.val_injective), Fintype.card_coe]
  have htot := Submodule.finrank_sup_add_finrank_inf_eq W₂ W₁
  have hsup_le : Module.finrank F (W₂ ⊔ W₁ : Submodule F V) ≤ Module.finrank F V :=
    Submodule.finrank_le _
  have hcard_eq : Fintype.card ι₁ = Module.finrank F V := (Module.finrank_eq_card_basis b₁).symm
  have hI_compl : Ic.card + I.card = Fintype.card ι₁ := Finset.card_compl_add_card I
  have : Nontrivial (W₂ ⊓ W₁ : Submodule F V) :=
    Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨⟨s, hs₂, hs₁⟩, hs0⟩ := exists_ne (0 : (W₂ ⊓ W₁ : Submodule F V))
  have hs_ne : s ≠ 0 := fun h ↦ hs0 (Subtype.ext h)
  have hrepr₂ : ∀ j, j ∉ J → b₂.repr s j = 0 := fun j hj ↦ by
    by_contra hne; exact hj ((b₂.mem_span_image (m := s) (s := (J : Set ι₂))).mp hs₂
      (Finsupp.mem_support_iff.mpr hne))
  have hrepr₁ : ∀ i, i ∈ I → b₁.repr s i = 0 := fun i hi ↦ by
    by_contra hne
    exact (Finset.mem_compl.mp ((b₁.mem_span_image (m := s) (s := (Ic : Set ι₁))).mp hs₁
      (Finsupp.mem_support_iff.mpr hne))) hi
  have hge : (t : WithTop ℝ) + χ' s ≤ χ s := by
    rw [h₂ s, le_iInf_withTop_iff]; intro j
    by_cases hj : j ∈ J
    · have hw : t ≤ w₂ j := (Finset.mem_filter.mp hj).2
      have hle_b : (t : WithTop ℝ) + χ' (b₂ j) ≤ χ (b₂ j) :=
        (withTop_add_le_iff WithTop.coe_ne_top (χ'.map_ne_top_iff.mpr (b₂.ne_zero j))
          (χ.map_ne_top_iff.mpr (b₂.ne_zero j))).mpr (by dsimp [w₂] at hw; simp; linarith)
      calc (t : WithTop ℝ) + χ' s ≤ (t : WithTop ℝ) + (v (b₂.repr s j) + χ' (b₂ j)) := by
              rw [h₂' s]; exact add_le_add_right (iInf_withTop_le _ j) _
        _ = v (b₂.repr s j) + ((t : WithTop ℝ) + χ' (b₂ j)) := by ac_rfl
        _ ≤ v (b₂.repr s j) + χ (b₂ j) := add_le_add_right hle_b _
    · rw [hrepr₂ j hj, v.map_zero, top_add]; exact le_top
  have hne₁ : Nonempty ι₁ := by
    by_contra h; have : IsEmpty ι₁ := not_nonempty_iff.mp h
    exact hs_ne (b₁.repr.injective (by ext i; exact (IsEmpty.false i).elim))
  obtain ⟨i₀, hi₀⟩ := exists_eq_iInf_withTop (fun i ↦ v (b₁.repr s i) + χ' (b₁ i))
  have hchi's : χ' s = v (b₁.repr s i₀) + χ' (b₁ i₀) := by rw [h₁' s, ← hi₀]
  have hci₀ : b₁.repr s i₀ ≠ 0 := fun h0 ↦
    hs_ne (χ'.map_eq_top_iff.mp (by rw [hchi's, h0, v.map_zero, top_add]))
  have hwlt : w₁ i₀ < t := by
    by_contra h; push Not at h
    exact hci₀ (hrepr₁ i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hle1 : χ s ≤ v (b₁.repr s i₀) + χ (b₁ i₀) := by rw [h₁ s]; exact iInf_withTop_le _ i₀
  rw [withTop_le_add_iff (χ.map_ne_top_iff.mpr hs_ne) (v.ne_top_iff.mpr hci₀)
    (χ.map_ne_top_iff.mpr (b₁.ne_zero i₀))] at hle1
  rw [withTop_eq_add_iff (χ'.map_ne_top_iff.mpr hs_ne) (v.ne_top_iff.mpr hci₀)
    (χ'.map_ne_top_iff.mpr (b₁.ne_zero i₀))] at hchi's
  exact not_lt_of_ge hge ((withTop_lt_add_iff (χ.map_ne_top_iff.mpr hs_ne) WithTop.coe_ne_top
    (χ'.map_ne_top_iff.mpr hs_ne)).mpr (by dsimp [w₁] at hwlt; simp; linarith))

/-- **Basis independence of the relative weight multiset**. -/
theorem relativeWeightMultiset_ofBasis_eq (χ χ' : NonarchimedeanNorm v V)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {b₁ : Module.Basis ι₁ F V} {b₂ : Module.Basis ι₂ F V}
    (h₁ : χ.Diagonalizes b₁) (h₁' : χ'.Diagonalizes b₁)
    (h₂ : χ.Diagonalizes b₂) (h₂' : χ'.Diagonalizes b₂) :
    relativeWeightMultisetOfBasis χ χ' b₁ = relativeWeightMultisetOfBasis χ χ' b₂ :=
  multiset_eq_of_card_filter_ge_eq fun t ↦
    le_antisymm (card_filter_le_of_simultaneous_diag χ χ' h₂ h₂' h₁ h₁' t)
      (card_filter_le_of_simultaneous_diag χ χ' h₁ h₁' h₂ h₂' t)

/-- Canonical basis-independent relative weight multiset of two jointly diagonalizable norms. -/
noncomputable def relativeWeightMultiset (χ χ' : NonarchimedeanNorm v V) : Multiset ℝ := by
  classical
  exact if h : IsJointlyDiagonalizable χ χ' then relativeWeightMultisetOfBasis χ χ' h.choose else 0

lemma relativeWeightMultiset_eq_of_diagonalizes {χ χ' : NonarchimedeanNorm v V}
    {ι : Type*} [Fintype ι] {b : Module.Basis ι F V}
    (h : χ.Diagonalizes b) (h' : χ'.Diagonalizes b) :
    relativeWeightMultiset χ χ' = relativeWeightMultisetOfBasis χ χ' b := by
  classical
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  have hjd : IsJointlyDiagonalizable χ χ' :=
    ⟨b.reindex e, diagonalizes_reindex h e, diagonalizes_reindex h' e⟩
  simp only [relativeWeightMultiset, hjd, ↓reduceDIte]
  exact relativeWeightMultiset_ofBasis_eq χ χ' hjd.choose_spec.1 hjd.choose_spec.2 h h'

/-- Total relative weight `∑_i (χ(b_i) - χ'(b_i))`. -/
noncomputable def relativeTotalWeight (χ χ' : NonarchimedeanNorm v V) : ℝ :=
  (relativeWeightMultiset χ χ').sum

lemma relativeTotalWeight_def (χ χ' : NonarchimedeanNorm v V) :
    relativeTotalWeight χ χ' = (relativeWeightMultiset χ χ').sum := rfl

lemma relativeTotalWeight_eq_sum_of_diagonalizes {χ χ' : NonarchimedeanNorm v V}
    {ι : Type*} [Fintype ι] {b : Module.Basis ι F V}
    (h : χ.Diagonalizes b) (h' : χ'.Diagonalizes b) :
    relativeTotalWeight χ χ' = ∑ i : ι, ((χ (b i)).untopD 0 - (χ' (b i)).untopD 0) := by
  rw [relativeTotalWeight_def, relativeWeightMultiset_eq_of_diagonalizes h h',
    relativeWeightMultisetOfBasis_def, Finset.sum_eq_multiset_sum]

/-- Mean relative weight (relative volume) `relativeTotalWeight χ χ' / dim V`. -/
noncomputable def relativeMeanWeight (χ χ' : NonarchimedeanNorm v V) : ℝ :=
  relativeTotalWeight χ χ' / (Module.finrank F V : ℝ)

lemma relativeMeanWeight_def (χ χ' : NonarchimedeanNorm v V) :
    relativeMeanWeight χ χ' = relativeTotalWeight χ χ' / (Module.finrank F V : ℝ) := rfl

/-- Maximal relative weight `sup_{s ≠ 0} (χ s - χ' s)`. -/
noncomputable def relativeMaxWeight (χ χ' : NonarchimedeanNorm v V) : ℝ :=
  sSup {r : ℝ | ∃ s : V, s ≠ 0 ∧ r = (χ s).untopD 0 - (χ' s).untopD 0}

lemma relativeMaxWeight_eq_sSup (χ χ' : NonarchimedeanNorm v V) :
    relativeMaxWeight χ χ' =
      sSup {r : ℝ | ∃ s : V, s ≠ 0 ∧ r = (χ s).untopD 0 - (χ' s).untopD 0} := rfl

private lemma relDiff_le_max_of_diagonalizes (χ χ' : NonarchimedeanNorm v V)
    {ι : Type*} [Fintype ι] [Nonempty ι] {b : Module.Basis ι F V} (hχ : χ.Diagonalizes b)
    {s : V} (hs : s ≠ 0) :
    (χ s).untopD 0 - (χ' s).untopD 0 ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (χ (b i)).untopD 0 - (χ' (b i)).untopD 0) := by
  obtain ⟨j₀, hj₀⟩ := exists_eq_iInf_withTop (fun j ↦ v (b.repr s j) + χ' (b j))
  have hle_chi' : v (b.repr s j₀) + χ' (b j₀) ≤ χ' s := by
    have hsum := χ'.le_map_sum Finset.univ (fun j ↦ b.repr s j • b j)
      (c := v (b.repr s j₀) + χ' (b j₀)) fun j _ ↦ by
        rw [χ'.map_smul, hj₀]; exact iInf_withTop_le _ j
    rwa [b.sum_repr] at hsum
  have hcj₀ : b.repr s j₀ ≠ 0 := fun h0 ↦
    hs (χ'.map_eq_top_iff.mp (top_le_iff.mp (by rwa [h0, v.map_zero, top_add] at hle_chi')))
  have hle_chi : χ s ≤ v (b.repr s j₀) + χ (b j₀) := by rw [hχ s]; exact iInf_withTop_le _ j₀
  rw [withTop_le_add_iff (χ.map_ne_top_iff.mpr hs) (v.ne_top_iff.mpr hcj₀)
    (χ.map_ne_top_iff.mpr (b.ne_zero j₀))] at hle_chi
  rw [withTop_add_le_iff (v.ne_top_iff.mpr hcj₀) (χ'.map_ne_top_iff.mpr (b.ne_zero j₀))
    (χ'.map_ne_top_iff.mpr hs)] at hle_chi'
  have hM := Finset.le_sup'
    (f := fun i ↦ (χ (b i)).untopD 0 - (χ' (b i)).untopD 0) (Finset.mem_univ j₀)
  linarith

lemma bddAbove_relDiff_of_diagonalizes (χ χ' : NonarchimedeanNorm v V)
    {ι : Type*} [Finite ι] {b : Module.Basis ι F V} (hχ : χ.Diagonalizes b) :
    BddAbove {r : ℝ | ∃ s : V, s ≠ 0 ∧ r = (χ s).untopD 0 - (χ' s).untopD 0} := by
  have := Fintype.ofFinite ι
  by_cases hne : Nonempty ι
  · exact ⟨_, fun _ ⟨s, hs, hr⟩ ↦ hr ▸ relDiff_le_max_of_diagonalizes χ χ' hχ hs⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact ⟨0, fun _ ⟨s, hs, _⟩ ↦
      (hs (b.repr.injective (by ext i; exact (IsEmpty.false i).elim))).elim⟩

/-- When `V` is nontrivial and `b` diagonalizes `χ`, `relativeMaxWeight χ χ'` equals the maximum
of the relative basis weights. -/
theorem relativeMaxWeight_eq_max'_of_diagonalizes [Nontrivial V] (χ χ' : NonarchimedeanNorm v V)
    {ι : Type*} [Fintype ι] [Nonempty ι] {b : Module.Basis ι F V} (h : χ.Diagonalizes b) :
    relativeMaxWeight χ χ' =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (χ (b i)).untopD 0 - (χ' (b i)).untopD 0) := by
  let w : ι → ℝ := fun i ↦ (χ (b i)).untopD 0 - (χ' (b i)).untopD 0
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V); rw [relativeMaxWeight_eq_sSup]
  exact le_antisymm
    (csSup_le ⟨_, x₀, hx₀, rfl⟩ fun _ ⟨s, hs, hr⟩ ↦ hr ▸ relDiff_le_max_of_diagonalizes χ χ' h hs)
    (hi_max ▸ le_csSup (bddAbove_relDiff_of_diagonalizes χ χ' h) ⟨b i_max, b.ne_zero i_max, rfl⟩)

/-- Subadditivity (triangle inequality) of `relativeMaxWeight` for diagonalizable norms. -/
theorem relativeMaxWeight_triangle [Nontrivial V] (χ χ' χ'' : NonarchimedeanNorm v V)
    (hχ : χ.IsDiagonalizable) (hχ' : χ'.IsDiagonalizable) :
    relativeMaxWeight χ χ'' ≤ relativeMaxWeight χ χ' + relativeMaxWeight χ' χ'' := by
  obtain ⟨b, hb⟩ := hχ; obtain ⟨b', hb'⟩ := hχ'; obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V)
  rw [relativeMaxWeight_eq_sSup]
  refine csSup_le ⟨_, x₀, hx₀, rfl⟩ fun _ ⟨s, hs, hr⟩ ↦ ?_
  have h1 : (χ s).untopD 0 - (χ' s).untopD 0 ≤ relativeMaxWeight χ χ' :=
    le_csSup (bddAbove_relDiff_of_diagonalizes χ χ' hb) ⟨s, hs, rfl⟩
  have h2 : (χ' s).untopD 0 - (χ'' s).untopD 0 ≤ relativeMaxWeight χ' χ'' :=
    le_csSup (bddAbove_relDiff_of_diagonalizes χ' χ'' hb') ⟨s, hs, rfl⟩
  linarith

private lemma sum_norm_sub_le_val_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : NonarchimedeanNorm v V) {b₁ b₂ : Module.Basis ι F V} (h₁ : χ.Diagonalizes b₁) :
    ∑ j : ι, (χ (b₂ j)).untopD 0 - ∑ i : ι, (χ (b₁ i)).untopD 0 ≤
      (v (b₁.toMatrix b₂).det).untopD 0 := by
  have hdet_ne : (b₁.toMatrix b₂).det ≠ 0 := by
    rw [← Module.Basis.det_apply]; exact (b₁.isUnit_det b₂).ne_zero
  have hterm : ∀ σ : Equiv.Perm ι,
      ((∑ j : ι, (χ (b₂ j)).untopD 0 - ∑ i : ι, (χ (b₁ i)).untopD 0 : ℝ) : WithTop ℝ) ≤
        v (Equiv.Perm.sign σ • ∏ j : ι, (b₁.toMatrix b₂) (σ j) j) := fun σ ↦ by
    have hsign : v (Equiv.Perm.sign σ • ∏ j : ι, (b₁.toMatrix b₂) (σ j) j) =
        v (∏ j : ι, (b₁.toMatrix b₂) (σ j) j) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign]
    by_cases hprod : ∏ j : ι, (b₁.toMatrix b₂) (σ j) j = 0; · rw [hprod, v.map_zero]; exact le_top
    · have hne : ∀ j, (b₁.toMatrix b₂) (σ j) j ≠ 0 := fun j h0 ↦
        hprod (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      have hv_prod : v (∏ j : ι, (b₁.toMatrix b₂) (σ j) j) =
          ((∑ j : ι, (v ((b₁.toMatrix b₂) (σ j) j)).untopD 0 : ℝ) : WithTop ℝ) := by
        induction (Finset.univ : Finset ι) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, v.map_mul, ih, WithTop.coe_add]
          congr 1; cases h : v ((b₁.toMatrix b₂) (σ a) a) with
          | top => exact (hne a (v.top_iff.mp h)).elim
          | coe r => simp
      rw [hv_prod, WithTop.coe_le_coe]
      have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        (withTop_le_add_iff (χ.map_ne_top_iff.mpr (b₂.ne_zero j)) (v.ne_top_iff.mpr (hne j))
          (χ.map_ne_top_iff.mpr (b₁.ne_zero (σ j)))).mp (by
            rw [h₁ (b₂ j), Module.Basis.toMatrix_apply]; exact iInf_withTop_le _ (σ j))
      rw [Finset.sum_add_distrib, Equiv.sum_comp σ fun i ↦ (χ (b₁ i)).untopD 0] at hsum_j
      linarith
  have hdet_le := v.map_le_sum (s := Finset.univ)
    (f := fun σ : Equiv.Perm ι ↦ Equiv.Perm.sign σ • ∏ j : ι, (b₁.toMatrix b₂) (σ j) j)
    (fun σ _ ↦ hterm σ)
  rw [← Matrix.det_apply] at hdet_le
  cases hv : v (b₁.toMatrix b₂).det with
  | top => exact (hdet_ne (v.top_iff.mp hv)).elim
  | coe r => rw [hv, WithTop.coe_le_coe] at hdet_le; simpa [WithTop.untopD_coe] using hdet_le

/-- Determinant change-of-basis identity for two bases diagonalizing `χ`. -/
theorem sum_norm_sub_sum_norm_eq_val_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : NonarchimedeanNorm v V) {b₁ b₂ : Module.Basis ι F V}
    (h₁ : χ.Diagonalizes b₁) (h₂ : χ.Diagonalizes b₂) :
    ∑ j : ι, (χ (b₂ j)).untopD 0 - ∑ i : ι, (χ (b₁ i)).untopD 0 =
      (v (b₁.toMatrix b₂).det).untopD 0 := by
  have hle₁ := sum_norm_sub_le_val_det χ h₁ (b₂ := b₂)
  have hle₂ := sum_norm_sub_le_val_det χ h₂ (b₂ := b₁)
  have hd1 : (b₁.toMatrix b₂).det ≠ 0 := by
    rw [← Module.Basis.det_apply]; exact (b₁.isUnit_det b₂).ne_zero
  have hd2 : (b₂.toMatrix b₁).det ≠ 0 := by
    rw [← Module.Basis.det_apply]; exact (b₂.isUnit_det b₁).ne_zero
  have hmul : v (1 : F) = v (b₁.toMatrix b₂).det + v (b₂.toMatrix b₁).det := by
    rw [← v.map_mul, ← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  rw [withTop_eq_add_iff (by simp) (v.ne_top_iff.mpr hd1) (v.ne_top_iff.mpr hd2),
    v.map_one, ← WithTop.coe_zero, WithTop.untopD_coe] at hmul
  linarith

/-- Exact cocycle identity for `relativeTotalWeight`. -/
theorem relativeTotalWeight_cocycle (χ χ' χ'' : NonarchimedeanNorm v V)
    (h₁₂ : IsJointlyDiagonalizable χ χ') (h₂₃ : IsJointlyDiagonalizable χ' χ'')
    (h₁₃ : IsJointlyDiagonalizable χ χ'') :
    relativeTotalWeight χ χ'' = relativeTotalWeight χ χ' + relativeTotalWeight χ' χ'' := by
  obtain ⟨b₁₂, hb₁₂_1, hb₁₂_2⟩ := h₁₂; obtain ⟨b₂₃, hb₂₃_2, hb₂₃_3⟩ := h₂₃
  obtain ⟨b₁₃, hb₁₃_1, hb₁₃_3⟩ := h₁₃
  rw [relativeTotalWeight_eq_sum_of_diagonalizes hb₁₃_1 hb₁₃_3,
    relativeTotalWeight_eq_sum_of_diagonalizes hb₁₂_1 hb₁₂_2,
    relativeTotalWeight_eq_sum_of_diagonalizes hb₂₃_2 hb₂₃_3]
  simp_rw [Finset.sum_sub_distrib]
  have hd₁ := sum_norm_sub_sum_norm_eq_val_det χ hb₁₂_1 hb₁₃_1
  have hd₂ := sum_norm_sub_sum_norm_eq_val_det χ' hb₁₂_2 hb₂₃_2
  have hd₃ := sum_norm_sub_sum_norm_eq_val_det χ'' hb₂₃_3 hb₁₃_3
  have hne13 : (b₁₂.toMatrix b₁₃).det ≠ 0 := by
    rw [← Module.Basis.det_apply]; exact (b₁₂.isUnit_det b₁₃).ne_zero
  have hne12 : (b₁₂.toMatrix b₂₃).det ≠ 0 := by
    rw [← Module.Basis.det_apply]; exact (b₁₂.isUnit_det b₂₃).ne_zero
  have hne23 : (b₂₃.toMatrix b₁₃).det ≠ 0 := by
    rw [← Module.Basis.det_apply]; exact (b₂₃.isUnit_det b₁₃).ne_zero
  have hm : v (b₁₂.toMatrix b₁₃).det = v (b₁₂.toMatrix b₂₃).det + v (b₂₃.toMatrix b₁₃).det := by
    rw [← v.map_mul, ← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix]
  rw [withTop_eq_add_iff (v.ne_top_iff.mpr hne13) (v.ne_top_iff.mpr hne12)
    (v.ne_top_iff.mpr hne23)] at hm
  linarith

/-- Exact cocycle identity for `relativeMeanWeight` (relative volume). -/
theorem relativeMeanWeight_cocycle (χ χ' χ'' : NonarchimedeanNorm v V)
    (h₁₂ : IsJointlyDiagonalizable χ χ') (h₂₃ : IsJointlyDiagonalizable χ' χ'')
    (h₁₃ : IsJointlyDiagonalizable χ χ'') :
    relativeMeanWeight χ χ'' = relativeMeanWeight χ χ' + relativeMeanWeight χ' χ'' := by
  rw [relativeMeanWeight_def, relativeMeanWeight_def, relativeMeanWeight_def,
    relativeTotalWeight_cocycle χ χ' χ'' h₁₂ h₂₃ h₁₃, add_div]

end RelativeWeights

end NonarchimedeanNorm
