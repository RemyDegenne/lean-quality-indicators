/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.CharacteristicPolynomial

import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Set-Based Affine Hyperplane Arrangements and Deletion–Restriction

Coordinate-free theory of finite affine hyperplane arrangements on general affine spaces `P`
modeled over `V` (`[AffineSpace V P]`), represented as `Finset (AffineHyperplane K P)`.

## Main declarations

- `IsAffineHyperplane`, `AffineHyperplane`, `AffineHyperplane.Parallel`,
  `AffineHyperplane.mkOfDual`, `exists_dual_eq_of_affineHyperplane`,
  `AffineHyperplane.finrank_direction_add_one`.
- `AffineHyperplane.map`, `mapAffine`, `restrictHyperplane`, `restrictAffine`, `restrictAlong`,
  `mapSubtypeEquiv`, `restrictAffine_mapAffine`.
- `setAffineFlatFinset`, `SetAffineFlat`, `setAffineMobius`, `setAffineFlatDim`, `charPolySet`,
  `setAffineFlatOrderIsoMapAffine`, `charPolySet_mapAffine`, `toSetArrangement`,
  `charPolyAffine_eq_charPolySet`, `charPolySet_eq_charPolyAffine`, `charPolySet_eq_sub`,
  `charPolySet_eq_sub_restrictAlong`, `charPolySet_empty`, `charPolySet_singleton`.
- `parallelLinesRat`, `intersectingLinesRat`, `charPolySet_parallelLinesRat`,
  `charPolySet_intersectingLinesRat`.
-/

public section
namespace HyperplaneArrangement
open scoped Affine LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open Polynomial (C)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  finrank_quotient_hyperplane)
private lemma mu_congr_orderIso' {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    (e : α ≃o β) (x y : α) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ β) (e x) (e y) =
      (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ α) x y := by
  induction hn : (Finset.Icc x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (fun h ↦ hxy (e.injective h)),
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy]
      have hmap : (Finset.Ico x y).map e.toEquiv.toEmbedding = Finset.Ico (e x) (e y) := by
        ext b; simp only [Finset.mem_map, Finset.mem_Ico, Equiv.coe_toEmbedding,
          OrderIso.coe_toEquiv]
        exact ⟨fun ⟨a, ⟨h1, h2⟩, hab⟩ ↦ hab ▸ ⟨e.map_rel_iff.mpr h1, e.lt_iff_lt.mpr h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨e.symm b, ⟨e.map_rel_iff.mp (by simpa using h1),
            e.lt_iff_lt.mp (by simpa using h2)⟩, e.apply_symm_apply b⟩⟩
      rw [← hmap, Finset.sum_map]; congr 1; refine Finset.sum_congr rfl fun z hz ↦ ?_
      obtain ⟨hxz, hzy⟩ := Finset.mem_Ico.mp hz
      exact ih _ (hn ▸ Finset.card_lt_card
        (Finset.Icc_ssubset_Icc_right (hxz.trans hzy.le) le_rfl hzy)) z rfl

private lemma mu_congr_decEq' {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    (d₁ d₂ : DecidableEq α) (x y : α) :
    (@IncidenceAlgebra.mu ℤ α _ _ _ _ d₁) x y = (@IncidenceAlgebra.mu ℤ α _ _ _ _ d₂) x y :=
  @mu_congr_orderIso' α α _ _ d₂ _ _ d₁ (OrderIso.refl α) x y

private lemma poly_X_sub_one_ne_zero : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := fun h ↦ by
  have := congrArg (Polynomial.eval 0) h; simp at this
/-! ### 1. Bundled affine hyperplanes on general affine spaces -/
section BundledRing
variable {K V P : Type*} [Ring K] [AddCommGroup V] [Module K V] [AffineSpace V P]
/-- Predicate that an affine subspace `H` of `P` is a nonempty codimension-one hyperplane. -/
def IsAffineHyperplane (H : AffineSubspace K P) : Prop :=
  (H : Set P).Nonempty ∧ IsCoatom H.direction

lemma isAffineHyperplane_def (H : AffineSubspace K P) :
    IsAffineHyperplane H ↔ (H : Set P).Nonempty ∧ IsCoatom H.direction := by rfl

@[simp, grind =] theorem isAffineHyperplane_iff {H : AffineSubspace K P} :
    IsAffineHyperplane H ↔ (H : Set P).Nonempty ∧ IsCoatom H.direction := by rfl
end BundledRing
/-- Bundled affine hyperplane in an affine space `P` over a ring `K`. -/
@[expose] def AffineHyperplane (K : Type*) {V : Type*} (P : Type*) [Ring K] [AddCommGroup V]
    [Module K V] [AffineSpace V P] : Type _ := {H : AffineSubspace K P // IsAffineHyperplane H}
namespace AffineHyperplane
section RingAPI
variable {K V P : Type*} [Ring K] [AddCommGroup V] [Module K V] [AffineSpace V P]
/-- `SetLike` structure on `AffineHyperplane K P` with carrier `(H.1 : Set P)`. -/
instance instSetLike : SetLike (AffineHyperplane K P) P where
  coe H := (H.1 : Set P)
  coe_injective _ _ h := Subtype.ext (AffineSubspace.coe_injective h)
section
variable (H : AffineHyperplane K P) {H₁ H₂ : AffineHyperplane K P}
/-- Underlying `AffineSubspace K P` of a bundled `AffineHyperplane K P`. -/
@[expose] def toAffineSubspace : AffineSubspace K P := H.1

lemma toAffineSubspace_def : H.toAffineSubspace = H.1 := by rfl

@[simp, grind =] theorem coe_toAffineSubspace : (H.toAffineSubspace : Set P) = (H : Set P) := by rfl

@[simp, grind =] theorem mem_toAffineSubspace {p : P} : p ∈ H.toAffineSubspace ↔ p ∈ H := by rfl

@[ext] theorem ext (h : ∀ p, p ∈ H₁ ↔ p ∈ H₂) : H₁ = H₂ := SetLike.ext h

/-- Coercion to `AffineSubspace K P` is injective. -/
theorem toAffineSubspace_injective : Function.Injective (toAffineSubspace (K := K) (P := P)) :=
  fun _ _ h ↦ Subtype.ext h

@[simp] theorem toAffineSubspace_inj : H₁.toAffineSubspace = H₂.toAffineSubspace ↔ H₁ = H₂ :=
  toAffineSubspace_injective.eq_iff

/-- Every affine hyperplane is nonempty as a subset of `P`. -/
theorem nonempty_set : (H : Set P).Nonempty := H.2.1

@[simp] theorem toAffineSubspace_ne_bot : H.toAffineSubspace ≠ ⊥ :=
  (AffineSubspace.nonempty_iff_ne_bot H.toAffineSubspace).mp H.nonempty_set

/-- Every affine hyperplane `H` is nonempty as a coerced subtype `↥H`. -/
instance instNonempty : Nonempty ↥H := H.nonempty_set.to_subtype

/-- Direction submodule `H.direction ≤ V` of an affine hyperplane `H`. -/
abbrev direction : Submodule K V := H.1.direction

/-- The direction submodule of an affine hyperplane is a coatom in `Submodule K V`. -/
theorem isCoatom_direction : IsCoatom H.direction := H.2.2

@[simp] theorem direction_ne_top : H.direction ≠ ⊤ := H.isCoatom_direction.1

/-- Canonical affine space structure on `↥H` over `H.direction` via `AffineSubspace.toAddTorsor`. -/
instance instAddTorsor : AffineSpace H.direction ↥H :=
  @AffineSubspace.toAddTorsor K V P _ _ _ _ H.1 H.nonempty_set.to_subtype

/-- Canonical affine inclusion `↥H →ᵃ[K] P` of an affine hyperplane into its ambient space. -/
@[expose] def subtype : ↥H →ᵃ[K] P :=
  @AffineSubspace.subtype K V P _ _ _ _ H.1 H.nonempty_set.to_subtype

lemma subtype_def :
    H.subtype = @AffineSubspace.subtype K V P _ _ _ _ H.1 H.nonempty_set.to_subtype := by rfl

@[simp, grind =] theorem subtype_apply (x : ↥H) : H.subtype x = (x : P) := by rfl

@[simp] theorem coe_subtype : (H.subtype : ↥H → P) = Subtype.val := by rfl

@[simp] theorem subtype_linear : H.subtype.linear = H.direction.subtype := by rfl

theorem subtype_injective : Function.Injective H.subtype := fun _ _ h ↦ Subtype.ext h
end
/-- Two affine hyperplanes are parallel if they have the same direction submodule. -/
def Parallel (H₁ H₂ : AffineHyperplane K P) : Prop := H₁.direction = H₂.direction

lemma parallel_def (H₁ H₂ : AffineHyperplane K P) :
    H₁.Parallel H₂ ↔ H₁.direction = H₂.direction := by rfl

@[refl] theorem Parallel.refl (H : AffineHyperplane K P) : H.Parallel H := by rfl

@[symm] theorem Parallel.symm {H₁ H₂ : AffineHyperplane K P} (h : H₁.Parallel H₂) :
    H₂.Parallel H₁ := Eq.symm h

theorem Parallel.trans {H₁ H₂ H₃ : AffineHyperplane K P} (h₁₂ : H₁.Parallel H₂)
    (h₂₃ : H₂.Parallel H₃) : H₁.Parallel H₃ := Eq.trans h₁₂ h₂₃

theorem parallel_comm {H₁ H₂ : AffineHyperplane K P} : H₁.Parallel H₂ ↔ H₂.Parallel H₁ :=
  ⟨Parallel.symm, Parallel.symm⟩

/-- Parallel affine hyperplanes are either equal or have disjoint underlying point sets. -/
theorem eq_or_disjoint_of_parallel {H₁ H₂ : AffineHyperplane K P} (h : H₁.Parallel H₂) :
    H₁ = H₂ ∨ Disjoint (H₁ : Set P) (H₂ : Set P) :=
  (Classical.em (Disjoint (H₁ : Set P) (H₂ : Set P))).elim Or.inr fun hdisj ↦
    Or.inl (Subtype.ext (AffineSubspace.ext_of_direction_eq h
      (Set.not_disjoint_iff_nonempty_inter.mp hdisj)))

/-- Disjoint affine hyperplanes are necessarily parallel. -/
theorem parallel_of_disjoint {H₁ H₂ : AffineHyperplane K P}
    (hdisj : Disjoint (H₁ : Set P) (H₂ : Set P)) : H₁.Parallel H₂ := by
  rw [parallel_def]; by_contra hne
  have hnotle : ¬ H₂.direction ≤ H₁.direction := fun hle ↦
    H₁.direction_ne_top (H₂.isCoatom_direction.2 _ (lt_of_le_of_ne hle (Ne.symm hne)))
  have hsup : H₁.direction ⊔ H₂.direction = ⊤ := H₁.isCoatom_direction.2 _ (left_lt_sup.mpr hnotle)
  obtain ⟨p₁, hp₁⟩ := H₁.nonempty_set; obtain ⟨p₂, hp₂⟩ := H₂.nonempty_set
  obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ := Submodule.mem_sup.mp
    (show p₂ -ᵥ p₁ ∈ H₁.direction ⊔ H₂.direction from hsup.symm ▸ Submodule.mem_top)
  have heq : w₁ +ᵥ p₁ = (-w₂) +ᵥ p₂ := by
    rw [← vsub_vadd p₂ p₁, ← hw, vadd_vadd, add_comm w₁ w₂, neg_add_cancel_left]
  exact Set.disjoint_left.mp hdisj (AffineSubspace.vadd_mem_of_mem_direction hw₁ hp₁)
    (heq ▸ AffineSubspace.vadd_mem_of_mem_direction (H₂.direction.neg_mem hw₂) hp₂)
end RingAPI

section FieldAPI
variable {K V P : Type*} [Field K] [AddCommGroup V] [Module K V]
private lemma exists_ne_zero_apply {f : Dual K V} (hf : f ≠ 0) : ∃ v : V, f v ≠ 0 := by
  by_contra h; push Not at h; exact hf (LinearMap.ext h)

private lemma isCoatom_ker_of_ne_zero {f : Dual K V} (hf : f ≠ 0) :
    IsCoatom (LinearMap.ker f) := by
  obtain ⟨v₀, hfv₀⟩ := exists_ne_zero_apply hf
  have hsurj : Function.Surjective f := fun c ↦
    ⟨(c * (f v₀)⁻¹) • v₀, by simp [mul_assoc, inv_mul_cancel₀ hfv₀]⟩
  refine (Submodule.isCoatom_comap_iff hsurj).mpr ⟨bot_ne_top, fun I hI ↦ ?_⟩
  obtain ⟨x, hx, hx0⟩ := IsConcreteLE.exists_of_lt hI
  have hx0' : x ≠ 0 := by simpa using hx0
  exact eq_top_iff.mpr fun y _ ↦ by
    simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0'] using I.smul_mem (y * x⁻¹) hx

private lemma ker_eq_ker_iff_exists_unit_smul {f₁ f₂ : Dual K V} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    LinearMap.ker f₁ = LinearMap.ker f₂ ↔ ∃ u : Kˣ, f₁ = (u : K) • f₂ := by
  refine ⟨fun hker ↦ ?_, fun ⟨u, hu⟩ ↦ by subst hu; ext x; simp [LinearMap.mem_ker, u.ne_zero]⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne_zero_apply hf₂
  have hv₁ : f₁ v₀ ≠ 0 := fun h0 ↦ hv₀ (LinearMap.mem_ker.mp (hker ▸ LinearMap.mem_ker.mpr h0))
  refine ⟨Units.mk0 (f₁ v₀ * (f₂ v₀)⁻¹) (mul_ne_zero hv₁ (inv_ne_zero hv₀)),
    LinearMap.ext fun x ↦ ?_⟩
  have hy : x - (f₂ x * (f₂ v₀)⁻¹) • v₀ ∈ LinearMap.ker f₂ := by
    simp [LinearMap.mem_ker, mul_assoc, inv_mul_cancel₀ hv₀]
  have hy₁ := LinearMap.mem_ker.mp (hker.symm ▸ hy)
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hy₁
  simp only [Units.val_mk0, LinearMap.smul_apply, smul_eq_mul, hy₁]; ring

private lemma exists_dual_ker_eq_of_isCoatom {W : Submodule K V} (hW : IsCoatom W) :
    ∃ f : Dual K V, f ≠ 0 ∧ LinearMap.ker f = W := by
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : V, v₁ ∉ W := by
    by_contra h; push Not at h; exact hW.1 (eq_top_iff.mpr fun x _ ↦ h x)
  have hv₁0 : v₁ ≠ 0 := fun h0 ↦ hv₁ (h0 ▸ W.zero_mem)
  have hcompl := Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hW hv₁
  let g : K →ₗ[K] V := LinearMap.toSpanSingleton K V v₁
  have hg_inj : Function.Injective g := fun a b hab ↦ sub_eq_zero.mp
    ((smul_eq_zero.mp (by simpa [g, sub_smul] using sub_eq_zero.mpr hab)).resolve_right hv₁0)
  let eSpan : K ≃ₗ[K] ↥(K ∙ v₁) := (LinearEquiv.ofInjective g hg_inj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range K V v₁).symm)
  let f : Dual K V :=
    ((Submodule.quotientEquivOfIsCompl W (K ∙ v₁) hcompl).trans eSpan.symm).toLinearMap.comp W.mkQ
  have hker : LinearMap.ker f = W := by ext x; simp [f]
  exact ⟨f, fun h0 ↦ hW.1 (by rw [← hker, h0, LinearMap.ker_zero]), hker⟩

/-- Affine hyperplane `{x : V | f x = c}` cut out by nonzero `f : Dual K V` and `c : K`. -/
def mkOfDual {f : Dual K V} (hf : f ≠ 0) (c : K) : AffineHyperplane K V :=
  let S : AffineSubspace K V :=
    { carrier := {x : V | f x = c}
      smul_vsub_vadd_mem' r p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
        change f (r • (p₁ - p₂) + p₃) = c
        rw [map_add, map_smul, map_sub, hp₁, hp₂, hp₃, sub_self, smul_zero, zero_add] }
  have hne : (S : Set V).Nonempty := let ⟨v₀, hv₀⟩ := exists_ne_zero_apply hf
    ⟨(c * (f v₀)⁻¹) • v₀, by change f _ = c; simp [mul_assoc, inv_mul_cancel₀ hv₀]⟩
  have hdir : S.direction = LinearMap.ker f := by
    obtain ⟨x₀, hx₀⟩ := hne; ext v; rw [← S.vadd_mem_iff_mem_direction v hx₀]
    change f (v + x₀) = c ↔ f v = 0; have hx₀' : f x₀ = c := hx₀; rw [map_add, hx₀', add_eq_right]
  ⟨S, hne, hdir ▸ isCoatom_ker_of_ne_zero hf⟩
section
variable {f f₁ f₂ : Dual K V} (hf : f ≠ 0) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (c c₁ c₂ : K)
@[simp, grind =] theorem mem_mkOfDual_iff {x : V} : x ∈ mkOfDual hf c ↔ f x = c := by rfl

@[simp] theorem coe_mkOfDual : (mkOfDual hf c : Set V) = {x : V | f x = c} := by rfl

@[simp] theorem direction_mkOfDual : (mkOfDual hf c).direction = LinearMap.ker f := by
  obtain ⟨x₀, hx₀⟩ := (mkOfDual hf c).nonempty_set; ext v
  rw [← (mkOfDual hf c).1.vadd_mem_iff_mem_direction v hx₀]; change f (v + x₀) = c ↔ v ∈ _
  have hx₀' : f x₀ = c := hx₀; rw [map_add, hx₀', add_eq_right, LinearMap.mem_ker]

/-- Two dual-functional hyperplanes are equal iff they differ by a common scalar unit `u : Kˣ`. -/
theorem mkOfDual_eq_mkOfDual_iff :
    mkOfDual hf₁ c₁ = mkOfDual hf₂ c₂ ↔ ∃ u : Kˣ, f₁ = (u : K) • f₂ ∧ c₁ = (u : K) * c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu, hc⟩ ↦ by
    subst hu hc; ext x; simp [mem_mkOfDual_iff, smul_eq_mul, mul_eq_mul_left_iff, u.ne_zero]⟩
  obtain ⟨u, hu⟩ := (ker_eq_ker_iff_exists_unit_smul hf₁ hf₂).mp (by
    rw [← direction_mkOfDual hf₁ c₁, ← direction_mkOfDual hf₂ c₂, h])
  obtain ⟨x₀, hx₀⟩ := (mkOfDual hf₂ c₂).nonempty_set; have hx₁ : x₀ ∈ mkOfDual hf₁ c₁ := h ▸ hx₀
  rw [SetLike.mem_coe, mem_mkOfDual_iff] at hx₀
  rw [mem_mkOfDual_iff, hu, LinearMap.smul_apply, smul_eq_mul, hx₀] at hx₁; exact ⟨u, hu, hx₁.symm⟩

/-- Two dual-functional hyperplanes are parallel iff their forms differ by a scalar unit. -/
theorem parallel_mkOfDual_iff :
    (mkOfDual hf₁ c₁).Parallel (mkOfDual hf₂ c₂) ↔ ∃ u : Kˣ, f₁ = (u : K) • f₂ := by
  rw [parallel_def, direction_mkOfDual, direction_mkOfDual]
  exact ker_eq_ker_iff_exists_unit_smul hf₁ hf₂
end
/-- In a finite-dimensional space `V`, `finrank K H.direction + 1 = finrank K V`. -/
theorem finrank_direction_add_one [Module.Finite K V] [AffineSpace V P]
    (H : AffineHyperplane K P) : finrank K H.direction + 1 = finrank K V := by
  obtain ⟨f, hf, hker⟩ := exists_dual_ker_eq_of_isCoatom H.isCoatom_direction
  have hquot : finrank K (V ⧸ H.direction) = 1 := by
    rw [← hker, ← hyperplane_mk hf]; exact finrank_quotient_hyperplane (Projectivization.mk K f hf)
  have := Submodule.finrank_quotient_add_finrank H.direction; omega
end FieldAPI
end AffineHyperplane

/-- Every `H : AffineHyperplane K V` over a field `K` has the form `AffineHyperplane.mkOfDual`. -/
theorem exists_dual_eq_of_affineHyperplane {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (H : AffineHyperplane K V) :
    ∃ (f : Dual K V) (hf : f ≠ 0) (c : K), H = AffineHyperplane.mkOfDual hf c := by
  obtain ⟨p₀, hp₀⟩ := H.nonempty_set
  obtain ⟨f, hf, hker⟩ := AffineHyperplane.exists_dual_ker_eq_of_isCoatom H.isCoatom_direction
  refine ⟨f, hf, f p₀, AffineHyperplane.ext fun x ↦ ?_⟩
  change x ∈ H.1 ↔ x ∈ AffineHyperplane.mkOfDual hf (f p₀)
  rw [← H.1.vsub_right_mem_direction_iff_mem hp₀ x, AffineHyperplane.mem_mkOfDual_iff]
  change x -ᵥ p₀ ∈ H.direction ↔ f x = f p₀
  rw [← hker, LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero]

/-! ### 2. Affine equivalence transport and intrinsic restriction -/

namespace AffineHyperplane
section Transport
variable {K V₁ P₁ V₂ P₂ V₃ P₃ : Type*} [Ring K]
  [AddCommGroup V₁] [Module K V₁] [AffineSpace V₁ P₁]
  [AddCommGroup V₂] [Module K V₂] [AffineSpace V₂ P₂]
  [AddCommGroup V₃] [Module K V₃] [AffineSpace V₃ P₃]
/-- Pushforward equivalence of bundled affine hyperplanes along `e : P₁ ≃ᵃ[K] P₂`. -/
def map (e : P₁ ≃ᵃ[K] P₂) : AffineHyperplane K P₁ ≃ AffineHyperplane K P₂ where
  toFun H := ⟨H.toAffineSubspace.map e.toAffineMap, H.nonempty_set.image e, by
    rw [AffineSubspace.map_direction]
    exact Submodule.isCoatom_map_of_ker_le e.linear.surjective (by simp [LinearEquiv.ker])
      H.isCoatom_direction⟩
  invFun H := ⟨H.toAffineSubspace.map e.symm.toAffineMap, H.nonempty_set.image e.symm, by
    rw [AffineSubspace.map_direction]
    exact Submodule.isCoatom_map_of_ker_le e.symm.linear.surjective (by simp [LinearEquiv.ker])
      H.isCoatom_direction⟩
  left_inv H := ext fun p ↦ by
    change p ∈ e.symm '' (e '' (H : Set P₁)) ↔ p ∈ H
    exact ⟨fun ⟨_, ⟨r, hr, hrq⟩, hqp⟩ ↦ by rwa [← hqp, ← hrq, e.symm_apply_apply],
      fun hp ↦ ⟨e p, ⟨p, hp, rfl⟩, e.symm_apply_apply p⟩⟩
  right_inv H := ext fun q ↦ by
    change q ∈ e '' (e.symm '' (H : Set P₂)) ↔ q ∈ H
    exact ⟨fun ⟨_, ⟨r, hr, hrp⟩, hpq⟩ ↦ by rwa [← hpq, ← hrp, e.apply_symm_apply],
      fun hq ↦ ⟨e.symm q, ⟨q, hq, rfl⟩, e.apply_symm_apply q⟩⟩

@[simp, grind =] theorem mem_map_iff (e : P₁ ≃ᵃ[K] P₂) {H : AffineHyperplane K P₁} {q : P₂} :
    q ∈ H.map e ↔ e.symm q ∈ H :=
  ⟨fun ⟨_, hp, hpq⟩ ↦ by simpa [← hpq] using hp, fun h ↦ ⟨e.symm q, h, e.apply_symm_apply q⟩⟩

@[simp] theorem coe_map (e : P₁ ≃ᵃ[K] P₂) (H : AffineHyperplane K P₁) :
    (H.map e : Set P₂) = e '' (H : Set P₁) := by rfl

theorem direction_map (e : P₁ ≃ᵃ[K] P₂) (H : AffineHyperplane K P₁) :
    (H.map e).direction = H.direction.map e.linear.toLinearMap :=
  AffineSubspace.map_direction e.toAffineMap H.toAffineSubspace

@[simp] theorem map_refl : map (AffineEquiv.refl K P₁) = Equiv.refl (AffineHyperplane K P₁) := by
  ext H p; simp

theorem map_trans (e₁ : P₁ ≃ᵃ[K] P₂) (e₂ : P₂ ≃ᵃ[K] P₃) :
    map (e₁.trans e₂) = (map e₁).trans (map e₂) := by
  ext H r; simp only [Equiv.trans_apply, mem_map_iff]; rfl

@[simp] theorem map_symm (e : P₁ ≃ᵃ[K] P₂) : (map e).symm = map e.symm := by rfl

@[simp] theorem parallel_map_iff (e : P₁ ≃ᵃ[K] P₂) {H₁ H₂ : AffineHyperplane K P₁} :
    (H₁.map e).Parallel (H₂.map e) ↔ H₁.Parallel H₂ := by
  rw [parallel_def, parallel_def, direction_map, direction_map]
  exact (Submodule.map_injective_of_injective e.linear.injective).eq_iff
end Transport

end AffineHyperplane

section MapAffine
variable {K V₁ P₁ V₂ P₂ V₃ P₃ : Type*} [Ring K]
  [AddCommGroup V₁] [Module K V₁] [AffineSpace V₁ P₁]
  [AddCommGroup V₂] [Module K V₂] [AffineSpace V₂ P₂]
  [AddCommGroup V₃] [Module K V₃] [AffineSpace V₃ P₃]
/-- Pushforward of a finite affine arrangement along an affine equivalence `e : P₁ ≃ᵃ[K] P₂`. -/
def mapAffine (e : P₁ ≃ᵃ[K] P₂) (A : Finset (AffineHyperplane K P₁)) :
    Finset (AffineHyperplane K P₂) := A.map (AffineHyperplane.map e).toEmbedding

lemma mapAffine_def (e : P₁ ≃ᵃ[K] P₂) (A : Finset (AffineHyperplane K P₁)) :
    mapAffine e A = A.map (AffineHyperplane.map e).toEmbedding := by rfl

@[simp, grind =] theorem mem_mapAffine_iff (e : P₁ ≃ᵃ[K] P₂)
    {A : Finset (AffineHyperplane K P₁)} {H' : AffineHyperplane K P₂} :
    H' ∈ mapAffine e A ↔ H'.map e.symm ∈ A := by
  simp [mapAffine_def, ← AffineHyperplane.map_symm]

theorem mem_mapAffine_iff_exists (e : P₁ ≃ᵃ[K] P₂) {A : Finset (AffineHyperplane K P₁)}
    {H' : AffineHyperplane K P₂} : H' ∈ mapAffine e A ↔ ∃ H ∈ A, H.map e = H' := by
  rw [mapAffine_def, Finset.mem_map]; rfl
section
variable (e : P₁ ≃ᵃ[K] P₂) (A : Finset (AffineHyperplane K P₁))
@[simp, grind =] theorem card_mapAffine : (mapAffine e A).card = A.card := Finset.card_map _

@[simp, grind =] theorem mapAffine_empty :
    mapAffine e (∅ : Finset (AffineHyperplane K P₁)) = ∅ := by simp [mapAffine_def]

@[simp, grind =] theorem mapAffine_insert [DecidableEq (AffineHyperplane K P₁)]
    [DecidableEq (AffineHyperplane K P₂)] (H : AffineHyperplane K P₁) :
    mapAffine e (insert H A) = insert (H.map e) (mapAffine e A) := by ext H'; simp [mapAffine_def]

@[simp, grind =] theorem mapAffine_erase [DecidableEq (AffineHyperplane K P₁)]
    [DecidableEq (AffineHyperplane K P₂)] (H : AffineHyperplane K P₁) :
    mapAffine e (A.erase H) = (mapAffine e A).erase (H.map e) := by
  ext H'; simp only [Finset.mem_erase, mem_mapAffine_iff, ← AffineHyperplane.map_symm, ne_eq,
    Equiv.symm_apply_eq]

@[simp, grind =] theorem mapAffine_refl : mapAffine (AffineEquiv.refl K P₁) A = A := by ext H; simp

theorem mapAffine_trans (e₁ : P₁ ≃ᵃ[K] P₂) (e₂ : P₂ ≃ᵃ[K] P₃) :
    mapAffine (e₁.trans e₂) A = mapAffine e₂ (mapAffine e₁ A) := by
  rw [mapAffine_def, mapAffine_def, mapAffine_def, Finset.map_map]; congr 1
  ext H; simp [AffineHyperplane.map_trans]

@[simp, grind =] theorem mapAffine_symm_mapAffine : mapAffine e.symm (mapAffine e A) = A := by
  ext H; simp [← AffineHyperplane.map_symm]
end
end MapAffine

section Restriction
variable {K V P W Q : Type*} [Field K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [AddCommGroup W] [Module K W] [AffineSpace W Q]
/-- Intrinsic restriction of an affine hyperplane `H ≠ H₀` meeting `H₀` to an affine hyperplane
of the affine subspace `↥H₀`. -/
def restrictHyperplane {H₀ H : AffineHyperplane K P} (hne : H ≠ H₀)
    (hinter : ((H₀ : Set P) ∩ (H : Set P)).Nonempty) : AffineHyperplane K ↥H₀ :=
  ⟨H.toAffineSubspace.comap H₀.subtype,
    let ⟨p, hp₀, hp⟩ := hinter; ⟨⟨p, hp₀⟩, AffineSubspace.mem_comap.mpr hp⟩, by
      have hne_bot : H.toAffineSubspace.comap H₀.subtype ≠ ⊥ := by
        obtain ⟨p, hp₀, hp⟩ := hinter
        exact (AffineSubspace.nonempty_iff_ne_bot _).mp ⟨⟨p, hp₀⟩, AffineSubspace.mem_comap.mpr hp⟩
      rw [AffineSubspace.direction_comap hne_bot, AffineHyperplane.subtype_linear]
      rcases Submodule.isCoatom_comap_or_eq_top H₀.direction.subtype H.isCoatom_direction with
        hco | htop
      · exact hco
      · exfalso
        have hle : H₀.direction ≤ H.direction := fun v hv ↦ by
          have hv_top : (⟨v, hv⟩ : ↥H₀.direction) ∈ (⊤ : Submodule K ↥H₀.direction) :=
            Submodule.mem_top
          rwa [← htop, Submodule.mem_comap, Submodule.coe_subtype] at hv_top
        have hdir : H₀.direction = H.direction := by
          by_contra hdir_ne
          exact H.direction_ne_top (H₀.isCoatom_direction.2 _ (lt_of_le_of_ne hle hdir_ne))
        exact hne (Subtype.ext (AffineSubspace.ext_of_direction_eq hdir.symm
          (let ⟨p, hp₀, hp⟩ := hinter; ⟨p, hp, hp₀⟩)))⟩
section
variable {H₀ H : AffineHyperplane K P} (hne : H ≠ H₀)
  (hinter : ((H₀ : Set P) ∩ (H : Set P)).Nonempty)
@[simp, grind =] theorem mem_restrictHyperplane_iff {x : ↥H₀} :
    x ∈ restrictHyperplane hne hinter ↔ (x : P) ∈ H := by rfl

@[simp] theorem coe_restrictHyperplane :
    (restrictHyperplane hne hinter : Set ↥H₀) = Subtype.val ⁻¹' (H : Set P) := by rfl

theorem direction_restrictHyperplane :
    (restrictHyperplane hne hinter).direction = H.direction.comap H₀.direction.subtype := by
  change (H.toAffineSubspace.comap H₀.subtype).direction = _
  rw [AffineSubspace.direction_comap (restrictHyperplane hne hinter).toAffineSubspace_ne_bot,
    AffineHyperplane.subtype_linear]; rfl
end
/-- Intrinsic restriction `A^{H₀}` of `A` to `H₀` over all `H ∈ A \ {H₀}` meeting `H₀`. -/
noncomputable def restrictAffine (A : Finset (AffineHyperplane K P))
    (H₀ : AffineHyperplane K P) : Finset (AffineHyperplane K ↥H₀) := by
  classical
  exact (A.filter fun H ↦ H ≠ H₀ ∧ ((H₀ : Set P) ∩ (H : Set P)).Nonempty).attach.image
    fun x ↦ restrictHyperplane (Finset.mem_filter.mp x.2).2.1 (Finset.mem_filter.mp x.2).2.2

@[simp, grind =] theorem mem_restrictAffine_iff {A : Finset (AffineHyperplane K P)}
    {H₀ : AffineHyperplane K P} {K' : AffineHyperplane K ↥H₀} :
    K' ∈ restrictAffine A H₀ ↔ ∃ H ∈ A, ∃ (hne : H ≠ H₀)
      (hinter : ((H₀ : Set P) ∩ (H : Set P)).Nonempty), restrictHyperplane hne hinter = K' := by
  classical
  simp only [restrictAffine, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter]
  exact ⟨fun ⟨H, ⟨hA, hne, hinter⟩, hEq⟩ ↦ ⟨H, hA, hne, hinter, hEq⟩,
    fun ⟨H, hA, hne, hinter, hEq⟩ ↦ ⟨H, ⟨hA, hne, hinter⟩, hEq⟩⟩

@[simp] theorem restrictAffine_empty (H₀ : AffineHyperplane K P) :
    restrictAffine (∅ : Finset (AffineHyperplane K P)) H₀ = ∅ := by ext K'; simp

/-- Transported restriction of `A` to `H₀` along an affine equivalence `e : ↥H₀ ≃ᵃ[K] Q`. -/
noncomputable def restrictAlong (A : Finset (AffineHyperplane K P))
    (H₀ : AffineHyperplane K P) (e : ↥H₀ ≃ᵃ[K] Q) : Finset (AffineHyperplane K Q) :=
  mapAffine e (restrictAffine A H₀)

lemma restrictAlong_def (A : Finset (AffineHyperplane K P)) (H₀ : AffineHyperplane K P)
    (e : ↥H₀ ≃ᵃ[K] Q) : restrictAlong A H₀ e = mapAffine e (restrictAffine A H₀) := by rfl

@[simp, grind =] theorem mem_restrictAlong_iff {A : Finset (AffineHyperplane K P)}
    {H₀ : AffineHyperplane K P} {e : ↥H₀ ≃ᵃ[K] Q} {K' : AffineHyperplane K Q} :
    K' ∈ restrictAlong A H₀ e ↔ K'.map e.symm ∈ restrictAffine A H₀ := mem_mapAffine_iff e

/-- Affine equivalence `↥H₀ ≃ᵃ[K] ↥(H₀.map e)` induced on hyperplane subtypes by `e : P ≃ᵃ[K] Q`. -/
def mapSubtypeEquiv (e : P ≃ᵃ[K] Q) (H₀ : AffineHyperplane K P) : ↥H₀ ≃ᵃ[K] ↥(H₀.map e) where
  toFun x := ⟨e x.1, (AffineHyperplane.mem_map_iff e).mpr (by rw [e.symm_apply_apply]; exact x.2)⟩
  invFun y := ⟨e.symm y.1, (AffineHyperplane.mem_map_iff e).mp y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  linear :=
    { toFun := fun v ↦ ⟨e.linear v.1, AffineHyperplane.direction_map e H₀ ▸
        Submodule.mem_map_of_mem v.2⟩
      invFun := fun w ↦ ⟨e.linear.symm w.1, by
        let w₀ : W := w.1; have hw : w₀ ∈ (H₀.map e).direction := w.2
        rw [AffineHyperplane.direction_map] at hw
        exact (Submodule.mem_map_equiv H₀.direction).mp hw⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e.linear _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul e.linear c _)
      left_inv := fun v ↦ Subtype.ext (e.linear.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.linear.apply_symm_apply w.1) }
  map_vadd' p v := by ext; exact e.map_vadd p.1 v.1
section
variable (e : P ≃ᵃ[K] Q) (H₀ : AffineHyperplane K P)
@[simp, grind =] theorem mapSubtypeEquiv_apply (x : ↥H₀) :
    ((mapSubtypeEquiv e H₀ x : ↥(H₀.map e)) : Q) = e x.1 := by rfl

@[simp, grind =] theorem mapSubtypeEquiv_symm_apply (y : ↥(H₀.map e)) :
    (((mapSubtypeEquiv e H₀).symm y : ↥H₀) : P) = e.symm y.1 := by rfl

/-- Intrinsic affine restriction commutes with affine equivalence pushforward `mapAffine`. -/
theorem restrictAffine_mapAffine (A : Finset (AffineHyperplane K P)) :
    restrictAffine (mapAffine e A) (H₀.map e) =
      mapAffine (mapSubtypeEquiv e H₀) (restrictAffine A H₀) := by
  ext K'; rw [mem_restrictAffine_iff, mem_mapAffine_iff_exists]; constructor
  · rintro ⟨J', hJ', hne', hinter', rfl⟩
    obtain ⟨J, hJ, rfl⟩ := (mem_mapAffine_iff_exists e).mp hJ'
    have hne : J ≠ H₀ := fun h ↦ hne' (h ▸ rfl); let ⟨q, hq₀, hqJ⟩ := hinter'
    have hinter : ((H₀ : Set P) ∩ (J : Set P)).Nonempty :=
      ⟨e.symm q, (AffineHyperplane.mem_map_iff e).mp hq₀, (AffineHyperplane.mem_map_iff e).mp hqJ⟩
    exact ⟨restrictHyperplane hne hinter, mem_restrictAffine_iff.mpr ⟨J, hJ, hne, hinter, rfl⟩,
      AffineHyperplane.ext fun y ↦ (AffineHyperplane.mem_map_iff (mapSubtypeEquiv e H₀)).trans
        (AffineHyperplane.mem_map_iff e).symm⟩
  · rintro ⟨K₀, hK₀, rfl⟩; obtain ⟨J, hJ, hne, hinter, rfl⟩ := mem_restrictAffine_iff.mp hK₀
    let ⟨p, hp₀, hpJ⟩ := hinter
    have hne' : J.map e ≠ H₀.map e := (AffineHyperplane.map e).injective.ne hne
    have hinter' : (((H₀.map e : AffineHyperplane K Q) : Set Q) ∩ (J.map e : Set Q)).Nonempty :=
      ⟨e p, ⟨p, hp₀, rfl⟩, ⟨p, hpJ, rfl⟩⟩
    exact ⟨J.map e, (mem_mapAffine_iff_exists e).mpr ⟨J, hJ, rfl⟩, hne', hinter',
      (AffineHyperplane.ext fun y ↦ (AffineHyperplane.mem_map_iff (mapSubtypeEquiv e H₀)).trans
        (AffineHyperplane.mem_map_iff e).symm).symm⟩
end
end Restriction

/-! ### 3. Set-based intersection poset, `charPolySet`, and deletion–restriction -/

section SetAffinePoset
variable {K V P W Q : Type*} [Field K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [AddCommGroup W] [Module K W] [AffineSpace W Q]
/-- The finite set of all nonempty intersections `⋂ H ∈ S, (H : Set P)` for `S ⊆ A`. -/
noncomputable def setAffineFlatFinset (A : Finset (AffineHyperplane K P)) : Finset (Set P) := by
  classical
  exact (A.powerset.image fun S : Finset (AffineHyperplane K P) ↦
    ⋂ H ∈ S, (H : Set P)).filter Set.Nonempty

lemma setAffineFlatFinset_def (A : Finset (AffineHyperplane K P)) [DecidableEq (Set P)]
    [DecidablePred (Set.Nonempty : Set P → Prop)] :
    setAffineFlatFinset A = (A.powerset.image fun S : Finset (AffineHyperplane K P) ↦
      ⋂ H ∈ S, (H : Set P)).filter Set.Nonempty := by
  classical
  ext X; simp [setAffineFlatFinset]

@[simp, grind =] theorem mem_setAffineFlatFinset_iff {A : Finset (AffineHyperplane K P)}
    {X : Set P} :
    X ∈ setAffineFlatFinset A ↔ X.Nonempty ∧ ∃ S ⊆ A, (⋂ H ∈ S, (H : Set P)) = X := by
  classical
  simp only [setAffineFlatFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
  exact ⟨fun ⟨⟨S, hS, hX⟩, hne⟩ ↦ ⟨hne, S, hS, hX⟩, fun ⟨hne, S, hS, hX⟩ ↦ ⟨⟨S, hS, hX⟩, hne⟩⟩

theorem univ_mem_setAffineFlatFinset (A : Finset (AffineHyperplane K P)) :
    (Set.univ : Set P) ∈ setAffineFlatFinset A :=
  mem_setAffineFlatFinset_iff.mpr ⟨Set.univ_nonempty, ∅, Finset.empty_subset A, by simp⟩

/-- Set-based affine intersection poset `L(A)` ordered by reverse inclusion. -/
@[expose] def SetAffineFlat (A : Finset (AffineHyperplane K P)) : Type _ :=
  {X : (Set P)ᵒᵈ // OrderDual.ofDual X ∈ setAffineFlatFinset A}
section
variable {A : Finset (AffineHyperplane K P)}
/-- Underlying point set `X.set ⊆ P` of an affine flat `X : SetAffineFlat A`. -/
@[expose] def SetAffineFlat.set (X : SetAffineFlat A) : Set P := OrderDual.ofDual X.1

lemma SetAffineFlat.set_def (X : SetAffineFlat A) : X.set = OrderDual.ofDual X.1 := by rfl

@[ext] theorem SetAffineFlat.ext {X Y : SetAffineFlat A} (h : X.set = Y.set) : X = Y :=
  Subtype.ext (OrderDual.ofDual_inj.mp h)

theorem SetAffineFlat.set_nonempty (X : SetAffineFlat A) : X.set.Nonempty :=
  (mem_setAffineFlatFinset_iff.mp X.2).1
end
section
variable (A : Finset (AffineHyperplane K P))
theorem SetAffineFlat.set_injective : Function.Injective (SetAffineFlat.set (A := A)) :=
  fun _ _ h ↦ SetAffineFlat.ext h

/-- Finite type instance on `SetAffineFlat A`. -/
noncomputable instance instFintypeSetAffineFlat : Fintype (SetAffineFlat A) :=
  Fintype.ofEquiv {X : Set P // X ∈ setAffineFlatFinset A}
    { toFun := fun X ↦ ⟨OrderDual.toDual X.1, X.2⟩, invFun := fun X ↦ ⟨OrderDual.ofDual X.1, X.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Reverse-inclusion partial order on `SetAffineFlat A`. -/
instance instPartialOrderSetAffineFlat : PartialOrder (SetAffineFlat A) := Subtype.partialOrder _

/-- Bottom element of `SetAffineFlat A`, given by the ambient space `Set.univ`. -/
instance instOrderBotSetAffineFlat : OrderBot (SetAffineFlat A) where
  bot := ⟨OrderDual.toDual Set.univ, univ_mem_setAffineFlatFinset A⟩
  bot_le _ := Set.subset_univ _

@[simp, grind =] theorem SetAffineFlat.set_bot : (⊥ : SetAffineFlat A).set = Set.univ := by rfl

/-- Locally finite order structure on `SetAffineFlat A`. -/
noncomputable instance instLocallyFiniteOrderSetAffineFlat :
    LocallyFiniteOrder (SetAffineFlat A) := by
  classical
  exact Fintype.toLocallyFiniteOrder

/-- Integer-valued Möbius function on `SetAffineFlat A`. -/
noncomputable def setAffineMobius (X Y : SetAffineFlat A) : ℤ := by
  classical
  exact (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (SetAffineFlat A)) X Y

lemma setAffineMobius_def [DecidableEq (SetAffineFlat A)] (X Y : SetAffineFlat A) :
    setAffineMobius A X Y = (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (SetAffineFlat A)) X Y :=
  mu_congr_decEq' _ _ X Y

@[simp] theorem setAffineMobius_self (X : SetAffineFlat A) : setAffineMobius A X X = 1 := by
  classical
  rw [setAffineMobius_def]; exact IncidenceAlgebra.mu_self X
end
@[simp, grind =] theorem SetAffineFlat.le_iff {A : Finset (AffineHyperplane K P)}
    {X Y : SetAffineFlat A} : X ≤ Y ↔ Y.set ⊆ X.set := by rfl

@[simp, grind =] theorem SetAffineFlat.lt_iff {A : Finset (AffineHyperplane K P)}
    {X Y : SetAffineFlat A} : X < Y ↔ Y.set ⊂ X.set := by rfl

theorem setAffineMobius_of_not_le {A : Finset (AffineHyperplane K P)}
    {X Y : SetAffineFlat A} (h : ¬ X ≤ Y) : setAffineMobius A X Y = 0 := by
  classical
  rw [setAffineMobius_def]
  exact IncidenceAlgebra.apply_eq_zero_of_not_le
    (f := (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (SetAffineFlat A))) h

/-- Affine dimension `finrank K (vectorSpan K X.set)` of `X : SetAffineFlat A`. -/
noncomputable def setAffineFlatDim
    {A : Finset (AffineHyperplane K P)} (X : SetAffineFlat A) : ℕ := finrank K (vectorSpan K X.set)

lemma setAffineFlatDim_def {A : Finset (AffineHyperplane K P)}
    (X : SetAffineFlat A) : setAffineFlatDim X = finrank K (vectorSpan K X.set) := by rfl

/-- Characteristic polynomial `χ(A, t) = ∑_{X ∈ L(A)} μ(⊥, X) t^{dim X}` of `A`. -/
noncomputable def charPolySet
    (A : Finset (AffineHyperplane K P)) : Polynomial ℤ :=
  ∑ X : SetAffineFlat A, C (setAffineMobius A ⊥ X) * Polynomial.X ^ (setAffineFlatDim X)

lemma charPolySet_def (A : Finset (AffineHyperplane K P)) :
    charPolySet A =
      ∑ X : SetAffineFlat A, C (setAffineMobius A ⊥ X) * Polynomial.X ^ (setAffineFlatDim X) := by
  rfl

private lemma image_mem_setAffineFlatFinset (e : P ≃ᵃ[K] Q)
    {A : Finset (AffineHyperplane K P)} {X : Set P} (hX : X ∈ setAffineFlatFinset A) :
    e '' X ∈ setAffineFlatFinset (mapAffine e A) := by
  obtain ⟨hne, S, hSA, rfl⟩ := mem_setAffineFlatFinset_iff.mp hX
  refine mem_setAffineFlatFinset_iff.mpr ⟨hne.image e, mapAffine e S, fun H' hH' ↦
    let ⟨H, hH, hEq⟩ := (mem_mapAffine_iff_exists e).mp hH'
    (mem_mapAffine_iff_exists e).mpr ⟨H, hSA hH, hEq⟩, ?_⟩
  ext q; rw [Set.mem_iInter₂, Set.mem_image]
  refine ⟨fun h ↦ ⟨e.symm q, Set.mem_iInter₂.mpr fun H hH ↦
    (AffineHyperplane.mem_map_iff e).mp
      (h (H.map e) ((mem_mapAffine_iff_exists e).mpr ⟨H, hH, rfl⟩)), e.apply_symm_apply q⟩,
    fun ⟨p, hp, hpq⟩ H' hH' ↦ ?_⟩
  subst hpq; obtain ⟨H, hH, rfl⟩ := (mem_mapAffine_iff_exists e).mp hH'
  exact ⟨p, Set.mem_iInter₂.mp hp H hH, rfl⟩

/-- Order isomorphism `SetAffineFlat A ≃o SetAffineFlat (mapAffine e A)` induced by `e`. -/
def setAffineFlatOrderIsoMapAffine (e : P ≃ᵃ[K] Q) (A : Finset (AffineHyperplane K P)) :
    SetAffineFlat A ≃o SetAffineFlat (mapAffine e A) where
  toFun X := ⟨OrderDual.toDual (e '' X.set), image_mem_setAffineFlatFinset e X.2⟩
  invFun Y := ⟨OrderDual.toDual (e.symm '' Y.set), by
    have h := image_mem_setAffineFlatFinset e.symm Y.2; rwa [mapAffine_symm_mapAffine] at h⟩
  left_inv X := SetAffineFlat.ext (by
    ext p; change p ∈ e.symm '' (e '' X.set) ↔ p ∈ X.set
    exact ⟨fun ⟨_, ⟨r, hr, hrq⟩, hqp⟩ ↦ by rwa [← hqp, ← hrq, e.symm_apply_apply],
      fun hp ↦ ⟨e p, ⟨p, hp, rfl⟩, e.symm_apply_apply p⟩⟩)
  right_inv Y := SetAffineFlat.ext (by
    ext q; change q ∈ e '' (e.symm '' Y.set) ↔ q ∈ Y.set
    exact ⟨fun ⟨_, ⟨r, hr, hrp⟩, hpq⟩ ↦ by rwa [← hpq, ← hrp, e.apply_symm_apply],
      fun hq ↦ ⟨e.symm q, ⟨q, hq, rfl⟩, e.apply_symm_apply q⟩⟩)
  map_rel_iff' := fun {X₁ X₂} ↦ Set.image_subset_image_iff e.injective
section
variable (e : P ≃ᵃ[K] Q) (A : Finset (AffineHyperplane K P))
@[simp, grind =] theorem set_setAffineFlatOrderIsoMapAffine (X : SetAffineFlat A) :
    (setAffineFlatOrderIsoMapAffine e A X).set = e '' X.set := by rfl

@[simp, grind =] theorem set_setAffineFlatOrderIsoMapAffine_symm
    (Y : SetAffineFlat (mapAffine e A)) :
    ((setAffineFlatOrderIsoMapAffine e A).symm Y).set = e.symm '' Y.set := by rfl

/-- The characteristic polynomial `charPolySet` is invariant under affine equivalences. -/
@[simp] theorem charPolySet_mapAffine :
    charPolySet (mapAffine e A) = charPolySet A := by
  rw [charPolySet_def, charPolySet_def]
  refine (Fintype.sum_equiv (setAffineFlatOrderIsoMapAffine e A).toEquiv _ _ fun X ↦ ?_).symm
  have hbot : setAffineFlatOrderIsoMapAffine e A ⊥ = ⊥ :=
    SetAffineFlat.ext (Set.image_univ_of_surjective e.surjective)
  have hmu : setAffineMobius (mapAffine e A) ⊥ (setAffineFlatOrderIsoMapAffine e A X) =
      setAffineMobius A ⊥ X := by
    classical
    rw [← hbot, setAffineMobius_def, setAffineMobius_def]
    exact mu_congr_orderIso' (setAffineFlatOrderIsoMapAffine e A) ⊥ X
  have hvspan : vectorSpan K (e '' X.set) = (vectorSpan K X.set).map e.linear.toLinearMap := by
    simpa using (AffineMap.map_vectorSpan e.toAffineMap (s := X.set)).symm
  have hdim : setAffineFlatDim (setAffineFlatOrderIsoMapAffine e A X) = setAffineFlatDim X := by
    rw [setAffineFlatDim_def, setAffineFlatDim_def, set_setAffineFlatOrderIsoMapAffine, hvspan]
    exact (e.linear.submoduleMap (vectorSpan K X.set)).finrank_eq.symm
  change C (setAffineMobius A ⊥ X) * Polynomial.X ^ setAffineFlatDim X =
    C (setAffineMobius (mapAffine e A) ⊥ (setAffineFlatOrderIsoMapAffine e A X)) *
      Polynomial.X ^ setAffineFlatDim (setAffineFlatOrderIsoMapAffine e A X)
  rw [hmu, hdim]
end
end SetAffinePoset

section BridgeAndConing
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- Chosen dual-functional pair `(f, c)` representing `H : AffineHyperplane K V` (`f ≠ 0`). -/
noncomputable def AffineHyperplane.toDualPair (H : AffineHyperplane K V) : (V →ₗ[K] K) × K :=
  let h := exists_dual_eq_of_affineHyperplane H
  (Classical.choose h, Classical.choose (Classical.choose_spec (Classical.choose_spec h)))

theorem AffineHyperplane.toDualPair_fst_ne_zero (H : AffineHyperplane K V) :
    H.toDualPair.1 ≠ 0 :=
  Classical.choose (Classical.choose_spec (exists_dual_eq_of_affineHyperplane H))

@[simp] theorem AffineHyperplane.mkOfDual_toDualPair (H : AffineHyperplane K V) :
    AffineHyperplane.mkOfDual H.toDualPair_fst_ne_zero H.toDualPair.2 = H :=
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_dual_eq_of_affineHyperplane H)))).symm

@[simp, grind =] theorem AffineHyperplane.affineHyperplaneSet_toDualPair
    (H : AffineHyperplane K V) : affineHyperplaneSet H.toDualPair = (H : Set V) := by
  ext x; rw [mem_affineHyperplaneSet_iff,
    ← AffineHyperplane.mem_mkOfDual_iff H.toDualPair_fst_ne_zero, H.mkOfDual_toDualPair]; rfl

/-- Set-based affine arrangement deduplicating `B : ι → (V →ₗ[K] K) × K` on `(B i).1 ≠ 0`. -/
noncomputable def toSetArrangement [Fintype ι] (B : ι → (V →ₗ[K] K) × K) :
    Finset (AffineHyperplane K V) := by
  classical
  exact Finset.univ.image fun i : {i : ι // (B i).1 ≠ 0} ↦ AffineHyperplane.mkOfDual i.2 (B i.1).2

@[simp, grind =] theorem mem_toSetArrangement_iff [Fintype ι] {B : ι → (V →ₗ[K] K) × K}
    {H : AffineHyperplane K V} : H ∈ toSetArrangement B ↔
      ∃ i : ι, ∃ (hi : (B i).1 ≠ 0), AffineHyperplane.mkOfDual hi (B i).2 = H := by
  classical
  simp [toSetArrangement, Subtype.exists]

@[simp] theorem toSetArrangement_toDualPair (A : Finset (AffineHyperplane K V)) :
    toSetArrangement (fun H : ↥A ↦ H.1.toDualPair) = A := by
  ext H'; rw [mem_toSetArrangement_iff]
  refine ⟨fun ⟨H, _, hEq⟩ ↦ ?_, fun hH' ↦
    ⟨⟨H', hH'⟩, H'.toDualPair_fst_ne_zero, H'.mkOfDual_toDualPair⟩⟩
  rw [← hEq]; exact H.1.mkOfDual_toDualPair.symm ▸ H.2

private lemma setAffineFlatFinset_toSetArrangement [Fintype ι] (B : ι → (V →ₗ[K] K) × K) :
    setAffineFlatFinset (toSetArrangement B) = affineFlatFinset B := by
  classical
  ext X; rw [mem_setAffineFlatFinset_iff, mem_affineFlatFinset_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    let T : Finset ι := Finset.univ.filter fun i ↦
      ∃ hi : (B i).1 ≠ 0, AffineHyperplane.mkOfDual hi (B i).2 ∈ S
    refine ⟨T, fun i hi ↦ (Finset.mem_filter.mp hi).2.1, ?_⟩
    ext v; simp only [Set.mem_iInter, mem_affineHyperplaneSet_iff, T, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun h H hHS ↦ ?_, fun h i ⟨_, hHS⟩ ↦ h _ hHS⟩
    obtain ⟨i, hi, rfl⟩ := mem_toSetArrangement_iff.mp (hS hHS); exact h i ⟨hi, hHS⟩
  · rintro ⟨T, hT, rfl⟩
    let S : Finset (AffineHyperplane K V) :=
      T.attach.image fun x ↦ AffineHyperplane.mkOfDual (hT x.1 x.2) (B x.1).2
    refine ⟨S, fun H hHS ↦ let ⟨⟨i, hiT⟩, _, hEq⟩ := Finset.mem_image.mp hHS
      hEq ▸ mem_toSetArrangement_iff.mpr ⟨i, hT i hiT, rfl⟩, ?_⟩
    ext v; simp only [Set.mem_iInter, S, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, mem_affineHyperplaneSet_iff]
    exact ⟨fun h i hi ↦ h _ ⟨i, hi, rfl⟩, fun h H ⟨i, hi, hEq⟩ ↦ hEq ▸ h i hi⟩

/-- Deduplicating an indexed arrangement `B` via `toSetArrangement` preserves `charPolyAffine`. -/
theorem charPolyAffine_eq_charPolySet [Fintype ι]
    (B : ι → (V →ₗ[K] K) × K) : charPolyAffine B = charPolySet (toSetArrangement B) := by
  rw [charPolyAffine_def, charPolySet_def]
  let e : SetAffineFlat (toSetArrangement B) ≃o AffineFlat B :=
    { toFun := fun X ↦ ⟨X.1, setAffineFlatFinset_toSetArrangement B ▸ X.2⟩
      invFun := fun Y ↦ ⟨Y.1, (setAffineFlatFinset_toSetArrangement B).symm ▸ Y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  refine Fintype.sum_equiv e.symm.toEquiv _ _ fun Y ↦ ?_
  have hbot : e ⊥ = ⊥ := AffineFlat.ext rfl
  have hmu : affineMobius B ⊥ Y = setAffineMobius (toSetArrangement B) ⊥ (e.symm Y) := by
    classical
    rw [affineMobius_def, setAffineMobius_def, ← e.apply_symm_apply Y, ← hbot]
    exact mu_congr_orderIso' e ⊥ (e.symm Y)
  have hdim : affineFlatDim Y = setAffineFlatDim (e.symm Y) := by
    rw [affineFlatDim_def, setAffineFlatDim_def]; rfl
  change C (affineMobius B ⊥ Y) * Polynomial.X ^ affineFlatDim Y =
    C (setAffineMobius (toSetArrangement B) ⊥ (e.symm Y)) *
      Polynomial.X ^ setAffineFlatDim (e.symm Y)
  rw [hmu, hdim]

/-- Bridge from set-based `charPolySet` on `V` to indexed `charPolyAffine` via `toDualPair`. -/
theorem charPolySet_eq_charPolyAffine (A : Finset (AffineHyperplane K V)) :
    charPolySet A = charPolyAffine (fun H : ↥A ↦ H.1.toDualPair) := by
  rw [charPolyAffine_eq_charPolySet, toSetArrangement_toDualPair]

private noncomputable def coneHyperplane (H : AffineHyperplane K V) : ℙ K (Dual K (V × K)) :=
  Projectivization.mk K (coneForm H.toDualPair) (coneForm_ne_zero H.toDualPair_fst_ne_zero)

private lemma mem_hyperplane_coneHyperplane_iff (H : AffineHyperplane K V) (p : V × K) :
    p ∈ hyperplane (coneHyperplane H) ↔ H.toDualPair.1 p.1 = H.toDualPair.2 * p.2 := by
  rw [coneHyperplane, hyperplane_mk, LinearMap.mem_ker, coneForm_apply, sub_eq_zero]

private lemma coneHyperplane_injective :
    Function.Injective (coneHyperplane (K := K) (V := V)) := fun H₁ H₂ h ↦ by
  ext v; have hmem := congrArg (fun P : ℙ K (Dual K (V × K)) ↦ (v, (1 : K)) ∈ hyperplane P) h
  simp only [mem_hyperplane_coneHyperplane_iff, mul_one, ← mem_affineHyperplaneSet_iff,
    AffineHyperplane.affineHyperplaneSet_toDualPair, SetLike.mem_coe] at hmem; exact iff_of_eq hmem

private lemma coneHyperplane_ne_infHyperplane (H : AffineHyperplane K V) :
    coneHyperplane H ≠ infHyperplane K V := mk_coneForm_ne_infHyperplane H.toDualPair_fst_ne_zero

private noncomputable def coneSet (A : Finset (AffineHyperplane K V)) :
    Finset (ℙ K (Dual K (V × K))) := cone (fun H : ↥A ↦ H.1.toDualPair)

private lemma mem_coneSet_iff {A : Finset (AffineHyperplane K V)} {P : ℙ K (Dual K (V × K))} :
    P ∈ coneSet A ↔ P = infHyperplane K V ∨ ∃ H ∈ A, coneHyperplane H = P := by
  rw [coneSet, mem_cone_iff]; exact or_congr_right ⟨fun ⟨H, _, hP⟩ ↦ ⟨H.1, H.2, hP⟩,
    fun ⟨H, hH, hP⟩ ↦ ⟨⟨H, hH⟩, H.toDualPair_fst_ne_zero, hP⟩⟩

private lemma charPolyCentral_coneSet [Module.Finite K V] (A : Finset (AffineHyperplane K V)) :
    charPolyCentral (coneSet A) = (Polynomial.X - 1) * charPolySet A := by
  rw [coneSet, charPolyCentral_cone, ← charPolySet_eq_charPolyAffine]
end BridgeAndConing

section CharPolyProperties
variable {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AffineSpace V P]
private lemma mul_charPolySet_eq_coneSet (A : Finset (AffineHyperplane K P)) :
    ∃ A' : Finset (AffineHyperplane K V),
      (Polynomial.X - 1) * charPolySet A = charPolyCentral (coneSet A') := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P)
  let e : P ≃ᵃ[K] V := (AffineEquiv.vaddConst K p₀).symm
  exact ⟨mapAffine e A, by rw [← charPolySet_mapAffine e A, charPolyCentral_coneSet]⟩

/-- The empty affine arrangement on `P` has characteristic polynomial `X ^ finrank K V`. -/
@[simp] theorem charPolySet_empty :
    charPolySet (∅ : Finset (AffineHyperplane K P)) = Polynomial.X ^ (finrank K V) := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P)
  let e : P ≃ᵃ[K] V := (AffineEquiv.vaddConst K p₀).symm
  rw [← charPolySet_mapAffine e ∅, mapAffine_empty, charPolySet_eq_charPolyAffine]
  exact charPolyAffine_empty _

/-- For every finite affine arrangement `A`, `charPolySet A` is a monic polynomial. -/
theorem monic_charPolySet (A : Finset (AffineHyperplane K P)) : (charPolySet A).Monic := by
  obtain ⟨A', hEq⟩ := mul_charPolySet_eq_coneSet A
  have hmon_prod : ((Polynomial.X - 1) * charPolySet A).Monic :=
    hEq.symm ▸ monic_charPolyCentral (coneSet A')
  have hmon_X : (Polynomial.X - (1 : Polynomial ℤ)).Monic := Polynomial.monic_X_sub_C 1
  have hmul := Polynomial.leadingCoeff_mul (Polynomial.X - 1) (charPolySet A)
  rw [hmon_prod.leadingCoeff, hmon_X.leadingCoeff, one_mul] at hmul; exact hmul.symm

/-- The characteristic polynomial `charPolySet A` is never zero. -/
theorem charPolySet_ne_zero (A : Finset (AffineHyperplane K P)) : charPolySet A ≠ 0 :=
  (monic_charPolySet A).ne_zero

/-- The degree of `charPolySet A` equals the ambient dimension `finrank K V`. -/
@[simp] theorem natDegree_charPolySet (A : Finset (AffineHyperplane K P)) :
    (charPolySet A).natDegree = finrank K V := by
  obtain ⟨A', hEq⟩ := mul_charPolySet_eq_coneSet A; have hdeg := congrArg Polynomial.natDegree hEq
  rw [Polynomial.natDegree_mul poly_X_sub_one_ne_zero (charPolySet_ne_zero A),
    show (Polynomial.X - (1 : Polynomial ℤ)) = Polynomial.X - C 1 by simp,
    Polynomial.natDegree_X_sub_C, natDegree_charPolyCentral, Module.finrank_prod,
    Module.finrank_self] at hdeg; omega

private lemma toDualPair_apply_eq_mul_iff {U : Type*} [AddCommGroup U] [Module K U]
    (H : AffineHyperplane K U) {u : U} {z : K} (hz : z ≠ 0) :
    H.toDualPair.1 u = H.toDualPair.2 * z ↔ z⁻¹ • u ∈ H := by
  have hz' : H.toDualPair.1 (z⁻¹ • u) = H.toDualPair.2 ↔ H.toDualPair.1 u = H.toDualPair.2 * z := by
    rw [map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hz, mul_comm]
  rw [← hz', ← mem_affineHyperplaneSet_iff, H.affineHyperplaneSet_toDualPair, SetLike.mem_coe]

private lemma cone_restrict_hyperplane_eq {U : Type*} [AddCommGroup U] [Module K U]
    {H₁ H : AffineHyperplane K U} {P₁ : ℙ K (Dual K (U × K))} (eW : ↥H₁ ≃ᵃ[K] ↥H₁.direction)
    (hew_val : ∀ x : ↥H₁.direction, (eW.symm x : U) = x.1)
    (hew_dir : eW.linear = LinearEquiv.refl K ↥H₁.direction)
    (eProd : ↥(hyperplane P₁) ≃ₗ[K] (↥H₁.direction × K))
    (heProd : ∀ r : ↥H₁.direction × K, ((eProd.symm r : ↥(hyperplane P₁)) : U × K) = (r.1.1, r.2))
    (hneH : H ≠ H₁) (hinter : ((H₁ : Set U) ∩ (H : Set U)).Nonempty)
    (hQP₁ : coneHyperplane H ≠ P₁) :
    mapDual eProd (restrictPoint hQP₁) =
      coneHyperplane ((restrictHyperplane hneH hinter).map eW) := by
  let K_aff : AffineHyperplane K ↥H₁.direction := (restrictHyperplane hneH hinter).map eW
  apply hyperplane_injective; ext ⟨w, z⟩
  rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_restrictPoint, Submodule.mem_comap,
    Submodule.coe_subtype, heProd, mem_hyperplane_coneHyperplane_iff,
    mem_hyperplane_coneHyperplane_iff]
  change H.toDualPair.1 w.1 = H.toDualPair.2 * z ↔ K_aff.toDualPair.1 w = K_aff.toDualPair.2 * z
  by_cases hz : z = 0
  · subst hz; simp only [mul_zero]
    rw [← LinearMap.mem_ker, ← LinearMap.mem_ker,
      ← AffineHyperplane.direction_mkOfDual H.toDualPair_fst_ne_zero H.toDualPair.2,
      H.mkOfDual_toDualPair,
      ← AffineHyperplane.direction_mkOfDual K_aff.toDualPair_fst_ne_zero K_aff.toDualPair.2,
      K_aff.mkOfDual_toDualPair, AffineHyperplane.direction_map, direction_restrictHyperplane,
      hew_dir]
    exact ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨u, hu, huw⟩ ↦ by simpa [← huw] using hu⟩
  · rw [toDualPair_apply_eq_mul_iff H hz, toDualPair_apply_eq_mul_iff K_aff hz,
      AffineHyperplane.mem_map_iff, mem_restrictHyperplane_iff, hew_val]; rfl

private lemma charPolySet_eq_sub_of_zero_mem {A : Finset (AffineHyperplane K V)}
    [DecidableEq (AffineHyperplane K V)] {H₁ : AffineHyperplane K V} (hH₁ : H₁ ∈ A)
    (h0 : (0 : V) ∈ H₁) :
    charPolySet A = charPolySet (A.erase H₁) - charPolySet (restrictAffine A H₁) := by
  classical
  let W₁ : Submodule K V := H₁.direction
  have hmem_H₁ : ∀ v : V, v ∈ H₁ ↔ v ∈ W₁ := fun v ↦ by
    change v ∈ H₁.1 ↔ v ∈ W₁
    rw [← H₁.1.vsub_right_mem_direction_iff_mem h0 v, vsub_eq_sub, sub_zero]
  let eW : ↥H₁ ≃ᵃ[K] ↥W₁ :=
    { toFun := fun x ↦ ⟨x.1, (hmem_H₁ x.1).mp x.2⟩, invFun := fun w ↦ ⟨w.1, (hmem_H₁ w.1).mpr w.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, linear := LinearEquiv.refl K ↥W₁
      map_vadd' := fun _ _ ↦ by ext; rfl }
  let R' : Finset (AffineHyperplane K ↥W₁) := mapAffine eW (restrictAffine A H₁)
  let P₁ : ℙ K (Dual K (V × K)) := coneHyperplane H₁
  have hP₁_mem : P₁ ∈ coneSet A := mem_coneSet_iff.mpr (Or.inr ⟨H₁, hH₁, rfl⟩)
  have hc₂ : H₁.toDualPair.2 = 0 := by
    have h0' : (0 : V) ∈ affineHyperplaneSet H₁.toDualPair :=
      H₁.affineHyperplaneSet_toDualPair.symm ▸ h0
    rw [mem_affineHyperplaneSet_iff, map_zero] at h0'; exact h0'.symm
  have hP₁_plane : ∀ p : V × K, p ∈ hyperplane P₁ ↔ p.1 ∈ W₁ := fun p ↦ by
    rw [mem_hyperplane_coneHyperplane_iff, hc₂, zero_mul, ← hc₂, ← mem_affineHyperplaneSet_iff,
      H₁.affineHyperplaneSet_toDualPair, SetLike.mem_coe, hmem_H₁]
  let eProd : ↥(hyperplane P₁) ≃ₗ[K] (↥W₁ × K) :=
    { toFun := fun q ↦ (⟨q.1.1, (hP₁_plane q.1).mp q.2⟩, q.1.2)
      invFun := fun r ↦ ⟨(r.1.1, r.2), (hP₁_plane _).mpr r.1.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hinf_eq : ∀ hne : infHyperplane K V ≠ P₁,
      mapDual eProd (restrictPoint hne) = infHyperplane K ↥W₁ := fun hne ↦ by
    apply hyperplane_injective; ext ⟨w, z⟩
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_restrictPoint, Submodule.mem_comap,
      Submodule.coe_subtype, mem_infHyperplane_iff, mem_infHyperplane_iff]; rfl
  have herase : (coneSet A).erase P₁ = coneSet (A.erase H₁) := by
    ext Q; rw [Finset.mem_erase, mem_coneSet_iff, mem_coneSet_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨hne, rfl | ⟨H, hH, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨H, Finset.mem_erase.mpr ⟨fun h ↦ hne (h ▸ rfl), hH⟩, rfl⟩
    · rintro (rfl | ⟨H, hH, rfl⟩)
      · exact ⟨(coneHyperplane_ne_infHyperplane H₁).symm, Or.inl rfl⟩
      · exact ⟨coneHyperplane_injective.ne (Finset.mem_erase.mp hH).1,
          Or.inr ⟨H, (Finset.mem_erase.mp hH).2, rfl⟩⟩
  have hrest : mapCentral eProd (restrictCentral (coneSet A) P₁) = coneSet R' := by
    ext M; rw [mem_mapCentral_iff_exists, mem_coneSet_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨K₀, hK₀, rfl⟩; obtain ⟨Q, hQ, hQP₁, rfl⟩ := mem_restrictCentral_iff.mp hK₀
      rcases mem_coneSet_iff.mp hQ with rfl | ⟨H, hHA, rfl⟩
      · exact Or.inl (hinf_eq hQP₁)
      · have hneH : H ≠ H₁ := fun h ↦ hQP₁ (h ▸ rfl)
        by_cases hinter : ((H₁ : Set V) ∩ (H : Set V)).Nonempty
        · exact Or.inr ⟨(restrictHyperplane hneH hinter).map eW, (mem_mapAffine_iff_exists eW).mpr
            ⟨restrictHyperplane hneH hinter,
              mem_restrictAffine_iff.mpr ⟨H, hHA, hneH, hinter, rfl⟩, rfl⟩,
            (cone_restrict_hyperplane_eq eW (fun _ ↦ rfl) rfl eProd (fun _ ↦ rfl)
              hneH hinter hQP₁).symm⟩
        · have hdisj : Disjoint (H₁ : Set V) (H : Set V) :=
            Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter)
          have hker_eq : LinearMap.ker H.toDualPair.1 = W₁ := by
            rw [← AffineHyperplane.direction_mkOfDual H.toDualPair_fst_ne_zero H.toDualPair.2,
              H.mkOfDual_toDualPair, (AffineHyperplane.parallel_of_disjoint hdisj).symm]
          have hc_ne : H.toDualPair.2 ≠ 0 := fun hc0 ↦ Set.disjoint_left.mp hdisj h0 (by
            rw [← H.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff, map_zero, hc0])
          refine Or.inl (hyperplane_injective ?_); ext ⟨w, z⟩
          rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_restrictPoint,
            Submodule.mem_comap, Submodule.coe_subtype, mem_hyperplane_coneHyperplane_iff,
            mem_infHyperplane_iff]
          have hw0 : H.toDualPair.1 w.1 = 0 := LinearMap.mem_ker.mp (hker_eq.symm ▸ w.2)
          change H.toDualPair.1 w.1 = H.toDualPair.2 * z ↔ z = 0
          rw [hw0, eq_comm, mul_eq_zero, or_iff_right hc_ne]
    · rintro (rfl | ⟨K_aff, hK_mem, rfl⟩)
      · have hinf_ne : infHyperplane K V ≠ P₁ := (coneHyperplane_ne_infHyperplane H₁).symm
        exact ⟨restrictPoint hinf_ne,
          mem_restrictCentral_iff.mpr ⟨infHyperplane K V, infHyperplane_mem_cone _, hinf_ne, rfl⟩,
          hinf_eq hinf_ne⟩
      · obtain ⟨K₀, hK₀, rfl⟩ := (mem_mapAffine_iff_exists eW).mp hK_mem
        obtain ⟨H, hHA, hneH, hinter, rfl⟩ := mem_restrictAffine_iff.mp hK₀
        have hQP₁ : coneHyperplane H ≠ P₁ := coneHyperplane_injective.ne hneH
        exact ⟨restrictPoint hQP₁, mem_restrictCentral_iff.mpr ⟨coneHyperplane H,
          mem_coneSet_iff.mpr (Or.inr ⟨H, hHA, rfl⟩), hQP₁, rfl⟩,
          cone_restrict_hyperplane_eq eW (fun _ ↦ rfl) rfl eProd (fun _ ↦ rfl) hneH hinter hQP₁⟩
  have hsub := charPolyCentral_eq_sub hP₁_mem
  rw [herase, ← charPolyCentral_mapCentral eProd (restrictCentral (coneSet A) P₁), hrest,
    charPolyCentral_coneSet, charPolyCentral_coneSet, charPolyCentral_coneSet,
    show R' = mapAffine eW (restrictAffine A H₁) from rfl, charPolySet_mapAffine, ← mul_sub] at hsub
  exact mul_left_cancel₀ poly_X_sub_one_ne_zero hsub

/-- Deletion–restriction theorem for finite set-based affine hyperplane arrangements on `P`. -/
theorem charPolySet_eq_sub {A : Finset (AffineHyperplane K P)}
    [DecidableEq (AffineHyperplane K P)] {H₀ : AffineHyperplane K P} (hH₀ : H₀ ∈ A) :
    charPolySet A = charPolySet (A.erase H₀) - charPolySet (restrictAffine A H₀) := by
  classical
  obtain ⟨p₀, hp₀⟩ := H₀.nonempty_set; let e : P ≃ᵃ[K] V := (AffineEquiv.vaddConst K p₀).symm
  have h0 : (0 : V) ∈ H₀.map e := (AffineHyperplane.mem_map_iff e).mpr (by
    change (0 : V) +ᵥ p₀ ∈ H₀; rwa [zero_vadd])
  have hV := charPolySet_eq_sub_of_zero_mem ((mem_mapAffine_iff_exists e).mpr ⟨H₀, hH₀, rfl⟩) h0
  rw [← mapAffine_erase e A H₀, restrictAffine_mapAffine e H₀ A, charPolySet_mapAffine,
    charPolySet_mapAffine, charPolySet_mapAffine] at hV; exact hV

/-- Deletion–restriction theorem along an affine parameterization `e : ↥H₀ ≃ᵃ[K] Q` of `H₀ ∈ A`. -/
theorem charPolySet_eq_sub_restrictAlong {W Q : Type*} [AddCommGroup W] [Module K W]
    [AffineSpace W Q] {A : Finset (AffineHyperplane K P)}
    [DecidableEq (AffineHyperplane K P)] {H₀ : AffineHyperplane K P} (hH₀ : H₀ ∈ A)
    (e : ↥H₀ ≃ᵃ[K] Q) :
    charPolySet A = charPolySet (A.erase H₀) - charPolySet (restrictAlong A H₀ e) := by
  rw [restrictAlong_def, charPolySet_mapAffine, charPolySet_eq_sub hH₀]

/-- Characteristic polynomial of a singleton arrangement `{H}` in `P`. -/
@[simp] theorem charPolySet_singleton (H : AffineHyperplane K P) :
    charPolySet ({H} : Finset (AffineHyperplane K P)) =
      Polynomial.X ^ (finrank K V) - Polynomial.X ^ (finrank K V - 1) := by
  classical
  have hsub := charPolySet_eq_sub (Finset.mem_singleton_self H)
  have hrest : restrictAffine ({H} : Finset (AffineHyperplane K P)) H = ∅ := by
    ext K'; simp only [mem_restrictAffine_iff, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_exists]; rintro H' ⟨rfl, hne, _⟩; exact hne rfl
  rw [Finset.erase_singleton, hrest, charPolySet_empty, charPolySet_empty] at hsub
  have := H.finrank_direction_add_one
  rw [hsub, show finrank K H.direction = finrank K V - 1 by omega]
end CharPolyProperties

/-! ### 4. Concrete witnesses in `Fin 2 → ℚ` -/

section Witnesses
private lemma proj_rat_fin2_ne_zero (i : Fin 2) :
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) i : Dual ℚ (Fin 2 → ℚ)) ≠ 0 := fun h ↦ by
  have := LinearMap.congr_fun h (Pi.single i (1 : ℚ)); simp [Pi.single_eq_same] at this

private lemma pair_erase_left {α : Type*} [DecidableEq α] {a b : α} (hne : a ≠ b) :
    ({a, b} : Finset α).erase a = {b} := by
  ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hn, h⟩ ↦ h.resolve_left hn, fun h ↦ ⟨h ▸ hne.symm, Or.inr h⟩⟩

/-- Coordinate line `{x : Fin 2 → ℚ | x 0 = 0}` in `ℚ²`. -/
def lineXZero : AffineHyperplane ℚ (Fin 2 → ℚ) := .mkOfDual (proj_rat_fin2_ne_zero 0) 0

/-- Shifted coordinate line `{x : Fin 2 → ℚ | x 0 = 1}` in `ℚ²`, parallel to `lineXZero`. -/
def lineXOne : AffineHyperplane ℚ (Fin 2 → ℚ) := .mkOfDual (proj_rat_fin2_ne_zero 0) 1

/-- Second coordinate axis `{x : Fin 2 → ℚ | x 1 = 0}` in `ℚ²`, transverse to `lineXZero`. -/
def lineYZero : AffineHyperplane ℚ (Fin 2 → ℚ) := .mkOfDual (proj_rat_fin2_ne_zero 1) 0

theorem lineXZero_ne_lineXOne : lineXZero ≠ lineXOne := fun h ↦ by
  have h0 : (0 : Fin 2 → ℚ) ∈ lineXZero := by simp [lineXZero]
  rw [h] at h0; simp [lineXOne] at h0

theorem lineXZero_ne_lineYZero : lineXZero ≠ lineYZero := fun h ↦ by
  have h1 : (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) ∈ lineXZero := by simp [lineXZero]
  rw [h] at h1; simp [lineYZero] at h1

private lemma finrank_direction_lineXZero : finrank ℚ lineXZero.direction = 1 := by
  have := lineXZero.finrank_direction_add_one; rw [Module.finrank_fin_fun] at this; omega

/-- Positive parallelism witness: `{x₀ = 0}` and `{x₀ = 1}` in `ℚ²` are parallel. -/
theorem parallel_lineXZero_lineXOne : lineXZero.Parallel lineXOne := by
  simp [lineXZero, lineXOne, AffineHyperplane.parallel_def]

/-- Positive disjointness witness: `{x₀ = 0}` and `{x₀ = 1}` in `ℚ²` are disjoint. -/
theorem disjoint_lineXZero_lineXOne :
    Disjoint (lineXZero : Set (Fin 2 → ℚ)) (lineXOne : Set (Fin 2 → ℚ)) := by
  rw [Set.disjoint_left]; intro x hx0 hx1
  simp only [SetLike.mem_coe, lineXZero, lineXOne, AffineHyperplane.mem_mkOfDual_iff,
    LinearMap.proj_apply] at hx0 hx1; exact zero_ne_one (hx0.symm.trans hx1)

/-- Negative parallelism witness: `{x₀ = 0}` and `{x₁ = 0}` in `ℚ²` are not parallel. -/
theorem not_parallel_lineXZero_lineYZero : ¬ lineXZero.Parallel lineYZero := by
  intro h; obtain ⟨u, hu⟩ := (AffineHyperplane.parallel_mkOfDual_iff _ _ _ _).mp h
  simpa [Pi.single_eq_same] using LinearMap.congr_fun hu (Pi.single (0 : Fin 2) (1 : ℚ))

/-- Two-line arrangement `{x₀ = 0, x₀ = 1}` of parallel lines in `ℚ²`. -/
noncomputable def parallelLinesRat : Finset (AffineHyperplane ℚ (Fin 2 → ℚ)) := by
  classical exact {lineXZero, lineXOne}

/-- Two-line arrangement `{x₀ = 0, x₁ = 0}` of intersecting coordinate lines in `ℚ²`. -/
noncomputable def intersectingLinesRat : Finset (AffineHyperplane ℚ (Fin 2 → ℚ)) := by
  classical exact {lineXZero, lineYZero}

/-- Restricting `{x₀ = 0, x₀ = 1}` to `{x₀ = 0}` yields `∅`. -/
theorem restrictAffine_parallelLinesRat : restrictAffine parallelLinesRat lineXZero = ∅ := by
  classical
  ext K'; simp only [mem_restrictAffine_iff, parallelLinesRat, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty, iff_false, not_exists]
  rintro H ⟨rfl | rfl, hne, ⟨x, hx0, hx1⟩, _⟩
  · exact hne rfl
  · exact Set.disjoint_left.mp disjoint_lineXZero_lineXOne hx0 hx1

/-- Concrete witness: `{x₀ = 0, x₀ = 1}` in `ℚ²` has characteristic polynomial `X ^ 2 - 2 * X`. -/
theorem charPolySet_parallelLinesRat :
    charPolySet parallelLinesRat = Polynomial.X ^ 2 - 2 * Polynomial.X := by
  classical
  have hmem : lineXZero ∈ parallelLinesRat := by simp [parallelLinesRat]
  have herase : parallelLinesRat.erase lineXZero = {lineXOne} :=
    pair_erase_left lineXZero_ne_lineXOne
  rw [charPolySet_eq_sub hmem, herase, restrictAffine_parallelLinesRat, charPolySet_singleton,
    charPolySet_empty, Module.finrank_fin_fun, finrank_direction_lineXZero]; ring

/-- The two coordinate lines `{x₀ = 0}` and `{x₁ = 0}` in `ℚ²` intersect at the origin. -/
theorem lineXZero_inter_lineYZero_nonempty :
    ((lineXZero : Set (Fin 2 → ℚ)) ∩ (lineYZero : Set (Fin 2 → ℚ))).Nonempty :=
  ⟨0, by simp [lineXZero], by simp [lineYZero]⟩

/-- Restricting `{x₀ = 0, x₁ = 0}` to `{x₀ = 0}` yields the singleton origin restriction. -/
theorem restrictAffine_intersectingLinesRat :
    restrictAffine intersectingLinesRat lineXZero =
      {restrictHyperplane lineXZero_ne_lineYZero.symm lineXZero_inter_lineYZero_nonempty} := by
  classical
  ext K'; simp only [mem_restrictAffine_iff, intersectingLinesRat, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨H, hH, hne, _, hEq⟩ ↦
      hH.elim (fun h ↦ (hne h).elim) fun h ↦ by subst h; exact hEq.symm,
    fun h ↦ ⟨lineYZero, Or.inr rfl, lineXZero_ne_lineYZero.symm, lineXZero_inter_lineYZero_nonempty,
      h.symm⟩⟩

/-- Restricting `{x₀ = 0, x₁ = 0}` to `{x₀ = 0}` produces an arrangement of cardinality `1`. -/
theorem card_restrictAffine_intersectingLinesRat :
    (restrictAffine intersectingLinesRat lineXZero).card = 1 := by
  rw [restrictAffine_intersectingLinesRat, Finset.card_singleton]

/-- Concrete witness: `{x₀ = 0, x₁ = 0}` in `ℚ²` has characteristic polynomial `(X - 1) ^ 2`. -/
theorem charPolySet_intersectingLinesRat :
    charPolySet intersectingLinesRat = (Polynomial.X - 1) ^ 2 := by
  classical
  have hmem : lineXZero ∈ intersectingLinesRat := by simp [intersectingLinesRat]
  have herase : intersectingLinesRat.erase lineXZero = {lineYZero} :=
    pair_erase_left lineXZero_ne_lineYZero
  rw [charPolySet_eq_sub hmem, herase, restrictAffine_intersectingLinesRat, charPolySet_singleton,
    charPolySet_singleton, Module.finrank_fin_fun, finrank_direction_lineXZero]; ring
end Witnesses
end HyperplaneArrangement
