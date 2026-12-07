module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Algebra.Category.FGModuleCat.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# Categorical Yang–Baxter Equations, Braid Representations, Rigid Duals, and Quantum Dimensions

This module develops foundational results connecting braided, balanced, ribbon, rigid, pivotal, and
spherical monoidal categories with Artin braid group representations and classical linear-algebraic
traces, proved under standard Lean axioms.

## Main results

* `PaperLib.CategoryTheory.Braided.RigidTrace.braiding_satisfies_yangBaxter`: the categorical
  Yang–Baxter equation derived from the hexagon identities and naturality of the braiding,
  together with its isomorphism and inverse-braiding forms and left-associated variant.
* `PaperLib.CategoryTheory.Braided.RigidTrace.doubleBraiding` and
  `PaperLib.CategoryTheory.Braided.RigidTrace.symmetricBalancedCategory`: double-braiding
  naturality, canonical trivial balanced structure on a symmetric monoidal category, and
  twist–braiding identities.
* `PaperLib.CategoryTheory.Braided.RigidTrace.YangBaxterOperator`,
  `PaperLib.CategoryTheory.Braided.RigidTrace.artinBraid3Rep`, and
  `PaperLib.CategoryTheory.Braided.RigidTrace.artinBraidRep`: Yang–Baxter operators on an object `V`
  and the induced 3-strand and general `n`-strand Artin braid group representations
  `TauCeti.BraidGroup n →* CategoryTheory.Aut (tensorPower V n)`.
* `PaperLib.CategoryTheory.Braided.RigidTrace.unique_rightDual_iso`,
  `PaperLib.CategoryTheory.Braided.RigidTrace.unique_leftDual_iso`,
  `PaperLib.CategoryTheory.Braided.RigidTrace.rightDualTensorIso_eval_compat`,
  `PaperLib.CategoryTheory.Braided.RigidTrace.rightDualTensorIso_coeval_compat`, and
  `PaperLib.CategoryTheory.Braided.RigidTrace.tensorRightAdjunction` / `tensorLeftAdjunction`:
  uniqueness of duals up to unique pairing-preserving isomorphism, monoidal contravariance of
  duals, and tensor–dual adjunction API.
* `PaperLib.CategoryTheory.Braided.RigidTrace.symmetricDualCategoricalTrace`,
  `PaperLib.CategoryTheory.Braided.RigidTrace.symmetricDualQuantumDim`, and
  `PaperLib.CategoryTheory.Braided.RigidTrace.categoricalTrace_cyclicity_and_multiplicativity`:
  categorical trace and quantum dimension in symmetric and ribbon categories, cyclicity, tensor
  multiplicativity, isomorphism and dual invariance, unit normalization, and agreement with
  `TauCeti.trace` and `TauCeti.quantumDim`.
* `PaperLib.CategoryTheory.Braided.RigidTrace.finiteDimVec_categoricalTrace_eq_linearTrace`: exact
  identification of the categorical trace and quantum dimension in `FGModuleCat 𝕜` with
  `LinearMap.trace`, `Matrix.trace`, and `Module.finrank`, together with explicit non-vacuity
  witnesses in `FGModuleCat ℚ`.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing

namespace PaperLib.CategoryTheory.Braided.RigidTrace

universe v u

section BraidedBalancedRibbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C]

/-- The **categorical Yang–Baxter (braid) equation** in a braided monoidal category, derived
directly from the hexagon axioms and naturality of the braiding. -/
@[reassoc]
theorem braiding_satisfies_yangBaxter (X Y Z : C) :
    (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
      Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
    X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫
      (α_ Z X Y).hom ≫ Z ◁ (β_ X Y).hom := by
  have h1 : (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom =
      (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom := by
    rw [← hexagon_forward X Y Z]
    simp only [Iso.inv_hom_id_assoc]
  rw [reassoc_of% h1, Iso.hom_inv_id_assoc, ← braiding_naturality_right_assoc]
  rw [← cancel_mono (α_ Z Y X).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    BraidedCategory.braiding_tensor_right_hom]

/-- Isomorphism form of the categorical Yang–Baxter equation on `X ⊗ (Y ⊗ Z) ≅ Z ⊗ (Y ⊗ X)`. -/
theorem braiding_satisfies_yangBaxter_iso (X Y Z : C) :
    (α_ X Y Z).symm ≪≫ whiskerRightIso (β_ X Y) Z ≪≫ α_ Y X Z ≪≫
      whiskerLeftIso Y (β_ X Z) ≪≫ (α_ Y Z X).symm ≪≫
      whiskerRightIso (β_ Y Z) X ≪≫ α_ Z Y X =
    whiskerLeftIso X (β_ Y Z) ≪≫ (α_ X Z Y).symm ≪≫
      whiskerRightIso (β_ X Z) Y ≪≫ α_ Z X Y ≪≫
      whiskerLeftIso Z (β_ X Y) :=
  Iso.ext (braiding_satisfies_yangBaxter X Y Z)

/-- Left-associated categorical Yang–Baxter equation on `(X ⊗ Y) ⊗ Z ⟶ (Z ⊗ Y) ⊗ X`. -/
@[reassoc]
theorem braiding_yangBaxter_leftAssoc (X Y Z : C) :
    (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫
      (β_ Y Z).hom ▷ X =
    (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫
      (α_ Z X Y).hom ≫ Z ◁ (β_ X Y).hom ≫ (α_ Z Y X).inv := by
  have h := congrArg (fun f ↦ (α_ X Y Z).hom ≫ f ≫ (α_ Z Y X).inv)
    (braiding_satisfies_yangBaxter X Y Z)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h

/-- Isomorphism form of the inverse-braiding Yang–Baxter equation. -/
theorem braiding_inv_satisfies_yangBaxter_iso (X Y Z : C) :
    (α_ Z Y X).symm ≪≫ whiskerRightIso (β_ Y Z).symm X ≪≫ α_ Y Z X ≪≫
      whiskerLeftIso Y (β_ X Z).symm ≪≫ (α_ Y X Z).symm ≪≫
      whiskerRightIso (β_ X Y).symm Z ≪≫ α_ X Y Z =
    whiskerLeftIso Z (β_ X Y).symm ≪≫ (α_ Z X Y).symm ≪≫
      whiskerRightIso (β_ X Z).symm Y ≪≫ α_ X Z Y ≪≫
      whiskerLeftIso X (β_ Y Z).symm := by
  have h := congrArg Iso.inv (braiding_satisfies_yangBaxter_iso X Y Z)
  ext1
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_inv, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] using h

/-- Inverse-braiding categorical Yang–Baxter equation on `Z ⊗ (Y ⊗ X) ⟶ X ⊗ (Y ⊗ Z)`. -/
@[reassoc]
theorem braiding_inv_satisfies_yangBaxter (X Y Z : C) :
    (α_ Z Y X).inv ≫ (β_ Y Z).inv ▷ X ≫ (α_ Y Z X).hom ≫
      Y ◁ (β_ X Z).inv ≫ (α_ Y X Z).inv ≫ (β_ X Y).inv ▷ Z ≫ (α_ X Y Z).hom =
    Z ◁ (β_ X Y).inv ≫ (α_ Z X Y).inv ≫ (β_ X Z).inv ▷ Y ≫
      (α_ X Z Y).hom ≫ X ◁ (β_ Y Z).inv :=
  congrArg Iso.hom (braiding_inv_satisfies_yangBaxter_iso X Y Z)

/-- Left-associated inverse-braiding Yang–Baxter equation on `(Z ⊗ Y) ⊗ X ⟶ (X ⊗ Y) ⊗ Z`. -/
@[reassoc]
theorem braiding_inv_yangBaxter_leftAssoc (X Y Z : C) :
    (β_ Y Z).inv ▷ X ≫ (α_ Y Z X).hom ≫ Y ◁ (β_ X Z).inv ≫ (α_ Y X Z).inv ≫
      (β_ X Y).inv ▷ Z =
    (α_ Z Y X).hom ≫ Z ◁ (β_ X Y).inv ≫ (α_ Z X Y).inv ≫ (β_ X Z).inv ▷ Y ≫
      (α_ X Z Y).hom ≫ X ◁ (β_ Y Z).inv ≫ (α_ X Y Z).inv := by
  have h := congrArg (fun f ↦ (α_ Z Y X).hom ≫ f ≫ (α_ X Y Z).inv)
    (braiding_inv_satisfies_yangBaxter X Y Z)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h

/-- The double braiding `β_{Y,X} ∘ β_{X,Y} : X ⊗ Y ≅ X ⊗ Y`. -/
def doubleBraiding (X Y : C) : X ⊗ Y ≅ X ⊗ Y :=
  β_ X Y ≪≫ β_ Y X

/-- The forward morphism of the double braiding. -/
@[simp]
theorem doubleBraiding_hom (X Y : C) :
    (doubleBraiding X Y).hom = (β_ X Y).hom ≫ (β_ Y X).hom :=
  (rfl)

/-- The inverse morphism of the double braiding. -/
@[simp]
theorem doubleBraiding_inv (X Y : C) :
    (doubleBraiding X Y).inv = (β_ Y X).inv ≫ (β_ X Y).inv :=
  (rfl)

/-- Naturality of the double braiding with respect to morphisms in both tensor factors. -/
@[reassoc]
theorem doubleBraiding_naturality {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ (doubleBraiding Y₁ Y₂).hom = (doubleBraiding X₁ X₂).hom ≫ (f ⊗ₘ g) := by
  simp only [doubleBraiding_hom, braiding_naturality_assoc, braiding_naturality, Category.assoc]

/-- Naturality of the inverse double braiding with respect to morphisms in both tensor factors. -/
@[reassoc]
theorem doubleBraiding_inv_naturality {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ (doubleBraiding Y₁ Y₂).inv = (doubleBraiding X₁ X₂).inv ≫ (f ⊗ₘ g) := by
  simp only [doubleBraiding_inv, braiding_inv_naturality_assoc, braiding_inv_naturality,
    Category.assoc]

/-- Isomorphism-level naturality of the double braiding. -/
theorem doubleBraiding_iso_naturality {X₁ X₂ Y₁ Y₂ : C} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) :
    (e₁ ⊗ᵢ e₂) ≪≫ doubleBraiding Y₁ Y₂ = doubleBraiding X₁ X₂ ≪≫ (e₁ ⊗ᵢ e₂) :=
  Iso.ext (doubleBraiding_naturality e₁.hom e₂.hom)

/-- In a balanced category, the twist of a tensor product factors through the component twists and
the double braiding. -/
@[reassoc]
theorem twist_tensor_eq_doubleBraiding (X Y : C) [TauCeti.BalancedCategory C] :
    TauCeti.BalancedCategory.twist.hom.app (X ⊗ Y) =
      (TauCeti.BalancedCategory.twist.hom.app X ⊗ₘ TauCeti.BalancedCategory.twist.hom.app Y) ≫
        (doubleBraiding X Y).hom := by
  simp only [TauCeti.BalancedCategory.twist_tensor, doubleBraiding_hom]

/-- In a balanced category, the double braiding is recovered from the twist on `X ⊗ Y` and the
inverse twists on `X` and `Y`. -/
@[reassoc]
theorem doubleBraiding_eq_twist_comp (X Y : C) [TauCeti.BalancedCategory C] :
    (doubleBraiding X Y).hom =
      (TauCeti.BalancedCategory.twist.inv.app X ⊗ₘ TauCeti.BalancedCategory.twist.inv.app Y) ≫
        TauCeti.BalancedCategory.twist.hom.app (X ⊗ Y) := by
  rw [twist_tensor_eq_doubleBraiding, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Iso.inv_hom_id_app, Functor.id_obj, tensorHom_id, id_whiskerRight, Category.id_comp]

/-- Twist–braiding compatibility on a tensor product. -/
@[reassoc]
theorem twist_comp_braiding_inv (X Y : C) [TauCeti.BalancedCategory C] :
    TauCeti.BalancedCategory.twist.hom.app (X ⊗ Y) ≫ (β_ Y X).inv =
      (TauCeti.BalancedCategory.twist.hom.app X ⊗ₘ TauCeti.BalancedCategory.twist.hom.app Y) ≫
        (β_ X Y).hom := by
  rw [TauCeti.BalancedCategory.twist_tensor, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Inverse-twist–braiding compatibility on a tensor product. -/
@[reassoc]
theorem braiding_comp_twist_inv (X Y : C) [TauCeti.BalancedCategory C] :
    (β_ X Y).hom ≫ TauCeti.BalancedCategory.twist.inv.app (Y ⊗ X) =
      (β_ Y X).inv ≫
        (TauCeti.BalancedCategory.twist.inv.app Y ⊗ₘ TauCeti.BalancedCategory.twist.inv.app X) := by
  rw [TauCeti.BalancedCategory.twist_inv_tensor, Iso.hom_inv_id_assoc]

end Braided

section Symmetric

variable [SymmetricCategory C]

/-- In a symmetric monoidal category, the double braiding is the identity isomorphism. -/
@[simp]
theorem doubleBraiding_symmetric_eq_id (X Y : C) :
    doubleBraiding X Y = Iso.refl (X ⊗ Y) := by
  ext1
  simp only [doubleBraiding_hom, Iso.refl_hom, SymmetricCategory.symmetry]

end Symmetric

end BraidedBalancedRibbon

section SymmetricBalancedConstructors

/-- The canonical trivial balanced structure on a symmetric monoidal category, with twist equal to
the identity natural isomorphism `Iso.refl (𝟭 C)`. Exposed as a `def` to avoid global instance
diamonds. -/
@[instance_reducible]
noncomputable def symmetricBalancedCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : TauCeti.BalancedCategory C where
  twist := Iso.refl (𝟭 C)
  twist_tensor X Y := by
    simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, tensorHom_id, id_whiskerRight,
      Category.id_comp, SymmetricCategory.symmetry]

/-- The forward twist component of `symmetricBalancedCategory C` is the identity. -/
@[simp]
theorem symmetricBalancedCategory_twist_hom_app {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (X : C) :
    (@TauCeti.BalancedCategory.twist C _ _ _ (symmetricBalancedCategory C)).hom.app X = 𝟙 X :=
  (rfl)

/-- The inverse twist component of `symmetricBalancedCategory C` is the identity. -/
@[simp]
theorem symmetricBalancedCategory_twist_inv_app {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (X : C) :
    (@TauCeti.BalancedCategory.twist C _ _ _ (symmetricBalancedCategory C)).inv.app X = 𝟙 X :=
  (rfl)

/-- Every symmetric rigid category is ribbon with respect to `symmetricBalancedCategory C`. -/
theorem symmetricRibbonCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [RigidCategory C] :
    @TauCeti.RibbonCategory C _ _ _ _ (symmetricBalancedCategory C) := by
  let := symmetricBalancedCategory C
  constructor
  intro X
  simp only [symmetricBalancedCategory_twist_hom_app]
  exact (rightAdjointMate_id (X := X)).symm

end SymmetricBalancedConstructors

section YangBaxterAndBraidRep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A **Yang–Baxter operator** on an object `V` of a monoidal category `C` is an automorphism
`iso : V ⊗ V ≅ V ⊗ V` satisfying the braid relation on `(V ⊗ V) ⊗ V`. -/
@[ext]
structure YangBaxterOperator (V : C) where
  /-- The underlying two-strand automorphism `V ⊗ V ≅ V ⊗ V`. -/
  iso : V ⊗ V ≅ V ⊗ V
  /-- The Yang–Baxter (braid) equation on `(V ⊗ V) ⊗ V`. -/
  yangBaxter :
    iso.hom ▷ V ≫ (α_ V V V).hom ≫ V ◁ iso.hom ≫ (α_ V V V).inv ≫ iso.hom ▷ V =
      (α_ V V V).hom ≫ V ◁ iso.hom ≫ (α_ V V V).inv ≫
        iso.hom ▷ V ≫ (α_ V V V).hom ≫ V ◁ iso.hom ≫ (α_ V V V).inv

namespace YangBaxterOperator

variable {V : C} (R : YangBaxterOperator V)

/-- Action of a Yang–Baxter operator on the first two factors of `(V ⊗ V) ⊗ V`. -/
def leftIso : (V ⊗ V) ⊗ V ≅ (V ⊗ V) ⊗ V :=
  whiskerRightIso R.iso V

/-- Action of a Yang–Baxter operator on the last two factors of `(V ⊗ V) ⊗ V`. -/
def rightIso : (V ⊗ V) ⊗ V ≅ (V ⊗ V) ⊗ V :=
  α_ V V V ≪≫ whiskerLeftIso V R.iso ≪≫ (α_ V V V).symm

/-- Forward morphism of `leftIso`. -/
@[simp]
theorem leftIso_hom : R.leftIso.hom = R.iso.hom ▷ V :=
  (rfl)

/-- Inverse morphism of `leftIso`. -/
@[simp]
theorem leftIso_inv : R.leftIso.inv = R.iso.inv ▷ V :=
  (rfl)

/-- Forward morphism of `rightIso`. -/
@[simp]
theorem rightIso_hom : R.rightIso.hom = (α_ V V V).hom ≫ V ◁ R.iso.hom ≫ (α_ V V V).inv :=
  (rfl)

/-- Inverse morphism of `rightIso`. -/
@[simp]
theorem rightIso_inv : R.rightIso.inv = (α_ V V V).hom ≫ V ◁ R.iso.inv ≫ (α_ V V V).inv := by
  simp only [rightIso, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc]

/-- Isomorphism form of the Yang–Baxter relation between `leftIso` and `rightIso`. -/
theorem leftIso_braid_rightIso :
    R.leftIso ≪≫ R.rightIso ≪≫ R.leftIso = R.rightIso ≪≫ R.leftIso ≪≫ R.rightIso := by
  ext1
  simpa only [Iso.trans_hom, leftIso_hom, rightIso_hom, Category.assoc] using R.yangBaxter

/-- The inverse of a Yang–Baxter operator also satisfies the Yang–Baxter equation. -/
theorem yangBaxter_inv :
    R.iso.inv ▷ V ≫ (α_ V V V).hom ≫ V ◁ R.iso.inv ≫ (α_ V V V).inv ≫ R.iso.inv ▷ V =
      (α_ V V V).hom ≫ V ◁ R.iso.inv ≫ (α_ V V V).inv ≫
        R.iso.inv ▷ V ≫ (α_ V V V).hom ≫ V ◁ R.iso.inv ≫ (α_ V V V).inv := by
  have h := congrArg (fun e ↦ e.inv) R.leftIso_braid_rightIso
  simpa only [Iso.trans_inv, leftIso_inv, rightIso_inv, Category.assoc] using h

/-- The inverse Yang–Baxter operator `R.iso.symm`. -/
def symm : YangBaxterOperator V where
  iso := R.iso.symm
  yangBaxter := R.yangBaxter_inv

/-- Underlying isomorphism of `R.symm`. -/
@[simp]
theorem symm_iso : R.symm.iso = R.iso.symm :=
  (rfl)

/-- Double inversion of a Yang–Baxter operator returns the original operator. -/
@[simp]
theorem symm_symm : R.symm.symm = R := by
  ext1
  simp only [symm_iso]
  ext1
  rfl

/-- Conjugating a Yang–Baxter operator by an isomorphism `e : V ≅ W`. -/
def conjugate {W : C} (e : V ≅ W) : YangBaxterOperator W where
  iso := (e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e)
  yangBaxter := by
    let e3 : (W ⊗ W) ⊗ W ≅ (V ⊗ V) ⊗ V :=
      (e.symm ⊗ᵢ e.symm) ⊗ᵢ e.symm
    have hL : (((e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e)).hom ▷ W) =
        e3.hom ≫ R.leftIso.hom ≫ e3.inv := by
      dsimp only [e3, Iso.trans_hom, Iso.trans_inv, tensorIso_hom, tensorIso_inv, Iso.symm_hom,
        Iso.symm_inv, leftIso_hom]
      calc (((e.inv ⊗ₘ e.inv) ≫ R.iso.hom ≫ (e.hom ⊗ₘ e.hom)) ▷ W)
          = ((e.inv ⊗ₘ e.inv) ⊗ₘ 𝟙 W) ≫ (R.iso.hom ▷ W) ≫ ((e.hom ⊗ₘ e.hom) ⊗ₘ 𝟙 W) := by
            simp only [comp_whiskerRight, tensorHom_id]
        _ = (((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ (𝟙 (V ⊗ V) ⊗ₘ e.hom)) ≫ (R.iso.hom ▷ W) ≫
              ((𝟙 (V ⊗ V) ⊗ₘ e.inv) ≫ ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom)) := by
            simp only [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
              Category.comp_id, Category.id_comp, Iso.inv_hom_id]
        _ = ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫
              (((𝟙 (V ⊗ V)) ⊗ₘ e.hom) ≫ (R.iso.hom ▷ W) ≫ ((𝟙 (V ⊗ V)) ⊗ₘ e.inv)) ≫
              ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) := by simp only [Category.assoc]
        _ = ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ (R.iso.hom ▷ V) ≫ ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) := by
            congr 2
            simp only [id_tensorHom, whisker_exchange_assoc,
              ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
              Category.comp_id]
    have hR : (α_ W W W).hom ≫
          W ◁ ((e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e)).hom ≫ (α_ W W W).inv =
        e3.hom ≫ R.rightIso.hom ≫ e3.inv := by
      have ha1 : e3.hom ≫ (α_ V V V).hom =
          (α_ W W W).hom ≫ (e.symm.hom ⊗ₘ (e.symm.hom ⊗ₘ e.symm.hom)) :=
        associator_naturality e.symm.hom e.symm.hom e.symm.hom
      have ha2 : (α_ V V V).inv ≫ e3.inv =
          (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)) ≫ (α_ W W W).inv :=
        (associator_inv_naturality e.hom e.hom e.hom).symm
      rw [← Category.assoc]
      calc ((α_ W W W).hom ≫
              W ◁ ((e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e)).hom) ≫ (α_ W W W).inv
          = (α_ W W W).hom ≫
              (W ◁ (e.symm.hom ⊗ₘ e.symm.hom) ≫ W ◁ R.iso.hom ≫ W ◁ (e.hom ⊗ₘ e.hom)) ≫
              (α_ W W W).inv := by
            simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom,
              MonoidalCategory.whiskerLeft_comp, Category.assoc]
        _ = (α_ W W W).hom ≫
              ((e.symm.hom ⊗ₘ (e.symm.hom ⊗ₘ e.symm.hom)) ≫
                V ◁ R.iso.hom ≫ (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom))) ≫
              (α_ W W W).inv := by
            congr 2
            calc W ◁ (e.symm.hom ⊗ₘ e.symm.hom) ≫ W ◁ R.iso.hom ≫ W ◁ (e.hom ⊗ₘ e.hom)
                = ((e.inv ⊗ₘ (e.inv ⊗ₘ e.inv)) ≫ (e.hom ⊗ₘ 𝟙 (V ⊗ V))) ≫
                    (𝟙 W ⊗ₘ R.iso.hom) ≫
                    ((e.inv ⊗ₘ 𝟙 (V ⊗ V)) ≫ (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom))) := by
                  simp only [MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id,
                    Category.id_comp, Category.comp_id, id_tensorHom, Iso.symm_hom]
              _ = (e.inv ⊗ₘ (e.inv ⊗ₘ e.inv)) ≫
                    ((e.hom ≫ 𝟙 W ≫ e.inv) ⊗ₘ (𝟙 (V ⊗ V) ≫ R.iso.hom ≫ 𝟙 (V ⊗ V))) ≫
                    (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)) := by
                  simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
              _ = (e.symm.hom ⊗ₘ (e.symm.hom ⊗ₘ e.symm.hom)) ≫
                    V ◁ R.iso.hom ≫ (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)) := by
                  simp only [Category.comp_id, Category.id_comp, Iso.hom_inv_id, id_tensorHom,
                    Iso.symm_hom]
        _ = e3.hom ≫ (α_ V V V).hom ≫ V ◁ R.iso.hom ≫ (α_ V V V).inv ≫ e3.inv := by
            simp only [← Category.assoc, ← ha1]; simp only [Category.assoc, ha2]
        _ = e3.hom ≫ R.rightIso.hom ≫ e3.inv := by simp only [rightIso_hom, Category.assoc]
    have hyb : R.leftIso.hom ≫ R.rightIso.hom ≫ R.leftIso.hom =
        R.rightIso.hom ≫ R.leftIso.hom ≫ R.rightIso.hom := by
      simpa only [Iso.trans_hom] using congrArg Iso.hom R.leftIso_braid_rightIso
    calc ((e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e)).hom ▷ W ≫
          (α_ W W W).hom ≫ W ◁ ((e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e)).hom ≫
          (α_ W W W).inv ≫ ((e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e)).hom ▷ W
        = (((e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e)).hom ▷ W) ≫
            ((α_ W W W).hom ≫ W ◁ ((e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e)).hom ≫
              (α_ W W W).inv) ≫
            (((e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e)).hom ▷ W) := by simp only [Category.assoc]
      _ = (e3.hom ≫ R.leftIso.hom ≫ e3.inv) ≫ (e3.hom ≫ R.rightIso.hom ≫ e3.inv) ≫
            (e3.hom ≫ R.leftIso.hom ≫ e3.inv) := by rw [hL, hR]
      _ = e3.hom ≫ (R.leftIso.hom ≫ R.rightIso.hom ≫ R.leftIso.hom) ≫ e3.inv := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = e3.hom ≫ (R.rightIso.hom ≫ R.leftIso.hom ≫ R.rightIso.hom) ≫ e3.inv := by rw [hyb]
      _ = (e3.hom ≫ R.rightIso.hom ≫ e3.inv) ≫ (e3.hom ≫ R.leftIso.hom ≫ e3.inv) ≫
            (e3.hom ≫ R.rightIso.hom ≫ e3.inv) := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = (α_ W W W).hom ≫ W ◁ ((e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e)).hom ≫
            (α_ W W W).inv ≫ ((e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e)).hom ▷ W ≫
            (α_ W W W).hom ≫ W ◁ ((e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e)).hom ≫
            (α_ W W W).inv := by rw [← hL, ← hR]; simp only [Category.assoc]

/-- Underlying isomorphism of a conjugated Yang–Baxter operator. -/
@[simp]
theorem conjugate_iso {W : C} (e : V ≅ W) :
    (R.conjugate e).iso = (e.symm ⊗ᵢ e.symm) ≪≫ R.iso ≪≫ (e ⊗ᵢ e) := (rfl)

/-- Conjugating a Yang–Baxter operator by the identity isomorphism leaves it unchanged. -/
@[simp]
theorem conjugate_refl : R.conjugate (Iso.refl V) = R := by
  ext1; simp only [conjugate_iso]; ext1
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Iso.refl_inv, Iso.refl_hom,
    tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]

/-- The Yang–Baxter operator induced by the braiding of a braided monoidal category. -/
def ofBraiding [BraidedCategory C] (V : C) : YangBaxterOperator V where
  iso := β_ V V
  yangBaxter := braiding_yangBaxter_leftAssoc V V V

/-- Underlying isomorphism of `ofBraiding`. -/
@[simp]
theorem ofBraiding_iso [BraidedCategory C] (V : C) : (ofBraiding V).iso = β_ V V := (rfl)

/-- The Yang–Baxter operator induced by the inverse braiding of a braided monoidal category. -/
def ofInvBraiding [BraidedCategory C] (V : C) : YangBaxterOperator V where
  iso := (β_ V V).symm
  yangBaxter := braiding_inv_yangBaxter_leftAssoc V V V

/-- Underlying isomorphism of `ofInvBraiding`. -/
@[simp]
theorem ofInvBraiding_iso [BraidedCategory C] (V : C) :
    (ofInvBraiding V).iso = (β_ V V).symm := (rfl)

/-- `ofInvBraiding V` is `ofBraiding V` inverted. -/
@[simp]
theorem ofBraiding_symm [BraidedCategory C] (V : C) :
    (ofBraiding V).symm = ofInvBraiding V := by
  ext1
  rfl

end YangBaxterOperator

/-- The 3-strand Artin braid group representation `TauCeti.BraidGroup 3 →* Aut ((V ⊗ V) ⊗ V)`
induced by a Yang–Baxter operator `R` on `V`, mapping `σ₀` to `R ▷ V` and `σ₁` to
`α ≫ V ◁ R ≫ α⁻¹`. -/
def artinBraid3Rep {V : C} (R : YangBaxterOperator V) :
    TauCeti.BraidGroup 3 →* CategoryTheory.Aut ((V ⊗ V) ⊗ V) :=
  TauCeti.BraidGroup.lift
    (fun i ↦ if (i : ℕ) = 0 then CategoryTheory.Aut.of R.leftIso
      else CategoryTheory.Aut.of R.rightIso)
    (fun {i j} h ↦ by omega)
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j
      · simp at h
      · apply CategoryTheory.Aut.ext
        simpa only [CategoryTheory.Aut.mul_asIso, Iso.trans_assoc, Fin.val_zero, ↓reduceIte,
          Fin.val_one, Nat.one_ne_zero] using R.leftIso_braid_rightIso
      · apply CategoryTheory.Aut.ext
        simpa only [CategoryTheory.Aut.mul_asIso, Iso.trans_assoc, Fin.val_zero, ↓reduceIte,
          Fin.val_one, Nat.one_ne_zero] using R.leftIso_braid_rightIso.symm
      · simp at h)

/-- Evaluation of `artinBraid3Rep R` on the first elementary braid `σ₀`. -/
@[simp]
theorem artinBraid3Rep_sigma_zero {V : C} (R : YangBaxterOperator V) :
    (artinBraid3Rep R (TauCeti.BraidGroup.sigma 0)).asIso = R.leftIso := by
  simp only [artinBraid3Rep, TauCeti.BraidGroup.lift_sigma, Fin.val_zero, ↓reduceIte]

/-- Evaluation of `artinBraid3Rep R` on the second elementary braid `σ₁`. -/
@[simp]
theorem artinBraid3Rep_sigma_one {V : C} (R : YangBaxterOperator V) :
    (artinBraid3Rep R (TauCeti.BraidGroup.sigma 1)).asIso = R.rightIso := by
  simp only [artinBraid3Rep, TauCeti.BraidGroup.lift_sigma, Fin.val_one, Nat.one_ne_zero,
    ↓reduceIte]

/-- Forward morphism of `artinBraid3Rep R (σ₀)`. -/
theorem artinBraid3Rep_sigma_zero_hom {V : C} (R : YangBaxterOperator V) :
    (artinBraid3Rep R (TauCeti.BraidGroup.sigma 0)).asIso.hom = R.iso.hom ▷ V := by
  rw [artinBraid3Rep_sigma_zero, YangBaxterOperator.leftIso_hom]

/-- Forward morphism of `artinBraid3Rep R (σ₁)`. -/
theorem artinBraid3Rep_sigma_one_hom {V : C} (R : YangBaxterOperator V) :
    (artinBraid3Rep R (TauCeti.BraidGroup.sigma 1)).asIso.hom =
      (α_ V V V).hom ≫ V ◁ R.iso.hom ≫ (α_ V V V).inv := by
  rw [artinBraid3Rep_sigma_one, YangBaxterOperator.rightIso_hom]

/-- The 3-strand Artin braid relation under `artinBraid3Rep R`. -/
theorem artinBraid3Rep_braid_rel {V : C} (R : YangBaxterOperator V) :
    artinBraid3Rep R (TauCeti.BraidGroup.sigma 0 * TauCeti.BraidGroup.sigma 1 *
      TauCeti.BraidGroup.sigma 0) =
    artinBraid3Rep R (TauCeti.BraidGroup.sigma 1 * TauCeti.BraidGroup.sigma 0 *
      TauCeti.BraidGroup.sigma 1) :=
  congrArg (artinBraid3Rep R)
    (TauCeti.BraidGroup.sigma_braid (n := 3) (i := 0) (j := 1) (by decide))

/-- Left-nested `n`-fold tensor power of an object `V`: `tensorPower V 0 = 𝟙_ C` and
`tensorPower V (k + 1) = tensorPower V k ⊗ V`. -/
@[expose]
def tensorPower (V : C) : ℕ → C
  | 0 => 𝟙_ C
  | k + 1 => tensorPower V k ⊗ V

/-- Base case of `tensorPower`. -/
@[simp]
theorem tensorPower_zero (V : C) : tensorPower V 0 = 𝟙_ C :=
  rfl

/-- Recursive step of `tensorPower`. -/
@[simp]
theorem tensorPower_succ (V : C) (k : ℕ) : tensorPower V (k + 1) = tensorPower V k ⊗ V :=
  rfl

/-- Elementary crossing isomorphism on `tensorPower V n` associated to a Yang–Baxter operator `R`
and generator index `i : Fin (n - 1)`. -/
@[expose]
def tensorPowerGenIso {V : C} (R : YangBaxterOperator V) :
    (n : ℕ) → Fin (n - 1) → (tensorPower V n ≅ tensorPower V n)
  | 0, i => i.elim0
  | 1, i => i.elim0
  | m + 2, i =>
    if h : (i : ℕ) < m then
      whiskerRightIso (tensorPowerGenIso R (m + 1) ⟨i, h⟩) V
    else
      α_ (tensorPower V m) V V ≪≫ whiskerLeftIso (tensorPower V m) R.iso ≪≫
        (α_ (tensorPower V m) V V).symm

/-- Recursion equation for `tensorPowerGenIso` on a lower index `j.castSucc`. -/
@[simp]
theorem tensorPowerGenIso_castSucc {V : C} (R : YangBaxterOperator V) (m : ℕ) (j : Fin m) :
    tensorPowerGenIso R (m + 2) j.castSucc =
      whiskerRightIso (tensorPowerGenIso R (m + 1) j) V := by
  simp only [tensorPowerGenIso, Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
  rfl

/-- Equation for `tensorPowerGenIso` on the top index `Fin.last m`. -/
@[simp]
theorem tensorPowerGenIso_last {V : C} (R : YangBaxterOperator V) (m : ℕ) :
    tensorPowerGenIso R (m + 2) (Fin.last m) =
      α_ (tensorPower V m) V V ≪≫ whiskerLeftIso (tensorPower V m) R.iso ≪≫
        (α_ (tensorPower V m) V V).symm := by
  simp only [tensorPowerGenIso, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  rfl

private theorem whiskerRight_comm_associator_whiskerLeft {A W : C}
    (f : A ⟶ A) (g : W ⊗ W ⟶ W ⊗ W) :
    ((f ▷ W) ▷ W) ≫ ((α_ A W W).hom ≫ A ◁ g ≫ (α_ A W W).inv) =
      ((α_ A W W).hom ≫ A ◁ g ≫ (α_ A W W).inv) ≫ ((f ▷ W) ▷ W) := by
  have h1 : (f ▷ W) ▷ W ≫ (α_ A W W).hom = (α_ A W W).hom ≫ f ▷ (W ⊗ W) :=
    associator_naturality_left f W W
  have h2 : f ▷ (W ⊗ W) ≫ (α_ A W W).inv = (α_ A W W).inv ≫ (f ▷ W) ▷ W :=
    associator_inv_naturality_left f W W
  calc ((f ▷ W) ▷ W) ≫ (α_ A W W).hom ≫ A ◁ g ≫ (α_ A W W).inv
      = ((f ▷ W) ▷ W ≫ (α_ A W W).hom) ≫ A ◁ g ≫
          (α_ A W W).inv := by simp only [Category.assoc]
    _ = (α_ A W W).hom ≫ (f ▷ (W ⊗ W) ≫ A ◁ g) ≫
          (α_ A W W).inv := by rw [h1]; simp only [Category.assoc]
    _ = (α_ A W W).hom ≫ (A ◁ g ≫ f ▷ (W ⊗ W)) ≫
          (α_ A W W).inv := by rw [whisker_exchange]
    _ = (α_ A W W).hom ≫ A ◁ g ≫
          (f ▷ (W ⊗ W) ≫ (α_ A W W).inv) := by simp only [Category.assoc]
    _ = ((α_ A W W).hom ≫ A ◁ g ≫ (α_ A W W).inv) ≫
          ((f ▷ W) ▷ W) := by rw [h2]; simp only [Category.assoc]

private theorem conjugate_braid_gen {X V : C} (R : YangBaxterOperator V) :
    let G₁ : ((X ⊗ V) ⊗ V) ⊗ V ≅ ((X ⊗ V) ⊗ V) ⊗ V :=
      (α_ X V V ≪≫ whiskerLeftIso X R.iso ≪≫ (α_ X V V).symm) ▷ᵢ V
    let G₂ : ((X ⊗ V) ⊗ V) ⊗ V ≅ ((X ⊗ V) ⊗ V) ⊗ V :=
      α_ (X ⊗ V) V V ≪≫ whiskerLeftIso (X ⊗ V) R.iso ≪≫ (α_ (X ⊗ V) V V).symm
    G₁ ≪≫ G₂ ≪≫ G₁ = G₂ ≪≫ G₁ ≪≫ G₂ := by
  intro G₁ G₂
  let Φ : ((X ⊗ V) ⊗ V) ⊗ V ≅ X ⊗ ((V ⊗ V) ⊗ V) :=
    (α_ X V V) ▷ᵢ V ≪≫ α_ X (V ⊗ V) V
  have hG₁ : G₁.hom = Φ.hom ≫ X ◁ R.leftIso.hom ≫ Φ.inv := by
    simp only [G₁, Φ, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      whiskerLeftIso_hom, Iso.symm_hom, YangBaxterOperator.leftIso_hom,
      comp_whiskerRight, Category.assoc]
    rw [← associator_naturality_middle_assoc, Iso.hom_inv_id_assoc]
  have hG₂ : G₂.hom = Φ.hom ≫ X ◁ R.rightIso.hom ≫ Φ.inv := by
    simp only [G₂, Φ, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      whiskerLeftIso_hom, Iso.symm_hom, YangBaxterOperator.rightIso_hom, Category.assoc]
    have hp : (α_ X V V).hom ▷ V ≫ (α_ X (V ⊗ V) V).hom ≫ X ◁ (α_ V V V).hom =
        (α_ (X ⊗ V) V V).hom ≫ (α_ X V (V ⊗ V)).hom :=
      pentagon X V V V
    have hpinv : X ◁ (α_ V V V).inv ≫ (α_ X (V ⊗ V) V).inv ≫ (α_ X V V).inv ▷ V =
        (α_ X V (V ⊗ V)).inv ≫ (α_ (X ⊗ V) V V).inv := by
      rw [← cancel_epi ((α_ (X ⊗ V) V V).hom ≫ (α_ X V (V ⊗ V)).hom)]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
      rw [← Category.assoc, ← Category.assoc, ← hp]
      simp only [Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
        Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.hom_inv_id,
        id_whiskerRight]
    calc (α_ (X ⊗ V) V V).hom ≫ (X ⊗ V) ◁ R.iso.hom ≫ (α_ (X ⊗ V) V V).inv
        = (α_ (X ⊗ V) V V).hom ≫
            ((α_ X V (V ⊗ V)).hom ≫ X ◁ (V ◁ R.iso.hom) ≫ (α_ X V (V ⊗ V)).inv) ≫
            (α_ (X ⊗ V) V V).inv := by
          congr 2
          rw [← cancel_epi (α_ X V (V ⊗ V)).inv]
          simp only [Iso.inv_hom_id_assoc]
          exact (associator_inv_naturality_right X V R.iso.hom).symm
      _ = ((α_ (X ⊗ V) V V).hom ≫ (α_ X V (V ⊗ V)).hom) ≫
            X ◁ (V ◁ R.iso.hom) ≫
            ((α_ X V (V ⊗ V)).inv ≫ (α_ (X ⊗ V) V V).inv) := by simp only [Category.assoc]
      _ = ((α_ X V V).hom ▷ V ≫ (α_ X (V ⊗ V) V).hom ≫ X ◁ (α_ V V V).hom) ≫
            X ◁ (V ◁ R.iso.hom) ≫
            (X ◁ (α_ V V V).inv ≫ (α_ X (V ⊗ V) V).inv ≫
              (α_ X V V).inv ▷ V) := by rw [hp, hpinv]
      _ = (α_ X V V).hom ▷ V ≫ (α_ X (V ⊗ V) V).hom ≫
            X ◁ ((α_ V V V).hom ≫ V ◁ R.iso.hom ≫ (α_ V V V).inv) ≫
            (α_ X (V ⊗ V) V).inv ≫ (α_ X V V).inv ▷ V := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  ext1
  simp only [Iso.trans_hom, hG₁, hG₂, Category.assoc, Iso.inv_hom_id_assoc]
  have hyb : X ◁ R.leftIso.hom ≫ X ◁ R.rightIso.hom ≫ X ◁ R.leftIso.hom =
      X ◁ R.rightIso.hom ≫ X ◁ R.leftIso.hom ≫ X ◁ R.rightIso.hom := by
    have h := congrArg Iso.hom R.leftIso_braid_rightIso
    simp only [Iso.trans_hom] at h
    simpa only [MonoidalCategory.whiskerLeft_comp] using congrArg (X ◁ ·) h
  calc Φ.hom ≫ X ◁ R.leftIso.hom ≫ X ◁ R.rightIso.hom ≫ X ◁ R.leftIso.hom ≫ Φ.inv
      = Φ.hom ≫ (X ◁ R.leftIso.hom ≫ X ◁ R.rightIso.hom ≫ X ◁ R.leftIso.hom) ≫
          Φ.inv := by simp only [Category.assoc]
    _ = Φ.hom ≫ (X ◁ R.rightIso.hom ≫ X ◁ R.leftIso.hom ≫ X ◁ R.rightIso.hom) ≫
          Φ.inv := by rw [hyb]
    _ = Φ.hom ≫ X ◁ R.rightIso.hom ≫ X ◁ R.leftIso.hom ≫ X ◁ R.rightIso.hom ≫
          Φ.inv := by simp only [Category.assoc]

/-- Distant generators in `tensorPowerGenIso` commute (`|i - j| ≥ 2`). -/
theorem tensorPowerGenIso_comm {V : C} (R : YangBaxterOperator V) :
    ∀ (n : ℕ) {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      (tensorPowerGenIso R n i).hom ≫ (tensorPowerGenIso R n j).hom =
        (tensorPowerGenIso R n j).hom ≫ (tensorPowerGenIso R n i).hom
  | 0, i, _, _ => i.elim0
  | 1, i, _, _ => i.elim0
  | m + 2, i, j, hij => by
    have hcomm_aux : ∀ {a b : Fin (m + 1)}, (a : ℕ) + 2 ≤ b →
        (tensorPowerGenIso R (m + 2) a).hom ≫ (tensorPowerGenIso R (m + 2) b).hom =
          (tensorPowerGenIso R (m + 2) b).hom ≫ (tensorPowerGenIso R (m + 2) a).hom := by
      intro a b hab
      obtain ⟨a', rfl⟩ : ∃ a' : Fin m, a'.castSucc = a :=
        ⟨⟨a, by omega⟩, Fin.ext rfl⟩
      by_cases hb : (b : ℕ) = m
      · obtain rfl : b = Fin.last m := Fin.ext hb
        rcases m with _ | k
        · exact a'.elim0
        · obtain ⟨a'', rfl⟩ : ∃ a'' : Fin k, a''.castSucc = a' :=
            ⟨⟨a', by simp only [Fin.val_castSucc] at hab; omega⟩, Fin.ext rfl⟩
          rw [tensorPowerGenIso_castSucc, tensorPowerGenIso_last, tensorPowerGenIso_castSucc]
          exact whiskerRight_comm_associator_whiskerLeft _ _
      · obtain ⟨b', rfl⟩ : ∃ b' : Fin m, b'.castSucc = b :=
          ⟨⟨b, by omega⟩, Fin.ext rfl⟩
        rw [tensorPowerGenIso_castSucc, tensorPowerGenIso_castSucc]
        change (tensorPowerGenIso R (m + 1) a').hom ▷ V ≫
            (tensorPowerGenIso R (m + 1) b').hom ▷ V =
          (tensorPowerGenIso R (m + 1) b').hom ▷ V ≫
            (tensorPowerGenIso R (m + 1) a').hom ▷ V
        rw [← comp_whiskerRight, ← comp_whiskerRight,
          tensorPowerGenIso_comm R (m + 1) (Or.inl (by simpa using hab))]
    rcases hij with h1 | h2
    · exact hcomm_aux h1
    · exact (hcomm_aux h2).symm

/-- Adjacent generators in `tensorPowerGenIso` satisfy the Artin braid relation (`|i - j| = 1`). -/
theorem tensorPowerGenIso_braid {V : C} (R : YangBaxterOperator V) :
    ∀ (n : ℕ) {i j : Fin (n - 1)},
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      (tensorPowerGenIso R n i).hom ≫ (tensorPowerGenIso R n j).hom ≫
          (tensorPowerGenIso R n i).hom =
        (tensorPowerGenIso R n j).hom ≫ (tensorPowerGenIso R n i).hom ≫
          (tensorPowerGenIso R n j).hom
  | 0, i, _, _ => i.elim0
  | 1, i, _, _ => i.elim0
  | m + 2, i, j, hij => by
    have hbraid_aux : ∀ {a b : Fin (m + 1)}, (a : ℕ) + 1 = b →
        (tensorPowerGenIso R (m + 2) a).hom ≫ (tensorPowerGenIso R (m + 2) b).hom ≫
            (tensorPowerGenIso R (m + 2) a).hom =
          (tensorPowerGenIso R (m + 2) b).hom ≫ (tensorPowerGenIso R (m + 2) a).hom ≫
            (tensorPowerGenIso R (m + 2) b).hom := by
      intro a b hab
      obtain ⟨a', rfl⟩ : ∃ a' : Fin m, a'.castSucc = a :=
        ⟨⟨a, by omega⟩, Fin.ext rfl⟩
      by_cases hb : (b : ℕ) = m
      · obtain rfl : b = Fin.last m := Fin.ext hb
        rcases m with _ | k
        · exact a'.elim0
        · obtain rfl : a' = Fin.last k := by
            ext
            simp only [Fin.val_castSucc, Fin.val_last] at hab
            simp only [Fin.val_last]
            omega
          have h1 : tensorPowerGenIso R (k + 1 + 2) (Fin.last k).castSucc =
              whiskerRightIso (tensorPowerGenIso R (k + 2) (Fin.last k)) V :=
            tensorPowerGenIso_castSucc R (k + 1) (Fin.last k)
          have h2 : tensorPowerGenIso R (k + 2) (Fin.last k) =
              α_ (tensorPower V k) V V ≪≫ whiskerLeftIso (tensorPower V k) R.iso ≪≫
                (α_ (tensorPower V k) V V).symm := tensorPowerGenIso_last R k
          have h3 : tensorPowerGenIso R (k + 1 + 2) (Fin.last (k + 1)) =
              α_ (tensorPower V (k + 1)) V V ≪≫ whiskerLeftIso (tensorPower V (k + 1)) R.iso ≪≫
                (α_ (tensorPower V (k + 1)) V V).symm := tensorPowerGenIso_last R (k + 1)
          rw [h1, h2, h3]
          have hcb := congrArg Iso.hom (conjugate_braid_gen (X := tensorPower V k) R)
          simpa only [tensorPower_succ, Iso.trans_hom, Category.assoc] using hcb
      · obtain ⟨b', rfl⟩ : ∃ b' : Fin m, b'.castSucc = b := ⟨⟨b, by omega⟩, Fin.ext rfl⟩
        rw [tensorPowerGenIso_castSucc, tensorPowerGenIso_castSucc]
        change (tensorPowerGenIso R (m + 1) a').hom ▷ V ≫
            (tensorPowerGenIso R (m + 1) b').hom ▷ V ≫
            (tensorPowerGenIso R (m + 1) a').hom ▷ V =
          (tensorPowerGenIso R (m + 1) b').hom ▷ V ≫
            (tensorPowerGenIso R (m + 1) a').hom ▷ V ≫
            (tensorPowerGenIso R (m + 1) b').hom ▷ V
        rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight,
          tensorPowerGenIso_braid R (m + 1) (Or.inl (by simpa using hab))]
    rcases hij with h1 | h2
    · exact hbraid_aux h1
    · exact (hbraid_aux h2).symm

/-- The general `n`-strand Artin braid group representation
`TauCeti.BraidGroup n →* CategoryTheory.Aut (tensorPower V n)` induced by a Yang–Baxter
operator `R` on `V`. -/
def artinBraidRep {V : C} (R : YangBaxterOperator V) (n : ℕ) :
    TauCeti.BraidGroup n →* CategoryTheory.Aut (tensorPower V n) :=
  TauCeti.BraidGroup.lift
    (fun i ↦ CategoryTheory.Aut.of (tensorPowerGenIso R n i))
    (fun {i j} h ↦ by
      apply CategoryTheory.Aut.ext; ext1
      simpa only [CategoryTheory.Aut.mul_asIso, Iso.trans_hom] using
        (tensorPowerGenIso_comm R n h).symm)
    (fun {i j} h ↦ by
      apply CategoryTheory.Aut.ext; ext1
      have hb := (tensorPowerGenIso_braid R n h).symm
      simpa only [CategoryTheory.Aut.mul_asIso, Iso.trans_hom, Category.assoc] using hb.symm)

/-- Evaluation of `artinBraidRep R n` on the elementary braid `σ i`. -/
@[simp]
theorem artinBraidRep_sigma {V : C} (R : YangBaxterOperator V) (n : ℕ) (i : Fin (n - 1)) :
    (artinBraidRep R n (TauCeti.BraidGroup.sigma i)).asIso = tensorPowerGenIso R n i := by
  simp only [artinBraidRep, TauCeti.BraidGroup.lift_sigma]

/-- Far-commutativity of the `n`-strand braid representation (`|i - j| ≥ 2`). -/
theorem artinBraidRep_far_comm {V : C} (R : YangBaxterOperator V) (n : ℕ)
    {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    artinBraidRep R n (TauCeti.BraidGroup.sigma i) *
        artinBraidRep R n (TauCeti.BraidGroup.sigma j) =
      artinBraidRep R n (TauCeti.BraidGroup.sigma j) *
        artinBraidRep R n (TauCeti.BraidGroup.sigma i) := by
  simpa only [← map_mul] using
    congrArg (artinBraidRep R n) (TauCeti.BraidGroup.sigma_mul_sigma_comm h)

/-- Adjacent Artin braid relation in the `n`-strand braid representation (`|i - j| = 1`). -/
theorem artinBraidRep_braid_rel {V : C} (R : YangBaxterOperator V) (n : ℕ)
    {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    artinBraidRep R n (TauCeti.BraidGroup.sigma i * TauCeti.BraidGroup.sigma j *
        TauCeti.BraidGroup.sigma i) =
      artinBraidRep R n (TauCeti.BraidGroup.sigma j * TauCeti.BraidGroup.sigma i *
        TauCeti.BraidGroup.sigma j) :=
  congrArg (artinBraidRep R n) (TauCeti.BraidGroup.sigma_braid h)

end YangBaxterAndBraidRep

section RigidDualIdentities

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Uniqueness of right duals (evaluation form): any morphism `φ : Y₁ ⟶ Y₂` intertwining the
evaluation morphisms equals `(rightDualIso p₁ p₂).hom`. -/
theorem unique_rightDual_hom_of_evaluation {X Y₁ Y₂ : C}
    (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) {φ : Y₁ ⟶ Y₂}
    (h : φ ▷ X ≫ ε_ X Y₂ = ε_ X Y₁) :
    φ = (rightDualIso p₁ p₂).hom := by
  apply @ExactPairing.rightHom_ext C _ _ X Y₂ Y₁ p₂
  rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation, h]

private theorem rightDual_coevaluation_formula {X Y₁ Y₂ : C}
    (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) {ψ : Y₁ ⟶ Y₂}
    (h : η_ X Y₁ ≫ X ◁ ψ = η_ X Y₂) :
    ψ = (ρ_ Y₁).inv ≫ Y₁ ◁ η_ X Y₂ ≫ (α_ Y₁ X Y₂).inv ≫ ε_ X Y₁ ▷ Y₂ ≫ (λ_ Y₂).hom := by
  rw [← h]
  have hce : (ρ_ Y₁).inv ≫ Y₁ ◁ η_ X Y₁ ≫ (α_ Y₁ X Y₁).inv ≫ ε_ X Y₁ ▷ Y₁ ≫ (λ_ Y₁).hom =
      𝟙 Y₁ := by
    have ht := @CategoryTheory.ExactPairing.coevaluation_evaluation' C _ _ X Y₁ p₁
    change Y₁ ◁ η_ X Y₁ ≫ (α_ Y₁ X Y₁).inv ≫ ε_ X Y₁ ▷ Y₁ = (ρ_ Y₁).hom ≫ (λ_ Y₁).inv at ht
    rw [reassoc_of% ht, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  calc ψ = 𝟙 Y₁ ≫ ψ := (Category.id_comp ψ).symm
    _ = ((ρ_ Y₁).inv ≫ Y₁ ◁ η_ X Y₁ ≫ (α_ Y₁ X Y₁).inv ≫ ε_ X Y₁ ▷ Y₁ ≫
          (λ_ Y₁).hom) ≫ ψ := by rw [hce]
    _ = (ρ_ Y₁).inv ≫ Y₁ ◁ η_ X Y₁ ≫ (α_ Y₁ X Y₁).inv ≫ ε_ X Y₁ ▷ Y₁ ≫ 𝟙_ C ◁ ψ ≫
          (λ_ Y₂).hom := by simp only [Category.assoc, leftUnitor_naturality]
    _ = (ρ_ Y₁).inv ≫ Y₁ ◁ η_ X Y₁ ≫ (α_ Y₁ X Y₁).inv ≫ (Y₁ ⊗ X) ◁ ψ ≫ ε_ X Y₁ ▷ Y₂ ≫
          (λ_ Y₂).hom := by
        rw [← whisker_exchange_assoc]
    _ = (ρ_ Y₁).inv ≫ Y₁ ◁ (η_ X Y₁ ≫ X ◁ ψ) ≫ (α_ Y₁ X Y₂).inv ≫ ε_ X Y₁ ▷ Y₂ ≫
          (λ_ Y₂).hom := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
          associator_inv_naturality_right_assoc]

/-- Uniqueness of right duals (coevaluation form): any morphism `φ : Y₁ ⟶ Y₂` intertwining the
coevaluation morphisms equals `(rightDualIso p₁ p₂).hom`. -/
theorem unique_rightDual_hom_of_coevaluation {X Y₁ Y₂ : C}
    (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) {φ : Y₁ ⟶ Y₂}
    (h : η_ X Y₁ ≫ X ◁ φ = η_ X Y₂) :
    φ = (rightDualIso p₁ p₂).hom := by
  have hmate : η_ X Y₁ ≫ X ◁ (rightDualIso p₁ p₂).hom = η_ X Y₂ := by
    have hrm := @ExactPairing.coevaluation_comp_rightMate C _ _ X Y₂ X Y₁ p₂ p₁ (𝟙 X)
    change η_ X Y₁ ≫ X ◁ p₂.rightMate p₁ (𝟙 X) = η_ X Y₂ ≫ (𝟙 X) ▷ Y₂ at hrm
    rw [← ExactPairing.rightDualIso_hom p₁ p₂, id_whiskerRight, Category.comp_id] at hrm
    exact hrm
  exact (rightDual_coevaluation_formula p₁ p₂ h).trans
    (rightDual_coevaluation_formula p₁ p₂ hmate).symm

/-- Uniqueness of right duals up to **unique** pairing-preserving isomorphism. -/
theorem unique_rightDual_iso {X Y₁ Y₂ : C}
    (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) (φ : Y₁ ≅ Y₂)
    (h : φ.hom ▷ X ≫ ε_ X Y₂ = ε_ X Y₁) :
    φ = rightDualIso p₁ p₂ :=
  Iso.ext (unique_rightDual_hom_of_evaluation p₁ p₂ h)

/-- Uniqueness of left duals (evaluation form): any morphism `φ : X₁ ⟶ X₂` intertwining the
evaluation morphisms equals `(leftDualIso p₁ p₂).hom`. -/
theorem unique_leftDual_hom_of_evaluation {X₁ X₂ Y : C}
    (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) {φ : X₁ ⟶ X₂}
    (h : Y ◁ φ ≫ ε_ X₂ Y = ε_ X₁ Y) :
    φ = (leftDualIso p₁ p₂).hom := by
  apply @ExactPairing.leftDualHom_ext C _ _ X₂ Y X₁ p₂
  rw [ExactPairing.leftDualIso_hom, ExactPairing.leftMate_comp_evaluation, id_whiskerRight,
    Category.id_comp, h]

private theorem leftDual_coevaluation_formula {X₁ X₂ Y : C}
    (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) {ψ : X₁ ⟶ X₂}
    (h : η_ X₁ Y ≫ ψ ▷ Y = η_ X₂ Y) :
    ψ = (λ_ X₁).inv ≫ η_ X₂ Y ▷ X₁ ≫ (α_ X₂ Y X₁).hom ≫ X₂ ◁ ε_ X₁ Y ≫ (ρ_ X₂).hom := by
  rw [← h]
  have hec : (λ_ X₁).inv ≫ η_ X₁ Y ▷ X₁ ≫ (α_ X₁ Y X₁).hom ≫ X₁ ◁ ε_ X₁ Y ≫ (ρ_ X₁).hom =
      𝟙 X₁ := by
    have ht := @CategoryTheory.ExactPairing.evaluation_coevaluation' C _ _ X₁ Y p₁
    change η_ X₁ Y ▷ X₁ ≫ (α_ X₁ Y X₁).hom ≫ X₁ ◁ ε_ X₁ Y = (λ_ X₁).hom ≫ (ρ_ X₁).inv at ht
    rw [reassoc_of% ht, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  calc ψ = 𝟙 X₁ ≫ ψ := (Category.id_comp ψ).symm
    _ = ((λ_ X₁).inv ≫ η_ X₁ Y ▷ X₁ ≫ (α_ X₁ Y X₁).hom ≫ X₁ ◁ ε_ X₁ Y ≫
          (ρ_ X₁).hom) ≫ ψ := by rw [hec]
    _ = (λ_ X₁).inv ≫ η_ X₁ Y ▷ X₁ ≫ (α_ X₁ Y X₁).hom ≫ X₁ ◁ ε_ X₁ Y ≫ ψ ▷ 𝟙_ C ≫
          (ρ_ X₂).hom := by
        simp only [Category.assoc, rightUnitor_naturality]
    _ = (λ_ X₁).inv ≫ η_ X₁ Y ▷ X₁ ≫ (α_ X₁ Y X₁).hom ≫ ψ ▷ (Y ⊗ X₁) ≫ X₂ ◁ ε_ X₁ Y ≫
          (ρ_ X₂).hom := by
        rw [whisker_exchange_assoc]
    _ = (λ_ X₁).inv ≫ (η_ X₁ Y ≫ ψ ▷ Y) ▷ X₁ ≫ (α_ X₂ Y X₁).hom ≫ X₂ ◁ ε_ X₁ Y ≫
          (ρ_ X₂).hom := by
        simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]

/-- Uniqueness of left duals (coevaluation form): any morphism `φ : X₁ ⟶ X₂` intertwining the
coevaluation morphisms equals `(leftDualIso p₁ p₂).hom`. -/
theorem unique_leftDual_hom_of_coevaluation {X₁ X₂ Y : C}
    (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) {φ : X₁ ⟶ X₂}
    (h : η_ X₁ Y ≫ φ ▷ Y = η_ X₂ Y) :
    φ = (leftDualIso p₁ p₂).hom := by
  have hmate : η_ X₁ Y ≫ (leftDualIso p₁ p₂).hom ▷ Y = η_ X₂ Y := by
    have hlm := @ExactPairing.coevaluation_comp_leftMate C _ _ Y X₂ Y X₁ p₂ p₁ (𝟙 Y)
    change η_ X₁ Y ≫ p₂.leftMate p₁ (𝟙 Y) ▷ Y = η_ X₂ Y ≫ X₂ ◁ 𝟙 Y at hlm
    rw [← ExactPairing.leftDualIso_hom p₁ p₂, whiskerLeft_id, Category.comp_id] at hlm
    exact hlm
  exact (leftDual_coevaluation_formula p₁ p₂ h).trans
    (leftDual_coevaluation_formula p₁ p₂ hmate).symm

/-- Uniqueness of left duals up to **unique** pairing-preserving isomorphism. -/
theorem unique_leftDual_iso {X₁ X₂ Y : C}
    (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) (φ : X₁ ≅ X₂)
    (h : Y ◁ φ.hom ≫ ε_ X₂ Y = ε_ X₁ Y) :
    φ = leftDualIso p₁ p₂ :=
  Iso.ext (unique_leftDual_hom_of_evaluation p₁ p₂ h)

/-- Compatibility of `rightDualTensorIso X Y : (X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` with evaluation. -/
@[reassoc]
theorem rightDualTensorIso_eval_compat (X Y : C) [HasRightDual X] [HasRightDual Y]
    [HasRightDual (X ⊗ Y)] :
    (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫
        @ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor =
      ε_ (X ⊗ Y) (X ⊗ Y)ᘁ :=
  TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation (X := X) (Y := Y)

/-- Compatibility of `rightDualTensorIso X Y` with coevaluation. -/
@[reassoc]
theorem rightDualTensorIso_coeval_compat (X Y : C) [HasRightDual X] [HasRightDual Y]
    [HasRightDual (X ⊗ Y)] :
    η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom =
      @ExactPairing.coevaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor := by
  have hu := @ExactPairing.coevaluation_comp_rightMate C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)
    (X ⊗ Y) (X ⊗ Y)ᘁ ExactPairing.tensor HasRightDual.exact (𝟙 (X ⊗ Y))
  have hm : (rightDualTensorIso X Y).hom =
      @ExactPairing.rightMate C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) (X ⊗ Y) (X ⊗ Y)ᘁ
        ExactPairing.tensor HasRightDual.exact (𝟙 (X ⊗ Y)) := by
    apply @ExactPairing.rightHom_ext C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) (X ⊗ Y)ᘁ ExactPairing.tensor
    rw [rightDualTensorIso_eval_compat,
      @ExactPairing.rightMate_comp_evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) (X ⊗ Y)
        (X ⊗ Y)ᘁ ExactPairing.tensor HasRightDual.exact (𝟙 (X ⊗ Y)),
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  change η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫ (X ⊗ Y) ◁
      (@ExactPairing.rightMate C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) (X ⊗ Y) (X ⊗ Y)ᘁ
        ExactPairing.tensor HasRightDual.exact (𝟙 (X ⊗ Y))) =
    @ExactPairing.coevaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor ≫
      𝟙 (X ⊗ Y) ▷ (Yᘁ ⊗ Xᘁ) at hu
  rw [← hm, id_whiskerRight, Category.comp_id] at hu
  exact hu

/-- Uniqueness characterization of `rightDualTensorIso X Y`. -/
theorem rightDualTensorIso_unique {X Y : C} [HasRightDual X] [HasRightDual Y]
    [HasRightDual (X ⊗ Y)] (φ : (X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ)
    (h : φ.hom ▷ (X ⊗ Y) ≫
      @ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor =
        ε_ (X ⊗ Y) (X ⊗ Y)ᘁ) :
    φ = rightDualTensorIso X Y :=
  unique_rightDual_iso HasRightDual.exact ExactPairing.tensor φ h

end RigidDualIdentities

section RigidUnitDual

/-- Canonical isomorphism `(𝟙_ C)ᘁ ≅ 𝟙_ C` for a right dual of the monoidal unit. -/
@[expose]
def rightDualUnitIso (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [HasRightDual (𝟙_ C)] : (𝟙_ C)ᘁ ≅ 𝟙_ C :=
  rightDualIso HasRightDual.exact exactPairingUnit

/-- Evaluation compatibility of `rightDualUnitIso`. -/
@[reassoc]
theorem rightDualUnitIso_hom_whiskerRight_evaluation {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [HasRightDual (𝟙_ C)] :
    (rightDualUnitIso C).hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom = ε_ (𝟙_ C) (𝟙_ C)ᘁ := by
  have h := @ExactPairing.rightDualIso_hom_whiskerRight_evaluation C _ _ (𝟙_ C) (𝟙_ C)ᘁ (𝟙_ C)
    HasRightDual.exact exactPairingUnit
  change (rightDualUnitIso C).hom ▷ 𝟙_ C ≫
      @ExactPairing.evaluation C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit = ε_ (𝟙_ C) (𝟙_ C)ᘁ at h
  rw [← TauCeti.ExactPairing.unit_evaluation (C := C)]
  exact h

/-- Coevaluation compatibility of `rightDualUnitIso`. -/
@[reassoc]
theorem coevaluation_eq_whiskerLeft_rightDualUnitIso_inv {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [HasRightDual (𝟙_ C)] :
    η_ (𝟙_ C) (𝟙_ C)ᘁ = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (rightDualUnitIso C).inv := by
  have h := @ExactPairing.coevaluation_comp_rightMate C _ _ (𝟙_ C) (𝟙_ C)ᘁ (𝟙_ C) (𝟙_ C)
    HasRightDual.exact exactPairingUnit (𝟙 (𝟙_ C))
  change @ExactPairing.coevaluation C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit ≫
      𝟙_ C ◁ (@ExactPairing.rightMate C _ _ (𝟙_ C) (𝟙_ C)ᘁ (𝟙_ C) (𝟙_ C)
        HasRightDual.exact exactPairingUnit (𝟙 (𝟙_ C))) =
    η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (𝟙 (𝟙_ C)) ▷ (𝟙_ C)ᘁ at h
  rw [← ExactPairing.rightDualIso_inv HasRightDual.exact exactPairingUnit,
    id_whiskerRight, Category.comp_id, TauCeti.ExactPairing.unit_coevaluation] at h
  exact h.symm

end RigidUnitDual

section RigidAdjunctions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensor–right-dual adjunction `- ⊗ X ⊣ - ⊗ Xᘁ`. -/
@[expose]
def tensorRightAdjunction (X : C) [HasRightDual X] : tensorRight X ⊣ tensorRight Xᘁ :=
  CategoryTheory.tensorRightAdjunction X Xᘁ

/-- `homEquiv` formula for `tensorRightAdjunction`. -/
theorem tensorRightAdjunction_homEquiv_apply (X : C) [HasRightDual X] {Y Z : C}
    (f : Y ⊗ X ⟶ Z) :
    (tensorRightAdjunction X).homEquiv Y Z f =
      (ρ_ Y).inv ≫ Y ◁ η_ X Xᘁ ≫ (α_ Y X Xᘁ).inv ≫ f ▷ Xᘁ := by
  simp only [tensorRightAdjunction, CategoryTheory.tensorRightAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk]

/-- Inverse `homEquiv` formula for `tensorRightAdjunction`. -/
theorem tensorRightAdjunction_homEquiv_symm_apply (X : C) [HasRightDual X] {Y Z : C}
    (g : Y ⟶ Z ⊗ Xᘁ) :
    ((tensorRightAdjunction X).homEquiv Y Z).symm g =
      g ▷ X ≫ (α_ Z Xᘁ X).hom ≫ Z ◁ ε_ X Xᘁ ≫ (ρ_ Z).hom := by
  simp only [tensorRightAdjunction, CategoryTheory.tensorRightAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv, tensorRightHomEquiv, Equiv.coe_fn_symm_mk]

/-- Unit component of `tensorRightAdjunction`. -/
@[simp]
theorem tensorRightAdjunction_unit_app (X : C) [HasRightDual X] (Y : C) :
    (tensorRightAdjunction X).unit.app Y =
      (ρ_ Y).inv ≫ Y ◁ η_ X Xᘁ ≫ (α_ Y X Xᘁ).inv := by
  simp only [tensorRightAdjunction, CategoryTheory.tensorRightAdjunction,
    Adjunction.mkOfHomEquiv_unit_app]
  change (ρ_ Y).inv ≫ Y ◁ η_ X Xᘁ ≫ (α_ Y X Xᘁ).inv ≫ (𝟙 (Y ⊗ X)) ▷ Xᘁ = _
  simp only [id_whiskerRight, Category.comp_id]

/-- Counit component of `tensorRightAdjunction`. -/
@[simp]
theorem tensorRightAdjunction_counit_app (X : C) [HasRightDual X] (Z : C) :
    (tensorRightAdjunction X).counit.app Z =
      (α_ Z Xᘁ X).hom ≫ Z ◁ ε_ X Xᘁ ≫ (ρ_ Z).hom := by
  simp only [tensorRightAdjunction, CategoryTheory.tensorRightAdjunction,
    Adjunction.mkOfHomEquiv_counit_app]
  change (𝟙 (Z ⊗ Xᘁ)) ▷ X ≫ (α_ Z Xᘁ X).hom ≫ Z ◁ ε_ X Xᘁ ≫ (ρ_ Z).hom = _
  simp only [id_whiskerRight, Category.id_comp]

/-- Tensor–left-dual adjunction `X ⊗ - ⊣ ᘁX ⊗ -`. -/
@[expose]
def tensorLeftAdjunction (X : C) [HasLeftDual X] : tensorLeft X ⊣ tensorLeft (ᘁX) :=
  CategoryTheory.tensorLeftAdjunction (ᘁX) X

/-- `homEquiv` formula for `tensorLeftAdjunction`. -/
theorem tensorLeftAdjunction_homEquiv_apply (X : C) [HasLeftDual X] {Y Z : C}
    (f : X ⊗ Y ⟶ Z) :
    (tensorLeftAdjunction X).homEquiv Y Z f =
      (λ_ Y).inv ≫ η_ (ᘁX) X ▷ Y ≫ (α_ (ᘁX) X Y).hom ≫ (ᘁX) ◁ f := by
  simp only [tensorLeftAdjunction, CategoryTheory.tensorLeftAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv, tensorLeftHomEquiv, Equiv.coe_fn_mk]

/-- Inverse `homEquiv` formula for `tensorLeftAdjunction`. -/
theorem tensorLeftAdjunction_homEquiv_symm_apply (X : C) [HasLeftDual X] {Y Z : C}
    (g : Y ⟶ (ᘁX) ⊗ Z) :
    ((tensorLeftAdjunction X).homEquiv Y Z).symm g =
      X ◁ g ≫ (α_ X (ᘁX) Z).inv ≫ ε_ (ᘁX) X ▷ Z ≫ (λ_ Z).hom := by
  simp only [tensorLeftAdjunction, CategoryTheory.tensorLeftAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]

/-- Unit component of `tensorLeftAdjunction`. -/
@[simp]
theorem tensorLeftAdjunction_unit_app (X : C) [HasLeftDual X] (Y : C) :
    (tensorLeftAdjunction X).unit.app Y =
      (λ_ Y).inv ≫ η_ (ᘁX) X ▷ Y ≫ (α_ (ᘁX) X Y).hom :=
  TauCeti.tensorLeftAdjunction_unit_app (ᘁX) X Y

/-- Counit component of `tensorLeftAdjunction`. -/
@[simp]
theorem tensorLeftAdjunction_counit_app (X : C) [HasLeftDual X] (Z : C) :
    (tensorLeftAdjunction X).counit.app Z =
      (α_ X (ᘁX) Z).inv ≫ ε_ (ᘁX) X ▷ Z ≫ (λ_ Z).hom :=
  TauCeti.tensorLeftAdjunction_counit_app (ᘁX) X Z

end RigidAdjunctions

section CategoricalTraceAndQuantumDim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section SymmetricTrace

variable [SymmetricCategory C]

/-- The **categorical trace** `tr(f) : 𝟙_ C ⟶ 𝟙_ C` of an endomorphism `f : X ⟶ X` in a
symmetric monoidal category with a right dual `Xᘁ`, defined as the braided trace loop
`η_ X Xᘁ ≫ f ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ`. -/
noncomputable def symmetricDualCategoricalTrace {X : C} [HasRightDual X] (f : X ⟶ X) :
    𝟙_ C ⟶ 𝟙_ C :=
  η_ X Xᘁ ≫ f ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ

/-- Defining formula for `symmetricDualCategoricalTrace`. -/
theorem symmetricDual_categoricalTrace_def {X : C} [HasRightDual X] (f : X ⟶ X) :
    symmetricDualCategoricalTrace f = η_ X Xᘁ ≫ f ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ :=
  (rfl)

/-- The **quantum dimension** of an object `X` with a right dual in a symmetric monoidal category,
defined as the categorical trace of `𝟙 X`. -/
noncomputable def symmetricDualQuantumDim (X : C) [HasRightDual X] : 𝟙_ C ⟶ 𝟙_ C :=
  symmetricDualCategoricalTrace (𝟙 X)

/-- Defining formula for `symmetricDualQuantumDim`. -/
theorem symmetricDualQuantumDim_def (X : C) [HasRightDual X] :
    symmetricDualQuantumDim X = η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  simp only [symmetricDualQuantumDim, symmetricDual_categoricalTrace_def, id_whiskerRight,
    Category.id_comp]

/-- The categorical trace of the identity morphism equals the quantum dimension. -/
@[simp]
theorem symmetricDual_categoricalTrace_id (X : C) [HasRightDual X] :
    symmetricDualCategoricalTrace (𝟙 X) = symmetricDualQuantumDim X :=
  (rfl)

/-- Alternative left-whiskered formula for `symmetricDualCategoricalTrace`. -/
theorem symmetricDual_categoricalTrace_eq_whiskerLeft {X : C} [HasRightDual X] (f : X ⟶ X) :
    symmetricDualCategoricalTrace f = η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ f ≫ ε_ X Xᘁ := by
  rw [symmetricDual_categoricalTrace_def, braiding_naturality_left_assoc]

/-- Exact agreement between `symmetricDualCategoricalTrace` and `TauCeti.trace` in a symmetric
rigid category. -/
@[simp]
theorem symmetricDual_categoricalTrace_eq_tauCeti_trace [RigidCategory C] {X : C} (f : X ⟶ X) :
    symmetricDualCategoricalTrace f = TauCeti.trace f := by
  rw [symmetricDual_categoricalTrace_def, TauCeti.trace_eq_braiding]

/-- Exact agreement between `symmetricDualQuantumDim` and `TauCeti.quantumDim` in a symmetric
rigid category. -/
@[simp]
theorem symmetricDualQuantumDim_eq_tauCeti_quantumDim [RigidCategory C] (X : C) :
    symmetricDualQuantumDim X = TauCeti.quantumDim X := by
  rw [← symmetricDual_categoricalTrace_id, symmetricDual_categoricalTrace_eq_tauCeti_trace,
    TauCeti.trace_id]

/-- Cyclicity of `symmetricDualCategoricalTrace` requiring only right duals on `X` and `Y`. -/
theorem symmetricDual_categoricalTrace_comm {X Y : C} [HasRightDual X] [HasRightDual Y]
    (f : X ⟶ Y) (g : Y ⟶ X) :
    symmetricDualCategoricalTrace (f ≫ g) = symmetricDualCategoricalTrace (g ≫ f) := by
  calc symmetricDualCategoricalTrace (f ≫ g)
      = (η_ X Xᘁ ≫ f ▷ Xᘁ) ≫ g ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
        simp only [symmetricDual_categoricalTrace_def, comp_whiskerRight, Category.assoc]
    _ = (η_ Y Yᘁ ≫ Y ◁ fᘁ) ≫ g ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
        rw [← coevaluation_comp_rightAdjointMate f]
    _ = η_ Y Yᘁ ≫ (Y ◁ fᘁ ≫ g ▷ Xᘁ) ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by simp only [Category.assoc]
    _ = η_ Y Yᘁ ≫ g ▷ Yᘁ ≫ (X ◁ fᘁ ≫ (β_ X Xᘁ).hom) ≫ ε_ X Xᘁ := by
        rw [whisker_exchange]; simp only [Category.assoc]
    _ = η_ Y Yᘁ ≫ g ▷ Yᘁ ≫ (β_ X Yᘁ).hom ≫ (fᘁ ▷ X ≫ ε_ X Xᘁ) := by
        rw [braiding_naturality_right]; simp only [Category.assoc]
    _ = η_ Y Yᘁ ≫ g ▷ Yᘁ ≫ ((β_ X Yᘁ).hom ≫ Yᘁ ◁ f) ≫ ε_ Y Yᘁ := by
        rw [rightAdjointMate_comp_evaluation f]; simp only [Category.assoc]
    _ = η_ Y Yᘁ ≫ g ▷ Yᘁ ≫ (f ▷ Yᘁ ≫ (β_ Y Yᘁ).hom) ≫ ε_ Y Yᘁ := by
        rw [← braiding_naturality_left]
    _ = symmetricDualCategoricalTrace (g ≫ f) := by
        simp only [symmetricDual_categoricalTrace_def, comp_whiskerRight, Category.assoc]

/-- Isomorphism invariance of `symmetricDualCategoricalTrace`. -/
@[simp]
theorem symmetricDual_categoricalTrace_conj {X Y : C} [HasRightDual X] [HasRightDual Y]
    (i : X ≅ Y) (f : X ⟶ X) :
    symmetricDualCategoricalTrace (i.inv ≫ f ≫ i.hom) = symmetricDualCategoricalTrace f := by
  rw [symmetricDual_categoricalTrace_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Isomorphism invariance of `symmetricDualQuantumDim`. -/
theorem symmetricDualQuantumDim_congr {X Y : C} [HasRightDual X] [HasRightDual Y]
    (i : X ≅ Y) : symmetricDualQuantumDim X = symmetricDualQuantumDim Y := by
  simpa only [symmetricDual_categoricalTrace_id, Iso.inv_hom_id] using
    (symmetricDual_categoricalTrace_conj i (𝟙 X)).symm.trans (by simp)

/-- Unit normalization of `symmetricDualCategoricalTrace` for `a : 𝟙_ C ⟶ 𝟙_ C`. -/
@[simp]
theorem symmetricDual_categoricalTrace_unit [HasRightDual (𝟙_ C)] (a : 𝟙_ C ⟶ 𝟙_ C) :
    symmetricDualCategoricalTrace a = a := by
  rw [symmetricDual_categoricalTrace_def]
  have h1 : η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ a ▷ (𝟙_ C)ᘁ ≫ (β_ (𝟙_ C) (𝟙_ C)ᘁ).hom ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ =
      η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (β_ (𝟙_ C) (𝟙_ C)ᘁ).hom ≫ (𝟙_ C)ᘁ ◁ a ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ := by
    rw [braiding_naturality_left_assoc]
  have h2 : (𝟙_ C)ᘁ ◁ a ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ = ε_ (𝟙_ C) (𝟙_ C)ᘁ ≫ a := by
    rw [← rightDualUnitIso_hom_whiskerRight_evaluation]
    calc (𝟙_ C)ᘁ ◁ a ≫ (rightDualUnitIso C).hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom
        = (rightDualUnitIso C).hom ▷ 𝟙_ C ≫ (𝟙_ C) ◁ a ≫ (ρ_ (𝟙_ C)).hom := by
          rw [← whisker_exchange_assoc]
      _ = (rightDualUnitIso C).hom ▷ 𝟙_ C ≫ 𝟙_ C ◁ a ≫ (λ_ (𝟙_ C)).hom := by rw [unitors_equal]
      _ = (rightDualUnitIso C).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ a := by rw [leftUnitor_naturality]
      _ = (rightDualUnitIso C).hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom ≫ a := by rw [unitors_equal]
      _ = ((rightDualUnitIso C).hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom) ≫ a := by simp only [Category.assoc]
  have h3 : η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (β_ (𝟙_ C) (𝟙_ C)ᘁ).hom ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ =
      𝟙 (𝟙_ C) := by
    rw [coevaluation_eq_whiskerLeft_rightDualUnitIso_inv,
      ← rightDualUnitIso_hom_whiskerRight_evaluation]
    calc ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (rightDualUnitIso C).inv) ≫ (β_ (𝟙_ C) (𝟙_ C)ᘁ).hom ≫
          (rightDualUnitIso C).hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom
        = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (rightDualUnitIso C).inv ≫
            𝟙_ C ◁ (rightDualUnitIso C).hom) ≫ (β_ (𝟙_ C) (𝟙_ C)).hom ≫
            (ρ_ (𝟙_ C)).hom := by
          simp only [Category.assoc, braiding_naturality_right_assoc]
      _ = (ρ_ (𝟙_ C)).inv ≫ (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom := by
          rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
            Category.id_comp]
      _ = (ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom := by rw [braiding_rightUnitor]
      _ = 𝟙 (𝟙_ C) := by rw [unitors_equal, Iso.inv_hom_id]
  rw [h1, h2]
  simp only [← Category.assoc] at h3 ⊢
  rw [h3, Category.id_comp]

/-- Dual invariance of `symmetricDualCategoricalTrace`. -/
@[simp]
theorem symmetricDual_categoricalTrace_rightAdjointMate {X : C}
    [HasRightDual X] [HasRightDual Xᘁ] (f : X ⟶ X) :
    symmetricDualCategoricalTrace (fᘁ) = symmetricDualCategoricalTrace f := by
  rw [symmetricDual_categoricalTrace_def, symmetricDual_categoricalTrace_eq_whiskerLeft]
  have h1 : fᘁ ▷ (Xᘁ : C)ᘁ ≫ (β_ Xᘁ (Xᘁ : C)ᘁ).hom ≫ ε_ (Xᘁ : C) (Xᘁ : C)ᘁ =
      Xᘁ ◁ (TauCeti.drinfeldIso X).inv ≫ Xᘁ ◁ f ≫ ε_ X Xᘁ := by
    rw [← TauCeti.drinfeldIso_inv_comp_evaluation (X := X)]
    calc fᘁ ▷ (Xᘁ : C)ᘁ ≫ (β_ Xᘁ (Xᘁ : C)ᘁ).hom ≫ (β_ (Xᘁ : C)ᘁ Xᘁ).hom ≫
          Xᘁ ◁ (TauCeti.drinfeldIso X).inv ≫ ε_ X Xᘁ
        = fᘁ ▷ (Xᘁ : C)ᘁ ≫ Xᘁ ◁ (TauCeti.drinfeldIso X).inv ≫
            ε_ X Xᘁ := by rw [SymmetricCategory.symmetry_assoc]
      _ = Xᘁ ◁ (TauCeti.drinfeldIso X).inv ≫ fᘁ ▷ X ≫
            ε_ X Xᘁ := by rw [← whisker_exchange_assoc]
      _ = Xᘁ ◁ (TauCeti.drinfeldIso X).inv ≫ Xᘁ ◁ f ≫
            ε_ X Xᘁ := by rw [rightAdjointMate_comp_evaluation]
  rw [h1, TauCeti.coevaluation_comp_drinfeldIso_inv_assoc,
    ← SymmetricCategory.braiding_swap_eq_inv_braiding]

/-- Tensor multiplicativity of `symmetricDualCategoricalTrace` in a symmetric rigid category. -/
theorem symmetricDual_categoricalTrace_tensorHom [RigidCategory C] {X Y : C}
    (f : X ⟶ X) (g : Y ⟶ Y) :
    symmetricDualCategoricalTrace (f ⊗ₘ g) =
      symmetricDualCategoricalTrace f ≫ symmetricDualCategoricalTrace g := by
  simp only [symmetricDual_categoricalTrace_eq_tauCeti_trace, TauCeti.trace_tensorHom]

/-- Headline theorem combining **cyclicity**, **tensor multiplicativity**,
**isomorphism invariance**, **unit normalization**, **dual invariance**, and **agreement with
`TauCeti.trace` and `TauCeti.quantumDim`** in a symmetric rigid category. -/
theorem categoricalTrace_cyclicity_and_multiplicativity [RigidCategory C] :
    (∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X),
      symmetricDualCategoricalTrace (f ≫ g) = symmetricDualCategoricalTrace (g ≫ f)) ∧
    (∀ {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y),
      symmetricDualCategoricalTrace (f ⊗ₘ g) =
        symmetricDualCategoricalTrace f ≫ symmetricDualCategoricalTrace g) ∧
    (∀ {X Y : C} (i : X ≅ Y) (f : X ⟶ X),
      symmetricDualCategoricalTrace (i.inv ≫ f ≫ i.hom) = symmetricDualCategoricalTrace f) ∧
    (∀ (a : 𝟙_ C ⟶ 𝟙_ C), symmetricDualCategoricalTrace a = a) ∧
    (∀ {X : C} (f : X ⟶ X),
      symmetricDualCategoricalTrace (fᘁ) = symmetricDualCategoricalTrace f) ∧
    (∀ {X : C} (f : X ⟶ X), symmetricDualCategoricalTrace f = TauCeti.trace f) ∧
    (∀ (X : C), symmetricDualQuantumDim X = TauCeti.quantumDim X) :=
  ⟨fun f g ↦ symmetricDual_categoricalTrace_comm f g,
   fun f g ↦ symmetricDual_categoricalTrace_tensorHom f g,
   fun i f ↦ symmetricDual_categoricalTrace_conj i f,
   fun a ↦ symmetricDual_categoricalTrace_unit a,
   fun f ↦ symmetricDual_categoricalTrace_rightAdjointMate f,
   fun f ↦ symmetricDual_categoricalTrace_eq_tauCeti_trace f,
   fun X ↦ symmetricDualQuantumDim_eq_tauCeti_quantumDim X⟩

/-- In a symmetric rigid category, the canonical pivotal left and right traces coincide with
`symmetricDualCategoricalTrace`. -/
theorem pivotal_leftTrace_eq_rightTrace_of_symmetric [RigidCategory C] {X : C} (f : X ⟶ X) :
    TauCeti.leftTrace f = TauCeti.rightTrace f ∧
      TauCeti.leftTrace f = symmetricDualCategoricalTrace f ∧
      TauCeti.rightTrace f = symmetricDualCategoricalTrace f := by
  refine ⟨TauCeti.leftTrace_eq_rightTrace_of_symmetric f, ?_, ?_⟩
  · rw [← TauCeti.trace_eq_leftTrace, symmetricDual_categoricalTrace_eq_tauCeti_trace]
  · rw [← TauCeti.trace_eq_rightTrace, symmetricDual_categoricalTrace_eq_tauCeti_trace]

end SymmetricTrace

section RibbonTrace

variable [BraidedCategory C] [RigidCategory C]

/-- In a ribbon category with its induced pivotal and spherical structure `pivotalOfBalanced`,
the left and right traces agree. -/
theorem ribbon_leftTrace_eq_rightTrace {X : C} (f : X ⟶ X)
    [TauCeti.BalancedCategory C] [TauCeti.RibbonCategory C] :
    @TauCeti.leftTrace C _ _ _ (TauCeti.pivotalOfBalanced C) X f =
      @TauCeti.rightTrace C _ _ _ (TauCeti.pivotalOfBalanced C) X f :=
  TauCeti.leftTrace_eq_rightTrace_pivotalOfBalanced f

/-- Ribbon categorical trace formula in terms of the twist and braiding. -/
theorem ribbon_trace_eq_braiding_twist {X : C} (f : X ⟶ X)
    [TauCeti.BalancedCategory C] [TauCeti.RibbonCategory C] :
    @TauCeti.trace C _ _ _ (TauCeti.pivotalOfBalanced C)
        (TauCeti.sphericalCategory_pivotalOfBalanced) X f =
      η_ X Xᘁ ≫ f ▷ Xᘁ ≫ TauCeti.BalancedCategory.twist.hom.app X ▷ Xᘁ ≫
        (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  rw [@TauCeti.trace_eq_rightTrace C _ _ _ (TauCeti.pivotalOfBalanced C)
      TauCeti.sphericalCategory_pivotalOfBalanced,
    TauCeti.rightTrace_pivotalOfBalanced]

/-- Ribbon quantum dimension formula in terms of the twist and braiding. -/
theorem ribbon_quantumDim_eq_twist_trace (X : C)
    [TauCeti.BalancedCategory C] [TauCeti.RibbonCategory C] :
    @TauCeti.quantumDim C _ _ _ (TauCeti.pivotalOfBalanced C)
        (TauCeti.sphericalCategory_pivotalOfBalanced) X =
      η_ X Xᘁ ≫ TauCeti.BalancedCategory.twist.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  rw [← @TauCeti.trace_id C _ _ _ (TauCeti.pivotalOfBalanced C)
    TauCeti.sphericalCategory_pivotalOfBalanced]
  simpa only [id_whiskerRight, Category.id_comp] using ribbon_trace_eq_braiding_twist (𝟙 X)

end RibbonTrace

end CategoricalTraceAndQuantumDim

section FGModuleCatTrace

open Module

/-- **Main linear-algebraic bridge**: in `FGModuleCat 𝕜`, the categorical trace of an endomorphism
`f : V ⟶ V` equals `LinearMap.trace 𝕜 V f.hom.hom` (acting by scalar multiplication on the unit
object, and evaluated at `1 : 𝕜`). -/
theorem finiteDimVec_categoricalTrace_eq_linearTrace {𝕜 : Type u} [Field 𝕜]
    {V : FGModuleCat.{u} 𝕜} (f : V ⟶ V) :
    (symmetricDualCategoricalTrace f).hom.hom (1 : 𝕜) = LinearMap.trace 𝕜 V f.hom.hom ∧
      symmetricDualCategoricalTrace f =
        LinearMap.trace 𝕜 V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat 𝕜)) ∧
      (symmetricDualQuantumDim V).hom.hom (1 : 𝕜) = (Module.finrank 𝕜 V : 𝕜) ∧
      symmetricDualQuantumDim V =
        (Module.finrank 𝕜 V : 𝕜) • 𝟙 (𝟙_ (FGModuleCat 𝕜)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [symmetricDual_categoricalTrace_eq_tauCeti_trace, FGModuleCat.trace_hom_hom_one]
  · rw [symmetricDual_categoricalTrace_eq_tauCeti_trace, FGModuleCat.trace_eq_smul]
  · rw [symmetricDualQuantumDim_eq_tauCeti_quantumDim, FGModuleCat.quantumDim_hom_hom_one]
  · rw [symmetricDualQuantumDim_eq_tauCeti_quantumDim, FGModuleCat.quantumDim_eq_smul]

/-- In `FGModuleCat 𝕜`, the categorical trace evaluated at `1` equals `Matrix.trace` in any finite
basis of `V`. -/
theorem finiteDimVec_categoricalTrace_eq_matrixTrace {𝕜 : Type u} [Field 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : FGModuleCat.{u} 𝕜} (b : Basis ι 𝕜 V) (f : V ⟶ V) :
    (symmetricDualCategoricalTrace f).hom.hom (1 : 𝕜) =
      Matrix.trace (LinearMap.toMatrix b b f.hom.hom) := by
  rw [(finiteDimVec_categoricalTrace_eq_linearTrace f).1,
    LinearMap.trace_eq_matrix_trace 𝕜 b f.hom.hom]

/-- For a square matrix `A : Matrix (Fin n) (Fin n) 𝕜`, the categorical trace of `A.toLin'` in
`FGModuleCat 𝕜` evaluated at `1` equals `A.trace`. -/
theorem finiteDimVec_matrix_categoricalTrace_eq_matrixTrace {𝕜 : Type u} [Field 𝕜]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    (symmetricDualCategoricalTrace
      (FGModuleCat.ofHom (Matrix.toLin' A) :
        FGModuleCat.of 𝕜 (Fin n → 𝕜) ⟶ FGModuleCat.of 𝕜 (Fin n → 𝕜))).hom.hom (1 : 𝕜) =
      A.trace := by
  rw [(finiteDimVec_categoricalTrace_eq_linearTrace _).1, FGModuleCat.hom_hom_ofHom,
    Matrix.trace_toLin'_eq]

end FGModuleCatTrace

section NonVacuityWitnesses

/-- Concrete non-vacuity witness for categorical trace and quantum dimension in `FGModuleCat ℚ`:
the diagonal endomorphism `diag(2, 3)` on `ℚ²` is non-scalar, has categorical trace `5`, and
`ℚ²` has quantum dimension `2`. -/
private theorem witness_fgModuleCat_trace_and_quantumDim :
    let V : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
    let f : V ⟶ V := FGModuleCat.ofHom (Matrix.toLin' (Matrix.diagonal ![2, 3]))
    f ≠ (2 : ℚ) • 𝟙 V ∧
      (symmetricDualCategoricalTrace f).hom.hom (1 : ℚ) = (5 : ℚ) ∧
      (symmetricDualQuantumDim V).hom.hom (1 : ℚ) = (2 : ℚ) := by
  intro V f
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun g : V ⟶ V ↦ g.hom.hom (fun i ↦ if i = 1 then 1 else 0) 1) h
    have hlhs : f.hom.hom (fun i ↦ if i = 1 then 1 else 0) 1 = 3 := by
      dsimp only [f]
      rw [FGModuleCat.hom_hom_ofHom, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      norm_num
    have hrhs : ((2 : ℚ) • 𝟙 V).hom.hom (fun i ↦ if i = 1 then 1 else 0) 1 = 2 := by
      rw [FGModuleCat.hom_hom_smul, FGModuleCat.hom_hom_id]
      change ((2 : ℚ) * (if (1 : Fin 2) = 1 then (1 : ℚ) else 0)) = 2
      norm_num
    rw [hlhs, hrhs] at h0
    norm_num at h0
  · dsimp only [f]
    rw [finiteDimVec_matrix_categoricalTrace_eq_matrixTrace, Matrix.trace_diagonal]
    norm_num
  · rw [(finiteDimVec_categoricalTrace_eq_linearTrace (𝟙 V)).2.2.1]
    simp [V]

/-- Concrete non-vacuity witness for the 3-strand Artin braid representation on `(V ⊗ V) ⊗ V` in
`FGModuleCat ℚ` with `V = ℚ²`, showing that the images of `σ₀` and `σ₁` do not commute. -/
private theorem witness_artinBraid3Rep_nonabelian :
    let V : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
    let R : YangBaxterOperator V := YangBaxterOperator.ofBraiding V
    let ρ := artinBraid3Rep R
    ρ (TauCeti.BraidGroup.sigma 0) * ρ (TauCeti.BraidGroup.sigma 1) ≠
      ρ (TauCeti.BraidGroup.sigma 1) * ρ (TauCeti.BraidGroup.sigma 0) := by
  intro V R ρ hcomm
  let e₀ : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℚ := fun i ↦ if i = 1 then 1 else 0
  let x : TensorProduct ℚ (TensorProduct ℚ V V) V := (e₀ ⊗ₜ[ℚ] e₀) ⊗ₜ[ℚ] e₁
  have hx := congrArg (fun g : CategoryTheory.Aut ((V ⊗ V) ⊗ V) ↦ g.asIso.hom.hom.hom x) hcomm
  let ev₀ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 0
  let ev₁ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 1
  let φ : TensorProduct ℚ (TensorProduct ℚ V V) V →ₗ[ℚ] ℚ :=
    (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
      TensorProduct.map ((TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ TensorProduct.map ev₀ ev₁) ev₀
  have hφ := congrArg φ hx
  simp only [CategoryTheory.Aut.mul_asIso, Iso.trans_hom, FGModuleCat.hom_hom_comp,
    LinearMap.comp_apply] at hφ
  have h0_hom : (ρ (TauCeti.BraidGroup.sigma 0)).asIso.hom.hom.hom =
      (TensorProduct.comm ℚ V V).toLinearMap.rTensor V := by
    rw [artinBraid3Rep_sigma_zero_hom]
    simp only [R, YangBaxterOperator.ofBraiding_iso, FGModuleCat.whiskerRight_hom_hom]
    exact congrArg (LinearMap.rTensor V) (FGModuleCat.braiding_hom_hom_hom V V)
  have h1_hom : (ρ (TauCeti.BraidGroup.sigma 1)).asIso.hom.hom.hom =
      (TensorProduct.assoc ℚ V V V).symm.toLinearMap ∘ₗ
        (TensorProduct.comm ℚ V V).toLinearMap.lTensor V ∘ₗ
        (TensorProduct.assoc ℚ V V V).toLinearMap := by
    rw [artinBraid3Rep_sigma_one_hom]
    simp only [R, YangBaxterOperator.ofBraiding_iso, FGModuleCat.hom_hom_comp]
    have hcomm_braid : (β_ V V).hom.hom.hom = (TensorProduct.comm ℚ V V).toLinearMap :=
      FGModuleCat.braiding_hom_hom_hom V V
    have hl : (V ◁ (β_ V V).hom).hom.hom = (TensorProduct.comm ℚ V V).toLinearMap.lTensor V :=
      congrArg (LinearMap.lTensor V) hcomm_braid
    exact congrArg (fun m ↦
      (TensorProduct.assoc ℚ V V V).symm.toLinearMap ∘ₗ m ∘ₗ
        (TensorProduct.assoc ℚ V V V).toLinearMap) hl
  rw [h0_hom, h1_hom] at hφ
  simp only [LinearMap.comp_apply] at hφ
  have hlhs : φ ((TensorProduct.comm ℚ V V).toLinearMap.rTensor V
      ((TensorProduct.assoc ℚ V V V).symm.toLinearMap
        ((TensorProduct.comm ℚ V V).toLinearMap.lTensor V
          ((TensorProduct.assoc ℚ V V V).toLinearMap x)))) = 0 := by
    dsimp only [x, φ, ev₀, ev₁, e₀, e₁]
    simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
    norm_num [LinearMap.proj]
  have hrhs : φ ((TensorProduct.assoc ℚ V V V).symm.toLinearMap
      ((TensorProduct.comm ℚ V V).toLinearMap.lTensor V
        ((TensorProduct.assoc ℚ V V V).toLinearMap
          ((TensorProduct.comm ℚ V V).toLinearMap.rTensor V x)))) = 1 := by
    dsimp only [x, φ, ev₀, ev₁, e₀, e₁]
    simp only [LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_symm_tmul]
    norm_num [LinearMap.proj]
  rw [hlhs, hrhs] at hφ
  norm_num at hφ

end NonVacuityWitnesses

end PaperLib.CategoryTheory.Braided.RigidTrace
