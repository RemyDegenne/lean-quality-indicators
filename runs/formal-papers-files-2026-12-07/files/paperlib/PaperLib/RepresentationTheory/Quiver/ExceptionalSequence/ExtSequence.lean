module

public import TauCeti.RepresentationTheory.Quiver.Representation.ArrowExtension.Classification

/-!
# Extension Spaces `extSpace` and Hereditary 6-Term `Hom`–`Ext¹` Exact Sequences

This module develops the concrete arrow-extension cokernel model of `Ext¹(M, N)` for quiver
representations `TauCeti.QuiverRep k Q` over a field `k`:

1. **Extension space `extSpace` and vanishing predicate `ExtZero`**:
   `extSpace M N := HomArrow M N ⧸ (homDifferential M N).range` and
   `ExtZero M N : Prop := Function.Surjective (homDifferential M N)` (equivalent to every short
   exact sequence `0 ⟶ N ⟶ E ⟶ M ⟶ 0` splitting by
   `TauCeti.QuiverRep.homDifferential_surjective_iff_all_extensions_split`). We establish
   covariant/contravariant functoriality (`extSpaceMapRight`, `extSpaceMapLeft`), isomorphism
   invariance (`extSpaceCongr`, `extZero_congr`), finite-dimensionality, and the Ringel–Euler
   identity `eulerForm_eq_finrank_hom_sub_finrank_ext`.
2. **Covariant and contravariant 6-term `Hom`–`Ext¹` exact sequences**:
   Because every short exact sequence of `k`-vector spaces splits, `HomVertex` and `HomArrow` are
   exact in both variables. Applying the Snake Lemma yields connecting homomorphisms
   `extSpaceConnectingRight`, `extSpaceConnectingLeft`, exactness at `Hom` and `extSpace`, and
   unconditional hereditariness (`Ext¹` right-exactness along epimorphisms in the second variable
   and along monomorphisms in the first variable) without derived categories or acyclicity.
3. **Pullback of arrow extensions**:
   `arrowExtensionPullbackHom` realizes pullback of an arrow extension along a morphism `A ⟶ B`.

## Main declarations

* `TauCeti.QuiverRep.extSpace`, `TauCeti.QuiverRep.ExtZero`, `TauCeti.QuiverRep.extZero_def`,
  `TauCeti.QuiverRep.extZero_iff`, `TauCeti.QuiverRep.extZero_iff_subsingleton`,
  `TauCeti.QuiverRep.extZero_iff_all_extensions_split`,
  `TauCeti.QuiverRep.ExtZero.nonempty_splitting`,
  `TauCeti.QuiverRep.extSpaceMapRight`, `TauCeti.QuiverRep.extSpaceMapLeft`,
  `TauCeti.QuiverRep.extSpaceCongr`, `TauCeti.QuiverRep.extZero_congr`,
  `TauCeti.QuiverRep.eulerForm_eq_finrank_hom_sub_finrank_ext`,
  `TauCeti.QuiverRep.finiteDimensional_extSpace`.
* `TauCeti.QuiverRep.extSpaceConnectingRight`, `TauCeti.QuiverRep.extSpaceConnectingRight_eq_mk`,
  `TauCeti.QuiverRep.extSpace_covariant_exact_hom_to_ext`,
  `TauCeti.QuiverRep.extSpace_covariant_exact_ext_to_ext₁`,
  `TauCeti.QuiverRep.extSpace_covariant_exact_ext_to_ext`,
  `TauCeti.QuiverRep.extSpaceMapRight_surjective_of_epi`,
  `TauCeti.QuiverRep.ExtZero.of_epi_right`, `TauCeti.QuiverRep.ExtZero.of_shortExact_right`.
* `TauCeti.QuiverRep.extSpaceConnectingLeft`, `TauCeti.QuiverRep.extSpaceConnectingLeft_eq_mk`,
  `TauCeti.QuiverRep.extSpace_contravariant_exact_hom_to_ext`,
  `TauCeti.QuiverRep.extSpace_contravariant_exact_ext_to_ext₃`,
  `TauCeti.QuiverRep.extSpace_contravariant_exact_ext_to_ext`,
  `TauCeti.QuiverRep.extSpaceMapLeft_surjective_of_mono`,
  `TauCeti.QuiverRep.ExtZero.of_mono_left`, `TauCeti.QuiverRep.ExtZero.of_shortExact_left`.
* `TauCeti.QuiverRep.arrowExtensionPullbackHom`, `TauCeti.QuiverRep.arrowExtensionPushoutHom`.
-/

public section

namespace TauCeti.QuiverRep

open CategoryTheory CategoryTheory.Limits

/-! ### 1. The Extension Space `extSpace` and Functoriality -/

section ExtSpace
universe u v w t
variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- The first extension space `Ext¹(M, N)` of quiver representations, realized concretely as the
cokernel `HomArrow M N ⧸ (homDifferential M N).range` of the arrow-commutativity differential. -/
abbrev extSpace (M N : QuiverRep.{u, v, w, t} k Q) : Type max v w t :=
  HomArrow M N ⧸ (homDifferential M N).range

/-- Vanishing of `Ext¹(M, N)`: the Hom differential `homDifferential M N` is surjective,
equivalently every short exact sequence `0 ⟶ N ⟶ E ⟶ M ⟶ 0` splits. -/
def ExtZero (M N : QuiverRep.{u, v, w, t} k Q) : Prop :=
  Function.Surjective (homDifferential M N)

/-- Definitional unfolding of `TauCeti.QuiverRep.ExtZero`. -/
theorem extZero_def (M N : QuiverRep.{u, v, w, t} k Q) :
    ExtZero M N = Function.Surjective (homDifferential M N) := (rfl)

/-- Equivalence unfolding `TauCeti.QuiverRep.ExtZero`. -/
@[grind =] theorem extZero_iff (M N : QuiverRep.{u, v, w, t} k Q) :
    ExtZero M N ↔ Function.Surjective (homDifferential M N) := Iff.rfl

/-- `ExtZero M N` holds iff `extSpace M N` is a subsingleton (i.e. vanishes). -/
theorem extZero_iff_subsingleton (M N : QuiverRep.{u, v, w, t} k Q) :
    ExtZero M N ↔ Subsingleton (extSpace M N) := by
  rw [extZero_iff, ← LinearMap.range_eq_top, Submodule.Quotient.subsingleton_iff]

/-- `ExtZero M N` holds iff every short exact sequence `0 ⟶ N ⟶ E ⟶ M ⟶ 0` splits. -/
theorem extZero_iff_all_extensions_split (M N : QuiverRep.{u, v, w, t} k Q) :
    ExtZero M N ↔
      ∀ (E : QuiverRep.{u, v, w, t} k Q) (f : N ⟶ E) (g : E ⟶ M)
        (hfg : f ≫ g = 0), (ShortComplex.mk f g hfg).ShortExact →
          Nonempty (ShortComplex.mk f g hfg).Splitting :=
  homDifferential_surjective_iff_all_extensions_split M N

/-- If `ExtZero M N`, then every short exact sequence with `S.X₁ = N` and `S.X₃ = M` splits. -/
theorem ExtZero.nonempty_splitting {M N : QuiverRep.{u, v, w, t} k Q}
    (h : ExtZero M N) {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)} (hS : S.ShortExact)
    (h₁ : S.X₁ = N) (h₃ : S.X₃ = M) : Nonempty S.Splitting := by
  subst h₁ h₃
  exact TauCeti.nonempty_splitting_of_surjective_homDifferential hS h

private lemma homVertex_add {M N : QuiverRep.{u, v, w, t} k Q} (f g : M ⟶ N) (i : Q) :
    homVertex M N (f + g) i = homVertex M N f i + homVertex M N g i := by
  ext x
  let x' : M.obj ((Paths.of Q).obj i) := x
  have h : ((f + g).app ((Paths.of Q).obj i)).hom x' =
      (f.app ((Paths.of Q).obj i)).hom x' + (g.app ((Paths.of Q).obj i)).hom x' := by
    rw [NatTrans.app_add, ModuleCat.hom_add, LinearMap.add_apply]
  exact (homVertex_apply M N (f + g) i x).trans
    (h.trans (congrArg₂ (· + ·) (homVertex_apply M N f i x).symm (homVertex_apply M N g i x).symm))

private lemma homVertex_smul {M N : QuiverRep.{u, v, w, t} k Q} (r : k) (f : M ⟶ N) (i : Q) :
    homVertex M N (r • f) i = r • homVertex M N f i := by
  ext x
  let x' : M.obj ((Paths.of Q).obj i) := x
  have h : ((r • f).app ((Paths.of Q).obj i)).hom x' =
      r • (f.app ((Paths.of Q).obj i)).hom x' := by
    rw [NatTrans.app_smul, ModuleCat.hom_smul, LinearMap.smul_apply]
  exact (homVertex_apply M N (r • f) i x).trans
    (h.trans (congrArg (r • ·) (homVertex_apply M N f i x).symm))

private lemma homVertex_comp {L M N : QuiverRep.{u, v, w, t} k Q} (f : L ⟶ M) (g : M ⟶ N)
    (i : Q) : homVertex L N (f ≫ g) i = (homVertex M N g i).comp (homVertex L M f i) := by
  ext x
  let x' : L.obj ((Paths.of Q).obj i) := x
  have h : ((f ≫ g).app ((Paths.of Q).obj i)).hom x' =
      (g.app ((Paths.of Q).obj i)).hom ((f.app ((Paths.of Q).obj i)).hom x') := by
    rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact (homVertex_apply L N (f ≫ g) i x).trans (h.trans
    ((congrArg (fun y ↦ (g.app ((Paths.of Q).obj i)).hom y) (homVertex_apply L M f i x).symm).trans
      (homVertex_apply M N g i (homVertex L M f i x)).symm))

private lemma homVertex_id (M : QuiverRep.{u, v, w, t} k Q) (i : Q) :
    homVertex M M (𝟙 M) i = LinearMap.id := by
  ext x
  exact homVertex_apply M M (𝟙 M) i x

private lemma homVertex_zero (M N : QuiverRep.{u, v, w, t} k Q) (i : Q) :
    homVertex M N 0 i = 0 := by
  ext x
  exact homVertex_apply M N 0 i x

private lemma homDifferential_homVertex {M N : QuiverRep.{u, v, w, t} k Q} (f : M ⟶ N) :
    homDifferential M N (homVertex M N f) = 0 := by
  rw [homDifferential_eq_zero_iff]
  intro i j a
  ext x
  exact (homVertex_naturality M N f i j a x).symm

private lemma homEquivKerDifferential_val_eq {M N : QuiverRep.{u, v, w, t} k Q} (f : M ⟶ N) :
    (homEquivKerDifferential M N f).val = homVertex M N f := by
  ext i x
  rw [homEquivKerDifferential_apply, homVertex_apply]
  rfl

private lemma homVertex_homEquivKerDifferential_symm {M N : QuiverRep.{u, v, w, t} k Q}
    (u : (homDifferential M N).ker) :
    homVertex M N ((homEquivKerDifferential M N).symm u) = u.val := by
  rw [← homEquivKerDifferential_val_eq, LinearEquiv.apply_symm_apply]

/-- `HomVertex` post-composition by a morphism `g : A ⟶ B` in the second variable. -/
noncomputable def homVertexMapRight (X : QuiverRep.{u, v, w, t} k Q)
    {A B : QuiverRep.{u, v, w, t} k Q} (g : A ⟶ B) : HomVertex X A →ₗ[k] HomVertex X B where
  toFun u i := (homVertex A B g i).comp (u i)
  map_add' _ _ := by ext i x; simp
  map_smul' _ _ := by ext i x; simp

@[simp] theorem homVertexMapRight_apply (X : QuiverRep.{u, v, w, t} k Q)
    {A B : QuiverRep.{u, v, w, t} k Q} (g : A ⟶ B) (u : HomVertex X A) (i : Q) :
    homVertexMapRight X g u i = (homVertex A B g i).comp (u i) := (rfl)

/-- `HomArrow` post-composition by a morphism `g : A ⟶ B` in the second variable. -/
noncomputable def homArrowMapRight (X : QuiverRep.{u, v, w, t} k Q)
    {A B : QuiverRep.{u, v, w, t} k Q} (g : A ⟶ B) : HomArrow X A →ₗ[k] HomArrow X B where
  toFun c i j a := (homVertex A B g j).comp (c i j a)
  map_add' _ _ := by ext i j a x; simp
  map_smul' _ _ := by ext i j a x; simp

@[simp] theorem homArrowMapRight_apply (X : QuiverRep.{u, v, w, t} k Q)
    {A B : QuiverRep.{u, v, w, t} k Q} (g : A ⟶ B) (c : HomArrow X A) (i j : Q) (a : i ⟶ j) :
    homArrowMapRight X g c i j a = (homVertex A B g j).comp (c i j a) := (rfl)

/-- `HomVertex` pre-composition by a morphism `f : A ⟶ B` in the first variable. -/
noncomputable def homVertexMapLeft {A B : QuiverRep.{u, v, w, t} k Q} (f : A ⟶ B)
    (X : QuiverRep.{u, v, w, t} k Q) : HomVertex B X →ₗ[k] HomVertex A X where
  toFun u i := (u i).comp (homVertex A B f i)
  map_add' _ _ := by ext i x; simp
  map_smul' _ _ := by ext i x; simp

@[simp] theorem homVertexMapLeft_apply {A B : QuiverRep.{u, v, w, t} k Q} (f : A ⟶ B)
    (X : QuiverRep.{u, v, w, t} k Q) (u : HomVertex B X) (i : Q) :
    homVertexMapLeft f X u i = (u i).comp (homVertex A B f i) := (rfl)

/-- `HomArrow` pre-composition by a morphism `f : A ⟶ B` in the first variable. -/
noncomputable def homArrowMapLeft {A B : QuiverRep.{u, v, w, t} k Q} (f : A ⟶ B)
    (X : QuiverRep.{u, v, w, t} k Q) : HomArrow B X →ₗ[k] HomArrow A X where
  toFun c i j a := (c i j a).comp (homVertex A B f i)
  map_add' _ _ := by ext i j a x; simp
  map_smul' _ _ := by ext i j a x; simp

@[simp] theorem homArrowMapLeft_apply {A B : QuiverRep.{u, v, w, t} k Q} (f : A ⟶ B)
    (X : QuiverRep.{u, v, w, t} k Q) (c : HomArrow B X) (i j : Q) (a : i ⟶ j) :
    homArrowMapLeft f X c i j a = (c i j a).comp (homVertex A B f i) := (rfl)

/-- Naturality of `homDifferential` with respect to post-composition in the second variable. -/
theorem homDifferential_comp_homVertexMapRight (X : QuiverRep.{u, v, w, t} k Q)
    {A B : QuiverRep.{u, v, w, t} k Q} (g : A ⟶ B) (u : HomVertex X A) :
    homDifferential X B (homVertexMapRight X g u) =
      homArrowMapRight X g (homDifferential X A u) := by
  ext i j a x
  simp only [homDifferential_apply, homArrowMapRight_apply, homVertexMapRight_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  rw [homVertex_naturality A B g i j a (u i x)]

/-- Naturality of `homDifferential` with respect to pre-composition in the first variable. -/
theorem homDifferential_comp_homVertexMapLeft {A B : QuiverRep.{u, v, w, t} k Q} (f : A ⟶ B)
    (X : QuiverRep.{u, v, w, t} k Q) (u : HomVertex B X) :
    homDifferential A X (homVertexMapLeft f X u) =
      homArrowMapLeft f X (homDifferential B X u) := by
  ext i j a x
  simp only [homDifferential_apply, homArrowMapLeft_apply, homVertexMapLeft_apply,
    LinearMap.sub_apply, LinearMap.comp_apply]
  rw [homVertex_naturality A B f i j a x]

/-- Covariant induced linear map `extSpace X A →ₗ[k] extSpace X B` along `g : A ⟶ B`. -/
noncomputable def extSpaceMapRight (X : QuiverRep.{u, v, w, t} k Q)
    {A B : QuiverRep.{u, v, w, t} k Q} (g : A ⟶ B) : extSpace X A →ₗ[k] extSpace X B :=
  Submodule.mapQ _ _ (homArrowMapRight X g) fun _ hc ↦ by
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hc
    exact LinearMap.mem_range.mpr
      ⟨homVertexMapRight X g u, homDifferential_comp_homVertexMapRight X g u⟩

@[simp] theorem extSpaceMapRight_mk (X : QuiverRep.{u, v, w, t} k Q)
    {A B : QuiverRep.{u, v, w, t} k Q} (g : A ⟶ B) (c : HomArrow X A) :
    extSpaceMapRight X g (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (homArrowMapRight X g c) := (rfl)

/-- Contravariant induced linear map `extSpace B X →ₗ[k] extSpace A X` along `f : A ⟶ B`. -/
noncomputable def extSpaceMapLeft {A B : QuiverRep.{u, v, w, t} k Q} (f : A ⟶ B)
    (X : QuiverRep.{u, v, w, t} k Q) : extSpace B X →ₗ[k] extSpace A X :=
  Submodule.mapQ _ _ (homArrowMapLeft f X) fun _ hc ↦ by
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hc
    exact LinearMap.mem_range.mpr
      ⟨homVertexMapLeft f X u, homDifferential_comp_homVertexMapLeft f X u⟩

@[simp] theorem extSpaceMapLeft_mk {A B : QuiverRep.{u, v, w, t} k Q} (f : A ⟶ B)
    (X : QuiverRep.{u, v, w, t} k Q) (c : HomArrow B X) :
    extSpaceMapLeft f X (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (homArrowMapLeft f X c) := (rfl)

theorem extSpaceMapRight_id (X A : QuiverRep.{u, v, w, t} k Q) :
    extSpaceMapRight X (𝟙 A) = LinearMap.id := by
  refine LinearMap.ext fun e ↦ ?_
  induction e using Submodule.Quotient.induction_on with
  | H c =>
    rw [extSpaceMapRight_mk, LinearMap.id_apply]
    congr 1; ext i j a x
    simp only [homArrowMapRight_apply, homVertex_id, LinearMap.comp_apply, LinearMap.id_apply]

theorem extSpaceMapRight_comp (X : QuiverRep.{u, v, w, t} k Q)
    {A B C : QuiverRep.{u, v, w, t} k Q} (f : A ⟶ B) (g : B ⟶ C) :
    extSpaceMapRight X (f ≫ g) = (extSpaceMapRight X g).comp (extSpaceMapRight X f) := by
  refine LinearMap.ext fun e ↦ ?_
  induction e using Submodule.Quotient.induction_on with
  | H c =>
    rw [extSpaceMapRight_mk, LinearMap.comp_apply, extSpaceMapRight_mk, extSpaceMapRight_mk]
    congr 1; ext i j a x
    simp only [homArrowMapRight_apply, LinearMap.comp_apply, homVertex_comp]

theorem extSpaceMapLeft_id (A X : QuiverRep.{u, v, w, t} k Q) :
    extSpaceMapLeft (𝟙 A) X = LinearMap.id := by
  refine LinearMap.ext fun e ↦ ?_
  induction e using Submodule.Quotient.induction_on with
  | H c =>
    rw [extSpaceMapLeft_mk, LinearMap.id_apply]
    congr 1; ext i j a x
    simp only [homArrowMapLeft_apply, homVertex_id, LinearMap.comp_apply, LinearMap.id_apply]

theorem extSpaceMapLeft_comp {A B C : QuiverRep.{u, v, w, t} k Q} (f : A ⟶ B) (g : B ⟶ C)
    (X : QuiverRep.{u, v, w, t} k Q) :
    extSpaceMapLeft (f ≫ g) X = (extSpaceMapLeft f X).comp (extSpaceMapLeft g X) := by
  refine LinearMap.ext fun e ↦ ?_
  induction e using Submodule.Quotient.induction_on with
  | H c =>
    rw [extSpaceMapLeft_mk, LinearMap.comp_apply, extSpaceMapLeft_mk, extSpaceMapLeft_mk]
    congr 1; ext i j a x
    simp only [homArrowMapLeft_apply, LinearMap.comp_apply, homVertex_comp]

/-- Isomorphism invariance of `extSpace` in both variables as a `k`-linear equivalence. -/
noncomputable def extSpaceCongr {M M' N N' : QuiverRep.{u, v, w, t} k Q}
    (eM : M ≅ M') (eN : N ≅ N') : extSpace M N ≃ₗ[k] extSpace M' N' :=
  LinearEquiv.ofLinearMap
    ((extSpaceMapLeft eM.inv N').comp (extSpaceMapRight M eN.hom))
    ((extSpaceMapRight M eN.inv).comp (extSpaceMapLeft eM.hom N'))
    (by
      refine LinearMap.ext fun e ↦ ?_
      induction e using Submodule.Quotient.induction_on with
      | H c =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, extSpaceMapLeft_mk,
          extSpaceMapRight_mk]
        congr 1; ext i j a x
        simp only [homArrowMapLeft_apply, homArrowMapRight_apply, LinearMap.comp_apply]
        have hM : homVertex M M' eM.hom i (homVertex M' M eM.inv i x) = x := by
          rw [← LinearMap.comp_apply, ← homVertex_comp, eM.inv_hom_id, homVertex_id,
            LinearMap.id_apply]
        have hN : ∀ y, homVertex N N' eN.hom j (homVertex N' N eN.inv j y) = y := fun y ↦ by
          rw [← LinearMap.comp_apply, ← homVertex_comp, eN.inv_hom_id, homVertex_id,
            LinearMap.id_apply]
        rw [hM, hN])
    (by
      refine LinearMap.ext fun e ↦ ?_
      induction e using Submodule.Quotient.induction_on with
      | H c =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, extSpaceMapLeft_mk,
          extSpaceMapRight_mk]
        congr 1; ext i j a x
        simp only [homArrowMapLeft_apply, homArrowMapRight_apply, LinearMap.comp_apply]
        have hM : homVertex M' M eM.inv i (homVertex M M' eM.hom i x) = x := by
          rw [← LinearMap.comp_apply, ← homVertex_comp, eM.hom_inv_id, homVertex_id,
            LinearMap.id_apply]
        have hN : ∀ y, homVertex N' N eN.inv j (homVertex N N' eN.hom j y) = y := fun y ↦ by
          rw [← LinearMap.comp_apply, ← homVertex_comp, eN.hom_inv_id, homVertex_id,
            LinearMap.id_apply]
        rw [hM, hN])

/-- Isomorphism invariance of `ExtZero` in both variables. -/
theorem extZero_congr {M M' N N' : QuiverRep.{u, v, w, t} k Q}
    (eM : M ≅ M') (eN : N ≅ N') : ExtZero M N ↔ ExtZero M' N' := by
  rw [extZero_iff_subsingleton, extZero_iff_subsingleton]
  exact (extSpaceCongr eM eN).toEquiv.subsingleton_congr

/-- Ringel–Euler formula in terms of `extSpace`:
`⟨dim M, dim N⟩_Q = finrank k (M ⟶ N) - finrank k (extSpace M N)`. -/
theorem eulerForm_eq_finrank_hom_sub_finrank_ext [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {M N : QuiverRep.{u, v, w, t} k Q} (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) :
    eulerForm Q (fun i ↦ (dimVector M i : ℤ)) (fun i ↦ (dimVector N i : ℤ)) =
      (Module.finrank k (M ⟶ N) : ℤ) - Module.finrank k (extSpace M N) :=
  eulerForm_eq_finrank_hom_sub_finrank_coker M N
    (fun i ↦ isFinDim_iff.mp hM i) (fun i ↦ isFinDim_iff.mp hN i)

/-- Finite-dimensionality of `extSpace M N` for pointwise finite-dimensional representations of a
finite quiver. -/
theorem finiteDimensional_extSpace [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    {M N : QuiverRep.{u, v, w, t} k Q} (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) :
    FiniteDimensional k (extSpace M N) := by
  let _ := Fintype.ofFinite Q
  let _ := fun i j : Q ↦ Fintype.ofFinite (i ⟶ j)
  let _ : ∀ i : Q, FiniteDimensional k (vertexSpace k Q M i) := fun i ↦ isFinDim_iff.mp hM i
  let _ : ∀ i : Q, FiniteDimensional k (vertexSpace k Q N i) := fun i ↦ isFinDim_iff.mp hN i
  infer_instance

end ExtSpace

/-! ### 2. Hereditary 6-Term `Hom`–`Ext¹` Exact Sequences (Covariant and Contravariant) -/

section LongExactSequence
universe u v w t
variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

private lemma vertexSplitting_retraction_comp_f
    {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (sp : ∀ i : Q,
      (S.map ((evaluation (Paths Q) (ModuleCat k)).obj ((Paths.of Q).obj i))).Splitting)
    (i : Q) (x : vertexSpace k Q S.X₁ i) :
    vertexSplittingRetraction sp i (homVertex S.X₁ S.X₂ S.f i x) = x := by
  rw [vertexSplittingRetraction_apply, homVertex_apply]
  exact congrArg (fun p ↦ p.hom x) (sp i).f_r

private lemma homVertex_g_comp_f
    {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)} (i : Q) (x : vertexSpace k Q S.X₁ i) :
    homVertex S.X₂ S.X₃ S.g i (homVertex S.X₁ S.X₂ S.f i x) = 0 := by
  rw [homVertex_apply, homVertex_apply]
  exact congrArg (fun p ↦ (p.app ((Paths.of Q).obj i)).hom x) S.zero

/-- Exactness of `HomVertex X -` on a short exact sequence: `ker g_* = range f_*`. -/
theorem homVertexMapRight_exact {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)} (hS : S.ShortExact)
    (X : QuiverRep.{u, v, w, t} k Q) (u : HomVertex X S.X₂) :
    homVertexMapRight X S.g u = 0 ↔ ∃ v : HomVertex X S.X₁, homVertexMapRight X S.f v = u := by
  let sp := vertexSplitting hS
  constructor
  · intro hu
    refine ⟨fun i ↦ (vertexSplittingRetraction sp i).comp (u i), ?_⟩
    ext i x
    have hgx : homVertex S.X₂ S.X₃ S.g i (u i x) = 0 :=
      congrArg (fun φ : HomVertex X S.X₃ ↦ φ i x) hu
    have hd := vertexSplitting_decomposition sp i (u i x)
    rw [hgx, map_zero, add_zero] at hd
    exact hd
  · rintro ⟨v, rfl⟩
    ext i x
    exact homVertex_g_comp_f i (v i x)

/-- Surjectivity of `HomVertex X S.X₂ → HomVertex X S.X₃` for a short exact sequence `S`. -/
theorem homVertexMapRight_surjective {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) :
    Function.Surjective (homVertexMapRight X S.g) := by
  let sp := vertexSplitting hS
  intro w
  refine ⟨fun i ↦ (vertexSplittingSection sp i).comp (w i), ?_⟩
  ext i x
  exact vertexSplittingSection_comp_g sp i (w i x)

/-- Injectivity of `HomArrow X S.X₁ → HomArrow X S.X₂` for a short exact sequence `S`. -/
theorem homArrowMapRight_injective {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) :
    Function.Injective (homArrowMapRight X S.f) := by
  let sp := vertexSplitting hS
  intro c₁ c₂ h
  ext i j a x
  have hx := congrArg (fun φ : HomArrow X S.X₂ ↦ vertexSplittingRetraction sp j (φ i j a x)) h
  simpa only [homArrowMapRight_apply, LinearMap.comp_apply,
    vertexSplitting_retraction_comp_f] using hx

/-- Surjectivity of `HomArrow X S.X₂ → HomArrow X S.X₃` for a short exact sequence `S`. -/
theorem homArrowMapRight_surjective {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) :
    Function.Surjective (homArrowMapRight X S.g) := by
  let sp := vertexSplitting hS
  intro c
  refine ⟨fun i j a ↦ (vertexSplittingSection sp j).comp (c i j a), ?_⟩
  ext i j a x
  exact vertexSplittingSection_comp_g sp j (c i j a x)

/-- Exactness of `HomArrow X -` on a short exact sequence: `ker g_* = range f_*`. -/
theorem homArrowMapRight_exact {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)} (hS : S.ShortExact)
    (X : QuiverRep.{u, v, w, t} k Q) (c : HomArrow X S.X₂) :
    homArrowMapRight X S.g c = 0 ↔ ∃ d : HomArrow X S.X₁, homArrowMapRight X S.f d = c := by
  let sp := vertexSplitting hS
  constructor
  · intro hc
    refine ⟨fun i j a ↦ (vertexSplittingRetraction sp j).comp (c i j a), ?_⟩
    ext i j a x
    have hgx : homVertex S.X₂ S.X₃ S.g j (c i j a x) = 0 :=
      congrArg (fun φ : HomArrow X S.X₃ ↦ φ i j a x) hc
    have hd := vertexSplitting_decomposition sp j (c i j a x)
    rw [hgx, map_zero, add_zero] at hd
    exact hd
  · rintro ⟨d, rfl⟩
    ext i j a x
    exact homVertex_g_comp_f j (d i j a x)

/-- **Covariant connecting homomorphism** `δ : (X ⟶ S.X₃) →ₗ[k] extSpace X S.X₁` for a short exact
sequence `S : 0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`, constructed via vertexwise splittings (Snake Lemma). -/
noncomputable def extSpaceConnectingRight {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) :
    (X ⟶ S.X₃) →ₗ[k] extSpace X S.X₁ :=
  let sp := vertexSplitting hS
  let lift : (X ⟶ S.X₃) →ₗ[k] HomArrow X S.X₁ :=
    { toFun := fun φ i j a ↦
        (vertexSplittingRetraction sp j).comp
          (homDifferential X S.X₂
            (fun v ↦ (vertexSplittingSection sp v).comp (homVertex X S.X₃ φ v)) i j a)
      map_add' := fun φ ψ ↦ by
        ext i j a x
        have hu : (fun v ↦ (vertexSplittingSection sp v).comp (homVertex X S.X₃ (φ + ψ) v)) =
            (fun v ↦ (vertexSplittingSection sp v).comp (homVertex X S.X₃ φ v)) +
              (fun v ↦ (vertexSplittingSection sp v).comp (homVertex X S.X₃ ψ v)) := by
          funext v; ext y
          simp only [Pi.add_apply, LinearMap.comp_apply, LinearMap.add_apply,
            homVertex_add, map_add]
        simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.comp_apply]
        rw [hu, map_add]
        simp only [Pi.add_apply, LinearMap.add_apply, map_add]
      map_smul' := fun r φ ↦ by
        ext i j a x
        have hu : (fun v ↦ (vertexSplittingSection sp v).comp (homVertex X S.X₃ (r • φ) v)) =
            r • (fun v ↦ (vertexSplittingSection sp v).comp (homVertex X S.X₃ φ v)) := by
          funext v; ext y
          simp only [Pi.smul_apply, LinearMap.comp_apply, LinearMap.smul_apply, homVertex_smul,
            map_smul]
        simp only [Pi.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, RingHom.id_apply]
        rw [hu, map_smul]
        simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul] }
  (Submodule.mkQ _).comp lift

/-- Characterization of the covariant connecting homomorphism via any vertex lift `u` of `φ`. -/
theorem extSpaceConnectingRight_eq_mk {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) (φ : X ⟶ S.X₃)
    (u : HomVertex X S.X₂) (hu : homVertexMapRight X S.g u = homVertex X S.X₃ φ)
    (c : HomArrow X S.X₁) (hc : homArrowMapRight X S.f c = homDifferential X S.X₂ u) :
    extSpaceConnectingRight hS X φ = Submodule.Quotient.mk c := by
  let sp := vertexSplitting hS
  let u₀ : HomVertex X S.X₂ :=
    fun v ↦ (vertexSplittingSection sp v).comp (homVertex X S.X₃ φ v)
  let c₀ : HomArrow X S.X₁ := fun i j a ↦
    (vertexSplittingRetraction sp j).comp (homDifferential X S.X₂ u₀ i j a)
  change Submodule.Quotient.mk c₀ = Submodule.Quotient.mk c
  have hu₀ : homVertexMapRight X S.g u₀ = homVertex X S.X₃ φ := by
    ext i x; exact vertexSplittingSection_comp_g sp i (homVertex X S.X₃ φ i x)
  have hdiff_g : homVertexMapRight X S.g (u₀ - u) = 0 := by
    rw [map_sub, hu₀, hu, sub_self]
  obtain ⟨w, hw⟩ := (homVertexMapRight_exact hS X (u₀ - u)).mp hdiff_g
  have hc₀ : homArrowMapRight X S.f c₀ = homDifferential X S.X₂ u₀ := by
    have hgu₀ : homArrowMapRight X S.g (homDifferential X S.X₂ u₀) = 0 := by
      rw [← homDifferential_comp_homVertexMapRight, hu₀]
      exact homDifferential_homVertex φ
    ext i j a x
    have hgx : homVertex S.X₂ S.X₃ S.g j (homDifferential X S.X₂ u₀ i j a x) = 0 :=
      congrArg (fun ψ : HomArrow X S.X₃ ↦ ψ i j a x) hgu₀
    have hd := vertexSplitting_decomposition sp j (homDifferential X S.X₂ u₀ i j a x)
    rw [hgx, map_zero, add_zero] at hd
    exact hd
  rw [Submodule.Quotient.eq]
  refine LinearMap.mem_range.mpr ⟨w, homArrowMapRight_injective hS X ?_⟩
  rw [← homDifferential_comp_homVertexMapRight, hw, map_sub, ← hc₀, ← hc, map_sub]

/-- **Covariant exactness at `Hom(X, S.X₃)`**: `φ : X ⟶ S.X₃` lies in `ker δ` iff `φ` lifts
along `S.g : S.X₂ ⟶ S.X₃`. -/
theorem extSpace_covariant_exact_hom_to_ext {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) (φ : X ⟶ S.X₃) :
    extSpaceConnectingRight hS X φ = 0 ↔ ∃ ψ : X ⟶ S.X₂, ψ ≫ S.g = φ := by
  constructor
  · intro h0
    let sp := vertexSplitting hS
    let u₀ : HomVertex X S.X₂ :=
      fun v ↦ (vertexSplittingSection sp v).comp (homVertex X S.X₃ φ v)
    have hu₀ : homVertexMapRight X S.g u₀ = homVertex X S.X₃ φ := by
      ext i x; exact vertexSplittingSection_comp_g sp i (homVertex X S.X₃ φ i x)
    have hgu₀ : homArrowMapRight X S.g (homDifferential X S.X₂ u₀) = 0 := by
      rw [← homDifferential_comp_homVertexMapRight, hu₀]
      exact homDifferential_homVertex φ
    obtain ⟨c, hc⟩ := (homArrowMapRight_exact hS X (homDifferential X S.X₂ u₀)).mp hgu₀
    rw [extSpaceConnectingRight_eq_mk hS X φ u₀ hu₀ c hc, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp h0
    let u : HomVertex X S.X₂ := u₀ - homVertexMapRight X S.f w
    have hu_ker : u ∈ (homDifferential X S.X₂).ker := by
      rw [LinearMap.mem_ker, map_sub, homDifferential_comp_homVertexMapRight, hw, hc, sub_self]
    refine ⟨(homEquivKerDifferential X S.X₂).symm ⟨u, hu_ker⟩, ?_⟩
    apply (homEquivKerDifferential X S.X₃).injective
    apply Subtype.ext
    rw [homEquivKerDifferential_val_eq, homEquivKerDifferential_val_eq]
    ext i x
    rw [homVertex_comp, LinearMap.comp_apply, homVertex_homEquivKerDifferential_symm]
    change homVertexMapRight X S.g u i x = homVertex X S.X₃ φ i x
    rw [map_sub, hu₀]
    have hfw : homVertexMapRight X S.g (homVertexMapRight X S.f w) = 0 :=
      (homVertexMapRight_exact hS X _).mpr ⟨w, rfl⟩
    rw [hfw, sub_zero]
  · rintro ⟨ψ, rfl⟩
    have hu : homVertexMapRight X S.g (homVertex X S.X₂ ψ) = homVertex X S.X₃ (ψ ≫ S.g) := by
      ext i x; rw [homVertexMapRight_apply, homVertex_comp]
    have hc : homArrowMapRight X S.f 0 = homDifferential X S.X₂ (homVertex X S.X₂ ψ) := by
      rw [map_zero, homDifferential_homVertex ψ]
    rw [extSpaceConnectingRight_eq_mk hS X (ψ ≫ S.g) (homVertex X S.X₂ ψ) hu 0 hc,
      Submodule.Quotient.mk_zero]

/-- **Covariant exactness at `extSpace X S.X₁`**: `ker (extSpaceMapRight X S.f) = range δ`. -/
theorem extSpace_covariant_exact_ext_to_ext₁ {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) (e : extSpace X S.X₁) :
    extSpaceMapRight X S.f e = 0 ↔ ∃ φ : X ⟶ S.X₃, extSpaceConnectingRight hS X φ = e := by
  induction e using Submodule.Quotient.induction_on with
  | H c =>
    constructor
    · intro h0
      rw [extSpaceMapRight_mk, Submodule.Quotient.mk_eq_zero] at h0
      obtain ⟨u, hu⟩ := LinearMap.mem_range.mp h0
      have hgu_ker : homVertexMapRight X S.g u ∈ (homDifferential X S.X₃).ker := by
        rw [LinearMap.mem_ker, homDifferential_comp_homVertexMapRight, hu]
        exact (homArrowMapRight_exact hS X _).mpr ⟨c, rfl⟩
      let φ : X ⟶ S.X₃ := (homEquivKerDifferential X S.X₃).symm ⟨homVertexMapRight X S.g u, hgu_ker⟩
      have hφ : homVertex X S.X₃ φ = homVertexMapRight X S.g u :=
        homVertex_homEquivKerDifferential_symm _
      exact ⟨φ, extSpaceConnectingRight_eq_mk hS X φ u hφ.symm c hu.symm⟩
    · rintro ⟨φ, hφ⟩
      rw [← hφ]
      let sp := vertexSplitting hS
      let u₀ : HomVertex X S.X₂ :=
        fun v ↦ (vertexSplittingSection sp v).comp (homVertex X S.X₃ φ v)
      have hu₀ : homVertexMapRight X S.g u₀ = homVertex X S.X₃ φ := by
        ext i x; exact vertexSplittingSection_comp_g sp i (homVertex X S.X₃ φ i x)
      have hgu₀ : homArrowMapRight X S.g (homDifferential X S.X₂ u₀) = 0 := by
        rw [← homDifferential_comp_homVertexMapRight, hu₀]
        exact homDifferential_homVertex φ
      obtain ⟨d, hd⟩ := (homArrowMapRight_exact hS X (homDifferential X S.X₂ u₀)).mp hgu₀
      rw [extSpaceConnectingRight_eq_mk hS X φ u₀ hu₀ d hd, extSpaceMapRight_mk, hd,
        Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range.mpr ⟨u₀, rfl⟩

/-- **Covariant exactness at `extSpace X S.X₂`**: `ker (extSpaceMapRight X S.g) = range f_*`. -/
theorem extSpace_covariant_exact_ext_to_ext {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) (e : extSpace X S.X₂) :
    extSpaceMapRight X S.g e = 0 ↔ ∃ e' : extSpace X S.X₁, extSpaceMapRight X S.f e' = e := by
  induction e using Submodule.Quotient.induction_on with
  | H c =>
    constructor
    · intro h0
      rw [extSpaceMapRight_mk, Submodule.Quotient.mk_eq_zero] at h0
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp h0
      obtain ⟨u, hu⟩ := homVertexMapRight_surjective hS X w
      have hdiff : homArrowMapRight X S.g (c - homDifferential X S.X₂ u) = 0 := by
        rw [map_sub, ← homDifferential_comp_homVertexMapRight, hu, hw, sub_self]
      obtain ⟨d, hd⟩ := (homArrowMapRight_exact hS X _).mp hdiff
      refine ⟨Submodule.Quotient.mk d, ?_⟩
      rw [extSpaceMapRight_mk, hd, Submodule.Quotient.eq]
      rw [sub_sub_cancel_left]
      exact LinearMap.mem_range.mpr ⟨-u, by rw [map_neg]⟩
    · rintro ⟨e', he'⟩
      rw [← he', ← LinearMap.comp_apply, ← extSpaceMapRight_comp, S.zero]
      induction e' using Submodule.Quotient.induction_on with
      | H d =>
        rw [extSpaceMapRight_mk]
        have : homArrowMapRight X (0 : S.X₁ ⟶ S.X₃) d = 0 := by
          ext i j a x; simp [homVertex_zero]
        rw [this, Submodule.Quotient.mk_zero]

/-- **Covariant hereditariness (right-exactness of `Ext¹`)**: for any epimorphism `g : B ⟶ C`,
the induced map `extSpace X B → extSpace X C` is surjective. -/
theorem extSpaceMapRight_surjective_of_epi (X : QuiverRep.{u, v, w, t} k Q)
    {B C : QuiverRep.{u, v, w, t} k Q} (g : B ⟶ C) [Epi g] :
    Function.Surjective (extSpaceMapRight X g) := by
  have hS : (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g))
      inferInstance inferInstance
  intro e
  induction e using Submodule.Quotient.induction_on with
  | H c =>
    obtain ⟨d, hd⟩ := homArrowMapRight_surjective hS X c
    exact ⟨Submodule.Quotient.mk d, by rw [extSpaceMapRight_mk, hd]⟩

/-- Covariant vanishing inheritance along an epimorphism: `ExtZero X B` and `Epi g` imply
`ExtZero X C`. -/
theorem ExtZero.of_epi_right {X B C : QuiverRep.{u, v, w, t} k Q}
    (h : ExtZero X B) (g : B ⟶ C) [Epi g] : ExtZero X C := by
  rw [extZero_iff_subsingleton] at h ⊢
  exact (extSpaceMapRight_surjective_of_epi X g).subsingleton

/-- Covariant extension inheritance: if `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` is short exact with
`ExtZero X S.X₁` and `ExtZero X S.X₃`, then `ExtZero X S.X₂`. -/
theorem ExtZero.of_shortExact_right {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) {X : QuiverRep.{u, v, w, t} k Q}
    (h₁ : ExtZero X S.X₁) (h₃ : ExtZero X S.X₃) : ExtZero X S.X₂ := by
  rw [extZero_iff_subsingleton] at h₁ h₃ ⊢
  refine subsingleton_of_forall_eq 0 fun e ↦ ?_
  have hge : extSpaceMapRight X S.g e = 0 := Subsingleton.elim _ _
  obtain ⟨e', rfl⟩ := (extSpace_covariant_exact_ext_to_ext hS X e).mp hge
  rw [Subsingleton.elim e' 0, map_zero]

/-! #### Contravariant 6-term exact sequence -/

/-- Exactness of `HomVertex - X` on a short exact sequence: `ker f^* = range g^*`. -/
theorem homVertexMapLeft_exact {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)} (hS : S.ShortExact)
    (X : QuiverRep.{u, v, w, t} k Q) (u : HomVertex S.X₂ X) :
    homVertexMapLeft S.f X u = 0 ↔ ∃ v : HomVertex S.X₃ X, homVertexMapLeft S.g X v = u := by
  let sp := vertexSplitting hS
  constructor
  · intro hu
    refine ⟨fun i ↦ (u i).comp (vertexSplittingSection sp i), ?_⟩
    ext i x
    have hfx : u i (homVertex S.X₁ S.X₂ S.f i (vertexSplittingRetraction sp i x)) = 0 :=
      congrArg (fun φ : HomVertex S.X₁ X ↦ φ i (vertexSplittingRetraction sp i x)) hu
    have hd := congrArg (u i) (vertexSplitting_decomposition sp i x)
    rw [map_add, hfx, zero_add] at hd
    exact hd
  · rintro ⟨v, rfl⟩
    ext i x
    simp only [homVertexMapLeft_apply, LinearMap.comp_apply, homVertex_g_comp_f, map_zero,
      Pi.zero_apply, LinearMap.zero_apply]

/-- Surjectivity of `HomVertex S.X₂ X → HomVertex S.X₁ X` for a short exact sequence `S`. -/
theorem homVertexMapLeft_surjective {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) :
    Function.Surjective (homVertexMapLeft S.f X) := by
  let sp := vertexSplitting hS
  intro w
  refine ⟨fun i ↦ (w i).comp (vertexSplittingRetraction sp i), ?_⟩
  ext i x
  simp only [homVertexMapLeft_apply, LinearMap.comp_apply, vertexSplitting_retraction_comp_f]

/-- Injectivity of `HomArrow S.X₃ X → HomArrow S.X₂ X` for a short exact sequence `S`. -/
theorem homArrowMapLeft_injective {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) :
    Function.Injective (homArrowMapLeft S.g X) := by
  let sp := vertexSplitting hS
  intro c₁ c₂ h
  ext i j a x
  have hx := congrArg (fun φ : HomArrow S.X₂ X ↦ φ i j a (vertexSplittingSection sp i x)) h
  simpa only [homArrowMapLeft_apply, LinearMap.comp_apply,
    vertexSplittingSection_comp_g] using hx

/-- Surjectivity of `HomArrow S.X₂ X → HomArrow S.X₁ X` for a short exact sequence `S`. -/
theorem homArrowMapLeft_surjective {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) :
    Function.Surjective (homArrowMapLeft S.f X) := by
  let sp := vertexSplitting hS
  intro c
  refine ⟨fun i j a ↦ (c i j a).comp (vertexSplittingRetraction sp i), ?_⟩
  ext i j a x
  simp only [homArrowMapLeft_apply, LinearMap.comp_apply, vertexSplitting_retraction_comp_f]

/-- Exactness of `HomArrow - X` on a short exact sequence: `ker f^* = range g^*`. -/
theorem homArrowMapLeft_exact {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)} (hS : S.ShortExact)
    (X : QuiverRep.{u, v, w, t} k Q) (c : HomArrow S.X₂ X) :
    homArrowMapLeft S.f X c = 0 ↔ ∃ d : HomArrow S.X₃ X, homArrowMapLeft S.g X d = c := by
  let sp := vertexSplitting hS
  constructor
  · intro hc
    refine ⟨fun i j a ↦ (c i j a).comp (vertexSplittingSection sp i), ?_⟩
    ext i j a x
    have hfx : c i j a (homVertex S.X₁ S.X₂ S.f i (vertexSplittingRetraction sp i x)) = 0 :=
      congrArg (fun φ : HomArrow S.X₁ X ↦ φ i j a (vertexSplittingRetraction sp i x)) hc
    have hd := congrArg (c i j a) (vertexSplitting_decomposition sp i x)
    rw [map_add, hfx, zero_add] at hd
    exact hd
  · rintro ⟨d, rfl⟩
    ext i j a x
    simp only [homArrowMapLeft_apply, LinearMap.comp_apply, homVertex_g_comp_f, map_zero,
      Pi.zero_apply, LinearMap.zero_apply]

/-- **Contravariant connecting homomorphism** `δ : (S.X₁ ⟶ X) →ₗ[k] extSpace S.X₃ X` for a short
exact sequence `S : 0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`. -/
noncomputable def extSpaceConnectingLeft {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) :
    (S.X₁ ⟶ X) →ₗ[k] extSpace S.X₃ X :=
  let sp := vertexSplitting hS
  let lift : (S.X₁ ⟶ X) →ₗ[k] HomArrow S.X₃ X :=
    { toFun := fun φ i j a ↦
        (homDifferential S.X₂ X
          (fun v ↦ (homVertex S.X₁ X φ v).comp (vertexSplittingRetraction sp v)) i j a).comp
          (vertexSplittingSection sp i)
      map_add' := fun φ ψ ↦ by
        ext i j a x
        have hu : (fun v ↦ (homVertex S.X₁ X (φ + ψ) v).comp (vertexSplittingRetraction sp v)) =
            (fun v ↦ (homVertex S.X₁ X φ v).comp (vertexSplittingRetraction sp v)) +
              (fun v ↦ (homVertex S.X₁ X ψ v).comp (vertexSplittingRetraction sp v)) := by
          funext v; ext y
          simp only [Pi.add_apply, LinearMap.comp_apply, LinearMap.add_apply, homVertex_add]
        simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.comp_apply]
        rw [hu, map_add]
        simp only [Pi.add_apply, LinearMap.add_apply]
      map_smul' := fun r φ ↦ by
        ext i j a x
        have hu : (fun v ↦ (homVertex S.X₁ X (r • φ) v).comp (vertexSplittingRetraction sp v)) =
            r • (fun v ↦ (homVertex S.X₁ X φ v).comp (vertexSplittingRetraction sp v)) := by
          funext v; ext y
          simp only [Pi.smul_apply, LinearMap.comp_apply, LinearMap.smul_apply, homVertex_smul]
        simp only [Pi.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, RingHom.id_apply]
        rw [hu, map_smul]
        simp only [Pi.smul_apply, LinearMap.smul_apply] }
  (Submodule.mkQ _).comp lift

/-- Characterization of the contravariant connecting homomorphism via any vertex lift `u` of `φ`. -/
theorem extSpaceConnectingLeft_eq_mk {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) (φ : S.X₁ ⟶ X)
    (u : HomVertex S.X₂ X) (hu : homVertexMapLeft S.f X u = homVertex S.X₁ X φ)
    (c : HomArrow S.X₃ X) (hc : homArrowMapLeft S.g X c = homDifferential S.X₂ X u) :
    extSpaceConnectingLeft hS X φ = Submodule.Quotient.mk c := by
  let sp := vertexSplitting hS
  let u₀ : HomVertex S.X₂ X :=
    fun v ↦ (homVertex S.X₁ X φ v).comp (vertexSplittingRetraction sp v)
  let c₀ : HomArrow S.X₃ X := fun i j a ↦
    (homDifferential S.X₂ X u₀ i j a).comp (vertexSplittingSection sp i)
  change Submodule.Quotient.mk c₀ = Submodule.Quotient.mk c
  have hu₀ : homVertexMapLeft S.f X u₀ = homVertex S.X₁ X φ := by
    ext i x
    simp only [homVertexMapLeft_apply, LinearMap.comp_apply, u₀, vertexSplitting_retraction_comp_f]
  have hdiff_f : homVertexMapLeft S.f X (u₀ - u) = 0 := by
    rw [map_sub, hu₀, hu, sub_self]
  obtain ⟨w, hw⟩ := (homVertexMapLeft_exact hS X (u₀ - u)).mp hdiff_f
  have hc₀ : homArrowMapLeft S.g X c₀ = homDifferential S.X₂ X u₀ := by
    have hfu₀ : homArrowMapLeft S.f X (homDifferential S.X₂ X u₀) = 0 := by
      rw [← homDifferential_comp_homVertexMapLeft, hu₀]
      exact homDifferential_homVertex φ
    ext i j a x
    have hfx : homDifferential S.X₂ X u₀ i j a
        (homVertex S.X₁ S.X₂ S.f i (vertexSplittingRetraction sp i x)) = 0 :=
      congrArg (fun ψ : HomArrow S.X₁ X ↦ ψ i j a (vertexSplittingRetraction sp i x)) hfu₀
    have hd := congrArg (homDifferential S.X₂ X u₀ i j a) (vertexSplitting_decomposition sp i x)
    rw [map_add, hfx, zero_add] at hd
    exact hd
  rw [Submodule.Quotient.eq]
  refine LinearMap.mem_range.mpr ⟨w, homArrowMapLeft_injective hS X ?_⟩
  rw [← homDifferential_comp_homVertexMapLeft, hw, map_sub, ← hc₀, ← hc, map_sub]

/-- **Contravariant exactness at `Hom(S.X₁, X)`**: `φ : S.X₁ ⟶ X` lies in `ker δ` iff `φ` extends
along `S.f : S.X₁ ⟶ S.X₂`. -/
theorem extSpace_contravariant_exact_hom_to_ext {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) (φ : S.X₁ ⟶ X) :
    extSpaceConnectingLeft hS X φ = 0 ↔ ∃ ψ : S.X₂ ⟶ X, S.f ≫ ψ = φ := by
  constructor
  · intro h0
    let sp := vertexSplitting hS
    let u₀ : HomVertex S.X₂ X :=
      fun v ↦ (homVertex S.X₁ X φ v).comp (vertexSplittingRetraction sp v)
    have hu₀ : homVertexMapLeft S.f X u₀ = homVertex S.X₁ X φ := by
      ext i x
      simp only [homVertexMapLeft_apply, LinearMap.comp_apply, u₀,
        vertexSplitting_retraction_comp_f]
    have hfu₀ : homArrowMapLeft S.f X (homDifferential S.X₂ X u₀) = 0 := by
      rw [← homDifferential_comp_homVertexMapLeft, hu₀]
      exact homDifferential_homVertex φ
    obtain ⟨c, hc⟩ := (homArrowMapLeft_exact hS X (homDifferential S.X₂ X u₀)).mp hfu₀
    rw [extSpaceConnectingLeft_eq_mk hS X φ u₀ hu₀ c hc, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp h0
    let u : HomVertex S.X₂ X := u₀ - homVertexMapLeft S.g X w
    have hu_ker : u ∈ (homDifferential S.X₂ X).ker := by
      rw [LinearMap.mem_ker, map_sub, homDifferential_comp_homVertexMapLeft, hw, hc, sub_self]
    refine ⟨(homEquivKerDifferential S.X₂ X).symm ⟨u, hu_ker⟩, ?_⟩
    apply (homEquivKerDifferential S.X₁ X).injective
    apply Subtype.ext
    rw [homEquivKerDifferential_val_eq, homEquivKerDifferential_val_eq]
    ext i x
    rw [homVertex_comp, LinearMap.comp_apply, homVertex_homEquivKerDifferential_symm]
    change homVertexMapLeft S.f X u i x = homVertex S.X₁ X φ i x
    rw [map_sub, hu₀]
    have hgw : homVertexMapLeft S.f X (homVertexMapLeft S.g X w) = 0 :=
      (homVertexMapLeft_exact hS X _).mpr ⟨w, rfl⟩
    rw [hgw, sub_zero]
  · rintro ⟨ψ, rfl⟩
    have hu : homVertexMapLeft S.f X (homVertex S.X₂ X ψ) = homVertex S.X₁ X (S.f ≫ ψ) := by
      ext i x; rw [homVertexMapLeft_apply, homVertex_comp]
    have hc : homArrowMapLeft S.g X 0 = homDifferential S.X₂ X (homVertex S.X₂ X ψ) := by
      rw [map_zero, homDifferential_homVertex ψ]
    rw [extSpaceConnectingLeft_eq_mk hS X (S.f ≫ ψ) (homVertex S.X₂ X ψ) hu 0 hc,
      Submodule.Quotient.mk_zero]

/-- **Contravariant exactness at `extSpace S.X₃ X`**: `ker (extSpaceMapLeft S.g X) = range δ`. -/
theorem extSpace_contravariant_exact_ext_to_ext₃ {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) (e : extSpace S.X₃ X) :
    extSpaceMapLeft S.g X e = 0 ↔ ∃ φ : S.X₁ ⟶ X, extSpaceConnectingLeft hS X φ = e := by
  induction e using Submodule.Quotient.induction_on with
  | H c =>
    constructor
    · intro h0
      rw [extSpaceMapLeft_mk, Submodule.Quotient.mk_eq_zero] at h0
      obtain ⟨u, hu⟩ := LinearMap.mem_range.mp h0
      have hfu_ker : homVertexMapLeft S.f X u ∈ (homDifferential S.X₁ X).ker := by
        rw [LinearMap.mem_ker, homDifferential_comp_homVertexMapLeft, hu]
        exact (homArrowMapLeft_exact hS X _).mpr ⟨c, rfl⟩
      let φ : S.X₁ ⟶ X := (homEquivKerDifferential S.X₁ X).symm ⟨homVertexMapLeft S.f X u, hfu_ker⟩
      have hφ : homVertex S.X₁ X φ = homVertexMapLeft S.f X u :=
        homVertex_homEquivKerDifferential_symm _
      exact ⟨φ, extSpaceConnectingLeft_eq_mk hS X φ u hφ.symm c hu.symm⟩
    · rintro ⟨φ, hφ⟩
      rw [← hφ]
      let sp := vertexSplitting hS
      let u₀ : HomVertex S.X₂ X :=
        fun v ↦ (homVertex S.X₁ X φ v).comp (vertexSplittingRetraction sp v)
      have hu₀ : homVertexMapLeft S.f X u₀ = homVertex S.X₁ X φ := by
        ext i x
        simp only [homVertexMapLeft_apply, LinearMap.comp_apply, u₀,
          vertexSplitting_retraction_comp_f]
      have hfu₀ : homArrowMapLeft S.f X (homDifferential S.X₂ X u₀) = 0 := by
        rw [← homDifferential_comp_homVertexMapLeft, hu₀]
        exact homDifferential_homVertex φ
      obtain ⟨d, hd⟩ := (homArrowMapLeft_exact hS X (homDifferential S.X₂ X u₀)).mp hfu₀
      rw [extSpaceConnectingLeft_eq_mk hS X φ u₀ hu₀ d hd, extSpaceMapLeft_mk, hd,
        Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range.mpr ⟨u₀, rfl⟩

/-- **Contravariant exactness at `extSpace S.X₂ X`**: `ker (extSpaceMapLeft S.f X) = range g^*`. -/
theorem extSpace_contravariant_exact_ext_to_ext {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (X : QuiverRep.{u, v, w, t} k Q) (e : extSpace S.X₂ X) :
    extSpaceMapLeft S.f X e = 0 ↔ ∃ e' : extSpace S.X₃ X, extSpaceMapLeft S.g X e' = e := by
  induction e using Submodule.Quotient.induction_on with
  | H c =>
    constructor
    · intro h0
      rw [extSpaceMapLeft_mk, Submodule.Quotient.mk_eq_zero] at h0
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp h0
      obtain ⟨u, hu⟩ := homVertexMapLeft_surjective hS X w
      have hdiff : homArrowMapLeft S.f X (c - homDifferential S.X₂ X u) = 0 := by
        rw [map_sub, ← homDifferential_comp_homVertexMapLeft, hu, hw, sub_self]
      obtain ⟨d, hd⟩ := (homArrowMapLeft_exact hS X _).mp hdiff
      refine ⟨Submodule.Quotient.mk d, ?_⟩
      rw [extSpaceMapLeft_mk, hd, Submodule.Quotient.eq]
      rw [sub_sub_cancel_left]
      exact LinearMap.mem_range.mpr ⟨-u, by rw [map_neg]⟩
    · rintro ⟨e', he'⟩
      rw [← he', ← LinearMap.comp_apply, ← extSpaceMapLeft_comp, S.zero]
      induction e' using Submodule.Quotient.induction_on with
      | H d =>
        rw [extSpaceMapLeft_mk]
        have : homArrowMapLeft (0 : S.X₁ ⟶ S.X₃) X d = 0 := by
          ext i j a x; simp [homVertex_zero]
        rw [this, Submodule.Quotient.mk_zero]

/-- **Contravariant hereditariness (right-exactness of `Ext¹`)**: for any monomorphism `f : A ⟶ B`,
the induced map `extSpace B X → extSpace A X` is surjective. -/
theorem extSpaceMapLeft_surjective_of_mono {A B : QuiverRep.{u, v, w, t} k Q} (f : A ⟶ B) [Mono f]
    (X : QuiverRep.{u, v, w, t} k Q) :
    Function.Surjective (extSpaceMapLeft f X) := by
  have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f))
      inferInstance inferInstance
  intro e
  induction e using Submodule.Quotient.induction_on with
  | H c =>
    obtain ⟨d, hd⟩ := homArrowMapLeft_surjective hS X c
    exact ⟨Submodule.Quotient.mk d, by rw [extSpaceMapLeft_mk, hd]⟩

/-- Contravariant vanishing inheritance along a monomorphism: `ExtZero B X` and `Mono f` imply
`ExtZero A X`. -/
theorem ExtZero.of_mono_left {A B X : QuiverRep.{u, v, w, t} k Q}
    (h : ExtZero B X) (f : A ⟶ B) [Mono f] : ExtZero A X := by
  rw [extZero_iff_subsingleton] at h ⊢
  exact (extSpaceMapLeft_surjective_of_mono f X).subsingleton

/-- Contravariant extension inheritance: if `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` is short exact with
`ExtZero S.X₁ X` and `ExtZero S.X₃ X`, then `ExtZero S.X₂ X`. -/
theorem ExtZero.of_shortExact_left {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) {X : QuiverRep.{u, v, w, t} k Q}
    (h₁ : ExtZero S.X₁ X) (h₃ : ExtZero S.X₃ X) : ExtZero S.X₂ X := by
  rw [extZero_iff_subsingleton] at h₁ h₃ ⊢
  refine subsingleton_of_forall_eq 0 fun e ↦ ?_
  have hfe : extSpaceMapLeft S.f X e = 0 := Subsingleton.elim _ _
  obtain ⟨e', rfl⟩ := (extSpace_contravariant_exact_ext_to_ext hS X e).mp hfe
  rw [Subsingleton.elim e' 0, map_zero]

/-- Pullback of an arrow extension `0 ⟶ N ⟶ E(c) ⟶ B ⟶ 0` along a morphism `f : A ⟶ B`:
`E(f^* c) ⟶ E(c)` fits into a morphism of short exact sequences with `𝟙 N` on the left and `f` on
the right. -/
noncomputable def arrowExtensionPullbackHom {A B N : QuiverRep.{u, v, w, t} k Q}
    (f : A ⟶ B) (c : HomArrow B N) :
    arrowExtension A N (homArrowMapLeft f N c) ⟶ arrowExtension B N c :=
  Paths.liftNatTrans (fun i ↦ ModuleCat.ofHom
    ((LinearMap.fst k (vertexSpace k Q N i) (vertexSpace k Q A i)).prod
      ((homVertex A B f i).comp (LinearMap.snd k _ _)))) (by
    intro i j a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change vertexSpace k Q N i × vertexSpace k Q A i at x
    change (((arrowExtension A N (homArrowMapLeft f N c)).map a.toPath x).1,
        homVertex A B f j ((arrowExtension A N (homArrowMapLeft f N c)).map a.toPath x).2) =
      (arrowExtension B N c).map a.toPath (x.1, homVertex A B f i x.2)
    simp only [arrowExtension_map_toPath, homArrowMapLeft_apply, LinearMap.comp_apply]
    exact Prod.ext rfl (homVertex_naturality A B f i j a x.2))

@[simp] theorem arrowExtensionPullbackHom_app_apply {A B N : QuiverRep.{u, v, w, t} k Q}
    (f : A ⟶ B) (c : HomArrow B N) (i : Q) (x : vertexSpace k Q N i × vertexSpace k Q A i) :
    ((arrowExtensionPullbackHom f c).app ((Paths.of Q).obj i)).hom x =
      (x.1, homVertex A B f i x.2) := (rfl)

/-- Pushout of an arrow extension `0 ⟶ A ⟶ E(c) ⟶ M ⟶ 0` along a morphism `g : A ⟶ B`:
`E(c) ⟶ E(g_* c)` fits into a morphism of short exact sequences with `g` on the left and `𝟙 M` on
the right. -/
noncomputable def arrowExtensionPushoutHom {M A B : QuiverRep.{u, v, w, t} k Q}
    (g : A ⟶ B) (c : HomArrow M A) :
    arrowExtension M A c ⟶ arrowExtension M B (homArrowMapRight M g c) :=
  Paths.liftNatTrans (fun i ↦ ModuleCat.ofHom
    (((homVertex A B g i).comp (LinearMap.fst k _ _)).prod
      (LinearMap.snd k (vertexSpace k Q A i) (vertexSpace k Q M i)))) (by
    intro i j a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change vertexSpace k Q A i × vertexSpace k Q M i at x
    change (homVertex A B g j ((arrowExtension M A c).map a.toPath x).1,
        ((arrowExtension M A c).map a.toPath x).2) =
      (arrowExtension M B (homArrowMapRight M g c)).map a.toPath (homVertex A B g i x.1, x.2)
    simp only [arrowExtension_map_toPath, homArrowMapRight_apply, LinearMap.comp_apply, map_add]
    exact Prod.ext (congrArg (· + _) (homVertex_naturality A B g i j a x.1)) rfl)

@[simp] theorem arrowExtensionPushoutHom_app_apply {M A B : QuiverRep.{u, v, w, t} k Q}
    (g : A ⟶ B) (c : HomArrow M A) (i : Q) (x : vertexSpace k Q A i × vertexSpace k Q M i) :
    ((arrowExtensionPushoutHom g c).app ((Paths.of Q).obj i)).hom x =
      (homVertex A B g i x.1, x.2) := (rfl)

end LongExactSequence

end TauCeti.QuiverRep
