module

public import PaperLib.Geometry.Lie.ParaKahler.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.TwoForm.Closed
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Almost Para-Complex, Para-Complex, and Para-Kähler Manifolds

Intrinsic smooth geometry of para-complex and para-Kähler manifolds on smooth manifolds modelled
over real normed spaces, built on `TauCeti`'s smooth nondegenerate metrics, indefinite Levi-Civita
connections, exterior calculus, and symplectic-Lagrangian API:

1. **Almost para-complex structures** (`Manifold.AlmostParaComplexStructure`): smooth tangent
   bundle endomorphisms `K` satisfying `K² = id` whose `+1` and `-1` eigenspaces are pointwise
   linearly equivalent, together with `posEigenSubspace`, `negEigenSubspace`, direct-sum
   splitting `isCompl_eigenspaces`, dimension count `finrank_eq_two_mul_halfDim`, finite-dimensional
   constructor `ofFinrankEq`, negation `-K`, constant structures `const`, and the canonical product
   structure `product` on `V × V`.
2. **Para-Nijenhuis tensor and para-complex structures**
   (`Manifold.AlmostParaComplexStructure.paraNijenhuis`, `Manifold.ParaComplexStructure`):
   tensorial construction via `TensorialAt.mkHom₂` of
   `N_K(X, Y) = [KX, KY] + [X, Y] - K([KX, Y] + [X, KY])`, algebraic symmetries, vanishing on
   constant structures, and equivalence `paraNijenhuis_eq_zero_iff_involutive` with simultaneous
   involutivity of the `±1` eigendistributions (with local and global smooth-field variants).
3. **Para-Kähler structures** (`Manifold.almostParaKahlerForm`, `Manifold.ParaKahlerStructure`):
   integrable `K` paired with a `K`-skew-symmetric smooth nondegenerate metric `g` whose
   fundamental two-form `ω(u, v) = g(u, Kv)` is closed; symplectic nondegeneracy, `g`-isotropy and
   `ω`-Lagrangianity of both eigendistributions, neutral signature `(n, n)`, covariant identities,
   and parallelism `∇K = 0` under the indefinite Levi-Civita connection (`covDerivK_eq_zero`).
4. **Canonical flat split model** (`Manifold.splitParaKahlerStructure`): the split pseudo-Euclidean
   model `(V × V, K(u, v) = (v, u), g((u₁, v₁), (u₂, v₂)) = ⟪u₁, u₂⟫ - ⟪v₁, v₂⟫)` and its
   concrete nontrivial instance on `ℝ × ℝ` of neutral signature `(1, 1)`.

## Main declarations

- `Manifold.AlmostParaComplexStructure`, `posEigenSubspace`, `negEigenSubspace`, `halfDim`,
  `isCompl_eigenspaces`, `finrank_eq_two_mul_halfDim`, `ofFinrankEq`, `neg`, `const`, `product`.
- `Manifold.AlmostParaComplexStructure.paraNijenhuis`, `paraNijenhuis_eq_zero_iff_involutive`,
  `Manifold.ParaComplexStructure`, `ofInvolutive`.
- `Manifold.almostParaKahlerForm`, `Manifold.ParaKahlerStructure`, `fundamentalForm`,
  `fundamentalForm_isSymplectic`, `eigenspace_isIsotropic_metric`, `eigenspace_isLagrangian`,
  `signature_metric`, `covDerivK_eq_zero`.
- `Manifold.splitMetric`, `Manifold.splitParaKahlerStructure`,
  `Manifold.nonempty_paraKahlerStructure_realProd`.
-/

public section

noncomputable section

open Bundle FiberBundle VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace Topology

namespace Manifold

/-! ### 1. Almost Para-Complex Structures -/

section AlmostParaComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An **almost para-complex structure** on a smooth manifold `M` is a smooth endomorphism field
`K` of `TM` satisfying `K² = id` at every point, such that the `+1` and `-1` eigenspaces
`ker (K_x - id)` and `ker (K_x + id)` are fiberwise linearly equivalent. -/
structure AlmostParaComplexStructure where
  /-- The underlying smooth section of the tangent endomorphism bundle. -/
  toEndomorphism :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
  /-- The involution identity `K_x (K_x v) = v` on every tangent fiber. -/
  apply_apply : ∀ (x : M) (v : TangentSpace I x), toEndomorphism x (toEndomorphism x v) = v
  /-- Fiberwise linear equivalence between the `+1` and `-1` eigenspaces of `K_x`. -/
  eigenEquiv : ∀ x : M, Nonempty
    (LinearMap.ker ((toEndomorphism x).toLinearMap - LinearMap.id) ≃ₗ[ℝ]
      LinearMap.ker ((toEndomorphism x).toLinearMap + LinearMap.id))

namespace AlmostParaComplexStructure

variable {I M}

/-- Extracting the underlying smooth endomorphism section is injective. -/
theorem toEndomorphism_injective :
    Function.Injective
      (toEndomorphism : AlmostParaComplexStructure I M →
        ContMDiffSection I (E →L[ℝ] E) ∞
          (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl

/-- Applying an almost para-complex structure `K` at `x` yields its continuous linear
endomorphism on `TangentSpace I x`. -/
instance : CoeFun (AlmostParaComplexStructure I M) fun _ ↦
    (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x where
  coe K x := K.toEndomorphism x

/-- Definitional unfolding of the function coercion on `AlmostParaComplexStructure`. -/
theorem coe_apply_def (K : AlmostParaComplexStructure I M) (x : M) :
    K x = K.toEndomorphism x := by rfl

/-- Two almost para-complex structures agreeing on every tangent vector are equal. -/
@[ext]
theorem ext {K L : AlmostParaComplexStructure I M}
    (h : ∀ (x : M) (v : TangentSpace I x), K x v = L x v) : K = L :=
  toEndomorphism_injective (by ext x v; exact h x v)

/-- Applying `K x` twice returns the tangent vector unchanged. -/
@[simp]
theorem apply_involution (K : AlmostParaComplexStructure I M) (x : M) (v : TangentSpace I x) :
    K x (K x v) = v := K.apply_apply x v

/-- Fiberwise composition identity `(K x) ∘L (K x) = id` as continuous linear maps. -/
theorem comp_self (K : AlmostParaComplexStructure I M) (x : M) :
    (K x).comp (K x) = ContinuousLinearMap.id ℝ (TangentSpace I x) := by ext v; simp

/-- Fiberwise composition identity `(K x).toLinearMap ∘ₗ (K x).toLinearMap = id`. -/
theorem toLinearMap_comp_self (K : AlmostParaComplexStructure I M) (x : M) :
    (K x).toLinearMap ∘ₗ (K x).toLinearMap = LinearMap.id := by ext v; exact K.apply_involution x v

section SmoothApply

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Applying `K` along a `C^n` base map `b` preserves `C^n` vector fields along `b`. -/
theorem contMDiff_apply {n : ℕ∞ω} [ENat.LEInfty n] (K : AlmostParaComplexStructure I M)
    {b : N → M} {V : ∀ y : N, TangentSpace I (b y)}
    (hV : ContMDiff I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (V y))) :
    ContMDiff I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (K (b y) (V y))) :=
  ((K.toEndomorphism.contMDiff.of_le ENat.LEInfty.out).comp
    ((contMDiff_proj (TangentSpace I)).comp hV)).clm_bundle_apply hV

/-- Applying `K` on an open set `U` preserves `C^n` local vector fields on `U`. -/
theorem contMDiffOn_apply {n : ℕ∞ω} [ENat.LEInfty n] (K : AlmostParaComplexStructure I M)
    {U : Set M} {V : ∀ y : M, TangentSpace I y} (hV : CMDiff[U] n (T% V)) :
    CMDiff[U] n (T% (fun y ↦ K y (V y))) :=
  ((K.toEndomorphism.contMDiff.of_le ENat.LEInfty.out).comp_contMDiffOn
    ((contMDiff_proj (TangentSpace I)).comp_contMDiffOn hV)).clm_bundle_apply hV

/-- Applying `K` along a base map `b` preserves vector fields differentiable at `y₀`. -/
theorem mdifferentiableAt_apply (K : AlmostParaComplexStructure I M) {b : N → M} {y₀ : N}
    {V : ∀ y : N, TangentSpace I (b y)}
    (hV : MDifferentiableAt I' I.tangent (fun y ↦ TotalSpace.mk' E (b y) (V y)) y₀) :
    MDifferentiableAt I' I.tangent (fun y ↦ TotalSpace.mk' E (b y) (K (b y) (V y))) y₀ :=
  ((K.toEndomorphism.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).comp y₀
    ((mdifferentiableAt_totalSpace _ _).1 hV).1).clm_bundle_apply hV

end SmoothApply

section Eigenspaces

/-- The `+1`-eigenspace `ker (K_x - id)` inside `TangentSpace I x`. -/
def posEigenSubspace (K : AlmostParaComplexStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x) := LinearMap.posEigenSubmodule (K x).toLinearMap

/-- The `-1`-eigenspace `ker (K_x + id)` inside `TangentSpace I x`. -/
def negEigenSubspace (K : AlmostParaComplexStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x) := LinearMap.negEigenSubmodule (K x).toLinearMap

/-- Definitional unfolding of `posEigenSubspace`. -/
theorem posEigenSubspace_def (K : AlmostParaComplexStructure I M) (x : M) :
    K.posEigenSubspace x = LinearMap.posEigenSubmodule (K x).toLinearMap := by rfl

/-- Definitional unfolding of `negEigenSubspace`. -/
theorem negEigenSubspace_def (K : AlmostParaComplexStructure I M) (x : M) :
    K.negEigenSubspace x = LinearMap.negEigenSubmodule (K x).toLinearMap := by rfl

/-- Characterization of membership in the `+1`-eigenspace of `K` at `x`. -/
@[simp]
theorem mem_posEigenSubspace_iff {K : AlmostParaComplexStructure I M} {x : M}
    {v : TangentSpace I x} : v ∈ K.posEigenSubspace x ↔ K x v = v := by
  rw [posEigenSubspace_def, LinearMap.mem_posEigenSubmodule_iff, ContinuousLinearMap.coe_coe]

/-- Characterization of membership in the `-1`-eigenspace of `K` at `x`. -/
@[simp]
theorem mem_negEigenSubspace_iff {K : AlmostParaComplexStructure I M} {x : M}
    {v : TangentSpace I x} : v ∈ K.negEigenSubspace x ↔ K x v = -v := by
  rw [negEigenSubspace_def, LinearMap.mem_negEigenSubmodule_iff, ContinuousLinearMap.coe_coe]

/-- At every point `x`, the `+1` and `-1` eigenspaces are complementary submodules of
`TangentSpace I x`. -/
theorem isCompl_eigenspaces (K : AlmostParaComplexStructure I M) (x : M) :
    IsCompl (K.posEigenSubspace x) (K.negEigenSubspace x) :=
  LinearMap.isCompl_posEigenSubmodule_negEigenSubmodule (K.toLinearMap_comp_self x)

/-- The half-dimension `Module.finrank ℝ E / 2` of the manifold. -/
def halfDim (_K : AlmostParaComplexStructure I M) : ℕ := Module.finrank ℝ E / 2

/-- Definitional unfolding of `halfDim`. -/
theorem halfDim_def (K : AlmostParaComplexStructure I M) :
    K.halfDim = Module.finrank ℝ E / 2 := by rfl

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- In finite dimensions, the `+1`-eigenspace at `x` has dimension `K.halfDim`. -/
theorem finrank_posEigenSubspace (K : AlmostParaComplexStructure I M) (x : M) :
    Module.finrank ℝ (K.posEigenSubspace x) = K.halfDim := by
  obtain ⟨e⟩ := K.eigenEquiv x
  have heq : Module.finrank ℝ (K.posEigenSubspace x) = Module.finrank ℝ (K.negEigenSubspace x) :=
    e.finrank_eq
  have hsum := Submodule.finrank_add_eq_of_isCompl (K.isCompl_eigenspaces x)
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  rw [halfDim_def]; omega

/-- In finite dimensions, the `-1`-eigenspace at `x` has dimension `K.halfDim`. -/
theorem finrank_negEigenSubspace (K : AlmostParaComplexStructure I M) (x : M) :
    Module.finrank ℝ (K.negEigenSubspace x) = K.halfDim := by
  obtain ⟨e⟩ := K.eigenEquiv x
  rw [← K.finrank_posEigenSubspace x]
  exact e.finrank_eq.symm

/-- On a nonempty finite-dimensional manifold carrying an almost para-complex structure, the
model dimension is even: `Module.finrank ℝ E = 2 * K.halfDim`. -/
theorem finrank_eq_two_mul_halfDim [Nonempty M] (K : AlmostParaComplexStructure I M) :
    Module.finrank ℝ E = 2 * K.halfDim := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hsum := Submodule.finrank_add_eq_of_isCompl (K.isCompl_eigenspaces x)
  rw [K.finrank_posEigenSubspace x, K.finrank_negEigenSubspace x] at hsum
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  omega

/-- Finite-dimensional constructor for `AlmostParaComplexStructure` from equal eigenspace
dimensions `finrank pos = finrank neg`. -/
@[expose] def ofFinrankEq
    (toEndomorphism : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x))
    (apply_apply : ∀ (x : M) (v : TangentSpace I x), toEndomorphism x (toEndomorphism x v) = v)
    (hfinrank : ∀ x : M,
      Module.finrank ℝ (LinearMap.posEigenSubmodule (toEndomorphism x).toLinearMap) =
        Module.finrank ℝ (LinearMap.negEigenSubmodule (toEndomorphism x).toLinearMap)) :
    AlmostParaComplexStructure I M where
  toEndomorphism := toEndomorphism
  apply_apply := apply_apply
  eigenEquiv x := ⟨LinearEquiv.ofFinrankEq _ _ (hfinrank x)⟩

end FiniteDimensional

end Eigenspaces

section NegAndConst

/-- The opposite almost para-complex structure `-K`, swapping the `+1` and `-1` eigenspaces. -/
def neg (K : AlmostParaComplexStructure I M) : AlmostParaComplexStructure I M where
  toEndomorphism := -K.toEndomorphism
  apply_apply x v := by simp
  eigenEquiv x := by
    obtain ⟨e⟩ := K.eigenEquiv x
    refine ⟨(LinearEquiv.ofEq _ _ ?_).trans (e.symm.trans (LinearEquiv.ofEq _ _ ?_))⟩
    · have h := LinearMap.posEigenSubmodule_neg (K x).toLinearMap
      simpa [LinearMap.posEigenSubmodule_def, LinearMap.negEigenSubmodule_def] using h
    · have h := LinearMap.posEigenSubmodule_neg (-(K x).toLinearMap)
      rw [neg_neg] at h
      simpa [LinearMap.posEigenSubmodule_def, LinearMap.negEigenSubmodule_def] using h

instance : Neg (AlmostParaComplexStructure I M) := ⟨neg⟩

/-- Negating an almost para-complex structure negates its endomorphism section. -/
@[simp]
theorem neg_toEndomorphism (K : AlmostParaComplexStructure I M) :
    (-K).toEndomorphism = -K.toEndomorphism := by rfl

/-- Evaluating `-K` at `x` negates `K x`. -/
theorem neg_apply (K : AlmostParaComplexStructure I M) (x : M) (v : TangentSpace I x) :
    (-K) x v = -K x v := by rfl

/-- Double negation returns the original almost para-complex structure. -/
@[simp]
theorem neg_neg (K : AlmostParaComplexStructure I M) : -(-K) = K := by ext x v; simp

/-- A constant involution on a real normed space `V` with equivalent `±1` eigenspaces defines
a constant almost para-complex structure on `(modelWithCornersSelf ℝ V) V`. -/
def const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Kc : V →L[ℝ] V) (hKc : ∀ v, Kc (Kc v) = v)
    (heig : Nonempty (LinearMap.ker (Kc.toLinearMap - LinearMap.id) ≃ₗ[ℝ]
      LinearMap.ker (Kc.toLinearMap + LinearMap.id))) :
    AlmostParaComplexStructure (modelWithCornersSelf ℝ V) V where
  toEndomorphism :=
    ⟨fun _ ↦ Kc, fun x ↦ by
      rw [contMDiffAt_hom_bundle]
      exact ⟨contMDiffAt_id, by
        simpa [inCoordinates_tangent_bundle_core_model_space] using
          (contMDiffAt_const (x := x) (c := Kc))⟩⟩
  apply_apply _ v := hKc v
  eigenEquiv _ := heig

/-- The endomorphism section of a constant almost para-complex structure equals `Kc` at every
point. -/
@[simp]
theorem const_toEndomorphism_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Kc : V →L[ℝ] V) (hKc : ∀ v, Kc (Kc v) = v)
    (heig : Nonempty (LinearMap.ker (Kc.toLinearMap - LinearMap.id) ≃ₗ[ℝ]
      LinearMap.ker (Kc.toLinearMap + LinearMap.id))) (x : V) :
    (const Kc hKc heig).toEndomorphism x = Kc := by rfl

/-- Evaluating a constant almost para-complex structure applies `Kc`. -/
theorem const_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Kc : V →L[ℝ] V) (hKc : ∀ v, Kc (Kc v) = v)
    (heig : Nonempty (LinearMap.ker (Kc.toLinearMap - LinearMap.id) ≃ₗ[ℝ]
      LinearMap.ker (Kc.toLinearMap + LinearMap.id))) (x v : V) :
    const Kc hKc heig x v = Kc v := by rfl

private def swapCLM (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (V × V) →L[ℝ] (V × V) :=
  (ContinuousLinearMap.snd ℝ V V).prod (ContinuousLinearMap.fst ℝ V V)

@[simp]
private theorem swapCLM_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : V × V) : swapCLM V p = (p.2, p.1) := by rfl

private def swapPosEquiv (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    LinearMap.ker ((swapCLM V).toLinearMap - LinearMap.id) ≃ₗ[ℝ] V where
  toFun p := p.1.1; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun v := ⟨(v, v), by simp [LinearMap.mem_ker]⟩
  left_inv p := by
    have hp := p.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
      swapCLM_apply, LinearMap.id_apply, sub_eq_zero] at hp
    exact Subtype.ext (Prod.ext rfl (congrArg Prod.fst hp).symm)
  right_inv _ := rfl

private def swapNegEquiv (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    LinearMap.ker ((swapCLM V).toLinearMap + LinearMap.id) ≃ₗ[ℝ] V where
  toFun p := p.1.1; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun v := ⟨(v, -v), by simp [LinearMap.mem_ker]⟩
  left_inv p := by
    have hp := p.2
    rw [LinearMap.mem_ker, LinearMap.add_apply, ContinuousLinearMap.coe_coe,
      swapCLM_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg] at hp
    exact Subtype.ext (Prod.ext rfl (congrArg Prod.fst hp).symm)
  right_inv _ := rfl

/-- The canonical split almost para-complex structure on `V × V`, sending `(u, v)` to
`(v, u)`. -/
def product (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    AlmostParaComplexStructure (modelWithCornersSelf ℝ (V × V)) (V × V) :=
  const (swapCLM V) (fun p ↦ by ext <;> simp) ⟨(swapPosEquiv V).trans (swapNegEquiv V).symm⟩

/-- Evaluating `AlmostParaComplexStructure.product V` at `x` swaps the two coordinates. -/
@[simp]
theorem product_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x v : V × V) :
    product V x v = (v.2, v.1) := by rfl

end NegAndConst

end AlmostParaComplexStructure

end AlmostParaComplex

/-! ### 2. Para-Nijenhuis Tensor and Para-Complex Structures -/

section ParaNijenhuis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace AlmostParaComplexStructure

private def paraNijenhuisAux (K : AlmostParaComplexStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I (fun y ↦ K y (X y)) (fun y ↦ K y (Y y)) x + mlieBracket I X Y x -
    K x (mlieBracket I (fun y ↦ K y (X y)) Y x + mlieBracket I X (fun y ↦ K y (Y y)) x)

private lemma paraNijenhuisAux_swap (K : AlmostParaComplexStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    paraNijenhuisAux K X Y x = -paraNijenhuisAux K Y X x := by
  simp only [paraNijenhuisAux]
  rw [mlieBracket_swap_apply (V := fun y ↦ K y (X y)), mlieBracket_swap_apply (V := X),
    mlieBracket_swap_apply (V := fun y ↦ K y (X y)) (W := Y),
    mlieBracket_swap_apply (V := X) (W := fun y ↦ K y (Y y))]
  simp only [map_add, map_neg]
  abel

private lemma paraNijenhuisAux_apply_left (K : AlmostParaComplexStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    paraNijenhuisAux K (fun y ↦ K y (X y)) Y x = -K x (paraNijenhuisAux K X Y x) := by
  simp only [paraNijenhuisAux, apply_involution, map_sub, map_add]
  abel

section Complete

variable [CompleteSpace E]

private theorem paraNijenhuisAux_tensorial₁ (K : AlmostParaComplexStructure I M)
    (Y : Π x : M, TangentSpace I x) (x : M) :
    TensorialAt I E (paraNijenhuisAux K · Y x) x where
  smul {f X} hf hX := by
    have hKX := K.mdifferentiableAt_apply hX
    have hKfX : (fun y ↦ K y ((f • X) y)) = f • fun y ↦ K y (X y) := by ext y; simp
    simp only [paraNijenhuisAux, hKfX, mlieBracket_smul_left hf hX, mlieBracket_smul_left hf hKX,
      map_add, map_smul, apply_involution]
    module
  add {X X'} hX hX' := by
    have hKX := K.mdifferentiableAt_apply hX
    have hKX' := K.mdifferentiableAt_apply hX'
    have hKXX' : (fun y ↦ K y ((X + X') y)) = (fun y ↦ K y (X y)) + fun y ↦ K y (X' y) := by
      ext y; simp
    simp only [paraNijenhuisAux, hKXX', mlieBracket_add_left hX hX', mlieBracket_add_left hKX hKX',
      map_add]
    abel

private theorem paraNijenhuisAux_tensorial₂ (K : AlmostParaComplexStructure I M)
    (X : Π x : M, TangentSpace I x) (x : M) :
    TensorialAt I E (paraNijenhuisAux K X · x) x where
  smul {f Y} hf hY := by
    rw [paraNijenhuisAux_swap K X, (paraNijenhuisAux_tensorial₁ K X x).smul hf hY,
      paraNijenhuisAux_swap K Y X]
    simp
  add {Y Y'} hY hY' := by
    rw [paraNijenhuisAux_swap K X, (paraNijenhuisAux_tensorial₁ K X x).add hY hY',
      paraNijenhuisAux_swap K Y X, paraNijenhuisAux_swap K Y' X]
    abel

end Complete

private def projPosSection (K : AlmostParaComplexStructure I M)
    (X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  (2⁻¹ : ℝ) • (X x + K x (X x))

private lemma projPosSection_mem (K : AlmostParaComplexStructure I M)
    (X : Π x : M, TangentSpace I x) (x : M) :
    projPosSection K X x ∈ K.posEigenSubspace x := by
  rw [mem_posEigenSubspace_iff, projPosSection, map_smul, map_add, apply_involution]
  congr 1; exact add_comm _ _

private lemma contMDiffOn_projPosSection (K : AlmostParaComplexStructure I M)
    {n : ℕ∞ω} [ENat.LEInfty n] {U : Set M} {X : Π x : M, TangentSpace I x}
    (hX : CMDiff[U] n (T% X)) : CMDiff[U] n (T% (projPosSection K X)) :=
  (contMDiffOn_const (c := (2⁻¹ : ℝ))).smul_section (hX.add_section (K.contMDiffOn_apply hX))

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The **para-Nijenhuis tensor** of an almost para-complex structure `K` at `x`: the continuous
bilinear map on `T_x M` whose value on differentiable vector fields `X`, `Y` is
`[KX, KY] + [X, Y] - K([KX, Y] + [X, KY])` at `x`. -/
def paraNijenhuis (K : AlmostParaComplexStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  have := FiniteDimensional.completeSpace ℝ E
  TensorialAt.mkHom₂ (paraNijenhuisAux K · · x) x
    (fun Y _ ↦ paraNijenhuisAux_tensorial₁ K Y x)
    (fun X _ ↦ paraNijenhuisAux_tensorial₂ K X x)

private lemma paraNijenhuis_apply_eq_aux (K : AlmostParaComplexStructure I M)
    {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    K.paraNijenhuis x (X x) (Y x) = paraNijenhuisAux K X Y x :=
  TensorialAt.mkHom₂_apply _ _ hX hY

/-- On vector fields differentiable at `x`, `K.paraNijenhuis x (X x) (Y x)` equals
`[KX, KY] + [X, Y] - K([KX, Y] + [X, KY])` at `x`. -/
theorem paraNijenhuis_apply (K : AlmostParaComplexStructure I M)
    {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    K.paraNijenhuis x (X x) (Y x) =
      mlieBracket I (fun y ↦ K y (X y)) (fun y ↦ K y (Y y)) x + mlieBracket I X Y x -
        K x (mlieBracket I (fun y ↦ K y (X y)) Y x +
          mlieBracket I X (fun y ↦ K y (Y y)) x) :=
  K.paraNijenhuis_apply_eq_aux hX hY

private lemma paraNijenhuis_apply_extend (K : AlmostParaComplexStructure I M) (x : M)
    (v w : TangentSpace I x) :
    K.paraNijenhuis x v w = paraNijenhuisAux K (extend E v) (extend E w) x := by
  conv_lhs => rw [← extend_apply_self E v, ← extend_apply_self E w]
  exact K.paraNijenhuis_apply_eq_aux (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..)

/-- The para-Nijenhuis tensor is skew-symmetric in its tangent arguments. -/
theorem paraNijenhuis_antisymm (K : AlmostParaComplexStructure I M) (x : M)
    (v w : TangentSpace I x) :
    K.paraNijenhuis x v w = -K.paraNijenhuis x w v := by
  rw [K.paraNijenhuis_apply_extend, K.paraNijenhuis_apply_extend, paraNijenhuisAux_swap]

/-- The para-Nijenhuis tensor vanishes on the diagonal. -/
@[simp]
theorem paraNijenhuis_self (K : AlmostParaComplexStructure I M) (x : M)
    (v : TangentSpace I x) : K.paraNijenhuis x v v = 0 := by
  linear_combination (norm := module) (2⁻¹ : ℝ) • K.paraNijenhuis_antisymm x v v

/-- The para-Nijenhuis tensor anticommutes with `K` in its first argument:
`N_K(Kv, w) = -K N_K(v, w)`. -/
@[simp]
theorem paraNijenhuis_apply_left (K : AlmostParaComplexStructure I M) (x : M)
    (v w : TangentSpace I x) :
    K.paraNijenhuis x (K x v) w = -K x (K.paraNijenhuis x v w) := by
  have hKX := K.mdifferentiableAt_apply (mdifferentiableAt_extend I E v)
  conv_lhs => rw [← extend_apply_self E v, ← extend_apply_self E w]
  rw [K.paraNijenhuis_apply_eq_aux hKX (mdifferentiableAt_extend ..),
    paraNijenhuisAux_apply_left, K.paraNijenhuis_apply_extend]

/-- The para-Nijenhuis tensor anticommutes with `K` in its second argument:
`N_K(v, Kw) = -K N_K(v, w)`. -/
@[simp]
theorem paraNijenhuis_apply_right (K : AlmostParaComplexStructure I M) (x : M)
    (v w : TangentSpace I x) :
    K.paraNijenhuis x v (K x w) = -K x (K.paraNijenhuis x v w) := by
  rw [K.paraNijenhuis_antisymm, K.paraNijenhuis_apply_left, K.paraNijenhuis_antisymm x w v]
  simp

/-- Applying `K` to both arguments preserves the para-Nijenhuis tensor:
`N_K(Kv, Kw) = N_K(v, w)`. -/
theorem paraNijenhuis_apply_both (K : AlmostParaComplexStructure I M) (x : M)
    (v w : TangentSpace I x) :
    K.paraNijenhuis x (K x v) (K x w) = K.paraNijenhuis x v w := by
  rw [K.paraNijenhuis_apply_left, K.paraNijenhuis_apply_right]; simp

/-- Negating an almost para-complex structure leaves its para-Nijenhuis tensor unchanged. -/
@[simp]
theorem paraNijenhuis_neg (K : AlmostParaComplexStructure I M) (x : M) :
    (-K).paraNijenhuis x = K.paraNijenhuis x := by
  ext v w
  rw [(-K).paraNijenhuis_apply_extend, K.paraNijenhuis_apply_extend]
  simp only [paraNijenhuisAux, neg_apply, ← Pi.neg_def, mlieBracket_neg_left,
    mlieBracket_neg_right, map_add, map_neg]
  abel

/-- Every constant almost para-complex structure on a finite-dimensional model space has
vanishing para-Nijenhuis tensor. -/
@[simp]
theorem paraNijenhuis_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (Kc : V →L[ℝ] V) (hKc : ∀ v, Kc (Kc v) = v)
    (heig : Nonempty (LinearMap.ker (Kc.toLinearMap - LinearMap.id) ≃ₗ[ℝ]
      LinearMap.ker (Kc.toLinearMap + LinearMap.id))) (x : V) :
    (const Kc hKc heig).paraNijenhuis x = 0 := by
  have := FiniteDimensional.completeSpace ℝ V
  ext v w
  let X (u : V) : Π y : V, TangentSpace (modelWithCornersSelf ℝ V) y := fun _ ↦ u
  have hc (u : V) : MDiffAt (T% (X u)) x := by
    let u₀ : TangentSpace (modelWithCornersSelf ℝ V) x := (NormedSpace.fromTangentSpace x).symm u
    have heq : FiberBundle.extend (x := x) V u₀ = X u := by
      ext y
      rw [TauCeti.Manifold.extend_eq_trivializationAt_symm]
      change (trivializationAt V (TangentSpace (modelWithCornersSelf ℝ V)) x).symm y u = u
      rw [← (trivializationAt V (TangentSpace (modelWithCornersSelf ℝ V)) x).symmL_apply
        (R := ℝ) (Set.mem_univ y), TangentBundle.symmL_model_space]
      rfl
    rw [← heq]; exact FiberBundle.mdifferentiableAt_extend _ V _
  let v₀ : V := NormedSpace.fromTangentSpace x v; let w₀ : V := NormedSpace.fromTangentSpace x w
  change (const Kc hKc heig).paraNijenhuis x (X v₀ x) (X w₀ x) = 0
  rw [paraNijenhuis_apply (const Kc hKc heig) (hc v₀) (hc w₀)]
  have hKconst (u : V) :
      (fun y : V ↦ (const Kc hKc heig).toEndomorphism y u) = fun _ : V ↦ Kc u := rfl
  simp only [X, hKconst, mlieBracket_const_model_space, add_zero, map_zero, sub_zero]

private lemma paraNijenhuis_pos_neg_eq_zero (K : AlmostParaComplexStructure I M) (x : M)
    {v w : TangentSpace I x} (hv : v ∈ K.posEigenSubspace x) (hw : w ∈ K.negEigenSubspace x) :
    K.paraNijenhuis x v w = 0 := by
  have h1 : K.paraNijenhuis x v w = -K x (K.paraNijenhuis x v w) := by
    rw [← K.paraNijenhuis_apply_left, mem_posEigenSubspace_iff.mp hv]
  have h2 : K.paraNijenhuis x v w = K x (K.paraNijenhuis x v w) := by
    have h := K.paraNijenhuis_apply_right x v w
    rwa [mem_negEigenSubspace_iff.mp hw, map_neg, neg_inj] at h
  linear_combination (norm := module) (2⁻¹ : ℝ) • (h1 + h2)

private lemma paraNijenhuis_eq_zero_of_eigenspaces (K : AlmostParaComplexStructure I M)
    (hpos : ∀ (x : M) {a b : TangentSpace I x},
      a ∈ K.posEigenSubspace x → b ∈ K.posEigenSubspace x → K.paraNijenhuis x a b = 0)
    (hneg : ∀ (x : M) {a b : TangentSpace I x},
      a ∈ K.negEigenSubspace x → b ∈ K.negEigenSubspace x → K.paraNijenhuis x a b = 0) :
    K.paraNijenhuis = 0 := by
  ext x v w
  have htop := (K.isCompl_eigenspaces x).codisjoint.eq_top
  obtain ⟨v1, hv1, v2, hv2, hv⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : v ∈ _)
  obtain ⟨w1, hw1, w2, hw2, hw⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : w ∈ _)
  have hnp : K.paraNijenhuis x v2 w1 = 0 := by
    rw [K.paraNijenhuis_antisymm, K.paraNijenhuis_pos_neg_eq_zero x hw1 hv2, neg_zero]
  rw [← hv, ← hw, map_add, map_add, _root_.add_apply, _root_.add_apply,
    K.paraNijenhuis_pos_neg_eq_zero x hv1 hw2, hnp, hpos x hv1 hw1, hneg x hv2 hw2]
  simp

omit [FiniteDimensional ℝ E] in
private lemma posEigenSubspace_neg (K : AlmostParaComplexStructure I M) (x : M) :
    (-K).posEigenSubspace x = K.negEigenSubspace x := by
  ext v; simp [neg_eq_iff_eq_neg]

private lemma paraNijenhuis_pos_eq_zero_of_section (K : AlmostParaComplexStructure I M)
    {x : M} {a b : TangentSpace I x} {V W : Π y : M, TangentSpace I y}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) (hVx : V x = a) (hWx : W x = b)
    (hVp : ∀ y, V y ∈ K.posEigenSubspace y) (hWp : ∀ y, W y ∈ K.posEigenSubspace y)
    (hbr : mlieBracket I V W x ∈ K.posEigenSubspace x) : K.paraNijenhuis x a b = 0 := by
  have hcalc := K.paraNijenhuis_apply hV hW
  have hKV : (fun y ↦ K y (V y)) = V := funext fun y ↦ mem_posEigenSubspace_iff.mp (hVp y)
  have hKW : (fun y ↦ K y (W y)) = W := funext fun y ↦ mem_posEigenSubspace_iff.mp (hWp y)
  rw [hVx, hWx, hKV, hKW] at hcalc
  rw [hcalc, map_add, mem_posEigenSubspace_iff.mp hbr]
  module

private lemma mlieBracket_mem_posEigenSubspace_of_paraNijenhuis_eq_zero
    (K : AlmostParaComplexStructure I M) (hN : K.paraNijenhuis = 0)
    {U : Set M} (hU : IsOpen U) {V W : Π x : M, TangentSpace I x}
    (hV : MDiff[U] (T% V)) (hW : MDiff[U] (T% W))
    (hVU : ∀ y ∈ U, V y ∈ K.posEigenSubspace y) (hWU : ∀ y ∈ U, W y ∈ K.posEigenSubspace y)
    {x : M} (hx : x ∈ U) : mlieBracket I V W x ∈ K.posEigenSubspace x := by
  have heqV : (fun y ↦ K y (V y)) =ᶠ[𝓝 x] V := by
    filter_upwards [hU.mem_nhds hx] with y hy; exact mem_posEigenSubspace_iff.mp (hVU y hy)
  have heqW : (fun y ↦ K y (W y)) =ᶠ[𝓝 x] W := by
    filter_upwards [hU.mem_nhds hx] with y hy; exact mem_posEigenSubspace_iff.mp (hWU y hy)
  have hcalc := K.paraNijenhuis_apply (hV.mdifferentiableAt (hU.mem_nhds hx))
    (hW.mdifferentiableAt (hU.mem_nhds hx))
  rw [hN, Pi.zero_apply, zero_apply, zero_apply, heqV.mlieBracket_vectorField_eq heqW,
    heqV.mlieBracket_vectorField_eq (Filter.EventuallyEq.rfl : W =ᶠ[𝓝 x] W),
    (Filter.EventuallyEq.rfl : V =ᶠ[𝓝 x] V).mlieBracket_vectorField_eq heqW, map_add] at hcalc
  rw [mem_posEigenSubspace_iff]
  linear_combination (norm := module) (2⁻¹ : ℝ) • hcalc

private lemma mlieBracket_mem_negEigenSubspace_of_paraNijenhuis_eq_zero
    (K : AlmostParaComplexStructure I M) (hN : K.paraNijenhuis = 0)
    {U : Set M} (hU : IsOpen U) {V W : Π x : M, TangentSpace I x}
    (hV : MDiff[U] (T% V)) (hW : MDiff[U] (T% W))
    (hVU : ∀ y ∈ U, V y ∈ K.negEigenSubspace y) (hWU : ∀ y ∈ U, W y ∈ K.negEigenSubspace y)
    {x : M} (hx : x ∈ U) : mlieBracket I V W x ∈ K.negEigenSubspace x := by
  simp only [← K.posEigenSubspace_neg] at hVU hWU ⊢
  exact (-K).mlieBracket_mem_posEigenSubspace_of_paraNijenhuis_eq_zero
    (by ext y v w; rw [paraNijenhuis_neg, hN]) hU hV hW hVU hWU hx

private lemma paraNijenhuis_pos_eq_zero_of_contMDiffOn (K : AlmostParaComplexStructure I M)
    (hpos : ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃V W : Π x : M, TangentSpace I x⦄,
      CMDiff[U] ∞ (T% V) → CMDiff[U] ∞ (T% W) →
      (∀ x ∈ U, V x ∈ K.posEigenSubspace x) → (∀ x ∈ U, W x ∈ K.posEigenSubspace x) →
      ∀ x ∈ U, mlieBracket I V W x ∈ K.posEigenSubspace x)
    (x : M) {a b : TangentSpace I x} (ha : a ∈ K.posEigenSubspace x)
    (hb : b ∈ K.posEigenSubspace x) : K.paraNijenhuis x a b = 0 := by
  obtain ⟨U1, hU1, hU1s⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E a
  obtain ⟨U2, hU2, hU2s⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E b
  let U := interior (U1 ∩ U2)
  have hxU : x ∈ U := mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hU1 hU2)
  have hVc : CMDiff[U] ∞ (T% (projPosSection K (extend E a))) :=
    K.contMDiffOn_projPosSection (hU1s.mono (interior_subset.trans Set.inter_subset_left))
  have hWc : CMDiff[U] ∞ (T% (projPosSection K (extend E b))) :=
    K.contMDiffOn_projPosSection (hU2s.mono (interior_subset.trans Set.inter_subset_right))
  exact K.paraNijenhuis_pos_eq_zero_of_section
    ((hVc.mdifferentiableOn (by simp)).mdifferentiableAt (isOpen_interior.mem_nhds hxU))
    ((hWc.mdifferentiableOn (by simp)).mdifferentiableAt (isOpen_interior.mem_nhds hxU))
    (by simp [projPosSection, extend_apply_self, mem_posEigenSubspace_iff.mp ha]; module)
    (by simp [projPosSection, extend_apply_self, mem_posEigenSubspace_iff.mp hb]; module)
    (projPosSection_mem K _) (projPosSection_mem K _)
    (hpos isOpen_interior hVc hWc (fun y _ ↦ projPosSection_mem K _ y)
      (fun y _ ↦ projPosSection_mem K _ y) x hxU)

private lemma paraNijenhuis_eq_zero_of_contMDiffOn_involutive
    (K : AlmostParaComplexStructure I M)
    (hpos : ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃V W : Π x : M, TangentSpace I x⦄,
      CMDiff[U] ∞ (T% V) → CMDiff[U] ∞ (T% W) →
      (∀ x ∈ U, V x ∈ K.posEigenSubspace x) → (∀ x ∈ U, W x ∈ K.posEigenSubspace x) →
      ∀ x ∈ U, mlieBracket I V W x ∈ K.posEigenSubspace x)
    (hneg : ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃V W : Π x : M, TangentSpace I x⦄,
      CMDiff[U] ∞ (T% V) → CMDiff[U] ∞ (T% W) →
      (∀ x ∈ U, V x ∈ K.negEigenSubspace x) → (∀ x ∈ U, W x ∈ K.negEigenSubspace x) →
      ∀ x ∈ U, mlieBracket I V W x ∈ K.negEigenSubspace x) :
    K.paraNijenhuis = 0 := by
  refine K.paraNijenhuis_eq_zero_of_eigenspaces
    (fun x _ _ ha hb ↦ K.paraNijenhuis_pos_eq_zero_of_contMDiffOn hpos x ha hb)
    (fun x _ _ ha hb ↦ ?_)
  rw [← paraNijenhuis_neg K x]
  refine (-K).paraNijenhuis_pos_eq_zero_of_contMDiffOn ?_ x
    (by rwa [K.posEigenSubspace_neg]) (by rwa [K.posEigenSubspace_neg])
  intro U hU V W hV hW hVU hWU y hy
  simp only [K.posEigenSubspace_neg] at hVU hWU ⊢
  exact hneg hU hV hW hVU hWU y hy

private lemma paraNijenhuis_pos_eq_zero_of_contMDiff [T2Space M]
    (K : AlmostParaComplexStructure I M)
    (hpos : ∀ ⦃V W : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% V) → CMDiff ∞ (T% W) →
      (∀ x, V x ∈ K.posEigenSubspace x) → (∀ x, W x ∈ K.posEigenSubspace x) →
      ∀ x, mlieBracket I V W x ∈ K.posEigenSubspace x)
    (x : M) {a b : TangentSpace I x} (ha : a ∈ K.posEigenSubspace x)
    (hb : b ∈ K.posEigenSubspace x) : K.paraNijenhuis x a b = 0 := by
  obtain ⟨A, hA, hAx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
  obtain ⟨B, hB, hBx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ b
  have hVc := contMDiffOn_univ.mp (K.contMDiffOn_projPosSection hA.contMDiffOn)
  have hWc := contMDiffOn_univ.mp (K.contMDiffOn_projPosSection hB.contMDiffOn)
  exact K.paraNijenhuis_pos_eq_zero_of_section (hVc.mdifferentiableAt (by simp))
    (hWc.mdifferentiableAt (by simp))
    (by simp [projPosSection, hAx, mem_posEigenSubspace_iff.mp ha]; module)
    (by simp [projPosSection, hBx, mem_posEigenSubspace_iff.mp hb]; module)
    (projPosSection_mem K A) (projPosSection_mem K B)
    (hpos hVc hWc (projPosSection_mem K A) (projPosSection_mem K B) x)

/-- **Integrability theorem for almost para-complex structures**: the para-Nijenhuis tensor
vanishes if and only if both `±1` eigendistributions are involutive. -/
theorem paraNijenhuis_eq_zero_iff_involutive (K : AlmostParaComplexStructure I M) :
    K.paraNijenhuis = 0 ↔
      TauCeti.IsInvolutiveDistribution I K.posEigenSubspace ∧
        TauCeti.IsInvolutiveDistribution I K.negEigenSubspace := by
  rw [TauCeti.isInvolutiveDistribution_iff, TauCeti.isInvolutiveDistribution_iff]
  refine ⟨fun hN ↦ ⟨fun _ hU _ _ hV hW ↦
      K.mlieBracket_mem_posEigenSubspace_of_paraNijenhuis_eq_zero hN hU hV hW,
    fun _ hU _ _ hV hW ↦
      K.mlieBracket_mem_negEigenSubspace_of_paraNijenhuis_eq_zero hN hU hV hW⟩,
    fun ⟨hpos, hneg⟩ ↦ K.paraNijenhuis_eq_zero_of_contMDiffOn_involutive
      (fun _ hU _ _ hV hW ↦ hpos hU (hV.mdifferentiableOn (by simp))
        (hW.mdifferentiableOn (by simp)))
      (fun _ hU _ _ hV hW ↦ hneg hU (hV.mdifferentiableOn (by simp))
        (hW.mdifferentiableOn (by simp)))⟩

/-- Smooth local vector-field characterization of vanishing para-Nijenhuis tensor. -/
theorem paraNijenhuis_eq_zero_iff_contMDiffOn_involutive (K : AlmostParaComplexStructure I M) :
    K.paraNijenhuis = 0 ↔
      (∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃V W : Π x : M, TangentSpace I x⦄,
        CMDiff[U] ∞ (T% V) → CMDiff[U] ∞ (T% W) →
        (∀ x ∈ U, V x ∈ K.posEigenSubspace x) → (∀ x ∈ U, W x ∈ K.posEigenSubspace x) →
        ∀ x ∈ U, mlieBracket I V W x ∈ K.posEigenSubspace x) ∧
      (∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃V W : Π x : M, TangentSpace I x⦄,
        CMDiff[U] ∞ (T% V) → CMDiff[U] ∞ (T% W) →
        (∀ x ∈ U, V x ∈ K.negEigenSubspace x) → (∀ x ∈ U, W x ∈ K.negEigenSubspace x) →
        ∀ x ∈ U, mlieBracket I V W x ∈ K.negEigenSubspace x) := by
  refine ⟨fun hN ↦ ?_, fun ⟨hp, hn⟩ ↦ K.paraNijenhuis_eq_zero_of_contMDiffOn_involutive hp hn⟩
  rw [K.paraNijenhuis_eq_zero_iff_involutive, TauCeti.isInvolutiveDistribution_iff,
    TauCeti.isInvolutiveDistribution_iff] at hN
  exact ⟨fun _ hU _ _ hV hW ↦ hN.1 hU (hV.mdifferentiableOn (by simp))
      (hW.mdifferentiableOn (by simp)),
    fun _ hU _ _ hV hW ↦ hN.2 hU (hV.mdifferentiableOn (by simp))
      (hW.mdifferentiableOn (by simp))⟩

/-- Global smooth vector-field characterization of vanishing para-Nijenhuis tensor on Hausdorff
manifolds. -/
theorem paraNijenhuis_eq_zero_iff_contMDiff_involutive [T2Space M]
    (K : AlmostParaComplexStructure I M) :
    K.paraNijenhuis = 0 ↔
      (∀ ⦃V W : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% V) → CMDiff ∞ (T% W) →
        (∀ x, V x ∈ K.posEigenSubspace x) → (∀ x, W x ∈ K.posEigenSubspace x) →
        ∀ x, mlieBracket I V W x ∈ K.posEigenSubspace x) ∧
      (∀ ⦃V W : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% V) → CMDiff ∞ (T% W) →
        (∀ x, V x ∈ K.negEigenSubspace x) → (∀ x, W x ∈ K.negEigenSubspace x) →
        ∀ x, mlieBracket I V W x ∈ K.negEigenSubspace x) := by
  constructor
  · intro hN
    rw [K.paraNijenhuis_eq_zero_iff_involutive, TauCeti.isInvolutiveDistribution_iff,
      TauCeti.isInvolutiveDistribution_iff] at hN
    exact ⟨fun _ _ hV hW hVU hWU x ↦ hN.1 isOpen_univ (hV.contMDiffOn.mdifferentiableOn (by simp))
        (hW.contMDiffOn.mdifferentiableOn (by simp)) (fun y _ ↦ hVU y) (fun y _ ↦ hWU y) x trivial,
      fun _ _ hV hW hVU hWU x ↦ hN.2 isOpen_univ (hV.contMDiffOn.mdifferentiableOn (by simp))
        (hW.contMDiffOn.mdifferentiableOn (by simp)) (fun y _ ↦ hVU y) (fun y _ ↦ hWU y) x trivial⟩
  · rintro ⟨hpos, hneg⟩
    refine K.paraNijenhuis_eq_zero_of_eigenspaces
      (fun x _ _ ha hb ↦ K.paraNijenhuis_pos_eq_zero_of_contMDiff hpos x ha hb)
      (fun x _ _ ha hb ↦ ?_)
    rw [← paraNijenhuis_neg K x]
    refine (-K).paraNijenhuis_pos_eq_zero_of_contMDiff ?_ x
      (by rwa [K.posEigenSubspace_neg]) (by rwa [K.posEigenSubspace_neg])
    intro V W hV hW hVU hWU y
    simp only [K.posEigenSubspace_neg] at hVU hWU ⊢
    exact hneg hV hW hVU hWU y

end FiniteDimensional

end AlmostParaComplexStructure

variable [FiniteDimensional ℝ E] (I M)

/-- A **para-complex structure** on a finite-dimensional smooth manifold `M` is an integrable
almost para-complex structure `K`, meaning its para-Nijenhuis tensor vanishes identically. -/
structure ParaComplexStructure extends
    toAlmostParaComplex : AlmostParaComplexStructure I M where
  /-- Integrability: vanishing of the para-Nijenhuis tensor. -/
  integrable : toAlmostParaComplex.paraNijenhuis = 0

namespace ParaComplexStructure

variable {I M}

/-- Applying a para-complex structure `P` at `x` returns its endomorphism of `TangentSpace I x`. -/
instance : CoeFun (ParaComplexStructure I M) fun _ ↦
    (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x where
  coe P x := P.toAlmostParaComplex x

/-- Definitional unfolding of the function coercion on `ParaComplexStructure`. -/
theorem coe_apply_def (P : ParaComplexStructure I M) (x : M) :
    P x = P.toAlmostParaComplex x := by rfl

/-- Extracting the underlying almost para-complex structure is injective. -/
theorem toAlmostParaComplex_injective :
    Function.Injective
      (toAlmostParaComplex : ParaComplexStructure I M → AlmostParaComplexStructure I M) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

/-- Two para-complex structures agreeing on every tangent vector are equal. -/
@[ext]
theorem ext {P Q : ParaComplexStructure I M}
    (h : ∀ (x : M) (v : TangentSpace I x), P x v = Q x v) : P = Q :=
  toAlmostParaComplex_injective (AlmostParaComplexStructure.ext h)

/-- Construct a para-complex structure from an almost para-complex structure whose `±1`
eigendistributions are involutive. -/
@[expose] def ofInvolutive (K : AlmostParaComplexStructure I M)
    (hpos : TauCeti.IsInvolutiveDistribution I K.posEigenSubspace)
    (hneg : TauCeti.IsInvolutiveDistribution I K.negEigenSubspace) :
    ParaComplexStructure I M where
  toAlmostParaComplex := K
  integrable := (K.paraNijenhuis_eq_zero_iff_involutive).mpr ⟨hpos, hneg⟩

/-- The opposite para-complex structure `-P`. -/
def neg (P : ParaComplexStructure I M) : ParaComplexStructure I M where
  toAlmostParaComplex := -P.toAlmostParaComplex
  integrable := by ext x v w; rw [AlmostParaComplexStructure.paraNijenhuis_neg, P.integrable]

instance : Neg (ParaComplexStructure I M) := ⟨neg⟩

/-- Negating a para-complex structure negates its underlying almost para-complex structure. -/
@[simp]
theorem neg_toAlmostParaComplex (P : ParaComplexStructure I M) :
    (-P).toAlmostParaComplex = -P.toAlmostParaComplex := by rfl

/-- Evaluating `-P` at `x` negates `P x`. -/
theorem neg_apply (P : ParaComplexStructure I M) (x : M) (v : TangentSpace I x) :
    (-P) x v = -P x v := by rfl

/-- Double negation returns the original para-complex structure. -/
@[simp]
theorem neg_neg (P : ParaComplexStructure I M) : -(-P) = P := by ext x v; simp

/-- A constant involution on a finite-dimensional real normed space with equivalent `±1`
eigenspaces defines a constant para-complex structure. -/
def const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Kc : V →L[ℝ] V) (hKc : ∀ v, Kc (Kc v) = v)
    (heig : Nonempty (LinearMap.ker (Kc.toLinearMap - LinearMap.id) ≃ₗ[ℝ]
      LinearMap.ker (Kc.toLinearMap + LinearMap.id))) :
    ParaComplexStructure (modelWithCornersSelf ℝ V) V where
  toAlmostParaComplex := AlmostParaComplexStructure.const Kc hKc heig
  integrable := by ext x v w; simp

/-- The underlying almost para-complex structure of a constant para-complex structure. -/
@[simp]
theorem const_toAlmostParaComplex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (Kc : V →L[ℝ] V) (hKc : ∀ v, Kc (Kc v) = v)
    (heig : Nonempty (LinearMap.ker (Kc.toLinearMap - LinearMap.id) ≃ₗ[ℝ]
      LinearMap.ker (Kc.toLinearMap + LinearMap.id))) :
    (const Kc hKc heig).toAlmostParaComplex =
      AlmostParaComplexStructure.const Kc hKc heig := by rfl

/-- Evaluating a constant para-complex structure applies `Kc`. -/
theorem const_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Kc : V →L[ℝ] V) (hKc : ∀ v, Kc (Kc v) = v)
    (heig : Nonempty (LinearMap.ker (Kc.toLinearMap - LinearMap.id) ≃ₗ[ℝ]
      LinearMap.ker (Kc.toLinearMap + LinearMap.id))) (x v : V) :
    const Kc hKc heig x v = Kc v := by rfl

/-- The canonical flat para-complex structure on `V × V` sending `(u, v)` to `(v, u)`. -/
def product (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ParaComplexStructure (modelWithCornersSelf ℝ (V × V)) (V × V) where
  toAlmostParaComplex := AlmostParaComplexStructure.product V
  integrable := by
    ext x v w
    exact congrArg (fun A : (V × V) →L[ℝ] (V × V) →L[ℝ] (V × V) ↦ A v w)
      (AlmostParaComplexStructure.paraNijenhuis_const _ _ _ x)

/-- Evaluating `ParaComplexStructure.product V` at `x` swaps the two coordinates. -/
@[simp]
theorem product_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (x v : V × V) : product V x v = (v.2, v.1) := by rfl

end ParaComplexStructure

end ParaNijenhuis

/-! ### 3. Fundamental Two-Form, Para-Kähler Manifolds, Symplectic and Signature Properties -/

section ParaKahler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def almostParaKahlerAt (K : AlmostParaComplexStructure I M)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  let e := (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  let : IsNormableSpace ℝ (TangentSpace I x) := e.isNormableSpace
  let B : E →L[ℝ] E →L[ℝ] ℝ :=
    (g x).bilinearComp (e.symm : E →L[ℝ] TangentSpace I x)
      ((K x).comp (e.symm : E →L[ℝ] TangentSpace I x))
  ((2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ B).compContinuousLinearMap
    (e : TangentSpace I x →L[ℝ] E)

private lemma almostParaKahlerAt_apply (K : AlmostParaComplexStructure I M)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    almostParaKahlerAt K g x v =
      (2⁻¹ : ℝ) * (g x (v 0) (K x (v 1)) - g x (v 1) (K x (v 0))) := by
  dsimp only [almostParaKahlerAt]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul]

variable [FiniteDimensional ℝ E]

private theorem isSmoothForm_almostParaKahlerAt
    (K : AlmostParaComplexStructure I M)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsSmoothForm I ∞ (almostParaKahlerAt K g) := by
  refine isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun x v ↦ ?_
  have hext (u : E) : CMDiffAt ∞
      (T% (fun y ↦ (trivializationAt E (TangentSpace I) x).symm y u :
        Π y : M, TangentSpace I y)) x := by
    have h := FiberBundle.contMDiffAt_extend (I := I) (k := ∞) (V := TangentSpace I) (x := x) E u
    rwa [TauCeti.Manifold.extend_eq_trivializationAt_symm (I := I) (x := x) u] at h
  have hgK (u w : E) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ g y ((trivializationAt E (TangentSpace I) x).symm y u)
        (K y ((trivializationAt E (TangentSpace I) x).symm y w))) x := by
    have hK := (K.toEndomorphism.contMDiff x).clm_bundle_apply (hext w)
    have h1 := ((g.contMDiff x).clm_bundle_apply (hext u)).clm_bundle_apply hK
    exact (contMDiffAt_totalSpace_iff.1 h1).2
  refine (contMDiffAt_const (c := (2⁻¹ : ℝ)).mul
    ((hgK (v 0) (v 1)).sub (hgK (v 1) (v 0)))).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
  have hsymm (u : E) :
      (trivializationAt E (TangentSpace I) x).symmL ℝ y u =
        (trivializationAt E (TangentSpace I) x).symm y u :=
    (trivializationAt E (TangentSpace I) x).symmL_apply (R := ℝ) hy u
  simp only [almostParaKahlerAt_apply, Function.comp_apply, hsymm]
  rfl

/-- The **fundamental two-form** associated with an almost para-complex structure `K` and a
`K`-skew-symmetric smooth nondegenerate metric `g`, satisfying `eval₂ ω x u v = g x u (K x v)`. -/
def almostParaKahlerForm (K : AlmostParaComplexStructure I M)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (_hskew : ∀ x u v, g x (K x u) v = -g x u (K x v)) :
    SmoothTwoForm I M :=
  ⟨almostParaKahlerAt K g, (isSmoothForm_almostParaKahlerAt K g).mem_smoothBundleForms⟩

/-- Ordered-pair evaluation of `almostParaKahlerForm`: `ω(u, v) = g(u, K v)`. -/
theorem almostParaKahlerForm_eval₂ (K : AlmostParaComplexStructure I M)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hskew : ∀ x u v, g x (K x u) v = -g x u (K x v))
    (x : M) (u v : TangentSpace I x) :
    SmoothBundleForm.eval₂ (almostParaKahlerForm K g hskew) x u v = g x u (K x v) := by
  rw [SmoothBundleForm.eval₂_apply]
  change almostParaKahlerAt K g x ![u, v] = g x u (K x v)
  rw [almostParaKahlerAt_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [g.apply_comm x v (K x u), hskew x u v]
  ring

variable (I M)

/-- A **para-Kähler structure** on a finite-dimensional smooth manifold `M` consists of a
para-complex structure `K` (`toParaComplex`) and a smooth symmetric nondegenerate metric `g`
(`metric`) satisfying `g(Ku, v) = -g(u, Kv)` whose fundamental two-form `ω(u, v) = g(u, Kv)` is
closed. -/
structure ParaKahlerStructure extends toParaComplex : ParaComplexStructure I M where
  /-- The underlying smooth symmetric nondegenerate metric. -/
  metric : ContMDiffNondegenerateMetric (I := I) (M := M)
  /-- Skew-symmetry of `K` with respect to `metric`: `g(Ku, v) = -g(u, Kv)`. -/
  metric_apply_K_left : ∀ x u v, metric x (toParaComplex x u) v = -metric x u (toParaComplex x v)
  /-- Closedness of the fundamental two-form `ω(u, v) = g(u, Kv)`. -/
  isClosed_fundamentalForm :
    (almostParaKahlerForm toParaComplex.toAlmostParaComplex metric metric_apply_K_left).IsClosed

namespace ParaKahlerStructure

variable {I M} (S : ParaKahlerStructure I M)

/-- The underlying almost para-complex structure of a para-Kähler structure. -/
@[expose] def K : AlmostParaComplexStructure I M := S.toParaComplex.toAlmostParaComplex

/-- Definitional unfolding of `ParaKahlerStructure.K`. -/
theorem K_def : S.K = S.toParaComplex.toAlmostParaComplex := rfl

/-- Evaluating `S.K` at `x` equals evaluating `S.toParaComplex` at `x`. -/
@[simp]
theorem K_apply (x : M) : S.K x = S.toParaComplex x := by rfl

/-- The half-dimension `Module.finrank ℝ E / 2` of the underlying para-complex structure. -/
abbrev halfDim : ℕ := S.K.halfDim

/-- The fundamental symplectic two-form `ω(u, v) = g(u, Kv)` of a para-Kähler structure. -/
def fundamentalForm : SmoothTwoForm I M :=
  almostParaKahlerForm S.K S.metric S.metric_apply_K_left

/-- Definitional unfolding of `ParaKahlerStructure.fundamentalForm`. -/
theorem fundamentalForm_def :
    S.fundamentalForm = almostParaKahlerForm S.K S.metric S.metric_apply_K_left := by rfl

/-- Ordered-pair evaluation of the fundamental two-form: `ω_x(u, v) = g_x(u, K_x v)`. -/
theorem fundamentalForm_eval₂ (x : M) (u v : TangentSpace I x) :
    SmoothBundleForm.eval₂ S.fundamentalForm x u v = S.metric x u (S.K x v) :=
  almostParaKahlerForm_eval₂ S.K S.metric S.metric_apply_K_left x u v

/-- Skew-symmetry of `K` in the right slot: `g(u, Kv) = -g(Ku, v)`. -/
theorem metric_apply_K_right (x : M) (u v : TangentSpace I x) :
    S.metric x u (S.K x v) = -S.metric x (S.K x u) v := by
  have h := S.metric_apply_K_left x u v; rw [← S.K_apply] at h; linarith

/-- Anti-isometry of `K`: `g(Ku, Kv) = -g(u, v)`. -/
theorem metric_apply_K_K (x : M) (u v : TangentSpace I x) :
    S.metric x (S.K x u) (S.K x v) = -S.metric x u v := by
  rw [S.metric_apply_K_right, S.K.apply_involution]

/-- Fiberwise identification of `S.fundamentalForm.bilinFormAt x` with
`-LinearMap.paraKahlerOmega (S.metric x).toBilinForm (S.K x).toLinearMap`. -/
theorem fundamentalForm_bilinFormAt_eq (x : M) :
    S.fundamentalForm.bilinFormAt x =
      -LinearMap.paraKahlerOmega (S.metric x).toBilinForm (S.K x).toLinearMap := by
  ext u v
  rw [SmoothForm.bilinFormAt_apply, S.fundamentalForm_eval₂, LinearMap.neg_apply,
    LinearMap.neg_apply, LinearMap.paraKahlerOmega_apply, ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.coe_coe, S.metric_apply_K_right]

/-- The fundamental two-form of a para-Kähler structure is closed. -/
theorem fundamentalForm_isClosed : S.fundamentalForm.IsClosed := S.isClosed_fundamentalForm

/-- The fundamental two-form of a para-Kähler structure is fiberwise nondegenerate. -/
theorem fundamentalForm_isNondegenerate : S.fundamentalForm.IsNondegenerate := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro x u hu
  refine (S.metric.nondegenerate x).1 u fun w ↦ ?_
  have hw := hu (S.K x w)
  rwa [S.fundamentalForm_eval₂, S.K.apply_involution] at hw

/-- The fundamental two-form of a para-Kähler structure is symplectic. -/
theorem fundamentalForm_isSymplectic : S.fundamentalForm.IsSymplectic :=
  ⟨S.fundamentalForm_isClosed, S.fundamentalForm_isNondegenerate⟩

/-- Both `±1` eigenspaces are isotropic for the para-Kähler metric: `g_x` vanishes identically
on `posEigenSubspace x × posEigenSubspace x` and on `negEigenSubspace x × negEigenSubspace x`. -/
theorem eigenspace_isIsotropic_metric (x : M) :
    (∀ u ∈ S.K.posEigenSubspace x, ∀ v ∈ S.K.posEigenSubspace x, S.metric x u v = 0) ∧
      (∀ u ∈ S.K.negEigenSubspace x, ∀ v ∈ S.K.negEigenSubspace x, S.metric x u v = 0) := by
  refine ⟨fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have h := S.metric_apply_K_K x u v
    rw [AlmostParaComplexStructure.mem_posEigenSubspace_iff.mp hu,
      AlmostParaComplexStructure.mem_posEigenSubspace_iff.mp hv] at h; linarith
  · have h := S.metric_apply_K_K x u v
    rw [AlmostParaComplexStructure.mem_negEigenSubspace_iff.mp hu,
      AlmostParaComplexStructure.mem_negEigenSubspace_iff.mp hv, map_neg, map_neg,
      neg_apply, neg_neg] at h; linarith

/-- The `+1`-eigenspace of `K_x` is totally isotropic for `S.metric x`. -/
theorem posEigenSubspace_isTotallyIsotropic_metric (x : M) :
    (S.metric x).toBilinForm.toQuadraticMap.IsTotallyIsotropic (S.K.posEigenSubspace x) := by
  rw [QuadraticMap.isTotallyIsotropic_iff]
  exact fun v hv ↦ (S.eigenspace_isIsotropic_metric x).1 v hv v hv

/-- The `-1`-eigenspace of `K_x` is totally isotropic for `S.metric x`. -/
theorem negEigenSubspace_isTotallyIsotropic_metric (x : M) :
    (S.metric x).toBilinForm.toQuadraticMap.IsTotallyIsotropic (S.K.negEigenSubspace x) := by
  rw [QuadraticMap.isTotallyIsotropic_iff]
  exact fun v hv ↦ (S.eigenspace_isIsotropic_metric x).2 v hv v hv

/-- The `+1`-eigenspace of `K_x` is Lagrangian for the fundamental symplectic form at `x`. -/
theorem posEigenSubspace_isLagrangian (x : M) :
    (S.fundamentalForm_isNondegenerate.symplecticFormAt x).IsLagrangian
      (S.K.posEigenSubspace x) := by
  refine TauCeti.SymplecticForm.IsIsotropic.isLagrangian_of_finrank ?_ ?_
  · rw [TauCeti.SymplecticForm.isIsotropic_iff]; intro u hu v hv
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, S.fundamentalForm_eval₂,
      AlmostParaComplexStructure.mem_posEigenSubspace_iff.mp hv]
    exact (S.eigenspace_isIsotropic_metric x).1 u hu v hv
  · have := (⟨x⟩ : Nonempty M)
    rw [S.K.finrank_posEigenSubspace x, ← S.K.finrank_eq_two_mul_halfDim]; rfl

/-- The `-1`-eigenspace of `K_x` is Lagrangian for the fundamental symplectic form at `x`. -/
theorem negEigenSubspace_isLagrangian (x : M) :
    (S.fundamentalForm_isNondegenerate.symplecticFormAt x).IsLagrangian
      (S.K.negEigenSubspace x) := by
  refine TauCeti.SymplecticForm.IsIsotropic.isLagrangian_of_finrank ?_ ?_
  · rw [TauCeti.SymplecticForm.isIsotropic_iff]; intro u hu v hv
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, S.fundamentalForm_eval₂,
      AlmostParaComplexStructure.mem_negEigenSubspace_iff.mp hv, map_neg]
    linarith [(S.eigenspace_isIsotropic_metric x).2 u hu v hv]
  · have := (⟨x⟩ : Nonempty M)
    rw [S.K.finrank_negEigenSubspace x, ← S.K.finrank_eq_two_mul_halfDim]; rfl

/-- Both `±1` eigenspaces are Lagrangian for `S.fundamentalForm` at every point `x`. -/
theorem eigenspace_isLagrangian (x : M) :
    (S.fundamentalForm_isNondegenerate.symplecticFormAt x).IsLagrangian
        (S.K.posEigenSubspace x) ∧
      (S.fundamentalForm_isNondegenerate.symplecticFormAt x).IsLagrangian
        (S.K.negEigenSubspace x) :=
  ⟨S.posEigenSubspace_isLagrangian x, S.negEigenSubspace_isLagrangian x⟩

/-- **Neutral signature**: at every point `x`, a para-Kähler metric has split signature
`(halfDim, halfDim)`. -/
theorem signature_metric (x : M) : S.metric.signature x = (S.halfDim, S.halfDim) := by
  have hQnd := (S.metric.nondegenerate x).toQuadraticMap
    (LinearMap.BilinForm.isSymm_iff_flip.mp (S.metric.symm x))
  have h1 := QuadraticForm.sigPos_eq_finrank_of_isCompl _ hQnd (S.K.isCompl_eigenspaces x)
    (S.posEigenSubspace_isTotallyIsotropic_metric x)
    (S.negEigenSubspace_isTotallyIsotropic_metric x)
  have h2 := QuadraticForm.sigNeg_eq_finrank_of_isCompl _ hQnd (S.K.isCompl_eigenspaces x)
    (S.posEigenSubspace_isTotallyIsotropic_metric x)
    (S.negEigenSubspace_isTotallyIsotropic_metric x)
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst, h1, S.K.finrank_posEigenSubspace x])
    (by rw [ContMDiffNondegenerateMetric.signature_snd, h2, S.K.finrank_posEigenSubspace x])

end ParaKahlerStructure

end ParaKahler

/-! ### 4. Covariant Derivative Identities and Parallelism `∇K = 0` -/

section Covariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace AlmostParaComplexStructure

/-- Anticommutation of `∇_u K` with `K`: `(∇_u K)(K_x v) = -K_x ((∇_u K) v)`. -/
theorem hom_apply_apply (K : AlmostParaComplexStructure I M)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (u v : TangentSpace I x) :
    cov.hom cov K.toEndomorphism x u (K x v) = -K x (cov.hom cov K.toEndomorphism x u v) := by
  have hKm := K.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp : (∞ : ℕ∞ω) ≠ 0)
  let V := extend E v
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hV0 : V x = v := extend_apply_self E v
  have hKKV : (fun y ↦ K.toEndomorphism y (K y (V y))) = V := by
    ext y; exact K.apply_involution y (V y)
  have h1 := cov.hom_apply cov hKm (K.mdifferentiableAt_apply hV) u
  have h2 := cov.hom_apply cov hKm hV u
  rw [hV0] at h1 h2
  have hpos : cov (fun y ↦ K.toEndomorphism y (K y (V y))) x u = cov V x u := by rw [hKKV]
  change _ = -(K.toEndomorphism x _)
  rw [h1, h2, hpos, map_sub, K.apply_apply]
  abel

/-- `K_x ((∇_u K) v) = -(∇_u K)(K_x v)`. -/
theorem apply_hom_apply (K : AlmostParaComplexStructure I M)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (u v : TangentSpace I x) :
    K x (cov.hom cov K.toEndomorphism x u v) = -cov.hom cov K.toEndomorphism x u (K x v) := by
  rw [K.hom_apply_apply cov x u v, _root_.neg_neg]

/-- Torsion-free covariant expression for the para-Nijenhuis tensor:
`N_K(v, w) = (∇_{Kv} K) w - (∇_{Kw} K) v + K((∇_w K) v - (∇_v K) w)`. -/
theorem paraNijenhuis_eq_covariant (K : AlmostParaComplexStructure I M)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (htors : cov.torsion = 0)
    (x : M) (v w : TangentSpace I x) :
    K.paraNijenhuis x v w =
      cov.hom cov K.toEndomorphism x (K x v) w - cov.hom cov K.toEndomorphism x (K x w) v +
        K x (cov.hom cov K.toEndomorphism x w v - cov.hom cov K.toEndomorphism x v w) := by
  let V := extend E v; let W := extend E w
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
  have hKm := K.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hN := K.paraNijenhuis_apply hV hW
  rw [← cov.torsion_eq_zero_iff.mp htors (K.mdifferentiableAt_apply hV)
      (K.mdifferentiableAt_apply hW), ← cov.torsion_eq_zero_iff.mp htors hV hW,
    ← cov.torsion_eq_zero_iff.mp htors (K.mdifferentiableAt_apply hV) hW,
    ← cov.torsion_eq_zero_iff.mp htors hV (K.mdifferentiableAt_apply hW)] at hN
  have hh1 := cov.hom_apply cov hKm hW (K x v)
  have hh2 := cov.hom_apply cov hKm hV (K x w)
  have hh3 := cov.hom_apply cov hKm hV w
  have hh4 := cov.hom_apply cov hKm hW v
  have hVx : V x = v := extend_apply_self E v; have hWx : W x = w := extend_apply_self E w
  have hKw (a : TangentSpace I x) : K x a = K.toEndomorphism x a := rfl
  simp only [hVx, hWx, hKw] at hN hh1 hh2 hh3 hh4 ⊢
  rw [hN, hh1, hh2, hh3, hh4]
  simp only [map_add, map_sub, K.apply_apply]
  abel

/-- Skew-symmetry of `∇_u K` with respect to a `K`-skew-symmetric nondegenerate metric `g` and a
`g`-compatible connection: `g((∇_u K) v, w) = -g(v, (∇_u K) w)`. -/
theorem metric_hom_left (K : AlmostParaComplexStructure I M)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hskew : ∀ x u v, g x (K x u) v = -g x u (K x v))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov) (x : M) (u v w : TangentSpace I x) :
    g x (cov.hom cov K.toEndomorphism x u v) w = -g x v (cov.hom cov K.toEndomorphism x u w) := by
  let U := extend E u; let V := extend E v; let W := extend E w
  have hV := mdifferentiableAt_extend I E v; have hW := mdifferentiableAt_extend I E w
  have hKm := K.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp : (∞ : ℕ∞ω) ≠ 0)
  have h1 := hcov.mvfderiv_eq (K.mdifferentiableAt_apply hV) hW (U x)
  have h2 := hcov.mvfderiv_eq hV (K.mdifferentiableAt_apply hW) (U x)
  have hfn : (fun y ↦ g y (K y (V y)) (W y)) = -fun y ↦ g y (V y) (K y (W y)) :=
    funext fun y ↦ hskew y (V y) (W y)
  have hd : mvfderiv I (fun y ↦ g y (K y (V y)) (W y)) x (U x) =
      -mvfderiv I (fun y ↦ g y (V y) (K y (W y))) x (U x) := by
    rw [hfn, mvfderiv_neg, _root_.neg_apply]
  have hhV := cov.hom_apply cov hKm hV (U x); have hhW := cov.hom_apply cov hKm hW (U x)
  rw [← extend_apply_self E u, ← extend_apply_self E v, ← extend_apply_self E w,
    hhV, hhW, map_sub, _root_.sub_apply, map_sub]
  linarith [hskew x (cov V x (U x)) (W x), hskew x (V x) (cov W x (U x))]

/-- Cyclic exterior-derivative identity for `almostParaKahlerForm`:
`dω(u, v, w) = -(g((∇_u K) v, w) + g((∇_v K) w, u) + g((∇_w K) u, v))`. -/
theorem mextDeriv_almostParaKahlerForm_eq (K : AlmostParaComplexStructure I M)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hskew : ∀ x u v, g x (K x u) v = -g x u (K x v))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (u v w : TangentSpace I x) :
    mextDeriv (almostParaKahlerForm K g hskew).1 x ![u, v, w] =
      -(g x (cov.hom cov K.toEndomorphism x u v) w +
        g x (cov.hom cov K.toEndomorphism x v w) u +
        g x (cov.hom cov K.toEndomorphism x w u) v) := by
  let U := extend E u; let V := extend E v; let W := extend E w
  have hU := mdifferentiableAt_extend I E u
  have hV := mdifferentiableAt_extend I E v; have hW := mdifferentiableAt_extend I E w
  have hKm := K.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hd := SmoothForm.mextDeriv_apply_two (φ := almostParaKahlerForm K g hskew) hU hV hW
  have he (A B : Π y : M, TangentSpace I y) :
      (fun y ↦ (almostParaKahlerForm K g hskew).1 y ![A y, B y]) =
        fun y ↦ g y (A y) (K y (B y)) := funext fun y ↦
    (SmoothBundleForm.eval₂_apply (almostParaKahlerForm K g hskew) y (A y) (B y)).symm.trans
      (almostParaKahlerForm_eval₂ K g hskew y (A y) (B y))
  rw [he, he, he, ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
    ← SmoothBundleForm.eval₂_apply, almostParaKahlerForm_eval₂,
    almostParaKahlerForm_eval₂, almostParaKahlerForm_eval₂] at hd
  have hm1 := hcov.isMetricCompatible.mvfderiv_eq hV (K.mdifferentiableAt_apply hW) (U x)
  have hm2 := hcov.isMetricCompatible.mvfderiv_eq hU (K.mdifferentiableAt_apply hW) (V x)
  have hm3 := hcov.isMetricCompatible.mvfderiv_eq hU (K.mdifferentiableAt_apply hV) (W x)
  rw [← cov.torsion_eq_zero_iff.mp hcov.torsion hU hV,
    ← cov.torsion_eq_zero_iff.mp hcov.torsion hU hW,
    ← cov.torsion_eq_zero_iff.mp hcov.torsion hV hW] at hd
  have hhUW := cov.hom_apply cov hKm hW (U x)
  have hhVW := cov.hom_apply cov hKm hW (V x)
  have hhWV := cov.hom_apply cov hKm hV (W x)
  rw [← extend_apply_self E u, ← extend_apply_self E v, ← extend_apply_self E w, hd, hm1, hm2,
    hm3, K.metric_hom_left hskew hcov.isMetricCompatible x (U x) (V x) (W x),
    K.metric_hom_left hskew hcov.isMetricCompatible x (W x) (U x) (V x), hhUW, hhVW, hhWV]
  have hKw (a : TangentSpace I x) : K x a = K.toEndomorphism x a := rfl
  simp only [hKw, map_sub, _root_.sub_apply]
  have hsk (a b : TangentSpace I x) :
      g x (K.toEndomorphism x a) b = -g x a (K.toEndomorphism x b) := hskew x a b
  linarith [hsk (cov V x (U x)) (W x), hsk (cov U x (V x)) (W x),
    hsk (cov U x (W x)) (V x), hsk (cov W x (U x)) (V x),
    hsk (cov W x (V x)) (U x), hsk (cov V x (W x)) (U x),
    g.apply_comm x (cov V x (U x)) (K.toEndomorphism x (W x)),
    g.apply_comm x (cov U x (V x)) (K.toEndomorphism x (W x)),
    g.apply_comm x (cov U x (W x)) (K.toEndomorphism x (V x)),
    g.apply_comm x (cov W x (U x)) (K.toEndomorphism x (V x)),
    g.apply_comm x (cov W x (V x)) (K.toEndomorphism x (U x)),
    g.apply_comm x (cov V x (W x)) (K.toEndomorphism x (U x)),
    g.apply_comm x (U x) (cov (fun y ↦ K.toEndomorphism y (W y)) x (V x)),
    g.apply_comm x (U x) (K.toEndomorphism x (cov W x (V x))),
    g.apply_comm x (V x) (cov (fun y ↦ K.toEndomorphism y (W y)) x (U x)),
    g.apply_comm x (V x) (K.toEndomorphism x (cov W x (U x))),
    g.apply_comm x (U x) (cov (fun y ↦ K.toEndomorphism y (V y)) x (W x)),
    g.apply_comm x (U x) (K.toEndomorphism x (cov V x (W x))),
    g.apply_comm x (U x) (cov (fun y ↦ K.toEndomorphism y (W y)) x (V x) -
      K.toEndomorphism x (cov W x (V x)))]

/-- Fundamental para-Kähler covariant identity relating `∇K`, `dω`, and `N_K`:
`2 * g((∇_u K) v, w) = g(K(N_K(v, w)), u) - dω(u, v, w) - dω(u, K v, K w)`. -/
theorem two_mul_metric_hom_eq (K : AlmostParaComplexStructure I M)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hskew : ∀ x u v, g x (K x u) v = -g x u (K x v))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (u v w : TangentSpace I x) :
    2 * g x (cov.hom cov K.toEndomorphism x u v) w =
      g x (K x (K.paraNijenhuis x v w)) u -
        mextDeriv (almostParaKahlerForm K g hskew).1 x ![u, v, w] -
        mextDeriv (almostParaKahlerForm K g hskew).1 x ![u, K x v, K x w] := by
  have hd1 := K.mextDeriv_almostParaKahlerForm_eq hskew hcov x u v w
  have hd2 := K.mextDeriv_almostParaKahlerForm_eq hskew hcov x u (K x v) (K x w)
  have hKN : K x (K.paraNijenhuis x v w) =
      -cov.hom cov K.toEndomorphism x (K x v) (K x w) +
        cov.hom cov K.toEndomorphism x (K x w) (K x v) +
        cov.hom cov K.toEndomorphism x w v - cov.hom cov K.toEndomorphism x v w := by
    have hN := K.paraNijenhuis_eq_covariant hcov.torsion x v w
    rw [hN, (K x).map_add, (K x).map_sub, K.apply_involution, K.apply_hom_apply, K.apply_hom_apply]
    abel
  have hs1 : g x (cov.hom cov K.toEndomorphism x u (K x v)) (K x w) =
      g x (cov.hom cov K.toEndomorphism x u v) w := by
    rw [K.hom_apply_apply cov x u v, map_neg, _root_.neg_apply, hskew, K.apply_involution,
      _root_.neg_neg]
  have hs2 : g x (cov.hom cov K.toEndomorphism x (K x w) u) (K x v) =
      -g x (cov.hom cov K.toEndomorphism x (K x w) (K x v)) u := by
    rw [K.metric_hom_left hskew hcov.isMetricCompatible x (K x w) u (K x v), g.apply_comm]
  have hs3 : g x (cov.hom cov K.toEndomorphism x w u) v =
      -g x (cov.hom cov K.toEndomorphism x w v) u := by
    rw [K.metric_hom_left hskew hcov.isMetricCompatible x w u v, g.apply_comm]
  rw [hd1, hd2, hKN, hs1, hs2, hs3, map_sub, _root_.sub_apply, map_add, _root_.add_apply,
    map_add, _root_.add_apply, map_neg, _root_.neg_apply]
  ring

end AlmostParaComplexStructure

namespace ParaKahlerStructure

/-- **Parallelism of a para-Kähler structure**: `∇K = 0` with respect to the Levi-Civita
connection of `S.metric`. -/
theorem covDerivK_eq_zero (S : ParaKahlerStructure I M) (x : M) :
    S.metric.leviCivitaConnection.hom S.metric.leviCivitaConnection S.toEndomorphism x = 0 := by
  ext u v
  refine (S.metric.nondegenerate x).1 _ fun w ↦ ?_
  have hid := S.K.two_mul_metric_hom_eq S.metric_apply_K_left
    S.metric.isLeviCivitaConnection_leviCivitaConnection x u v w
  have hc : mextDeriv (almostParaKahlerForm S.K S.metric S.metric_apply_K_left).1 = 0 :=
    (SmoothForm.isClosed_def S.fundamentalForm).mp S.fundamentalForm_isClosed
  have hN : S.K.paraNijenhuis = 0 := S.integrable
  rw [hc, hN] at hid
  simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_apply, map_zero, sub_zero]
    at hid
  change S.metric x
    (S.metric.leviCivitaConnection.hom S.metric.leviCivitaConnection
      S.K.toEndomorphism x u v) w = 0
  linarith

end ParaKahlerStructure

end Covariant

/-! ### 5. Canonical Flat Split Model Witness on `V × V` and `ℝ × ℝ` -/

section FlatSplitModel

private def splitMetricBilin (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (V × V) →L[ℝ] (V × V) →L[ℝ] ℝ :=
  (innerSL ℝ (E := V)).bilinearComp (ContinuousLinearMap.fst ℝ V V)
      (ContinuousLinearMap.fst ℝ V V) -
    (innerSL ℝ (E := V)).bilinearComp (ContinuousLinearMap.snd ℝ V V)
      (ContinuousLinearMap.snd ℝ V V)

@[simp]
private theorem splitMetricBilin_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p q : V × V) : splitMetricBilin V p q = ⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ := by
  simp [splitMetricBilin]

private theorem isSymm_splitMetricBilin (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : (splitMetricBilin V).toBilinForm.IsSymm :=
  ⟨fun _ _ ↦ by simp [real_inner_comm]⟩

private theorem nondegenerate_splitMetricBilin (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : (splitMetricBilin V).toBilinForm.Nondegenerate := by
  refine (LinearMap.BilinForm.isSymm_iff.mp
    (isSymm_splitMetricBilin V)).isRefl.nondegenerate_iff_separatingLeft.mpr fun p hp ↦ ?_
  have h1 : ⟪p.1, p.1⟫_ℝ = 0 := by simpa using hp (p.1, 0)
  have h2 : ⟪p.2, p.2⟫_ℝ = 0 := by simpa using hp (0, p.2)
  exact Prod.ext (inner_self_eq_zero.mp h1) (inner_self_eq_zero.mp h2)

private def constNondegenerateMetric {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : W →L[ℝ] W →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm)
    (hnd : B.toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := modelWithCornersSelf ℝ W) (M := W) :=
  let B' : ∀ y : W, TangentSpace (modelWithCornersSelf ℝ W) y →L[ℝ]
      TangentSpace (modelWithCornersSelf ℝ W) y →L[ℝ] ℝ := fun y ↦
    let : IsNormableSpace ℝ (TangentSpace (modelWithCornersSelf ℝ W) y) :=
      (VectorBundle.continuousLinearEquivAt ℝ W (TangentSpace (modelWithCornersSelf ℝ W))
        y).isNormableSpace
    B.bilinearComp (NormedSpace.fromTangentSpace y).toContinuousLinearMap
      (NormedSpace.fromTangentSpace y).toContinuousLinearMap
  { toContMDiffSection :=
      ⟨B', fun x ↦ by
        rw [contMDiffAt_hom_bundle]
        refine ⟨contMDiffAt_id, ?_⟩
        have heq : (fun y : W ↦ ContinuousLinearMap.inCoordinates W
            (TangentSpace (modelWithCornersSelf ℝ W)) (W →L[ℝ] ℝ)
            (fun z ↦ TangentSpace (modelWithCornersSelf ℝ W) z →L[ℝ] ℝ) x y x y (B' y)) =
            fun _ ↦ B := by
          funext y; ext u v
          have hx : y ∈ (trivializationAt W (TangentSpace (modelWithCornersSelf ℝ W)) x).baseSet :=
            Set.mem_univ y
          have hsymm (w : W) :
              (trivializationAt W (TangentSpace (modelWithCornersSelf ℝ W)) x).symm y w = w := by
            rw [← (trivializationAt W (TangentSpace (modelWithCornersSelf ℝ W)) x).symmL_apply
              (R := ℝ) hx, TangentBundle.symmL_model_space]; rfl
          rw [inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₃ := ℝ)
            (E₁ := TangentSpace (modelWithCornersSelf ℝ W))
            (E₂ := TangentSpace (modelWithCornersSelf ℝ W))
            (E₃ := Bundle.Trivial W ℝ) (x₀ := x) (x := y) hx hx (Set.mem_univ y)]
          simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
            ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
            LinearMap.id_coe, id_eq, B']
          rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply, hsymm, hsymm]
        rw [heq]; exact contMDiffAt_const⟩
    symm y := ⟨fun u v ↦
      hsymm.eq (NormedSpace.fromTangentSpace y u) (NormedSpace.fromTangentSpace y v)⟩
    nondegenerate y :=
      (LinearMap.BilinForm.isSymm_iff.mp
        ⟨fun u v ↦ hsymm.eq (NormedSpace.fromTangentSpace y u)
          (NormedSpace.fromTangentSpace y v)⟩).isRefl.nondegenerate_iff_separatingLeft.mpr
        fun u hu ↦ (NormedSpace.fromTangentSpace y).injective
          ((LinearMap.BilinForm.isSymm_iff.mp hsymm).isRefl.nondegenerate_iff_separatingLeft.mp
            hnd _ fun w ↦ by
            have hw := hu ((NormedSpace.fromTangentSpace y).symm w)
            change B (NormedSpace.fromTangentSpace y u)
              (NormedSpace.fromTangentSpace y ((NormedSpace.fromTangentSpace y).symm w)) = 0
              at hw
            simpa using hw) }

/-- The canonical flat split nondegenerate metric `g((u₁, v₁), (u₂, v₂)) = ⟪u₁, u₂⟫ - ⟪v₁, v₂⟫`
on `V × V`. -/
def splitMetric (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ContMDiffNondegenerateMetric (I := modelWithCornersSelf ℝ (V × V)) (M := V × V) :=
  constNondegenerateMetric (splitMetricBilin V) (isSymm_splitMetricBilin V)
    (nondegenerate_splitMetricBilin V)

/-- Evaluating `splitMetric V` at any base point gives `⟪p.1, q.1⟫ - ⟪p.2, q.2⟫`. -/
@[simp]
theorem splitMetric_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x p q : V × V) : splitMetric V x p q = ⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ := by rfl

private lemma splitMetric_skew {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (x : V × V) (u v : TangentSpace (modelWithCornersSelf ℝ (V × V)) x) :
    splitMetric V x ((ParaComplexStructure.product V).toAlmostParaComplex x u) v =
      -splitMetric V x u ((ParaComplexStructure.product V).toAlmostParaComplex x v) := by
  change splitMetric V x (ParaComplexStructure.product V x (NormedSpace.fromTangentSpace x u))
      (NormedSpace.fromTangentSpace x v) =
    -splitMetric V x (NormedSpace.fromTangentSpace x u)
      (ParaComplexStructure.product V x (NormedSpace.fromTangentSpace x v))
  rw [ParaComplexStructure.product_apply, ParaComplexStructure.product_apply,
    splitMetric_apply, splitMetric_apply]; ring

/-- The canonical flat split para-Kähler structure on `V × V`, equipped with `K(u, v) = (v, u)`
and `g((u₁, v₁), (u₂, v₂)) = ⟪u₁, u₂⟫ - ⟪v₁, v₂⟫`. -/
def splitParaKahlerStructure (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ParaKahlerStructure (modelWithCornersSelf ℝ (V × V)) (V × V) where
  toParaComplex := ParaComplexStructure.product V
  metric := splitMetric V
  metric_apply_K_left := splitMetric_skew
  isClosed_fundamentalForm := by
    let B : (V × V) →L[ℝ] (V × V) →L[ℝ] ℝ :=
      (splitMetricBilin V).bilinearComp (ContinuousLinearMap.id ℝ (V × V))
        (AlmostParaComplexStructure.swapCLM V)
    have heq : almostParaKahlerForm (ParaComplexStructure.product V).toAlmostParaComplex
        (splitMetric V) splitMetric_skew = SmoothTwoForm.const B := by
      refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
      rw [almostParaKahlerForm_eval₂, SmoothTwoForm.const_apply B (fun w ↦ by
        simp only [B, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
          AlmostParaComplexStructure.swapCLM_apply, splitMetricBilin_apply]
        rw [real_inner_comm w.2 w.1]; ring)]
      change splitMetric V x (NormedSpace.fromTangentSpace x u)
        (ParaComplexStructure.product V x (NormedSpace.fromTangentSpace x v)) = _
      rw [ParaComplexStructure.product_apply, splitMetric_apply]; simp [B]
    rw [heq]; exact SmoothTwoForm.isClosed_const B

/-- The underlying para-complex structure of `splitParaKahlerStructure V` is `product V`. -/
@[simp]
theorem splitParaKahlerStructure_toParaComplex {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    (splitParaKahlerStructure V).toParaComplex = ParaComplexStructure.product V := by rfl

/-- The underlying metric of `splitParaKahlerStructure V` is `splitMetric V`. -/
@[simp]
theorem splitParaKahlerStructure_metric {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    (splitParaKahlerStructure V).metric = splitMetric V := by rfl

/-- On `V × V`, the split para-Kähler structure has half-dimension `Module.finrank ℝ V`. -/
theorem splitParaKahlerStructure_halfDim (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    (splitParaKahlerStructure V).halfDim = Module.finrank ℝ V := by
  change Module.finrank ℝ (V × V) / 2 = Module.finrank ℝ V
  rw [Module.finrank_prod]; omega

/-- Concrete non-vacuity witness: `ℝ × ℝ` carries a para-Kähler structure of neutral signature
`(1, 1)`. -/
theorem nonempty_paraKahlerStructure_realProd :
    Nonempty (ParaKahlerStructure (modelWithCornersSelf ℝ (ℝ × ℝ)) (ℝ × ℝ)) :=
  ⟨splitParaKahlerStructure ℝ⟩

/-- The canonical flat split para-Kähler structure on `ℝ × ℝ` has signature `(1, 1)` at every
point. -/
theorem splitParaKahlerStructure_realProd_signature (x : ℝ × ℝ) :
    (splitParaKahlerStructure ℝ).metric.signature x = (1, 1) := by
  rw [(splitParaKahlerStructure ℝ).signature_metric x, splitParaKahlerStructure_halfDim]; simp

end FlatSplitModel

end Manifold

end
