module

public import PaperLib.RepresentationTheory.HallAlgebra.FramedQuiver
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.PathCategory.MorphismProperty
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.Splitting

import TauCeti.RepresentationTheory.Quiver.Representation.ArrowExtension.Classification

/-!
# Affine Quiver Representation Spaces, Gauge Orbits, Voigt Geometry, and Cycle Traces

Fixing underlying $k$-modules $V = (V_i)_{i \in Q_0}$ at the vertices of a quiver $Q$ identifies
quiver representations with points of the affine representation space
$\mathrm{Rep}_k(Q, V) = \prod_{i, j \in Q_0} \prod_{a : i \to j} \mathrm{Hom}_k(V_i, V_j)$, and
isomorphism classes of representations on $V$ with orbits of the vertex gauge group
$\mathrm{GL}_k(V) = \prod_{i \in Q_0} \mathrm{GL}_k(V_i)$ acting $k$-linearly by base change
$(g \cdot x)_a = g_j \circ x_a \circ g_i^{-1}$.

This module constructs `TauCeti.RepSpace`, its coordinate model `TauCeti.dimensionRepSpace`,
recursive path evaluation `TauCeti.RepSpace.evalPath`, and the associated functorial representation
`TauCeti.RepSpace.toQuiverRep`; develops the $k$-linear `TauCeti.GaugeGroup` action, path
equivariance, the orbit--isomorphism dictionary, and the stabilizer--automorphism group isomorphism
`TauCeti.RepSpace.stabilizerMulEquivAut`; constructs `TauCeti.GaugeLieAlgebra` and the orbit tangent
map `TauCeti.RepSpace.orbitTangentMap`, bridges it over a field to
`TauCeti.QuiverRep.homDifferential`, and proves Voigt's tangent and normal space dimension formulas
and infinitesimal rigidity criteria; and introduces the Le Bruyn--Procesi closed-path trace
functionals `TauCeti.RepSpace.cycleTrace`, establishing their gauge invariance, cyclic rotation
invariance, direct-sum additivity, acyclic constancy, and `[Nontrivial]` witnesses on
`TauCeti.Quiver.OneLoop` and `TauCeti.Quiver.Kronecker`.

## Main declarations

- `TauCeti.RepSpace`, `TauCeti.dimensionRepSpace`, `TauCeti.RepSpace.evalPath`,
  `TauCeti.RepSpace.toQuiverRep`, `TauCeti.RepSpace.prod`: affine representation space, coordinate
  model, path evaluation, functorial representation, and Cartesian direct sum.
- `TauCeti.GaugeGroup`, `TauCeti.RepSpace.evalPath_smul`,
  `TauCeti.RepSpace.exists_smul_eq_iff_nonempty_iso`, `TauCeti.RepSpace.orbitRel_iff_nonempty_iso`,
  `TauCeti.RepSpace.stabilizerMulEquivAut`: vertex gauge group action, path equivariance,
  orbit--isomorphism dictionary, and stabilizer group isomorphism with categorical automorphisms.
- `TauCeti.GaugeLieAlgebra`, `TauCeti.RepSpace.orbitTangentMap`,
  `TauCeti.RepSpace.kerOrbitTangentMapEquivEnd`,
  `TauCeti.RepSpace.orbitTangentMap_eq_neg_homDifferential`,
  `TauCeti.RepSpace.voigt_finrank_range_orbitTangentMap`,
  `TauCeti.RepSpace.voigt_finrank_quotient_orbitTangentMap`,
  `TauCeti.RepSpace.orbitTangentMap_surjective_iff_titsForm_eq_finrank_end`,
  `TauCeti.RepSpace.orbitTangentMap_surjective_iff_all_self_extensions_split`: gauge Lie algebra,
  orbit tangent map, kernel--endomorphism equivalence, Voigt tangent--normal dimension formulas, and
  infinitesimal rigidity criteria.
- `TauCeti.RepSpace.cycleTrace`, `TauCeti.RepSpace.cycleTrace_smul`,
  `TauCeti.RepSpace.cycleTrace_comp_comm`, `TauCeti.RepSpace.cycleTrace_prod`,
  `TauCeti.RepSpace.cycleTrace_of_isAcyclic`: closed-path trace functionals, gauge invariance,
  cyclic rotation invariance, direct-sum additivity, and acyclic constancy.
- `TauCeti.RepSpace.oneLoopDiag01Point`, `TauCeti.RepSpace.oneLoopDiag12Point`,
  `TauCeti.RepSpace.not_exists_smul_eq_oneLoopDiagPoints`,
  `TauCeti.RepSpace.isEmpty_iso_oneLoopDiagPoints`, `TauCeti.RepSpace.kroneckerBoolPencilPoint`,
  `TauCeti.RepSpace.kroneckerUnitIdPoint`: concrete `[Nontrivial]` witnesses on `OneLoop` and
  `Kronecker`.
-/

public section

namespace TauCeti

open CategoryTheory
open scoped BigOperators

universe u v w t t'

/-! ### Affine representation space, path evaluation, and associated functorial representation -/

section RepresentationSpace

variable (k : Type u) (Q : Type v) [CommRing k] [Quiver.{w} Q]
variable (V : Q → Type t) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- The affine representation space $\mathrm{Rep}_k(Q, V) = \prod_{i, j \in Q_0} \prod_{a : i \to j}
\mathrm{Hom}_k(V_i, V_j)$ of a quiver `Q` on a family of $k$-modules `V`. -/
@[expose] def RepSpace : Type (max v w t) := ∀ i j : Q, (i ⟶ j) → (V i →ₗ[k] V j)

namespace RepSpace

/-- Pointwise additive group structure on `TauCeti.RepSpace k Q V`. -/
instance instAddCommGroup : AddCommGroup (RepSpace k Q V) :=
  inferInstanceAs (AddCommGroup (∀ i j : Q, (i ⟶ j) → (V i →ₗ[k] V j)))

/-- Pointwise $k$-module structure on `TauCeti.RepSpace k Q V`. -/
instance instModule : Module k (RepSpace k Q V) :=
  inferInstanceAs (Module k (∀ i j : Q, (i ⟶ j) → (V i →ₗ[k] V j)))

/-- Default zero-arrow `Inhabited` instance on `TauCeti.RepSpace k Q V`. -/
instance instInhabited : Inhabited (RepSpace k Q V) := ⟨0⟩

end RepSpace

/-- Standard coordinate affine representation space $\mathrm{Rep}_k(Q, d)$ with vertex modules
$V_i = (\mathrm{Fin}(d_i) \to k)$ for a dimension vector $d : Q \to \mathbb{N}$. -/
abbrev dimensionRepSpace (d : Q → ℕ) : Type (max u v w) := RepSpace k Q (fun i ↦ Fin (d i) → k)

variable {k Q V}

namespace RepSpace

/-- Extensionality in `TauCeti.RepSpace` by equality on every arrow. -/
@[ext]
theorem ext {x y : RepSpace k Q V}
    (h : ∀ (i j : Q) (a : i ⟶ j), x i j a = y i j a) : x = y :=
  funext fun i ↦ funext fun j ↦ funext fun a ↦ h i j a

/-- Evaluation of the zero representation point `0 : RepSpace k Q V` on an arrow. -/
@[simp] theorem zero_apply (i j : Q) (a : i ⟶ j) : (0 : RepSpace k Q V) i j a = 0 := rfl

/-- Pointwise evaluation of addition in `RepSpace k Q V` on an arrow. -/
@[simp, grind =] theorem add_apply (x y : RepSpace k Q V) (i j : Q) (a : i ⟶ j) :
    (x + y) i j a = x i j a + y i j a := rfl

/-- Pointwise evaluation of negation in `RepSpace k Q V` on an arrow. -/
@[simp] theorem neg_apply (x : RepSpace k Q V) (i j : Q) (a : i ⟶ j) :
    (-x) i j a = -(x i j a) := rfl

/-- Pointwise evaluation of subtraction in `RepSpace k Q V` on an arrow. -/
@[simp, grind =] theorem sub_apply (x y : RepSpace k Q V) (i j : Q) (a : i ⟶ j) :
    (x - y) i j a = x i j a - y i j a := rfl

/-- Pointwise evaluation of scalar multiplication in `RepSpace k Q V` on an arrow. -/
@[simp, grind =] theorem smul_apply (c : k) (x : RepSpace k Q V) (i j : Q) (a : i ⟶ j) :
    (c • x) i j a = c • x i j a := rfl

/-- Recursive evaluation $x(p) : V_i \to_k V_j$ of `x : RepSpace k Q V` along a quiver path
`p : Quiver.Path i j`, sending `nil` to `LinearMap.id` and `p.cons a` to `(x _ _ a) ∘ₗ x(p)`. -/
@[expose] def evalPath (x : RepSpace k Q V) {i j : Q} : _root_.Quiver.Path i j → (V i →ₗ[k] V j)
  | .nil => LinearMap.id
  | .cons p a => (x _ _ a).comp (evalPath x p)

/-- Evaluation of `x : RepSpace k Q V` along the trivial path `Quiver.Path.nil` is the identity. -/
@[simp, grind =] theorem evalPath_nil (x : RepSpace k Q V) (i : Q) :
    x.evalPath (_root_.Quiver.Path.nil : _root_.Quiver.Path i i) = LinearMap.id := rfl

/-- Evaluation of `x : RepSpace k Q V` along `p.cons a` composes `x j l a` after `x.evalPath p`. -/
@[simp, grind =] theorem evalPath_cons (x : RepSpace k Q V) {i j l : Q}
    (p : _root_.Quiver.Path i j) (a : j ⟶ l) :
    x.evalPath (p.cons a) = (x j l a).comp (x.evalPath p) := rfl

/-- Evaluation of `x : RepSpace k Q V` along a single-arrow path `a.toPath` is `x i j a`. -/
@[simp, grind =] theorem evalPath_toPath (x : RepSpace k Q V) {i j : Q} (a : i ⟶ j) :
    x.evalPath a.toPath = x i j a := LinearMap.comp_id (x i j a)

/-- Path concatenation reverses into linear-map composition: $x(p \cdot q) = x(q) \circ x(p)$. -/
theorem evalPath_comp (x : RepSpace k Q V) {i j l : Q}
    (p : _root_.Quiver.Path i j) (q : _root_.Quiver.Path j l) :
    x.evalPath (p.comp q) = (x.evalPath q).comp (x.evalPath p) := by
  induction q with
  | nil => exact (LinearMap.id_comp (x.evalPath p)).symm
  | cons q a ih =>
    rw [_root_.Quiver.Path.comp_cons, evalPath_cons, evalPath_cons, ih, LinearMap.comp_assoc]

/-- The functorial quiver representation $\mathcal{R}_V(x) \in \mathrm{Rep}_k(Q)$ associated to
`x : RepSpace k Q V`, with `(toQuiverRep x).obj i = ModuleCat.of k (V i)`. -/
@[expose] def toQuiverRep (x : RepSpace k Q V) : QuiverRep.{u, v, w, t} k Q :=
  Paths.lift { obj := fun i ↦ ModuleCat.of k (V i), map := fun {i j} a ↦ ModuleCat.ofHom (x i j a) }

/-- Unfolded definition of `TauCeti.RepSpace.toQuiverRep`. -/
theorem toQuiverRep_def (x : RepSpace k Q V) : x.toQuiverRep =
    Paths.lift { obj := fun i ↦ .of k (V i), map := fun {_ _} a ↦ ModuleCat.ofHom (x _ _ a) } := rfl

/-- Vertex space of `x.toQuiverRep` at `i : Q` is `ModuleCat.of k (V i)`. -/
@[simp, grind =] theorem toQuiverRep_obj (x : RepSpace k Q V) (i : Q) :
    x.toQuiverRep.obj ((Paths.of Q).obj i) = ModuleCat.of k (V i) := rfl

/-- Action of `x.toQuiverRep` on a single arrow `a : i ⟶ j` is `ModuleCat.ofHom (x i j a)`. -/
@[simp, grind =] theorem toQuiverRep_map_toPath (x : RepSpace k Q V) {i j : Q} (a : i ⟶ j) :
    x.toQuiverRep.map a.toPath = ModuleCat.ofHom (x i j a) := Paths.lift_toPath _ a

/-- The retyped structure map `QuiverRep.mapₗ` of `toQuiverRep x` along any path `p` coincides with
`TauCeti.RepSpace.evalPath x p`. -/
@[simp, grind =]
theorem mapₗ_toQuiverRep (x : RepSpace k Q V) {i j : Q} (p : _root_.Quiver.Path i j) :
    QuiverRep.mapₗ k Q x.toQuiverRep p = x.evalPath p := by
  induction p with
  | nil => rw [QuiverRep.mapₗ_nil, evalPath_nil]; rfl
  | cons p a ih =>
    have hc : p.cons a = p.comp a.toPath := by simp
    have ha : QuiverRep.mapₗ k Q x.toQuiverRep a.toPath = x _ _ a :=
      congrArg ModuleCat.Hom.hom (x.toQuiverRep_map_toPath a)
    rw [hc, QuiverRep.mapₗ_comp, ih, ha, evalPath_comp, evalPath_toPath]; rfl

/-- Cartesian direct sum $x \oplus x' \in \mathrm{Rep}_k(Q, V \oplus V')$ of arrow families `x` and
`x'`, acting block-diagonally via `LinearMap.prodMap`. -/
@[expose] def prod {V' : Q → Type t'} [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]
    (x : RepSpace k Q V) (x' : RepSpace k Q V') : RepSpace k Q (fun i ↦ V i × V' i) :=
  fun i j a ↦ LinearMap.prodMap (x i j a) (x' i j a)

/-- Unfolded definition of `TauCeti.RepSpace.prod`. -/
theorem prod_def {V' : Q → Type t'} [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]
    (x : RepSpace k Q V) (x' : RepSpace k Q V') :
    x.prod x' = fun i j a ↦ (x i j a).prodMap (x' i j a) := rfl

/-- Evaluation of the Cartesian direct sum `x.prod x'` on an arrow `a : i ⟶ j`. -/
@[simp, grind =]
theorem prod_apply {V' : Q → Type t'} [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]
    (x : RepSpace k Q V) (x' : RepSpace k Q V') (i j : Q) (a : i ⟶ j) :
    (x.prod x') i j a = LinearMap.prodMap (x i j a) (x' i j a) := rfl

/-- Path evaluation commutes with Cartesian direct sums: $(x \oplus x')(p) = x(p) \times x'(p)$. -/
@[simp, grind =]
theorem evalPath_prod {V' : Q → Type t'} [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]
    (x : RepSpace k Q V) (x' : RepSpace k Q V') {i j : Q} (p : _root_.Quiver.Path i j) :
    (x.prod x').evalPath p = LinearMap.prodMap (x.evalPath p) (x'.evalPath p) := by
  induction p with
  | nil => exact LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  | cons p a ih =>
    rw [evalPath_cons, evalPath_cons, evalPath_cons, prod_apply, ih]
    exact LinearMap.ext fun ⟨_, _⟩ ↦ rfl

end RepSpace
end RepresentationSpace

/-! ### Vertex gauge group action, orbit--isomorphism dictionary, and stabilizer group -/

section GaugeGroup

variable (k : Type u) {Q : Type v} [CommRing k]
variable (V : Q → Type t) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- The vertex gauge group $\mathrm{GL}_k(V) = \prod_{i \in Q_0} \mathrm{GL}_k(V_i)$ of $k$-linear
automorphisms of the vertex module family `V`. -/
@[expose] def GaugeGroup : Type (max v t) := ∀ i : Q, V i ≃ₗ[k] V i

namespace GaugeGroup

/-- Direct-product group structure on `TauCeti.GaugeGroup k V` with `(g * h) i = g i * h i`. -/
instance instGroup : Group (GaugeGroup k V) :=
  inferInstanceAs (Group (∀ i : Q, V i ≃ₗ[k] V i))

/-- Default identity `Inhabited` instance on `TauCeti.GaugeGroup k V`. -/
instance instInhabited : Inhabited (GaugeGroup k V) := ⟨1⟩

variable {k V}

/-- Extensionality of elements of `TauCeti.GaugeGroup k V` by vertexwise action on vectors. -/
@[ext]
theorem ext {g h : GaugeGroup k V} (heq : ∀ (i : Q) (v : V i), g i v = h i v) :
    g = h := funext fun i ↦ LinearEquiv.ext (heq i)

/-- Vertex component of the identity gauge transformation `1 : GaugeGroup k V`. -/
@[simp] theorem one_apply (i : Q) :
    (1 : GaugeGroup k V) i = LinearEquiv.refl k (V i) := rfl

/-- Vertexwise multiplication in `GaugeGroup k V`. -/
@[simp, grind =] theorem mul_apply (g h : GaugeGroup k V) (i : Q) :
    (g * h) i = g i * h i := rfl

/-- Vertexwise inversion in `GaugeGroup k V`. -/
@[simp, grind =] theorem inv_apply (g : GaugeGroup k V) (i : Q) :
    g⁻¹ i = (g i).symm := rfl

end GaugeGroup

variable {k V}

section GaugeGroupAction

variable [Quiver.{w} Q]

namespace RepSpace

/-- Base-change scalar action of `TauCeti.GaugeGroup k V` on `TauCeti.RepSpace k Q V`:
$(g \cdot x)_a = g_j \circ x_a \circ g_i^{-1}$. -/
instance instSMulGaugeGroup : SMul (GaugeGroup k V) (RepSpace k Q V) where
  smul g x i j a := (g j).toLinearMap.comp ((x i j a).comp (g i).symm.toLinearMap)

/-- Unfolded formula for the gauge-group action on `TauCeti.RepSpace`. -/
theorem gaugeSmul_def (g : GaugeGroup k V) (x : RepSpace k Q V) :
    g • x = fun i j a ↦ (g j).toLinearMap.comp ((x i j a).comp (g i).symm.toLinearMap) := rfl

/-- Evaluation of the gauge-group action `g • x` on an arrow `a : i ⟶ j`. -/
@[simp, grind =]
theorem gaugeSmul_apply (g : GaugeGroup k V) (x : RepSpace k Q V)
    (i j : Q) (a : i ⟶ j) :
    (g • x) i j a = (g j).toLinearMap.comp ((x i j a).comp (g i).symm.toLinearMap) := rfl

/-- Distributive multiplicative action of `TauCeti.GaugeGroup k V` on `TauCeti.RepSpace k Q V`. -/
instance instDistribMulActionGaugeGroup :
    DistribMulAction (GaugeGroup k V) (RepSpace k Q V) where
  one_smul _ := RepSpace.ext fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl
  mul_smul _ _ _ := RepSpace.ext fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl
  smul_zero g := RepSpace.ext fun i j a ↦ LinearMap.ext fun v ↦ by
    rw [RepSpace.gaugeSmul_apply, RepSpace.zero_apply, LinearMap.zero_comp, LinearMap.comp_zero,
      LinearMap.zero_apply]
  smul_add g x y := RepSpace.ext fun i j a ↦ LinearMap.ext fun v ↦
    map_add (g j) (x i j a ((g i).symm v)) (y i j a ((g i).symm v))

/-- Scalar multiplication by `k` commutes with the `TauCeti.GaugeGroup k V` action. -/
instance instSMulCommClassLeftGaugeGroup :
    SMulCommClass k (GaugeGroup k V) (RepSpace k Q V) where
  smul_comm c g x := RepSpace.ext fun i j a ↦ LinearMap.ext fun v ↦
    (map_smul (g j) c (x i j a ((g i).symm v))).symm

/-- Symmetric `SMulCommClass` instance making the `GaugeGroup k V` action $k$-linear. -/
instance instSMulCommClassRightGaugeGroup :
    SMulCommClass (GaugeGroup k V) k (RepSpace k Q V) :=
  SMulCommClass.symm k (GaugeGroup k V) (RepSpace k Q V)

/-- Path-evaluation conjugation equivariance under the vertex gauge group:
$(g \cdot x)(p) = g_j \circ x(p) \circ g_i^{-1}$ for every path $p : i \to j$. -/
@[simp, grind =]
theorem evalPath_smul (g : GaugeGroup k V) (x : RepSpace k Q V) {i j : Q}
    (p : _root_.Quiver.Path i j) :
    (g • x).evalPath p = (g j).toLinearMap.comp ((x.evalPath p).comp (g i).symm.toLinearMap) := by
  induction p with
  | nil => exact LinearMap.ext fun v ↦ ((g i).apply_symm_apply v).symm
  | cons p a ih =>
    rw [evalPath_cons, evalPath_cons, gaugeSmul_apply, ih]
    exact LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- A gauge transformation $g \in \mathrm{GL}_k(V)$ with `g • x = y` induces a categorical
isomorphism `toQuiverRep x ≅ toQuiverRep y` with vertex components `(g i).toModuleIso`. -/
@[expose] def isoOfSmulEq {x y : RepSpace k Q V} (g : GaugeGroup k V) (h : g • x = y) :
    x.toQuiverRep ≅ y.toQuiverRep :=
  Paths.liftNatIso (fun i ↦ (g i).toModuleIso) fun {i j} a ↦ by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
    have ha : (g • x) i j a ((g i) v) = y i j a ((g i) v) := by rw [h]
    have hg : (g • x) i j a ((g i) v) = (g j) (x i j a v) :=
      congrArg (fun u ↦ (g j) (x i j a u)) ((g i).symm_apply_apply v)
    change (((toQuiverRep x).map a.toPath) ≫ ((g j).toModuleIso).hom).hom v =
      (((g i).toModuleIso).hom ≫ ((toQuiverRep y).map a.toPath)).hom v
    rw [toQuiverRep_map_toPath, toQuiverRep_map_toPath]; exact hg.symm.trans ha

/-- Vertex linear map of `(isoOfSmulEq g h).hom` at `i : Q`. -/
@[simp, grind =] theorem isoOfSmulEq_hom_app {x y : RepSpace k Q V} (g : GaugeGroup k V)
    (h : g • x = y) (i : Q) :
    ((isoOfSmulEq g h).hom.app ((Paths.of Q).obj i)).hom = (g i).toLinearMap := rfl

/-- Vertex linear map of `(isoOfSmulEq g h).inv` at `i : Q`. -/
@[simp, grind =] theorem isoOfSmulEq_inv_app {x y : RepSpace k Q V} (g : GaugeGroup k V)
    (h : g • x = y) (i : Q) :
    ((isoOfSmulEq g h).inv.app ((Paths.of Q).obj i)).hom = (g i).symm.toLinearMap := rfl

/-- An isomorphism `e : toQuiverRep x ≅ toQuiverRep y` extracts a vertex gauge transformation
`gaugeOfIso e : GaugeGroup k V` via its vertex `LinearEquiv` components. -/
@[expose]
def gaugeOfIso {x y : RepSpace k Q V} (e : x.toQuiverRep ≅ y.toQuiverRep) : GaugeGroup k V :=
  fun i ↦ (e.app ((Paths.of Q).obj i)).toLinearEquiv

/-- Unfolded definition of `TauCeti.RepSpace.gaugeOfIso`. -/
theorem gaugeOfIso_def {x y : RepSpace k Q V} (e : x.toQuiverRep ≅ y.toQuiverRep) :
    gaugeOfIso e = fun i ↦ (e.app ((Paths.of Q).obj i)).toLinearEquiv := rfl

/-- Vertex component of `gaugeOfIso e` at `i : Q`. -/
@[simp]
theorem gaugeOfIso_apply {x y : RepSpace k Q V} (e : x.toQuiverRep ≅ y.toQuiverRep) (i : Q) :
    gaugeOfIso e i = (e.app ((Paths.of Q).obj i)).toLinearEquiv := rfl

/-- The gauge transformation extracted from `e : toQuiverRep x ≅ toQuiverRep y` satisfies
`gaugeOfIso e • x = y`. -/
@[simp]
theorem gaugeOfIso_smul {x y : RepSpace k Q V} (e : x.toQuiverRep ≅ y.toQuiverRep) :
    gaugeOfIso e • x = y := by
  ext i j a v
  have hnat := congrArg ModuleCat.Hom.hom (e.hom.naturality ((Paths.of Q).map a))
  have hv := LinearMap.congr_fun hnat ((gaugeOfIso e i).symm v)
  have hmapx : (x.toQuiverRep.map ((Paths.of Q).map a)).hom = x i j a :=
    congrArg ModuleCat.Hom.hom (x.toQuiverRep_map_toPath a)
  have hmapy : (y.toQuiverRep.map ((Paths.of Q).map a)).hom = y i j a :=
    congrArg ModuleCat.Hom.hom (y.toQuiverRep_map_toPath a)
  change (gaugeOfIso e j) ((x.toQuiverRep.map ((Paths.of Q).map a)).hom ((gaugeOfIso e i).symm v)) =
    (y.toQuiverRep.map ((Paths.of Q).map a)).hom ((gaugeOfIso e i) ((gaugeOfIso e i).symm v)) at hv
  rw [hmapx, hmapy, LinearEquiv.apply_symm_apply] at hv; exact hv

/-- **Orbit--Isomorphism Dictionary**: two points `x, y : RepSpace k Q V` lie in the same
`GaugeGroup k V`-orbit (`∃ g, g • x = y`) iff `toQuiverRep x ≅ toQuiverRep y` in `QuiverRep k Q`. -/
theorem exists_smul_eq_iff_nonempty_iso (x y : RepSpace k Q V) :
    (∃ g : GaugeGroup k V, g • x = y) ↔ Nonempty (x.toQuiverRep ≅ y.toQuiverRep) :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨isoOfSmulEq g hg⟩, fun ⟨e⟩ ↦ ⟨gaugeOfIso e, gaugeOfIso_smul e⟩⟩

/-- Formulation of the orbit--isomorphism dictionary via `MulAction.orbitRel`. -/
theorem orbitRel_iff_nonempty_iso (x y : RepSpace k Q V) :
    MulAction.orbitRel (GaugeGroup k V) (RepSpace k Q V) x y ↔
      Nonempty (x.toQuiverRep ≅ y.toQuiverRep) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨(isoOfSmulEq g hg).symm⟩,
    fun ⟨e⟩ ↦ ⟨gaugeOfIso e.symm, gaugeOfIso_smul e.symm⟩⟩

/-- **Stabilizer--Automorphism Group Isomorphism**: sending a stabilizing gauge transformation
$g \in \mathrm{Stab}_{\mathrm{GL}_k(V)}(x)$ to its vertexwise categorical automorphism defines a
group isomorphism onto $\mathrm{Aut}_{\mathrm{Rep}_k(Q)}(\mathcal{R}_V(x))$. -/
@[expose] def stabilizerMulEquivAut (x : RepSpace k Q V) :
    MulAction.stabilizer (GaugeGroup k V) x ≃* Aut x.toQuiverRep where
  toFun g := Aut.of (isoOfSmulEq g.val g.property)
  invFun e := ⟨gaugeOfIso e.asIso, gaugeOfIso_smul e.asIso⟩
  left_inv _ := Subtype.ext (GaugeGroup.ext fun _ _ ↦ rfl)
  right_inv _ := Aut.ext <| Iso.ext <| NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext rfl
  map_mul' _ _ := Aut.ext <| Iso.ext <| NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext rfl

/-- Vertex linear map of `stabilizerMulEquivAut x g` at `i : Q`. -/
@[simp, grind =]
theorem stabilizerMulEquivAut_apply_hom_app (x : RepSpace k Q V)
    (g : MulAction.stabilizer (GaugeGroup k V) x) (i : Q) :
    (((stabilizerMulEquivAut x g).asIso.hom).app ((Paths.of Q).obj i)).hom =
      (g.val i).toLinearMap := rfl

/-- Vertex component of `(stabilizerMulEquivAut x).symm e` at `i : Q`. -/
@[simp]
theorem stabilizerMulEquivAut_symm_apply (x : RepSpace k Q V) (e : Aut x.toQuiverRep) (i : Q) :
    ((stabilizerMulEquivAut x).symm e).val i =
      (e.asIso.app ((Paths.of Q).obj i)).toLinearEquiv := rfl

end RepSpace
end GaugeGroupAction
end GaugeGroup

/-! ### Gauge Lie algebra, orbit tangent map, and Voigt tangent--normal dimension formulas -/

section GaugeLieAlgebraAndOrbitTangent

variable (k : Type u) {Q : Type v} [CommRing k]
variable (V : Q → Type t) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- The gauge Lie algebra $\mathfrak{gl}_k(V) = \prod_{i \in Q_0} \mathrm{End}_k(V_i)$ of vertexwise
$k$-linear endomorphisms of `V`. -/
@[expose] def GaugeLieAlgebra : Type (max v t) := ∀ i : Q, Module.End k (V i)

namespace GaugeLieAlgebra

/-- Pointwise additive group structure on `TauCeti.GaugeLieAlgebra k V`. -/
instance instAddCommGroup : AddCommGroup (GaugeLieAlgebra k V) :=
  inferInstanceAs (AddCommGroup (∀ i : Q, Module.End k (V i)))

/-- Pointwise $k$-module structure on `TauCeti.GaugeLieAlgebra k V`. -/
instance instModule : Module k (GaugeLieAlgebra k V) :=
  inferInstanceAs (Module k (∀ i : Q, Module.End k (V i)))

/-- Pointwise associative ring structure on `TauCeti.GaugeLieAlgebra k V`. -/
instance instRing : Ring (GaugeLieAlgebra k V) :=
  inferInstanceAs (Ring (∀ i : Q, Module.End k (V i)))

/-- Pointwise $k$-algebra structure on `TauCeti.GaugeLieAlgebra k V`. -/
instance instAlgebra : Algebra k (GaugeLieAlgebra k V) :=
  inferInstanceAs (Algebra k (∀ i : Q, Module.End k (V i)))

/-- Commutator `LieRing` structure $[\xi, \eta]_i = \xi_i \circ \eta_i - \eta_i \circ \xi_i$ on
`TauCeti.GaugeLieAlgebra k V`. -/
instance instLieRing : LieRing (GaugeLieAlgebra k V) := LieRing.ofAssociativeRing

/-- Commutator `LieAlgebra k` structure on `TauCeti.GaugeLieAlgebra k V`. -/
instance instLieAlgebra : LieAlgebra k (GaugeLieAlgebra k V) :=
  LieAlgebra.ofAssociativeAlgebra

/-- Default zero `Inhabited` instance on `TauCeti.GaugeLieAlgebra k V`. -/
instance instInhabited : Inhabited (GaugeLieAlgebra k V) := ⟨0⟩

variable {k V}

/-- Extensionality of elements in `TauCeti.GaugeLieAlgebra k V`. -/
@[ext]
theorem ext {ξ η : GaugeLieAlgebra k V} (h : ∀ i : Q, ξ i = η i) : ξ = η :=
  funext h

/-- Vertex component of `0 : GaugeLieAlgebra k V`. -/
@[simp] theorem zero_apply (i : Q) : (0 : GaugeLieAlgebra k V) i = 0 := rfl

/-- Vertexwise addition in `GaugeLieAlgebra k V`. -/
@[simp, grind =] theorem add_apply (ξ η : GaugeLieAlgebra k V) (i : Q) :
    (ξ + η) i = ξ i + η i := rfl

/-- Vertexwise subtraction in `GaugeLieAlgebra k V`. -/
@[simp, grind =] theorem sub_apply (ξ η : GaugeLieAlgebra k V) (i : Q) :
    (ξ - η) i = ξ i - η i := rfl

/-- Vertexwise scalar multiplication in `GaugeLieAlgebra k V`. -/
@[simp, grind =] theorem smul_apply (c : k) (ξ : GaugeLieAlgebra k V) (i : Q) :
    (c • ξ) i = c • ξ i := rfl

/-- Vertexwise commutator Lie bracket in `GaugeLieAlgebra k V`. -/
@[simp, grind =] theorem bracket_apply (ξ η : GaugeLieAlgebra k V) (i : Q) :
    (⁅ξ, η⁆ : GaugeLieAlgebra k V) i = (ξ i).comp (η i) - (η i).comp (ξ i) := rfl

end GaugeLieAlgebra

variable {k V}

section OrbitTangentOverCommRing

variable [Quiver.{w} Q]

namespace RepSpace

/-- The $k$-linear **orbit tangent map** $\tau_x : \mathfrak{gl}_k(V) \to \mathrm{Rep}_k(Q, V)$
at `x : RepSpace k Q V`, sending $\xi$ to $(\tau_x(\xi))_a = \xi_j \circ x_a - x_a \circ \xi_i$. -/
@[expose] def orbitTangentMap (x : RepSpace k Q V) : GaugeLieAlgebra k V →ₗ[k] RepSpace k Q V where
  toFun ξ i j a := (ξ j).comp (x i j a) - (x i j a).comp (ξ i)
  map_add' ξ η := RepSpace.ext fun i j a ↦ LinearMap.ext fun v ↦ by
    change (ξ j + η j) (x i j a v) - x i j a ((ξ i + η i) v) =
      (ξ j (x i j a v) - x i j a (ξ i v)) + (η j (x i j a v) - x i j a (η i v))
    simp only [LinearMap.add_apply, map_add]; abel
  map_smul' c ξ := RepSpace.ext fun i j a ↦ LinearMap.ext fun v ↦ by
    change (c • ξ j) (x i j a v) - x i j a ((c • ξ i) v) = c • (ξ j (x i j a v) - x i j a (ξ i v))
    simp only [LinearMap.smul_apply, map_smul, smul_sub]

/-- Unfolded definition of `TauCeti.RepSpace.orbitTangentMap`. -/
theorem orbitTangentMap_def (x : RepSpace k Q V) (ξ : GaugeLieAlgebra k V) :
    x.orbitTangentMap ξ = fun i j a ↦ (ξ j).comp (x i j a) - (x i j a).comp (ξ i) := rfl

/-- Evaluation of the orbit tangent map `x.orbitTangentMap ξ` on an arrow `a : i ⟶ j`. -/
@[simp, grind =]
theorem orbitTangentMap_apply (x : RepSpace k Q V) (ξ : GaugeLieAlgebra k V)
    (i j : Q) (a : i ⟶ j) :
    x.orbitTangentMap ξ i j a = (ξ j).comp (x i j a) - (x i j a).comp (ξ i) := rfl

/-- The orbit tangent map vanishes on $\xi \in \mathfrak{gl}_k(V)$ iff
$\xi_j \circ x_a = x_a \circ \xi_i$ for every arrow $a : i \to j$. -/
@[simp, grind =]
theorem orbitTangentMap_eq_zero_iff (x : RepSpace k Q V) (ξ : GaugeLieAlgebra k V) :
    x.orbitTangentMap ξ = 0 ↔
      ∀ (i j : Q) (a : i ⟶ j), (ξ j).comp (x i j a) = (x i j a).comp (ξ i) :=
  ⟨fun h i j a ↦ sub_eq_zero.mp (congrFun (congrFun (congrFun h i) j) a),
    fun h ↦ RepSpace.ext fun i j a ↦ sub_eq_zero.mpr (h i j a)⟩

/-- An element $\xi \in \mathfrak{gl}_k(V)$ lies in $\ker(\tau_x)$ iff
$\xi_j \circ x_a = x_a \circ \xi_i$ for every arrow $a : i \to j$. -/
theorem mem_ker_orbitTangentMap_iff (x : RepSpace k Q V) (ξ : GaugeLieAlgebra k V) :
    ξ ∈ LinearMap.ker x.orbitTangentMap ↔
      ∀ (i j : Q) (a : i ⟶ j), (ξ j).comp (x i j a) = (x i j a).comp (ξ i) :=
  LinearMap.mem_ker.trans (x.orbitTangentMap_eq_zero_iff ξ)

/-- Over any commutative ring `k`, the kernel $\ker(\tau_x)$ of the orbit tangent map is
$k$-linearly isomorphic to the endomorphism $k$-module `End (toQuiverRep x)`. -/
@[expose] def kerOrbitTangentMapEquivEnd (x : RepSpace k Q V) :
    LinearMap.ker x.orbitTangentMap ≃ₗ[k] End x.toQuiverRep where
  toFun ξ := End.of <|
    Paths.liftNatTrans (fun i ↦ ModuleCat.ofHom (ξ.val i)) fun {i j} a ↦ by
      rw [x.toQuiverRep_map_toPath a]
      exact ModuleCat.hom_ext ((x.mem_ker_orbitTangentMap_iff ξ.val).mp ξ.property i j a)
  invFun f :=
    ⟨fun i ↦ (f.asHom.app ((Paths.of Q).obj i)).hom,
      (x.mem_ker_orbitTangentMap_iff _).mpr fun i j a ↦ by
        have hnat := congrArg ModuleCat.Hom.hom (f.asHom.naturality ((Paths.of Q).map a))
        have hmap : (x.toQuiverRep.map ((Paths.of Q).map a)).hom = x i j a :=
          congrArg ModuleCat.Hom.hom (x.toQuiverRep_map_toPath a)
        exact LinearMap.ext fun v ↦ by
          have hv := LinearMap.congr_fun hnat v
          change (f.asHom.app ((Paths.of Q).obj j)).hom
              ((x.toQuiverRep.map ((Paths.of Q).map a)).hom v) =
            (x.toQuiverRep.map ((Paths.of Q).map a)).hom
              ((f.asHom.app ((Paths.of Q).obj i)).hom v) at hv
          rw [hmap] at hv; exact hv⟩
  left_inv _ := Subtype.ext (GaugeLieAlgebra.ext fun _ ↦ rfl)
  right_inv _ := End.ext <| NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext rfl
  map_add' _ _ := End.ext <| NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext rfl
  map_smul' _ _ := End.ext <| NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext rfl

/-- Vertex linear map of `x.kerOrbitTangentMapEquivEnd ξ` at `i : Q`. -/
@[simp, grind =]
theorem kerOrbitTangentMapEquivEnd_apply_app (x : RepSpace k Q V)
    (ξ : LinearMap.ker x.orbitTangentMap) (i : Q) :
    ((x.kerOrbitTangentMapEquivEnd ξ).asHom.app ((Paths.of Q).obj i)).hom = ξ.val i := rfl

/-- Vertex component of `x.kerOrbitTangentMapEquivEnd.symm f` at `i : Q`. -/
@[simp]
theorem kerOrbitTangentMapEquivEnd_symm_apply (x : RepSpace k Q V)
    (f : End x.toQuiverRep) (i : Q) :
    (x.kerOrbitTangentMapEquivEnd.symm f).val i = (f.asHom.app ((Paths.of Q).obj i)).hom := rfl

end RepSpace
end OrbitTangentOverCommRing
end GaugeLieAlgebraAndOrbitTangent

/-! ### Field bridges to `homDifferential` and Voigt's tangent--normal formulas -/

section VoigtOverField
namespace RepSpace

section GaugeLieAlgebraDimension

variable {k : Type u} {Q : Type v} [Field k]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [Fintype Q] [∀ i : Q, FiniteDimensional k (V i)]

/-- For finite `Q` and finite-dimensional $V_i$ of dimensions $d_i = \dim_k V_i$, the gauge Lie
algebra $\mathfrak{gl}_k(V)$ has dimension $\sum_{i \in Q_0} d_i^2$. -/
theorem finrank_gaugeLieAlgebra :
    Module.finrank k (GaugeLieAlgebra k V) = ∑ i : Q, Module.finrank k (V i) ^ 2 := by
  classical
  change Module.finrank k (∀ i : Q, V i →ₗ[k] V i) = _
  rw [Module.finrank_pi_fintype k]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Module.finrank_linearMap k k, sq]

/-- The integer cast of $\dim_k \mathfrak{gl}_k(V)$ equals `Quiver.gaugeDim Q` on
$i \mapsto (\dim_k V_i : \mathbb{Z})$. -/
theorem natCast_finrank_gaugeLieAlgebra_eq_gaugeDim :
    (Module.finrank k (GaugeLieAlgebra k V) : ℤ) =
      _root_.Quiver.gaugeDim Q (fun i ↦ (Module.finrank k (V i) : ℤ)) := by
  rw [finrank_gaugeLieAlgebra, _root_.Quiver.gaugeDim_apply, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring

end GaugeLieAlgebraDimension

section QuiverField

variable {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Over a field `k`, `dimVector (toQuiverRep x) i` equals `Module.finrank k (V i)`. -/
theorem dimVector_toQuiverRep (x : RepSpace k Q V) (i : Q) :
    dimVector x.toQuiverRep i = Module.finrank k (V i) := by rw [dimVector_apply]; rfl

/-- Under $\mathfrak{gl}_k(V) = \mathrm{Hom}_{Q_0}(M_x, M_x)$ and
$\mathrm{Rep}_k(Q, V) = \mathrm{Hom}_{Q_1}(M_x, M_x)$ for $M_x = \mathcal{R}_V(x)$, the orbit
tangent map satisfies $\tau_x = -d_{M_x, M_x}$. -/
theorem orbitTangentMap_eq_neg_homDifferential (x : RepSpace k Q V) :
    x.orbitTangentMap = -QuiverRep.homDifferential x.toQuiverRep x.toQuiverRep := by
  apply LinearMap.ext; intro ξ; funext i j a
  have hhd := QuiverRep.homDifferential_apply x.toQuiverRep x.toQuiverRep ξ a
  have ha : QuiverRep.mapₗ k Q x.toQuiverRep a.toPath = x i j a :=
    congrArg ModuleCat.Hom.hom (x.toQuiverRep_map_toPath a)
  have hdiff : QuiverRep.homDifferential x.toQuiverRep x.toQuiverRep ξ i j a =
      (x i j a).comp (ξ i) - (ξ j).comp (x i j a) := by rw [hhd, ha]; rfl
  have hneg : (-QuiverRep.homDifferential x.toQuiverRep x.toQuiverRep) ξ i j a =
      -(QuiverRep.homDifferential x.toQuiverRep x.toQuiverRep ξ i j a) := rfl
  change (ξ j).comp (x i j a) - (x i j a).comp (ξ i) =
    (-QuiverRep.homDifferential x.toQuiverRep x.toQuiverRep) ξ i j a
  exact (neg_sub ((x i j a).comp (ξ i)) ((ξ j).comp (x i j a))).symm.trans
    ((congrArg Neg.neg hdiff.symm).trans hneg.symm)

/-- The kernel of the orbit tangent map $\tau_x$ coincides with $\ker(d_{M_x, M_x})$. -/
theorem ker_orbitTangentMap_eq (x : RepSpace k Q V) :
    LinearMap.ker x.orbitTangentMap =
      LinearMap.ker (QuiverRep.homDifferential x.toQuiverRep x.toQuiverRep) :=
  (congrArg LinearMap.ker x.orbitTangentMap_eq_neg_homDifferential).trans (LinearMap.ker_neg _)

/-- The tangent-to-orbit space $\mathrm{im}(\tau_x)$ coincides with $\mathrm{im}(d_{M_x, M_x})$. -/
theorem range_orbitTangentMap_eq (x : RepSpace k Q V) :
    LinearMap.range x.orbitTangentMap =
      LinearMap.range (QuiverRep.homDifferential x.toQuiverRep x.toQuiverRep) :=
  (congrArg LinearMap.range x.orbitTangentMap_eq_neg_homDifferential).trans (LinearMap.range_neg _)

/-- The orbit tangent map $\tau_x$ is surjective iff $d_{M_x, M_x}$ is surjective. -/
theorem orbitTangentMap_surjective_iff_homDifferential_surjective (x : RepSpace k Q V) :
    Function.Surjective x.orbitTangentMap ↔
      Function.Surjective (QuiverRep.homDifferential x.toQuiverRep x.toQuiverRep) := by
  rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top]
  exact ⟨fun h ↦ x.range_orbitTangentMap_eq.symm.trans h,
    fun h ↦ x.range_orbitTangentMap_eq.trans h⟩

/-- **Voigt Self-Extension Splitting Criterion**: over any field `k` (with no finiteness or
acyclicity assumption on `Q`), $\tau_x$ is surjective iff every short exact self-extension
$0 \to M_x \to E \to M_x \to 0$ in `QuiverRep k Q` splits. -/
theorem orbitTangentMap_surjective_iff_all_self_extensions_split (x : RepSpace k Q V) :
    Function.Surjective x.orbitTangentMap ↔
      ∀ (E : QuiverRep.{u, v, w, t} k Q) (f : x.toQuiverRep ⟶ E) (g : E ⟶ x.toQuiverRep)
        (hfg : f ≫ g = 0), (ShortComplex.mk f g hfg).ShortExact →
          Nonempty (ShortComplex.mk f g hfg).Splitting :=
  x.orbitTangentMap_surjective_iff_homDifferential_surjective.trans
    (QuiverRep.homDifferential_surjective_iff_all_extensions_split x.toQuiverRep x.toQuiverRep)

section FiniteVertices

variable [Fintype Q] [∀ i : Q, FiniteDimensional k (V i)]

/-- Natural-number rank-nullity form of **Voigt's Orbit-Tangent Dimension Formula**:
$\dim_k \mathrm{im}(\tau_x) + \dim_k \mathrm{End}_Q(M_x) = \sum_{i \in Q_0} (\dim_k V_i)^2$. -/
theorem finrank_range_orbitTangentMap_add_finrank_end (x : RepSpace k Q V) :
    Module.finrank k (LinearMap.range x.orbitTangentMap) +
      Module.finrank k (End x.toQuiverRep) = ∑ i : Q, Module.finrank k (V i) ^ 2 := by
  have hfd : FiniteDimensional k (GaugeLieAlgebra k V) :=
    inferInstanceAs (FiniteDimensional k (∀ i : Q, V i →ₗ[k] V i))
  rw [← x.kerOrbitTangentMapEquivEnd.finrank_eq,
    LinearMap.finrank_range_add_finrank_ker x.orbitTangentMap, finrank_gaugeLieAlgebra]

/-- **Voigt's Orbit-Tangent Dimension Formula** (integer subtraction form):
$\dim_k \mathrm{im}(\tau_x) = \sum_{i \in Q_0} d_i^2 - \dim_k \mathrm{End}_Q(M_x)$. -/
theorem voigt_finrank_range_orbitTangentMap (x : RepSpace k Q V) :
    (Module.finrank k (LinearMap.range x.orbitTangentMap) : ℤ) =
      (∑ i : Q, (Module.finrank k (V i) : ℤ) ^ 2) - Module.finrank k (End x.toQuiverRep) := by
  have h := congrArg (fun n : ℕ ↦ (n : ℤ)) x.finrank_range_orbitTangentMap_add_finrank_end
  push_cast at h; linarith

/-- Formulation of Voigt's orbit-tangent dimension formula in terms of `Quiver.gaugeDim`:
$\dim_k \mathrm{im}(\tau_x) = \mathrm{gaugeDim}_Q(d) - \dim_k \mathrm{End}_Q(M_x)$. -/
theorem voigt_finrank_range_orbitTangentMap_eq_gaugeDim_sub (x : RepSpace k Q V) :
    (Module.finrank k (LinearMap.range x.orbitTangentMap) : ℤ) =
      _root_.Quiver.gaugeDim Q (fun i ↦ (Module.finrank k (V i) : ℤ)) -
        Module.finrank k (End x.toQuiverRep) := by
  rw [← natCast_finrank_gaugeLieAlgebra_eq_gaugeDim, finrank_gaugeLieAlgebra]
  push_cast; exact x.voigt_finrank_range_orbitTangentMap

end FiniteVertices

section FiniteQuiver

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [∀ i : Q, FiniteDimensional k (V i)]

/-- For finite `Q` and finite-dimensional $V_i$, the integer cast of $\dim_k \mathrm{Rep}_k(Q, V)$
equals `Quiver.repSpaceDim Q` on $d_i = \dim_k V_i$. -/
theorem natCast_finrank_repSpace_eq_repSpaceDim :
    (Module.finrank k (RepSpace k Q V) : ℤ) =
      _root_.Quiver.repSpaceDim Q (fun i ↦ (Module.finrank k (V i) : ℤ)) := by
  let hfd : ∀ i : Q,
      FiniteDimensional k (QuiverRep.vertexSpace k Q (0 : RepSpace k Q V).toQuiverRep i) :=
    fun i ↦ inferInstanceAs (FiniteDimensional k (V i))
  have h := _root_.Quiver.repSpaceDim_dimVector_eq_finrank Q (0 : RepSpace k Q V).toQuiverRep
  have hdim : (fun i ↦ (dimVector (0 : RepSpace k Q V).toQuiverRep i : ℤ)) =
      (fun i ↦ (Module.finrank k (V i) : ℤ)) := funext fun _ ↦ by rw [dimVector_toQuiverRep]
  rw [hdim] at h; exact h.symm

/-- **Voigt's Normal-Space Dimension Formula**: for a finite quiver `Q` and finite-dimensional
vertex spaces $V_i$ of dimensions $d_i = \dim_k V_i$, the normal space to the gauge orbit satisfies
$\dim_k(\mathrm{Rep}_k(Q, V) / \mathrm{im}(\tau_x)) = \dim_k \mathrm{End}_Q(M_x) - q_Q(d)$, where
$q_Q$ is the Tits quadratic form `TauCeti.titsForm Q`. -/
theorem voigt_finrank_quotient_orbitTangentMap (x : RepSpace k Q V) :
    (Module.finrank k (RepSpace k Q V ⧸ LinearMap.range x.orbitTangentMap) : ℤ) =
      (Module.finrank k (End x.toQuiverRep) : ℤ) -
        titsForm Q (fun i ↦ (Module.finrank k (V i) : ℤ)) := by
  have hM : ∀ i : Q, FiniteDimensional k (x.toQuiverRep.obj i) := fun i ↦
    inferInstanceAs (FiniteDimensional k (V i))
  have heuler := QuiverRep.eulerForm_eq_finrank_hom_sub_finrank_coker
    x.toQuiverRep x.toQuiverRep hM hM
  have hdim : (fun i ↦ (dimVector x.toQuiverRep i : ℤ)) =
      (fun i ↦ (Module.finrank k (V i) : ℤ)) := funext fun _ ↦ by rw [dimVector_toQuiverRep]
  rw [← titsForm_def, hdim, ← (End.linearEquiv (R := k) (X := x.toQuiverRep)).finrank_eq] at heuler
  have hcoker : Module.finrank k (RepSpace k Q V ⧸ LinearMap.range x.orbitTangentMap) =
      Module.finrank k (QuiverRep.HomArrow x.toQuiverRep x.toQuiverRep ⧸
        (QuiverRep.homDifferential x.toQuiverRep x.toQuiverRep).range) := by
    rw [x.range_orbitTangentMap_eq]; rfl
  rw [hcoker]; linarith

/-- **Infinitesimal Rigidity Tits-Form Criterion**: for finite `Q` and finite-dimensional $V_i$ of
dimensions $d_i = \dim_k V_i$, $\tau_x$ is surjective iff $q_Q(d) = \dim_k \mathrm{End}_Q(M_x)$. -/
theorem orbitTangentMap_surjective_iff_titsForm_eq_finrank_end (x : RepSpace k Q V) :
    Function.Surjective x.orbitTangentMap ↔
      titsForm Q (fun i ↦ (Module.finrank k (V i) : ℤ)) =
        (Module.finrank k (End x.toQuiverRep) : ℤ) := by
  have hM : ∀ i : Q, FiniteDimensional k (x.toQuiverRep.obj i) := fun i ↦
    inferInstanceAs (FiniteDimensional k (V i))
  have hdim : (fun i ↦ (dimVector x.toQuiverRep i : ℤ)) =
      (fun i ↦ (Module.finrank k (V i) : ℤ)) := funext fun _ ↦ by rw [dimVector_toQuiverRep]
  rw [x.orbitTangentMap_surjective_iff_homDifferential_surjective,
    QuiverRep.homDifferential_surjective_iff x.toQuiverRep x.toQuiverRep hM hM,
    ← titsForm_def, hdim, ← (End.linearEquiv (R := k) (X := x.toQuiverRep)).finrank_eq]

end FiniteQuiver
end QuiverField
end RepSpace
end VoigtOverField

/-! ### Closed-path trace invariants (Le Bruyn--Procesi) -/

section CycleTraceInvariants

variable {k : Type u} {Q : Type v} [CommRing k] [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {V' : Q → Type t'} [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]

namespace RepSpace

/-- The **closed-path trace functional** $\mathrm{tr}_c : \mathrm{Rep}_k(Q, V) \to k$ of a closed
path `c : Quiver.Path v v` at a finite free $k$-module $V_v$, evaluating $\mathrm{tr}_k(x(c))$. -/
@[expose] noncomputable def cycleTrace {v : Q} [Module.Free k (V v)] [Module.Finite k (V v)]
    (c : _root_.Quiver.Path v v) (x : RepSpace k Q V) : k :=
  LinearMap.traceAux k (Module.Free.chooseBasis k (V v)) (x.evalPath c)

/-- Equation identifying `cycleTrace c x` with `LinearMap.trace k (V v) (x.evalPath c)`. -/
theorem cycleTrace_def {v : Q} [Module.Free k (V v)] [Module.Finite k (V v)]
    (c : _root_.Quiver.Path v v) (x : RepSpace k Q V) :
    cycleTrace c x = LinearMap.trace k (V v) (x.evalPath c) :=
  (LinearMap.trace_eq_matrix_trace k (Module.Free.chooseBasis k (V v)) (x.evalPath c)).symm

/-- The cycle trace along the trivial path `Quiver.Path.nil` equals the rank of `V v` in `k`. -/
@[simp, grind =]
theorem cycleTrace_nil {v : Q} [Module.Free k (V v)] [Module.Finite k (V v)]
    (x : RepSpace k Q V) :
    cycleTrace (_root_.Quiver.Path.nil : _root_.Quiver.Path v v) x =
      (Module.finrank k (V v) : k) := by
  rw [cycleTrace_def, evalPath_nil, LinearMap.trace_id]

/-- **Gauge Invariance of Cycle Traces**: for any closed path `c : Quiver.Path v v` at a finite free
vertex module $V_v$ and $g \in \mathrm{GL}_k(V)$, $\mathrm{tr}_c(g \cdot x) = \mathrm{tr}_c(x)$. -/
@[simp, grind =]
theorem cycleTrace_smul {v : Q} [Module.Free k (V v)] [Module.Finite k (V v)]
    (c : _root_.Quiver.Path v v) (g : GaugeGroup k V) (x : RepSpace k Q V) :
    cycleTrace c (g • x) = cycleTrace c x := by
  rw [cycleTrace_def, cycleTrace_def, evalPath_smul]
  exact LinearMap.trace_conj' (x.evalPath c) (g v)

/-- Isomorphic representations in `RepSpace k Q V` have equal closed-path traces on every closed
path at a finite free vertex module. -/
theorem cycleTrace_eq_of_iso {v : Q} [Module.Free k (V v)] [Module.Finite k (V v)]
    (c : _root_.Quiver.Path v v) {x y : RepSpace k Q V} (e : x.toQuiverRep ≅ y.toQuiverRep) :
    cycleTrace c x = cycleTrace c y := by
  rw [← gaugeOfIso_smul e, cycleTrace_smul]

/-- **Cyclic Rotation Invariance of Cycle Traces**: for composable paths $p : i \to j$ and
$q : j \to i$ between finite free vertex $k$-modules $V_i$ and $V_j$,
$\mathrm{tr}_{p \cdot q}(x) = \mathrm{tr}_{q \cdot p}(x)$. -/
theorem cycleTrace_comp_comm {i j : Q}
    [Module.Free k (V i)] [Module.Finite k (V i)]
    [Module.Free k (V j)] [Module.Finite k (V j)]
    (p : _root_.Quiver.Path i j) (q : _root_.Quiver.Path j i) (x : RepSpace k Q V) :
    cycleTrace (p.comp q) x = cycleTrace (q.comp p) x := by
  rw [cycleTrace_def, cycleTrace_def, evalPath_comp, evalPath_comp, LinearMap.trace_comp_comm']

/-- **Direct-Sum Additivity of Cycle Traces**: for finite free vertex $k$-modules $V_v$ and $V'_v$,
$\mathrm{tr}_c(x \oplus x') = \mathrm{tr}_c(x) + \mathrm{tr}_c(x')$. -/
@[simp, grind =]
theorem cycleTrace_prod {v : Q}
    [Module.Free k (V v)] [Module.Finite k (V v)]
    [Module.Free k (V' v)] [Module.Finite k (V' v)]
    (c : _root_.Quiver.Path v v) (x : RepSpace k Q V) (x' : RepSpace k Q V') :
    cycleTrace c (x.prod x') = cycleTrace c x + cycleTrace c x' := by
  rw [cycleTrace_def, cycleTrace_def, cycleTrace_def, evalPath_prod, LinearMap.trace_prodMap']

/-- **Acyclic Constancy of Cycle Traces**: if `Q` is acyclic (`TauCeti.Quiver.IsAcyclic Q`) and
$V_v$ is finite free over $k$, every closed path $c : v \to v$ equals `Quiver.Path.nil`, so
$\mathrm{tr}_c(x) = (\mathrm{rk}_k V_v) \cdot 1_k$ is constant on `RepSpace k Q V`. -/
theorem cycleTrace_of_isAcyclic {v : Q} [Module.Free k (V v)] [Module.Finite k (V v)]
    (hQ : Quiver.IsAcyclic Q) (c : _root_.Quiver.Path v v) (x : RepSpace k Q V) :
    cycleTrace c x = (Module.finrank k (V v) : k) := by
  rw [hQ.eq_nil c, cycleTrace_nil]

end RepSpace
end CycleTraceInvariants

/-! ### Explicit `[Nontrivial]` witnesses on `OneLoop` and `Kronecker` -/

section Witnesses
namespace RepSpace

/-- Point of `dimensionRepSpace ℚ Quiver.OneLoop (fun _ ↦ 2)` assigning a $2 \times 2$ rational
matrix `A` to the unique loop of `TauCeti.Quiver.OneLoop`. -/
def oneLoopMatrixPoint (A : Matrix (Fin 2) (Fin 2) ℚ) :
    dimensionRepSpace ℚ Quiver.OneLoop (fun _ ↦ 2) := fun _ _ _ ↦ Matrix.toLin' A

/-- Concrete `OneLoop` witness point ($\mathrm{diag}(0, 1)$, trace $1$) in dimension 2 over `ℚ`. -/
def oneLoopDiag01Point : dimensionRepSpace ℚ Quiver.OneLoop (fun _ ↦ 2) :=
  oneLoopMatrixPoint (Matrix.diagonal ![0, 1])

/-- Concrete `OneLoop` witness point ($\mathrm{diag}(1, 2)$, trace $3$) in dimension 2 over `ℚ`. -/
def oneLoopDiag12Point : dimensionRepSpace ℚ Quiver.OneLoop (fun _ ↦ 2) :=
  oneLoopMatrixPoint (Matrix.diagonal ![1, 2])

/-- The loop cycle trace of `oneLoopMatrixPoint A` equals `A.trace`. -/
@[simp] theorem cycleTrace_loop_oneLoopMatrixPoint (A : Matrix (Fin 2) (Fin 2) ℚ) :
    cycleTrace Quiver.OneLoop.loop.toPath (oneLoopMatrixPoint A) = A.trace := by
  rw [cycleTrace_def, evalPath_toPath]; exact Matrix.trace_toLin'_eq A

/-- The loop cycle trace of `oneLoopDiag01Point` equals `1`. -/
@[simp] theorem cycleTrace_loop_oneLoopDiag01Point :
    cycleTrace Quiver.OneLoop.loop.toPath oneLoopDiag01Point = 1 := by
  rw [oneLoopDiag01Point, cycleTrace_loop_oneLoopMatrixPoint]; simp [Matrix.trace, Fin.sum_univ_two]

/-- The loop cycle trace of `oneLoopDiag12Point` equals `3`. -/
@[simp] theorem cycleTrace_loop_oneLoopDiag12Point :
    cycleTrace Quiver.OneLoop.loop.toPath oneLoopDiag12Point = 3 := by
  rw [oneLoopDiag12Point, cycleTrace_loop_oneLoopMatrixPoint]
  simp [Matrix.trace, Fin.sum_univ_two]; norm_num

/-- **Non-Vacuity Witness (Orbit Separation by Cycle Traces)**: on `Quiver.OneLoop` in dimension $2$
over $\mathbb{Q}$, `cycleTrace` separates `oneLoopDiag01Point` and `oneLoopDiag12Point`, proving
that they lie in distinct `GaugeGroup` orbits. -/
theorem not_exists_smul_eq_oneLoopDiagPoints :
    ¬ ∃ g : GaugeGroup ℚ (fun _ : Quiver.OneLoop ↦ Fin 2 → ℚ),
        g • oneLoopDiag01Point = oneLoopDiag12Point := by
  rintro ⟨g, hg⟩
  have htr := congrArg (cycleTrace Quiver.OneLoop.loop.toPath) hg
  rw [cycleTrace_smul, cycleTrace_loop_oneLoopDiag01Point,
    cycleTrace_loop_oneLoopDiag12Point] at htr
  norm_num at htr

/-- The functorial `QuiverRep ℚ Quiver.OneLoop` representations associated to `oneLoopDiag01Point`
and `oneLoopDiag12Point` are non-isomorphic. -/
theorem isEmpty_iso_oneLoopDiagPoints :
    IsEmpty (oneLoopDiag01Point.toQuiverRep ≅ oneLoopDiag12Point.toQuiverRep) :=
  ⟨fun e ↦ not_exists_smul_eq_oneLoopDiagPoints
    ((exists_smul_eq_iff_nonempty_iso oneLoopDiag01Point oneLoopDiag12Point).mpr ⟨e⟩)⟩

/-- Positive orbit witness: conjugation by swapping the two basis vectors of `Fin 2 → ℚ` exhibits
two distinct points in `dimensionRepSpace ℚ Quiver.OneLoop (fun _ ↦ 2)` lying in the same
`GaugeGroup` orbit and hence having isomorphic `QuiverRep`s. -/
theorem exists_ne_and_smul_eq_oneLoop :
    ∃ x y : dimensionRepSpace ℚ Quiver.OneLoop (fun _ ↦ 2),
      x ≠ y ∧ ∃ g : GaugeGroup ℚ (fun _ : Quiver.OneLoop ↦ Fin 2 → ℚ), g • x = y := by
  let swapEquiv : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap (0 : Fin 2) 1)
  let g : GaugeGroup ℚ (fun _ : Quiver.OneLoop ↦ Fin 2 → ℚ) := fun _ ↦ swapEquiv
  refine ⟨oneLoopDiag01Point, g • oneLoopDiag01Point, fun heq ↦ ?_, g, rfl⟩
  let e0 : Fin 2 → ℚ := Pi.single 0 1
  have hval := congrArg
    (fun z : dimensionRepSpace ℚ Quiver.OneLoop (fun _ ↦ 2) ↦
      z .vertex .vertex Quiver.OneLoop.loop e0 0) heq
  have hlhs : oneLoopDiag01Point .vertex .vertex Quiver.OneLoop.loop e0 0 = 0 := by
    simp [oneLoopDiag01Point, oneLoopMatrixPoint, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, e0]
  have hrhs : (g • oneLoopDiag01Point) .vertex .vertex Quiver.OneLoop.loop e0 0 = 1 := by
    change swapEquiv (Matrix.toLin' (Matrix.diagonal ![0, 1]) (swapEquiv.symm e0)) 0 = 1
    simp [swapEquiv, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, e0]
  linarith

/-- Explicit representation point on the two-arrow Kronecker quiver `TauCeti.Quiver.Kronecker Bool`
with vertex spaces $\mathbb{Q}$ and arrow maps $(\mathrm{id}, 2 \cdot \mathrm{id})$. -/
def kroneckerBoolPencilPoint : RepSpace ℚ (Quiver.Kronecker Bool) (fun _ ↦ ℚ) :=
  fun i j a ↦ match i, j, a with
    | .src, .tgt, false => LinearMap.id
    | .src, .tgt, true => (2 : ℚ) • LinearMap.id
    | .src, .src, e | .tgt, .src, e | .tgt, .tgt, e => isEmptyElim e

/-- **Non-Vacuity Witness (Infinitesimally Non-Rigid Kronecker Pencil)**: on
`TauCeti.Quiver.Kronecker Bool` at dimension vector $(1, 1)$ over $\mathbb{Q}$ (where
$q_Q(1, 1) = 0 < 1 = \dim_{\mathbb{Q}} \mathrm{End}_Q(M_x)$), the orbit tangent map at
`kroneckerBoolPencilPoint` is not surjective. -/
theorem not_surjective_orbitTangentMap_kroneckerBoolPencilPoint :
    ¬ Function.Surjective kroneckerBoolPencilPoint.orbitTangentMap := by
  intro hsurj
  let y : RepSpace ℚ (Quiver.Kronecker Bool) (fun _ ↦ ℚ) :=
    fun i j a ↦ match i, j, a with
      | .src, .tgt, false => LinearMap.id
      | .src, .tgt, true => 0
      | .src, .src, e | .tgt, .src, e | .tgt, .tgt, e => isEmptyElim e
  obtain ⟨ξ, hξ⟩ := hsurj y
  have hfalse := congrArg (fun f ↦ f Quiver.Kronecker.src Quiver.Kronecker.tgt false 1) hξ
  have htrue := congrArg (fun f ↦ f Quiver.Kronecker.src Quiver.Kronecker.tgt true 1) hξ
  change ξ Quiver.Kronecker.tgt 1 - ξ Quiver.Kronecker.src 1 = 1 at hfalse
  change ξ Quiver.Kronecker.tgt ((2 : ℚ) • (1 : ℚ)) -
    (2 : ℚ) • ξ Quiver.Kronecker.src 1 = 0 at htrue
  rw [LinearMap.map_smul, smul_eq_mul, smul_eq_mul] at htrue; linarith

/-- On `TauCeti.Quiver.Kronecker Bool`, every closed path at either vertex evaluates under
`cycleTrace` to `(1 : ℚ)` on `RepSpace ℚ (Quiver.Kronecker Bool) (fun _ ↦ ℚ)` by acyclicity. -/
theorem cycleTrace_kroneckerBool_eq_one {v : Quiver.Kronecker Bool}
    (c : _root_.Quiver.Path v v) (x : RepSpace ℚ (Quiver.Kronecker Bool) (fun _ ↦ ℚ)) :
    cycleTrace c x = 1 := by
  rw [cycleTrace_of_isAcyclic Quiver.Kronecker.isAcyclic c x, Module.finrank_self, Nat.cast_one]

/-- On `TauCeti.Quiver.Kronecker Bool`, the normal space
$\mathrm{Rep}_{\mathbb{Q}}(Q, (\mathbb{Q}, \mathbb{Q})) / \mathrm{im}(\tau_x)$ at
`kroneckerBoolPencilPoint` has dimension equal to $\dim_{\mathbb{Q}} \mathrm{End}_Q(M_x)$. -/
theorem finrank_normal_kroneckerBoolPencilPoint :
    Module.finrank ℚ
      (RepSpace ℚ (Quiver.Kronecker Bool) (fun _ ↦ ℚ) ⧸
        LinearMap.range kroneckerBoolPencilPoint.orbitTangentMap) =
      Module.finrank ℚ (End kroneckerBoolPencilPoint.toQuiverRep) := by
  have h := kroneckerBoolPencilPoint.voigt_finrank_quotient_orbitTangentMap
  have htits : titsForm (Quiver.Kronecker Bool) (fun _ ↦ (Module.finrank ℚ ℚ : ℤ)) = 0 := by
    simp only [Module.finrank_self, Nat.cast_one]; exact _root_.Quiver.kroneckerBool_titsForm_one
  rw [htits, sub_zero] at h; exact Int.ofNat.inj h

/-- Explicit infinitesimally rigid representation point on the $A_2$ quiver
`TauCeti.Quiver.Kronecker Unit` with vertex spaces $\mathbb{Q}$ and identity arrow map. -/
def kroneckerUnitIdPoint : RepSpace ℚ (Quiver.Kronecker Unit) (fun _ ↦ ℚ) :=
  fun i j a ↦ match i, j, a with
    | .src, .tgt, () => LinearMap.id
    | .src, .src, e | .tgt, .src, e | .tgt, .tgt, e => isEmptyElim e

/-- **Positive Witness (Infinitesimally Rigid $A_2$ Point)**: on `TauCeti.Quiver.Kronecker Unit` at
dimension vector $(1, 1)$ over $\mathbb{Q}$, the orbit tangent map at `kroneckerUnitIdPoint` is
surjective ($q_{A_2}(1, 1) = 1 = \dim_{\mathbb{Q}} \mathrm{End}_{A_2}(M_x)$). -/
theorem surjective_orbitTangentMap_kroneckerUnitIdPoint :
    Function.Surjective kroneckerUnitIdPoint.orbitTangentMap := by
  intro y
  let c : ℚ := y Quiver.Kronecker.src Quiver.Kronecker.tgt () 1
  let ξ : GaugeLieAlgebra ℚ (fun _ : Quiver.Kronecker Unit ↦ ℚ) :=
    fun v ↦ match v with | .src => 0 | .tgt => c • LinearMap.id
  refine ⟨ξ, RepSpace.ext fun i j a ↦ ?_⟩
  match i, j, a with
  | .src, .tgt, () =>
    apply LinearMap.ext; intro q
    have hq : q = q • (1 : ℚ) := (mul_one q).symm
    have hy : y Quiver.Kronecker.src Quiver.Kronecker.tgt () q = q * c := by
      conv_lhs => rw [hq]
      rw [LinearMap.map_smul, smul_eq_mul]
    change c * q - 0 = y Quiver.Kronecker.src Quiver.Kronecker.tgt () q
    rw [hy]; ring
  | .src, .src, e | .tgt, .src, e | .tgt, .tgt, e => exact isEmptyElim e

/-- By `orbitTangentMap_surjective_iff_titsForm_eq_finrank_end`, the endomorphism algebra of
`kroneckerUnitIdPoint.toQuiverRep` has dimension $1$ over $\mathbb{Q}$. -/
theorem finrank_end_kroneckerUnitIdPoint :
    Module.finrank ℚ (End kroneckerUnitIdPoint.toQuiverRep) = 1 := by
  have h := kroneckerUnitIdPoint.orbitTangentMap_surjective_iff_titsForm_eq_finrank_end.mp
    surjective_orbitTangentMap_kroneckerUnitIdPoint
  have htits : titsForm (Quiver.Kronecker Unit) (fun _ ↦ (Module.finrank ℚ ℚ : ℤ)) = 1 := by
    simp only [Module.finrank_self, Nat.cast_one]; change titsForm (Quiver.Kronecker Unit) 1 = 1
    rw [Quiver.Kronecker.titsForm_one]; norm_num
  rw [htits] at h; omega

end RepSpace
end Witnesses
end TauCeti
