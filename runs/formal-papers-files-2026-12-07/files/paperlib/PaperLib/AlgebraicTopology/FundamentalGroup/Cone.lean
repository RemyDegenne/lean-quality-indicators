module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import Mathlib.Topology.Algebra.Algebra
import TauCeti.Topology.Homotopy.Quotient

/-!
# Topological Cones and Unconditional Contractibility

This module constructs the topological cone `TauCeti.TopCone X` of an arbitrary topological space
`X` with unconditional apex point `TopCone.apex X` (valid even when `X` is empty), establishes its
quotient universal property (`TopCone.lift`, `TopCone.hom_ext`, `TopCone.map`), and constructs an
explicit straight-line relative deformation retraction (`TopCone.contraction`) onto `{apex X}`,
proving unconditional contractibility and simple connectedness of `TopCone X`.

## Main declarations

- `TauCeti.TopCone`, `TauCeti.TopCone.apex`, `TauCeti.TopCone.mkCone`, `TauCeti.TopCone.incl`,
  `TauCeti.TopCone.instNontrivial`, `TauCeti.TopCone.lift`, `TauCeti.TopCone.hom_ext`,
  `TauCeti.TopCone.lift_unique`, `TauCeti.TopCone.map`
- `TauCeti.TopCone.contraction`, `TauCeti.TopCone.instContractibleSpace`,
  `TauCeti.TopCone.instSimplyConnectedSpace`,
  `TauCeti.TopCone.nontrivial_contractible_simplyConnected_bool`,
  `TauCeti.TopCone.subsingleton_empty`
-/

public section

noncomputable section

namespace TauCeti

open Set Topology unitInterval

universe u v w

/-! ### Part 1: Topological Cones -/

private def coneNormalize (X : Type u) (a : PUnit.{u + 1} ⊕ I × X) : PUnit.{u + 1} ⊕ I × X :=
  a.elim (fun _ ↦ .inl PUnit.unit) fun p ↦ if p.1 = 0 then .inl PUnit.unit else .inr p

/-- The underlying carrier of the topological cone $(I \times X) / (\{0\} \times X)$ on any type
`X : Type u`, with a canonical apex point `TopCone.apex X` even when `X` is empty; when
`[TopologicalSpace X]`, the quotient topology is supplied by `TopCone.instTopologicalSpace`. -/
def TopCone (X : Type u) : Type u :=
  Quotient (Setoid.ker (coneNormalize X))

namespace TopCone

section PointedCarrier

variable (X : Type u)

/-- The apex of the topological cone `TopCone X`. -/
def apex : TopCone X := Quotient.mk _ (.inl PUnit.unit)

/-- `TopCone X` is pointed by its apex `TopCone.apex X`. -/
instance instInhabited : Inhabited (TopCone X) := ⟨apex X⟩

end PointedCarrier

section ExplicitCarrier

variable (X : Type u) [TopologicalSpace X]

/-- Quotient topology on `TopCone X`. -/
@[no_expose] instance instTopologicalSpace : TopologicalSpace (TopCone X) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker (coneNormalize X))))

/-- The canonical quotient map `I × X → TopCone X` sending `(0, x)` to `apex X`. -/
def mkCone : C(I × X, TopCone X) :=
  ⟨fun p ↦ Quotient.mk _ (.inr p), continuous_quot_mk.comp continuous_inr⟩

/-- The base inclusion `X → TopCone X` sending `x` to `mkCone X (1, x)`. -/
def incl : C(X, TopCone X) := (mkCone X).comp ⟨fun x ↦ (1, x), by fun_prop⟩

/-- Definitional expansion of the base inclusion `TopCone.incl X`. -/
lemma incl_def : incl X = (mkCone X).comp ⟨fun x ↦ (1, x), by fun_prop⟩ := (rfl)

end ExplicitCarrier

section Basic

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- Pointwise formula for the base inclusion `TopCone.incl X` at `x : X`. -/
@[grind =] lemma incl_apply (x : X) : incl X x = mkCone X (1, x) := (rfl)

/-- Every point `(0, x)` at height `0` collapses to the apex `TopCone.apex X`. -/
@[simp, grind =] lemma mkCone_zero (x : X) : TopCone.mkCone X (0, x) = TopCone.apex X :=
  (Quotient.eq (r := Setoid.ker (coneNormalize X))).2 (by simp [coneNormalize])

/-- A cone point `TopCone.mkCone X (s, x)` equals the apex `TopCone.apex X` iff `s = 0`. -/
@[simp, grind =] lemma mkCone_eq_apex_iff {s : I} {x : X} : mkCone X (s, x) = apex X ↔ s = 0 :=
  (Quotient.eq (r := Setoid.ker (coneNormalize X))).trans <| by
    simp only [Setoid.ker_def, coneNormalize, Sum.elim_inr, Sum.elim_inl]
    split_ifs with hs <;> simp [hs]

/-- The apex `TopCone.apex X` equals `TopCone.mkCone X (s, x)` iff `s = 0`. -/
@[simp, grind =] lemma apex_eq_mkCone_iff {s : I} {x : X} : apex X = mkCone X (s, x) ↔ s = 0 := by
  rw [eq_comm, mkCone_eq_apex_iff]

/-- Two cone points `TopCone.mkCone X (s, x)` and `TopCone.mkCone X (t, y)` coincide iff both lie
at height `0` or `(s, x) = (t, y)`. -/
@[grind =] lemma mkCone_eq_mkCone_iff {s t : I} {x y : X} :
    mkCone X (s, x) = mkCone X (t, y) ↔ (s = 0 ∧ t = 0) ∨ (s = t ∧ x = y) :=
  (Quotient.eq (r := Setoid.ker (coneNormalize X))).trans <| by
    simp only [Setoid.ker_def, coneNormalize, Sum.elim_inr]
    split_ifs with hs ht ht <;> simp_all [Prod.ext_iff, eq_comm]

/-- Two base points `TopCone.incl X x` and `TopCone.incl X y` coincide iff `x = y`. -/
@[simp, grind =] lemma incl_inj {x y : X} : incl X x = incl X y ↔ x = y := by
  rw [incl_apply, incl_apply, mkCone_eq_mkCone_iff]; simp [one_ne_zero]

/-- The base inclusion `TopCone.incl X : X → TopCone X` is injective. -/
lemma incl_injective : Function.Injective (incl X) := fun _ _ h ↦ incl_inj.1 h

/-- No point in the image of the base inclusion `TopCone.incl X` equals `TopCone.apex X`. -/
@[simp] lemma incl_ne_apex (x : X) : incl X x ≠ apex X := by
  rw [incl_apply, ne_eq, mkCone_eq_apex_iff]; exact one_ne_zero

/-- The apex `TopCone.apex X` is distinct from every base point `TopCone.incl X x`. -/
@[simp] lemma apex_ne_incl {x : X} : apex X ≠ incl X x := (incl_ne_apex x).symm

/-- For any nonempty topological space `X`, `TopCone X` is nontrivial because every base point
`TopCone.incl X x` is distinct from `TopCone.apex X`. -/
instance instNontrivial [Nonempty X] : Nontrivial (TopCone X) :=
  let ⟨x⟩ := ‹Nonempty X›
  ⟨⟨incl X x, apex X, incl_ne_apex x⟩⟩

/-- Induction principle for `TopCone X`: every point is either `apex X` or `mkCone X q`. -/
@[elab_as_elim]
lemma ind {p : TopCone X → Prop} (hapex : p (apex X)) (hcone : ∀ q : I × X, p (mkCone X q))
    (z : TopCone X) : p z := by
  induction z using Quotient.ind with
  | _ a => cases a with
    | inl _ => exact hapex
    | inr q => exact hcone q

/-- `TopCone X` is the topological quotient of `PUnit ⊕ I × X` by `Sum.elim (const apex) mkCone`. -/
theorem isQuotientMap_sumElim :
    IsQuotientMap (Sum.elim (fun _ : PUnit.{u + 1} ↦ apex X) (⇑(mkCone X))) := by
  have h : (Sum.elim (fun _ : PUnit.{u + 1} ↦ apex X) (⇑(mkCone X))) =
      Quotient.mk (Setoid.ker (coneNormalize X)) := by funext a; cases a <;> rfl
  exact h ▸ isQuotientMap_quot_mk

/-- A subset of `TopCone X` is open if and only if its preimage under `mkCone X` is open. -/
theorem isOpen_iff {S : Set (TopCone X)} : IsOpen S ↔ IsOpen (mkCone X ⁻¹' S) := by
  rw [← isQuotientMap_sumElim.isOpen_preimage, isOpen_sum_iff]
  exact and_iff_right (isOpen_discrete _)

section Lift

variable {W : Type w} [TopologicalSpace W]

private lemma sumElim_coneNormalize {w₀ : W} {g : C(I × X, W)}
    (hg : ∀ x : X, g (0, x) = w₀) (a : PUnit.{u + 1} ⊕ I × X) :
    Sum.elim (fun _ : PUnit.{u + 1} ↦ w₀) (⇑g) (coneNormalize X a) =
      Sum.elim (fun _ : PUnit.{u + 1} ↦ w₀) (⇑g) a := by
  rcases a with _ | p; · rfl
  simp only [coneNormalize, Sum.elim_inr]; split_ifs with hp
  · rw [Sum.elim_inl, ← hg p.2, ← hp]
  · rfl

/-- Universal property of `TopCone X`: a point `w₀ : W` and a continuous map `g : C(I × X, W)`
sending `{0} × X` to `w₀` descend to a continuous map `C(TopCone X, W)`. -/
def lift (w₀ : W) (g : C(I × X, W)) (hg : ∀ x : X, g (0, x) = w₀) : C(TopCone X, W) :=
  ⟨Quotient.lift (Sum.elim (fun _ : PUnit.{u + 1} ↦ w₀) (⇑g)) fun a b hab ↦ by
      rw [← sumElim_coneNormalize hg a, ← sumElim_coneNormalize hg b, hab],
    Continuous.quotient_lift (continuous_const.sumElim g.continuous) _⟩

/-- Evaluating `TopCone.lift` at the apex `TopCone.apex X` returns `w₀`. -/
@[simp, grind =] lemma lift_apex (w₀ : W) (g : C(I × X, W)) (hg : ∀ x : X, g (0, x) = w₀) :
    lift w₀ g hg (apex X) = w₀ := (rfl)

/-- Evaluating `TopCone.lift` at `TopCone.mkCone X p` returns `g p`. -/
@[simp, grind =] lemma lift_mkCone (w₀ : W) (g : C(I × X, W)) (hg : ∀ x : X, g (0, x) = w₀)
    (p : I × X) : lift w₀ g hg (mkCone X p) = g p := (rfl)

/-- Evaluating `TopCone.lift` at a base point `TopCone.incl X x` returns `g (1, x)`. -/
@[simp, grind =] lemma lift_incl (w₀ : W) (g : C(I × X, W)) (hg : ∀ x : X, g (0, x) = w₀) (x : X) :
    lift w₀ g hg (incl X x) = g (1, x) := (rfl)

/-- Extensionality for continuous maps out of `TopCone X`. -/
@[ext] theorem hom_ext {F G : C(TopCone X, W)} (hapex : F (apex X) = G (apex X))
    (hcone : ∀ p : I × X, F (mkCone X p) = G (mkCone X p)) : F = G :=
  ContinuousMap.ext fun z ↦ ind hapex hcone z

/-- Uniqueness of the universal cone lift `TopCone.lift`. -/
theorem lift_unique {w₀ : W} {g : C(I × X, W)} (hg : ∀ x : X, g (0, x) = w₀)
    {F : C(TopCone X, W)} (hapex : F (apex X) = w₀)
    (hcone : ∀ p : I × X, F (mkCone X p) = g p) : F = lift w₀ g hg :=
  hom_ext (hapex.trans (lift_apex w₀ g hg).symm)
    fun p ↦ (hcone p).trans (lift_mkCone w₀ g hg p).symm

end Lift

/-- Continuity criterion for maps out of `Z × TopCone X` when `Z` is locally compact. -/
theorem continuous_prod_iff {Z W : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]
    [TopologicalSpace W] {g : Z × TopCone X → W} :
    Continuous g ↔
      (Continuous fun z : Z ↦ g (z, apex X)) ∧
        Continuous fun q : Z × (I × X) ↦ g (q.1, mkCone X q.2) := by
  refine ⟨fun hg ↦ ⟨hg.comp (by fun_prop), hg.comp (by fun_prop)⟩,
    fun ⟨hapex, hcone⟩ ↦ isQuotientMap_sumElim.continuous_lift_prod_right ?_⟩
  rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
  exact ⟨hapex.comp continuous_fst, hcone⟩

/-- Functoriality of `TopCone`: a continuous map `f : C(X, Y)` induces `C(TopCone X, TopCone Y)`. -/
def map (f : C(X, Y)) : C(TopCone X, TopCone Y) :=
  lift (apex Y) ((mkCone Y).comp (ContinuousMap.prodMap (.id I) f)) fun x ↦ mkCone_zero (f x)

/-- Definitional expansion of `TopCone.map f`. -/
lemma map_def (f : C(X, Y)) :
    map f = lift (apex Y) ((mkCone Y).comp (ContinuousMap.prodMap (.id I) f))
      (fun x ↦ mkCone_zero (f x)) := (rfl)

/-- The functorial cone map `TopCone.map f` sends `TopCone.apex X` to `TopCone.apex Y`. -/
@[simp, grind =] lemma map_apex (f : C(X, Y)) : map f (apex X) = apex Y := (rfl)

/-- Action of `TopCone.map f` on a cone point `TopCone.mkCone X (s, x)`. -/
@[simp, grind =] lemma map_mkCone (f : C(X, Y)) (s : I) (x : X) :
    map f (mkCone X (s, x)) = mkCone Y (s, f x) := (rfl)

/-- The functorial cone map `TopCone.map f` intertwines the base inclusions `TopCone.incl`. -/
@[simp, grind =] lemma map_incl (f : C(X, Y)) (x : X) : map f (incl X x) = incl Y (f x) := (rfl)

/-- `TopCone.map` preserves the identity continuous map. -/
@[simp, grind =] lemma map_id : map (ContinuousMap.id X) = ContinuousMap.id (TopCone X) := by
  ext <;> rfl

/-- `TopCone.map` preserves composition of continuous maps. -/
@[simp, grind =] lemma map_comp {Z : Type w} [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    TopCone.map (g.comp f) = (TopCone.map g).comp (TopCone.map f) := by ext <;> rfl

end Basic

section Contractible

variable (X : Type u) [TopologicalSpace X]

/-- Explicit straight-line deformation retraction of `TopCone X` onto `{apex X}` sending
`(t, mkCone X (s, x))` to `mkCone X ((1 - t) * s, x)`. -/
def contraction :
    (ContinuousMap.id (TopCone X)).HomotopyRel (ContinuousMap.const (TopCone X) (apex X))
      {apex X} where
  toFun q :=
    lift (apex X) ((mkCone X).comp ⟨fun p ↦ (symm q.1 * p.1, p.2), by fun_prop⟩)
      (fun _ ↦ by simp) q.2
  continuous_toFun := continuous_prod_iff.mpr ⟨continuous_const,
    (mkCone X).continuous.comp
      (((continuous_symm.comp continuous_fst).mul
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))⟩
  map_zero_left z := ind rfl (fun p ↦ by change mkCone X (symm 0 * p.1, p.2) = mkCone X p; simp) z
  map_one_left z := ind rfl (fun p ↦ by change mkCone X (symm 1 * p.1, p.2) = apex X; simp) z
  prop' _ _ hz := by rcases Set.mem_singleton_iff.mp hz with rfl; rfl

/-- Definitional formula for the cone contraction homotopy `TopCone.contraction X`. -/
lemma contraction_def :
    (contraction X : I × TopCone X → TopCone X) =
      fun q : I × TopCone X ↦
        lift (apex X) ((mkCone X).comp ⟨fun p ↦ (symm q.1 * p.1, p.2), by fun_prop⟩)
          (fun _ ↦ by simp) q.2 := (rfl)

/-- For every topological space `X` (including `X = Empty`), `TopCone X` is contractible. -/
instance instContractibleSpace : ContractibleSpace (TopCone X) :=
  (contractible_iff_id_nullhomotopic (TopCone X)).mpr ⟨apex X, ⟨(contraction X).toHomotopy⟩⟩

/-- For every topological space `X`, `TopCone X` is simply connected. -/
scoped instance instSimplyConnectedSpace : SimplyConnectedSpace (TopCone X) :=
  SimplyConnectedSpace.ofContractible (TopCone X)

end Contractible

section ContractionSimp

variable {X : Type u} [TopologicalSpace X]

/-- Pointwise evaluation formula for `TopCone.contraction X` at `(t, z)`. -/
lemma contraction_apply (t : I) (z : TopCone X) :
    contraction X (t, z) =
      lift (apex X) ((mkCone X).comp ⟨fun p ↦ (symm t * p.1, p.2), by fun_prop⟩)
        (fun _ ↦ by simp) z := (rfl)

/-- The cone contraction `TopCone.contraction X` fixes the apex `TopCone.apex X` at all times. -/
@[simp, grind =] lemma contraction_apex (t : I) : contraction X (t, apex X) = apex X := (rfl)

/-- Action of `TopCone.contraction X` at time `t` on `TopCone.mkCone X (s, x)`. -/
@[simp, grind =] lemma contraction_mkCone (t s : I) (x : X) :
    contraction X (t, mkCone X (s, x)) = mkCone X (symm t * s, x) := (rfl)

/-- Action of `TopCone.contraction X` at time `t` on a base point `TopCone.incl X x`. -/
@[simp, grind =] lemma contraction_incl (t : I) (x : X) :
    contraction X (t, incl X x) = mkCone X (symm t, x) := by
  change mkCone X (symm t * 1, x) = mkCone X (symm t, x)
  rw [mul_one]

end ContractionSimp

section Witnesses

/-- Positive `[Nontrivial]` witness: the cone over the discrete two-point space `Bool` is
nontrivial, contractible, and simply connected. -/
theorem nontrivial_contractible_simplyConnected_bool :
    Nontrivial (TopCone Bool) ∧ ContractibleSpace (TopCone Bool) ∧
      SimplyConnectedSpace (TopCone Bool) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Empty-base contrast witness: the cone over `Empty` collapses to its single apex point and is
therefore a `Subsingleton`. -/
theorem subsingleton_empty : Subsingleton (TopCone Empty) :=
  ⟨fun a b ↦ ind (ind rfl (fun ⟨_, x⟩ ↦ x.elim) b) (fun ⟨_, x⟩ ↦ x.elim) a⟩

end Witnesses

end TopCone

end TauCeti

end
