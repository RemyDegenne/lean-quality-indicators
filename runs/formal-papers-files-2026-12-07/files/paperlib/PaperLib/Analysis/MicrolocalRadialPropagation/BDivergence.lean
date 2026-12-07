module

public import PaperLib.Analysis.MicrolocalRadialPropagation.CollarMetric
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence

/-!
# $\mathrm{b}$-Inner Products, Interior Divergence Theorem, and $\mathrm{b}$-Divergence

Develops $\mathrm{b}$-integration, the interior divergence theorem on manifolds with boundary, and
formal adjoints of smooth $\mathrm{b}$-vector fields with respect to the $\mathrm{b}$-density
$dV / \rho$:

1. **Interior density, division by $\rho$, and $\mathrm{b}$-inner products**: unique factorization
   `divRho : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ`, the $\mathrm{b}$-volume
   integral `bInt` and positive-definite Hermitian inner product `bInner` on
   $\dot{C}^\infty(X; \mathbb{C})$, and the boundary inner product `bdryInner` on
   $C^\infty(\partial X; \mathbb{C})$.
2. **Interior divergence theorem**: `integral_divergence_eq_zero_of_tsupport_subset_interior` and
   `integral_mul_divergence_of_tsupport_subset_interior` for smooth vector fields supported in
   the interior $\{x \in X \mid 0 < \rho(x)\}$.
3. **$\mathrm{b}$-divergence and formal adjoints**: smooth normal coefficient `bCoeff`,
   $\mathrm{b}$-divergence `bDiv = div - bCoeff`, integration by parts for real and complex
   $\mathrm{b}$-vector fields, and the explicit formal adjoint `bVectorFieldFormalAdjoint` with
   respect to `bInner`.

## Main declarations

- `Microlocal.divRho`, `Microlocal.bInt`, `Microlocal.bInner`, `Microlocal.bdryInt`,
  `Microlocal.bdryInner`.
- `Microlocal.integral_divergence_eq_zero_of_tsupport_subset_interior`,
  `Microlocal.integral_mul_divergence_of_tsupport_subset_interior`.
- `Microlocal.bCoeff`, `Microlocal.bDiv`, `Microlocal.bInt_realBVectorField`,
  `Microlocal.conjBVectorField`, `Microlocal.complexBDiv`, `Microlocal.bVectorFieldFormalAdjoint`,
  `Microlocal.bInner_bVectorField_eq`.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: $\mathrm{b}$-density
  integration by parts and formal-adjoint identities for `Microlocal.melrose_bCalculus_exists`.
-/

public section

noncomputable section

open Bundle FiberBundle MeasureTheory Riemannian.Tensor Set Topology Filter
open scoped ContDiff InnerProductSpace Manifold TauCeti

namespace Microlocal

universe u

/-! ### Section 1: Interior Density, Division by $\rho$, and $\mathrm{b}$-Inner Products -/

section BInnerProduct

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Two continuous maps into a Hausdorff space agreeing on `{x | 0 < ρ x}` are equal everywhere. -/
theorem eq_of_eq_on_interior_general [IsManifold (𝓡∂ (n + 1)) ∞ X]
    {E : Type*} [TopologicalSpace E] [T2Space E]
    (hρ : IsSmoothBoundaryDefFun ρ) {f g : X → E} (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x : X, 0 < ρ x → f x = g x) : ∀ x : X, f x = g x := by
  let _ : MeasurableSpace (Euc n) := borel _
  have _ : BorelSpace (Euc n) := ⟨rfl⟩
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hdense : Dense ((𝓡∂ (n + 1)).boundary X)ᶜ :=
    (TauCeti.isNullSet_boundary (I := 𝓡∂ (n + 1)) (M := X)).dense_compl
  have hfun : f = g := hf.ext_on hdense hg fun x hx ↦ heq x <|
    (hρ.pos_iff_isInteriorPoint x).mpr
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx)
  exact congrFun hfun

/-- Cancellation of multiplication by `ρ` on real smooth functions. -/
theorem eq_of_rho_mul_eq_real [IsManifold (𝓡∂ (n + 1)) ∞ X] (hρ : IsSmoothBoundaryDefFun ρ)
    {f g : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (h : ρ * f = ρ * g) : f = g := by
  ext x
  refine eq_of_eq_on_interior_general hρ f.contMDiff.continuous g.contMDiff.continuous
    (fun y hy ↦ ?_) x
  have hy_eq : ρ y * f y = ρ y * g y := congrArg (fun k : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ ↦ k y) h
  exact mul_left_cancel₀ hy.ne' hy_eq

/-- Cancellation of multiplication by `ofReal ρ` on complex smooth functions. -/
theorem eq_of_rho_mul_eq [IsManifold (𝓡∂ (n + 1)) ∞ X] (hρ : IsSmoothBoundaryDefFun ρ)
    {f g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (h : ContMDiffMap.ofReal ρ * f = ContMDiffMap.ofReal ρ * g) : f = g := by
  ext x
  refine eq_of_eq_on_interior_general hρ f.contMDiff.continuous g.contMDiff.continuous
    (fun y hy ↦ ?_) x
  have hy_eq := congrArg (fun k : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ k y) h
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.ofReal_apply] at hy_eq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hy.ne') hy_eq

/-- Pointwise complex conjugation preserves `vanishingToInfiniteOrder ρ`. -/
@[expose] def conjOnVanishing (u : vanishingToInfiniteOrder ρ) : vanishingToInfiniteOrder ρ :=
  ⟨ContMDiffMap.conj u.1, fun k ↦ by
    rcases u.2 k with ⟨v, hv⟩
    refine ⟨ContMDiffMap.conj v, ?_⟩
    rw [hv, map_mul, map_pow, ContMDiffMap.conj_ofReal]⟩

@[simp]
lemma conjOnVanishing_coe (u : vanishingToInfiniteOrder ρ) :
    (conjOnVanishing u).1 = ContMDiffMap.conj u.1 := rfl

/-- Product of two functions in `vanishingToInfiniteOrder ρ`. -/
@[expose] def mulVanishing (u v : vanishingToInfiniteOrder ρ) : vanishingToInfiniteOrder ρ :=
  ⟨u.1 * v.1, fun k ↦ by
    rcases u.2 k with ⟨w, hw⟩
    exact ⟨w * v.1, by rw [hw]; ring⟩⟩

@[simp]
lemma mulVanishing_coe (u v : vanishingToInfiniteOrder ρ) :
    (mulVanishing u v).1 = u.1 * v.1 := rfl

/-- Compactness of `∂X` inside a compact manifold with boundary `(X, ρ)`. -/
lemma compactSpace_boundary [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ) :
    CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := by
  have hclosed : IsClosed ((𝓡∂ (n + 1)).boundary X) := by
    have heq : (𝓡∂ (n + 1)).boundary X = ρ ⁻¹' {0} := by
      ext x; exact (hρ.eq_zero_iff x).symm
    rw [heq]
    exact isClosed_singleton.preimage ρ.contMDiff.continuous
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

section DivRho

variable [IsManifold (𝓡∂ (n + 1)) ∞ X]

private lemma divRho_exists (hρ : IsSmoothBoundaryDefFun ρ) (u : vanishingToInfiniteOrder ρ) :
    ∃ v : vanishingToInfiniteOrder ρ, ContMDiffMap.ofReal ρ * v.1 = u.1 := by
  rcases u.2 1 with ⟨v₀, hv₀⟩
  rw [pow_one] at hv₀
  refine ⟨⟨v₀, fun k ↦ ?_⟩, hv₀.symm⟩
  rcases u.2 (k + 1) with ⟨w, hw⟩
  refine ⟨w, eq_of_rho_mul_eq hρ ?_⟩
  rw [← hv₀, hw, pow_succ', mul_assoc]

/-- Division by `ρ` on `vanishingToInfiniteOrder ρ`, sending `u = ρ · v` to `v`. -/
def divRho (hρ : IsSmoothBoundaryDefFun ρ) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ where
  toFun u := (divRho_exists hρ u).choose
  map_add' u₁ u₂ := by
    apply Subtype.ext
    apply eq_of_rho_mul_eq hρ
    calc ContMDiffMap.ofReal ρ * (divRho_exists hρ (u₁ + u₂)).choose.1
        = (u₁ + u₂).1 := (divRho_exists hρ (u₁ + u₂)).choose_spec
      _ = u₁.1 + u₂.1 := rfl
      _ = ContMDiffMap.ofReal ρ * (divRho_exists hρ u₁).choose.1 +
            ContMDiffMap.ofReal ρ * (divRho_exists hρ u₂).choose.1 := by
          rw [(divRho_exists hρ u₁).choose_spec, (divRho_exists hρ u₂).choose_spec]
      _ = ContMDiffMap.ofReal ρ *
            ((divRho_exists hρ u₁).choose + (divRho_exists hρ u₂).choose).1 :=
          (mul_add _ _ _).symm
  map_smul' c u := by
    apply Subtype.ext
    apply eq_of_rho_mul_eq hρ
    have hcu := (divRho_exists hρ (c • u)).choose_spec
    have hu := (divRho_exists hρ u).choose_spec
    simpa only [RingHom.id_apply, Submodule.coe_smul_of_tower, mul_smul_comm] using
      hcu.trans (congrArg (c • ·) hu.symm)

@[simp]
lemma mul_divRho (hρ : IsSmoothBoundaryDefFun ρ) (u : vanishingToInfiniteOrder ρ) :
    ContMDiffMap.ofReal ρ * (divRho hρ u).1 = u.1 :=
  (divRho_exists hρ u).choose_spec

@[simp]
lemma divRho_mul_rho (hρ : IsSmoothBoundaryDefFun ρ) (u : vanishingToInfiniteOrder ρ) :
    divRho hρ (mulOnVanishing ρ (ContMDiffMap.ofReal ρ) u) = u := by
  apply Subtype.ext
  apply eq_of_rho_mul_eq hρ
  exact mul_divRho hρ _

@[simp]
lemma divRho_mulOnVanishing (hρ : IsSmoothBoundaryDefFun ρ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (u : vanishingToInfiniteOrder ρ) :
    (divRho hρ (mulOnVanishing ρ f u)).1 = f * (divRho hρ u).1 := by
  apply eq_of_rho_mul_eq hρ
  rw [mul_divRho hρ, mulOnVanishing_apply, ← mul_left_comm, mul_divRho hρ]

lemma divRho_conj (hρ : IsSmoothBoundaryDefFun ρ) (u : vanishingToInfiniteOrder ρ) :
    (divRho hρ (conjOnVanishing u)).1 = ContMDiffMap.conj (divRho hρ u).1 := by
  apply eq_of_rho_mul_eq hρ
  rw [mul_divRho hρ, conjOnVanishing_coe, ← ContMDiffMap.conj_ofReal ρ, ← map_mul, mul_divRho hρ]

lemma divRho_eq_div_of_pos (hρ : IsSmoothBoundaryDefFun ρ) (u : vanishingToInfiniteOrder ρ)
    {x : X} (hx : 0 < ρ x) : (divRho hρ u).1 x = u.1 x / (ρ x : ℂ) := by
  have h := congrArg (fun k : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ k x) (mul_divRho hρ u)
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.ofReal_apply] at h
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hx.ne'), mul_comm]
  exact h

section XMeasure

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The $\mathrm{b}$-integral $\int_X u \, dV / \rho$ on $\dot{C}^\infty(X; \mathbb{C})$. -/
@[expose] def bInt (hρ : IsSmoothBoundaryDefFun ρ) (u : vanishingToInfiniteOrder ρ) : ℂ :=
  ∫ x, (divRho hρ u).1 x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X

lemma bInt_def (hρ : IsSmoothBoundaryDefFun ρ) (u : vanishingToInfiniteOrder ρ) :
    bInt hρ u = ∫ x, (divRho hρ u).1 x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X := rfl

lemma bInt_add [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ)
    (u v : vanishingToInfiniteOrder ρ) : bInt hρ (u + v) = bInt hρ u + bInt hρ v := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsLocallyFiniteMeasure (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡∂ (n + 1))
  have hu : Integrable (fun x ↦ (divRho hρ u).1 x) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X) :=
    (divRho hρ u).1.contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv : Integrable (fun x ↦ (divRho hρ v).1 x) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X) :=
    (divRho hρ v).1.contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [bInt, map_add, Submodule.coe_add, ContMDiffMap.coe_add, Pi.add_apply]
  exact integral_add hu hv

lemma bInt_smul (hρ : IsSmoothBoundaryDefFun ρ) (c : ℂ) (u : vanishingToInfiniteOrder ρ) :
    bInt hρ (c • u) = c * bInt hρ u := by
  simp only [bInt, map_smul, Submodule.coe_smul_of_tower, ContMDiffMap.complex_smul_apply]
  exact integral_const_mul c _

lemma bInt_conj (hρ : IsSmoothBoundaryDefFun ρ) (u : vanishingToInfiniteOrder ρ) :
    bInt hρ (conjOnVanishing u) = starRingEnd ℂ (bInt hρ u) := by
  simp only [bInt, divRho_conj, ContMDiffMap.conj_apply]
  exact integral_conj

/-- Positive-definite Hermitian $\mathrm{b}$-inner product $\int_X \overline{u}\, v\, dV / \rho$
on $\dot{C}^\infty(X; \mathbb{C})$, conjugate-linear in the first slot and linear in the second. -/
@[expose] def bInner (hρ : IsSmoothBoundaryDefFun ρ) (u v : vanishingToInfiniteOrder ρ) : ℂ :=
  bInt hρ (mulVanishing (conjOnVanishing u) v)

lemma bInner_def (hρ : IsSmoothBoundaryDefFun ρ) (u v : vanishingToInfiniteOrder ρ) :
    bInner hρ u v = bInt hρ (mulVanishing (conjOnVanishing u) v) := rfl

lemma bInner_add_left [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ)
    (u₁ u₂ v : vanishingToInfiniteOrder ρ) :
    bInner hρ (u₁ + u₂) v = bInner hρ u₁ v + bInner hρ u₂ v := by
  have h : mulVanishing (conjOnVanishing (u₁ + u₂)) v =
      mulVanishing (conjOnVanishing u₁) v + mulVanishing (conjOnVanishing u₂) v := by
    apply Subtype.ext; ext x; simp [add_mul]
  rw [bInner, h, bInt_add]
  rfl

lemma bInner_add_right [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ)
    (u v₁ v₂ : vanishingToInfiniteOrder ρ) :
    bInner hρ u (v₁ + v₂) = bInner hρ u v₁ + bInner hρ u v₂ := by
  have h : mulVanishing (conjOnVanishing u) (v₁ + v₂) =
      mulVanishing (conjOnVanishing u) v₁ + mulVanishing (conjOnVanishing u) v₂ := by
    apply Subtype.ext; ext x; simp [mul_add]
  rw [bInner, h, bInt_add]
  rfl

lemma bInner_smul_left (hρ : IsSmoothBoundaryDefFun ρ) (c : ℂ)
    (u v : vanishingToInfiniteOrder ρ) :
    bInner hρ (c • u) v = starRingEnd ℂ c * bInner hρ u v := by
  have h : mulVanishing (conjOnVanishing (c • u)) v =
      (starRingEnd ℂ c) • mulVanishing (conjOnVanishing u) v := by
    apply Subtype.ext; ext x
    simp only [mulVanishing_coe, conjOnVanishing_coe, Submodule.coe_smul_of_tower,
      ContMDiffMap.coe_mul, ContMDiffMap.conj_apply, ContMDiffMap.complex_smul_apply,
      Pi.mul_apply, star_mul', mul_assoc, Complex.star_def]
  rw [bInner, h, bInt_smul]
  rfl

lemma bInner_smul_right (hρ : IsSmoothBoundaryDefFun ρ) (c : ℂ)
    (u v : vanishingToInfiniteOrder ρ) :
    bInner hρ u (c • v) = c * bInner hρ u v := by
  have h : mulVanishing (conjOnVanishing u) (c • v) =
      c • mulVanishing (conjOnVanishing u) v := by
    apply Subtype.ext; ext x
    simp only [mulVanishing_coe, conjOnVanishing_coe, Submodule.coe_smul_of_tower,
      ContMDiffMap.coe_mul, ContMDiffMap.conj_apply, ContMDiffMap.complex_smul_apply,
      Pi.mul_apply]
    ring
  rw [bInner, h, bInt_smul]
  rfl

lemma bInner_conj_symm (hρ : IsSmoothBoundaryDefFun ρ) (u v : vanishingToInfiniteOrder ρ) :
    starRingEnd ℂ (bInner hρ u v) = bInner hρ v u := by
  rw [bInner, ← bInt_conj]
  congr 1
  apply Subtype.ext; ext x
  simp only [conjOnVanishing_coe, mulVanishing_coe, ContMDiffMap.conj_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply, star_mul', star_star, mul_comm]

lemma bInner_mulOnVanishing_right (hρ : IsSmoothBoundaryDefFun ρ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (u v : vanishingToInfiniteOrder ρ) :
    bInner hρ u (mulOnVanishing ρ f v) =
      bInner hρ (mulOnVanishing ρ (ContMDiffMap.conj f) u) v := by
  simp only [bInner]
  congr 1
  apply Subtype.ext; ext x
  simp only [mulVanishing_coe, conjOnVanishing_coe, mulOnVanishing_apply, ContMDiffMap.coe_mul,
    ContMDiffMap.conj_apply, Pi.mul_apply, star_mul', star_star]
  ring

/-- Nondegeneracy of `bInner`: if `bInner hρ u u = 0`, then `u = 0`. -/
theorem eq_zero_of_bInner_self_eq_zero [CompactSpace X] [T2Space X]
    (hρ : IsSmoothBoundaryDefFun ρ) {u : vanishingToInfiniteOrder ρ}
    (hu : bInner hρ u u = 0) : u = 0 := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsLocallyFiniteMeasure (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡∂ (n + 1))
  let v := divRho hρ u
  have hdiv : (divRho hρ (mulVanishing (conjOnVanishing u) u)).1 =
      ContMDiffMap.ofReal ρ * (ContMDiffMap.conj v.1 * v.1) := by
    apply eq_of_rho_mul_eq hρ
    rw [mul_divRho hρ, mulVanishing_coe, conjOnVanishing_coe]
    have huv : ContMDiffMap.ofReal ρ * v.1 = u.1 := mul_divRho hρ u
    have hconj : ContMDiffMap.ofReal ρ * ContMDiffMap.conj v.1 = ContMDiffMap.conj u.1 := by
      rw [← huv, map_mul, ContMDiffMap.conj_ofReal]
    rw [← hconj, ← huv]
    ring
  let g : X → ℝ := fun x ↦ ρ x * ‖v.1 x‖ ^ 2
  have hg_cont : Continuous g :=
    ρ.contMDiff.continuous.mul (v.1.contMDiff.continuous.norm.pow 2)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ mul_nonneg (hρ.nonneg x) (sq_nonneg _)
  have hg_int : Integrable g (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre_eq : ∀ x, ((divRho hρ (mulVanishing (conjOnVanishing u) u)).1 x).re = g x := fun x ↦ by
    rw [hdiv]
    simp only [ContMDiffMap.coe_mul, ContMDiffMap.ofReal_apply, ContMDiffMap.conj_apply,
      Pi.mul_apply]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hint0 : ∫ x, g x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X = 0 := by
    have h1 : (bInner hρ u u).re = 0 := by rw [hu, Complex.zero_re]
    rw [bInner, bInt] at h1
    have hcr := Complex.reCLM.integral_comp_comm
      ((divRho hρ (mulVanishing (conjOnVanishing u) u)).1.contMDiff.continuous
        |>.integrable_of_hasCompactSupport (μ := TauCeti.riemannianVolume (𝓡∂ (n + 1)) X)
          (HasCompactSupport.of_compactSpace _))
    simp only [Complex.reCLM_apply] at hcr
    rw [← h1, ← hcr]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (hre_eq x).symm)
  have hv_zero : ∀ x : X, 0 < ρ x → v.1 x = 0 := fun x hx ↦ by
    by_contra hne
    have hpos : 0 < g x := mul_pos hx (sq_pos_of_pos (norm_pos_iff.mpr hne))
    have hlpos := TauCeti.lintegral_riemannianVolume_pos (I := 𝓡∂ (n + 1)) hg_cont ⟨x, hpos⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg), hint0,
      ENNReal.ofReal_zero] at hlpos
    exact lt_irrefl 0 hlpos
  have hv_all : v.1 = 0 := by
    ext x
    exact eq_of_eq_on_interior_general hρ v.1.contMDiff.continuous continuous_const hv_zero x
  apply Subtype.ext
  rw [← mul_divRho hρ u]
  change ContMDiffMap.ofReal ρ * v.1 = 0
  rw [hv_all, mul_zero]

end XMeasure

end DivRho

section BdryMeasure

variable [SecondCountableTopology X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [MeasurableSpace ↥((𝓡∂ (n + 1)).boundary X)] [BorelSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]

/-- Boundary integral $\int_{\partial X} g \, dV_{\partial X}$ on
$C^\infty(\partial X; \mathbb{C})$. -/
@[expose] def bdryInt (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) : ℂ :=
  ∫ y, g y ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X)

lemma bdryInt_def (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    bdryInt g = ∫ y, g y ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X) := rfl

/-- Positive-definite Hermitian inner product $\int_{\partial X} \overline{g}\, h\, dV_{\partial X}$
on $C^\infty(\partial X; \mathbb{C})$. -/
@[expose] def bdryInner (g h : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) : ℂ :=
  bdryInt (ContMDiffMap.conj g * h)

lemma bdryInner_eq_bdryInt (g h : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    bdryInner g h = bdryInt (ContMDiffMap.conj g * h) := rfl

lemma bdryInner_def (g h : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    bdryInner g h =
      ∫ y, star (g y) * h y ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X) := by
  simp only [bdryInner, bdryInt, ContMDiffMap.coe_mul, ContMDiffMap.conj_apply, Pi.mul_apply]

private lemma integrable_continuous_bdry [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ)
    {E : Type*} [NormedAddCommGroup E]
    {f : ↥((𝓡∂ (n + 1)).boundary X) → E} (hf : Continuous f) :
    Integrable f (TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X)) := by
  let _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsLocallyFiniteMeasure (TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X)) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡 n)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma bdryInner_add_left [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ)
    (g₁ g₂ h : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    bdryInner (g₁ + g₂) h = bdryInner g₁ h + bdryInner g₂ h := by
  have h1 := integrable_continuous_bdry hρ (g₁.contMDiff.continuous.star.mul h.contMDiff.continuous)
  have h2 := integrable_continuous_bdry hρ (g₂.contMDiff.continuous.star.mul h.contMDiff.continuous)
  simp only [bdryInner_def, ContMDiffMap.coe_add, Pi.add_apply, star_add, add_mul]
  exact integral_add h1 h2

lemma bdryInner_add_right [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ)
    (g h₁ h₂ : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    bdryInner g (h₁ + h₂) = bdryInner g h₁ + bdryInner g h₂ := by
  have h1 := integrable_continuous_bdry hρ (g.contMDiff.continuous.star.mul h₁.contMDiff.continuous)
  have h2 := integrable_continuous_bdry hρ (g.contMDiff.continuous.star.mul h₂.contMDiff.continuous)
  simp only [bdryInner_def, ContMDiffMap.coe_add, Pi.add_apply, mul_add]
  exact integral_add h1 h2

lemma bdryInner_smul_left (c : ℂ) (g h : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    bdryInner (c • g) h = starRingEnd ℂ c * bdryInner g h := by
  simp only [bdryInner_def, ContMDiffMap.complex_smul_apply, star_mul', mul_assoc, Complex.star_def]
  exact integral_const_mul (starRingEnd ℂ c) _

lemma bdryInner_smul_right (c : ℂ) (g h : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    bdryInner g (c • h) = c * bdryInner g h := by
  simp only [bdryInner_def, ContMDiffMap.complex_smul_apply]
  have heq : (fun y ↦ star (g y) * (c * h y)) = fun y ↦ c * (star (g y) * h y) := by
    ext y; ring
  rw [heq]
  exact integral_const_mul c _

lemma bdryInner_conj_symm (g h : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    starRingEnd ℂ (bdryInner g h) = bdryInner h g := by
  simp only [bdryInner_def]
  rw [← integral_conj]
  congr 1; ext y; simp [mul_comm]

theorem eq_zero_of_bdryInner_self_eq_zero [CompactSpace X]
    (hρ : IsSmoothBoundaryDefFun ρ)
    {g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : bdryInner g g = 0) : g = 0 := by
  let _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let hfun : ↥((𝓡∂ (n + 1)).boundary X) → ℝ := fun y ↦ ‖g y‖ ^ 2
  have hh_cont : Continuous hfun := g.contMDiff.continuous.norm.pow 2
  have hh_int := integrable_continuous_bdry hρ hh_cont
  have hint0 : ∫ y, hfun y ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X) = 0 := by
    have h1 : (bdryInner g g).re = 0 := by rw [hg, Complex.zero_re]
    rw [bdryInner_def] at h1
    have hcr := Complex.reCLM.integral_comp_comm
      (integrable_continuous_bdry hρ (g.contMDiff.continuous.star.mul g.contMDiff.continuous))
    simp only [Complex.reCLM_apply, Pi.mul_apply, Pi.star_apply] at hcr
    rw [← h1, ← hcr]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [hfun]
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  ext y
  by_contra hne
  have hlpos := TauCeti.lintegral_riemannianVolume_pos (I := 𝓡 n) hh_cont
    ⟨y, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ fun _ ↦ sq_nonneg _), hint0,
    ENNReal.ofReal_zero] at hlpos
  exact lt_irrefl 0 hlpos

end BdryMeasure

end BInnerProduct

/-! ### Section 2: Interior Divergence Theorem on Manifolds with Boundary -/

section InteriorDivergence

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

private def interiorChartImg (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (α : X) : Set (Euc n) :=
  extChartAt (𝓡∂ (n + 1)) α ''
    ((chartAt (EuclideanHalfSpace (n + 1)) α).source ∩ {x : X | 0 < ρ x})

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma isOpen_interiorChartImg (hρ : IsSmoothBoundaryDefFun ρ) (α : X) :
    IsOpen (interiorChartImg ρ α) := by
  have hopen_tgt : IsOpen (chartAt (EuclideanHalfSpace (n + 1)) α).target :=
    (chartAt (EuclideanHalfSpace (n + 1)) α).open_target
  rw [isOpen_induced_iff] at hopen_tgt
  rcases hopen_tgt with ⟨W, hW, hWt⟩
  have hEq : interiorChartImg ρ α = W ∩ {z : Euc n | 0 < z.ofLp 0} := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx_src, hx_pos⟩, rfl⟩
      have hx_tgt : chartAt (EuclideanHalfSpace (n + 1)) α x ∈
          (chartAt (EuclideanHalfSpace (n + 1)) α).target :=
        (chartAt (EuclideanHalfSpace (n + 1)) α).map_source hx_src
      rw [← hWt] at hx_tgt
      have hint : (𝓡∂ (n + 1)).IsInteriorPoint x := (hρ.pos_iff_isInteriorPoint x).mp hx_pos
      have hch :=
        TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff (d := n + 1) hx_src
      exact ⟨hx_tgt, hch.mp hint⟩
    · rintro ⟨hzW, hz0⟩
      let hpt : EuclideanHalfSpace (n + 1) := ⟨z, hz0.le⟩
      have hhpt : hpt ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).target := by
        rw [← hWt]; exact hzW
      let x : X := (chartAt (EuclideanHalfSpace (n + 1)) α).symm hpt
      have hx_src : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source :=
        (chartAt (EuclideanHalfSpace (n + 1)) α).map_target hhpt
      have hchart_x : chartAt (EuclideanHalfSpace (n + 1)) α x = hpt :=
        (chartAt (EuclideanHalfSpace (n + 1)) α).right_inv hhpt
      have hext_x : extChartAt (𝓡∂ (n + 1)) α x = z := congrArg Subtype.val hchart_x
      have hch :=
        TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff (d := n + 1) hx_src
      have hx_int : (𝓡∂ (n + 1)).IsInteriorPoint x :=
        hch.mpr (by rw [hchart_x]; exact hz0)
      exact ⟨x, ⟨hx_src, (hρ.pos_iff_isInteriorPoint x).mpr hx_int⟩, hext_x⟩
  rw [hEq]
  exact hW.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous)

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma interiorChartImg_subset_target (α : X) :
    interiorChartImg ρ α ⊆ (extChartAt (𝓡∂ (n + 1)) α).target := by
  rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
  exact (extChartAt (𝓡∂ (n + 1)) α).map_source (by rwa [extChartAt_source])

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma range_mem_nhds_of_mem_interiorChartImg (hρ : IsSmoothBoundaryDefFun ρ)
    {α : X} {z : Euc n} (hz : z ∈ interiorChartImg ρ α) :
    range (𝓡∂ (n + 1)) ∈ 𝓝 z :=
  Filter.mem_of_superset ((isOpen_interiorChartImg hρ α).mem_nhds hz)
    ((interiorChartImg_subset_target α).trans (extChartAt_target_subset_range α))

private lemma mvfderiv_chartLocalFrame_of_pos (hρ : IsSmoothBoundaryDefFun ρ)
    (α : X) {y : X} (hy : y ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source) (hypos : 0 < ρ y)
    {f : X → ℝ} (hf : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) f y)
    (k : Fin (Module.finrank ℝ (Euc n))) :
    mvfderiv (𝓡∂ (n + 1)) f y (chartLocalFrame (I := 𝓡∂ (n + 1)) α k y) =
      fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) α).symm)
        (extChartAt (𝓡∂ (n + 1)) α y) (Module.finBasis ℝ (Euc n) k) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hz_mem : extChartAt (𝓡∂ (n + 1)) α y ∈ interiorChartImg ρ α := ⟨y, ⟨hy, hypos⟩, rfl⟩
  have hz_tgt : extChartAt (𝓡∂ (n + 1)) α y ∈ (extChartAt (𝓡∂ (n + 1)) α).target :=
    interiorChartImg_subset_target α hz_mem
  have hnhds : range (𝓡∂ (n + 1)) ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) α y) :=
    range_mem_nhds_of_mem_interiorChartImg hρ hz_mem
  have hsymm : MDifferentiableAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) (extChartAt (𝓡∂ (n + 1)) α).symm
      (extChartAt (𝓡∂ (n + 1)) α y) :=
    (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ (n + 1)) hz_tgt).mdifferentiableAt hnhds
  have hy' : (extChartAt (𝓡∂ (n + 1)) α).symm (extChartAt (𝓡∂ (n + 1)) α y) = y :=
    (extChartAt (𝓡∂ (n + 1)) α).left_inv (by rwa [extChartAt_source])
  have h := mvfderiv_comp_apply_of_eq (g := f) (extChartAt (𝓡∂ (n + 1)) α y) (hy'.symm ▸ hf)
    hsymm hy' (Module.finBasis ℝ (Euc n) k)
  rw [mvfderiv_eq_fderiv] at h
  rw [chartLocalFrame_eq_symmL, TangentBundle.symmL_trivializationAt hy,
    mfderivWithin_of_mem_nhds hnhds]
  exact h.symm

private def intChartFlux (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    (α : X) (W : (x : X) → TangentSpace (𝓡∂ (n + 1)) x)
    (k : Fin (Module.finrank ℝ (Euc n))) : Euc n → ℝ :=
  (interiorChartImg ρ α).indicator fun z ↦
    TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α ((extChartAt (𝓡∂ (n + 1)) α).symm z) *
      (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) α).localFrameCoeff (𝓡∂ (n + 1))
        (Module.finBasis ℝ (Euc n)) k ((extChartAt (𝓡∂ (n + 1)) α).symm z)
        (W ((extChartAt (𝓡∂ (n + 1)) α).symm z))

private lemma intChartFlux_eq_zero
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    (α : X) (W : (x : X) → TangentSpace (𝓡∂ (n + 1)) x)
    (k : Fin (Module.finrank ℝ (Euc n))) {z : Euc n}
    (hz : z ∉ extChartAt (𝓡∂ (n + 1)) α '' tsupport (α := Euc n) W) :
    intChartFlux ρ α W k z = 0 := by
  by_cases hm : z ∈ interiorChartImg ρ α
  · have ht := interiorChartImg_subset_target α hm
    have hW : W ((extChartAt (𝓡∂ (n + 1)) α).symm z) = 0 :=
      image_eq_zero_of_notMem_tsupport (α := Euc n) fun h ↦
        hz ⟨_, h, (extChartAt (𝓡∂ (n + 1)) α).right_inv ht⟩
    simp only [intChartFlux, indicator_of_mem hm, hW, map_zero, mul_zero]
  · exact indicator_of_notMem hm _

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma manifold_low_reg :
    IsManifold (𝓡∂ (n + 1)) 2 X ∧ IsManifold (𝓡∂ (n + 1)) 1 X ∧
      IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc n)
        (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  ⟨IsManifold.of_le (by simp : (2 : ℕ∞ω) ≤ ∞), IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞),
    IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)⟩

private lemma integral_divergence_eq_zero_of_tsupport_subset_chart_interior
    (hρ : IsSmoothBoundaryDefFun ρ) (α : X) {W : (x : X) → TangentSpace (𝓡∂ (n + 1)) x}
    (hW : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% W))
    (hK : IsCompact (tsupport (α := Euc n) W))
    (hKs : tsupport (α := Euc n) W ⊆ (chartAt (EuclideanHalfSpace (n + 1)) α).source)
    (hKint : tsupport (α := Euc n) W ⊆ {x : X | 0 < ρ x}) :
    ∫ x, TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x
      ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X = 0 := by
  have ⟨_, _, _⟩ := manifold_low_reg (n := n) (X := X)
  let _ : MeasurableSpace (Euc n) := borel _
  have _ : BorelSpace (Euc n) := ⟨rfl⟩
  let U := interiorChartImg ρ α
  have hU_open : IsOpen U := isOpen_interiorChartImg hρ α
  have hU_tgt : U ⊆ (extChartAt (𝓡∂ (n + 1)) α).target := interiorChartImg_subset_target α
  have hKs' : tsupport (α := Euc n) W ⊆ (extChartAt (𝓡∂ (n + 1)) α).source := by
    rwa [extChartAt_source]
  have hKc : IsCompact (extChartAt (𝓡∂ (n + 1)) α '' tsupport (α := Euc n) W) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt α).mono hKs')
  have himage : extChartAt (𝓡∂ (n + 1)) α '' tsupport (α := Euc n) W ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hKs hx, hKint hx⟩, rfl⟩
  have hcoeff : ∀ k : Fin (Module.finrank ℝ (Euc n)),
      ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 1
        (fun y ↦ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α y *
          (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) α).localFrameCoeff (𝓡∂ (n + 1))
            (Module.finBasis ℝ (Euc n)) k y (W y))
        (chartAt (EuclideanHalfSpace (n + 1)) α).source := fun k ↦ by
    have : IsManifold (𝓡∂ (n + 1)) (1 + 1) X := by norm_num; infer_instance
    have hs : (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) α).baseSet =
        (chartAt (EuclideanHalfSpace (n + 1)) α).source := by simp
    have h1 := TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓡∂ (n + 1)) (n := 1) α
    have h2 := contMDiffOn_baseSet_localFrameCoeff (I := 𝓡∂ (n + 1))
      (e := trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) α)
      (Module.finBasis ℝ (Euc n)) (k := 1) hW.contMDiffOn k
    rw [hs] at h1 h2
    exact h1.mul h2
  have hflux : ∀ k, ContDiff ℝ 1 (intChartFlux ρ α W k) := fun k ↦ by
    have hon : ContDiffOn ℝ 1 (intChartFlux ρ α W k) U := by
      have hcomp := (hcoeff k).comp
        ((contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := 1) α).mono hU_tgt)
        fun z hz ↦ by
          rw [mem_preimage, ← extChartAt_source (I := 𝓡∂ (n + 1))]
          exact (extChartAt (𝓡∂ (n + 1)) α).map_target (hU_tgt hz)
      exact (contMDiffOn_iff_contDiffOn.1 hcomp).congr fun z hz ↦ indicator_of_mem hz _
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ U
    · exact hon.contDiffAt (hU_open.mem_nhds hz)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      exact Filter.eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds fun h ↦ hz (himage h))
        fun _ h ↦ intChartFlux_eq_zero α W k h
  have hfluxc : ∀ k, HasCompactSupport (intChartFlux ρ α W k) := fun k ↦
    HasCompactSupport.intro hKc fun _ hz ↦ intChartFlux_eq_zero α W k hz
  have hint : ∀ k, Integrable (fun z ↦ fderiv ℝ (intChartFlux ρ α W k) z
      (Module.finBasis ℝ (Euc n) k)) (Module.finBasis ℝ (Euc n)).addHaar := fun k ↦
    ((hflux k).continuous_fderiv one_ne_zero).clm_apply continuous_const
      |>.integrable_of_hasCompactSupport ((hfluxc k).fderiv_apply ℝ _)
  have hsum_fderiv : ∀ z ∈ U,
      ∑ k, fderiv ℝ (intChartFlux ρ α W k) z (Module.finBasis ℝ (Euc n) k) =
        TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α ((extChartAt (𝓡∂ (n + 1)) α).symm z) *
          TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W ((extChartAt (𝓡∂ (n + 1)) α).symm z) := by
    intro z hz
    rcases hz with ⟨y, ⟨hy_src, hy_pos⟩, rfl⟩
    have hy_inv : (extChartAt (𝓡∂ (n + 1)) α).symm (extChartAt (𝓡∂ (n + 1)) α y) = y :=
      (extChartAt (𝓡∂ (n + 1)) α).left_inv (by rwa [extChartAt_source])
    rw [hy_inv, TauCeti.chartVolumeDensity_mul_divergence α (by simpa using hy_src)
      ((hW y).mdifferentiableAt one_ne_zero)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mvfderiv_chartLocalFrame_of_pos hρ α hy_src hy_pos
      (((hcoeff k).contMDiffAt
        ((chartAt (EuclideanHalfSpace (n + 1)) α).open_source.mem_nhds hy_src)).mdifferentiableAt
          one_ne_zero)]
    have hev : intChartFlux ρ α W k =ᶠ[𝓝 (extChartAt (𝓡∂ (n + 1)) α y)] _ :=
      Filter.eventually_of_mem (hU_open.mem_nhds ⟨y, ⟨hy_src, hy_pos⟩, rfl⟩) fun z' hz' ↦
        indicator_of_mem hz' _
    rw [hev.fderiv_eq, Function.comp_def]
  let S : Set X := (chartAt (EuclideanHalfSpace (n + 1)) α).source ∩ {x : X | 0 < ρ x}
  have hS_open : IsOpen S :=
    (chartAt (EuclideanHalfSpace (n + 1)) α).open_source.inter
      (isOpen_lt continuous_const ρ.contMDiff.continuous)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun x hx ↦
      TauCeti.Manifold.divergence_eq_zero_of_notMem_tsupport (𝓡∂ (n + 1)) fun h ↦
        hx ⟨hKs h, hKint h⟩,
    TauCeti.setIntegral_riemannianVolume_of_subset inter_subset_left hS_open.measurableSet]
  change ∫ z in U, _ ∂(Module.finBasis ℝ (Euc n)).addHaar = 0
  simp_rw [smul_eq_mul]
  rw [setIntegral_congr_fun hU_open.measurableSet fun z hz ↦ (hsum_fderiv z hz).symm,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ Finset.sum_eq_zero fun k _ ↦ by
      have hev : intChartFlux ρ α W k =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds fun h ↦ hz (himage h))
          fun _ h ↦ intChartFlux_eq_zero α W k h
      rw [hev.fderiv_eq]; simp,
    integral_finsetSum _ fun k _ ↦ hint k]
  exact Finset.sum_eq_zero fun k _ ↦
    TauCeti.integral_apply_eq_zero_of_hasFDerivAt_off_countable
      countable_empty (hflux k).continuous (hfluxc k)
      (fun z _ ↦ ((hflux k).differentiable one_ne_zero z).hasFDerivAt) _

/-- Divergence theorem on a manifold with boundary for vector fields compactly supported in the
interior `{x : X | 0 < ρ x}`. -/
theorem integral_divergence_eq_zero_of_tsupport_subset_interior
    [T2Space X] [SigmaCompactSpace X]
    (hρ : IsSmoothBoundaryDefFun ρ) {W : (x : X) → TangentSpace (𝓡∂ (n + 1)) x}
    (hW : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% W))
    (hc : HasCompactSupport (β := Euc n) W)
    (hint : tsupport (α := Euc n) W ⊆ {x : X | 0 < ρ x}) :
    ∫ x, TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x
      ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X = 0 := by
  classical
  have ⟨_, _, _⟩ := manifold_low_reg (n := n) (X := X)
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡∂ (n + 1)) X
  have hfin := φ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_inter_compact hc
  set s := hfin.toFinset
  have hmem (i x : X) (hφx : φ i x ≠ 0) (hWx : W x ≠ 0) : i ∈ s :=
    hfin.mem_toFinset.mpr ⟨x, subset_tsupport (φ i) hφx, subset_tsupport (α := Euc n) W hWx⟩
  have hsum (x : X) : W x = ∑ i ∈ s, φ i x • W x := by
    by_cases hx : W x = 0
    · simp [hx]
    · have hs : φ.finsupport x ⊆ s := fun i hi ↦
        hmem i x (by simpa only [SmoothPartitionOfUnity.mem_finsupport, Function.mem_support]
          using hi) hx
      rw [← Finset.sum_smul, φ.sum_finsupport' x (mem_univ x) hs, one_smul]
  have hY (i : X) : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% (fun x ↦ φ i x • W x)) :=
    ((φ i).contMDiff.of_le (by simp)).smul_section hW
  have hK (i : X) : IsCompact (tsupport (α := Euc n) (fun x ↦ φ i x • W x)) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  have hdiv (x : X) :
      TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x =
        ∑ i ∈ s, TauCeti.Manifold.divergence (𝓡∂ (n + 1)) (fun x ↦ φ i x • W x) x := by
    rw [← TauCeti.Manifold.divergence_finsetSum (𝓡∂ (n + 1)) s _ x
      fun i _ ↦ (hY i x).mdifferentiableAt one_ne_zero]
    exact congrArg (TauCeti.Manifold.divergence (𝓡∂ (n + 1)) · x) (funext hsum)
  rw [integral_congr_ae (ae_of_all _ hdiv),
    integral_finsetSum _ fun i _ ↦ TauCeti.Manifold.integrable_divergence (hY i) (hK i)]
  exact Finset.sum_eq_zero fun i _ ↦
    integral_divergence_eq_zero_of_tsupport_subset_chart_interior hρ i (hY i) (hK i)
      ((tsupport_smul_subset_left _ _).trans (hφ i))
      ((tsupport_smul_subset_right _ _).trans hint)

/-- Integration by parts on a manifold with boundary for `f` compactly supported in `{0 < ρ}`. -/
theorem integral_mul_divergence_of_tsupport_subset_interior
    [T2Space X] [SigmaCompactSpace X]
    (hρ : IsSmoothBoundaryDefFun ρ) {f : X → ℝ} (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 f)
    (hfc : HasCompactSupport f) (hfint : tsupport f ⊆ {x : X | 0 < ρ x})
    {W : (x : X) → TangentSpace (𝓡∂ (n + 1)) x}
    (hW : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% W)) :
    ∫ x, f x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X =
      -∫ x, mvfderiv (𝓡∂ (n + 1)) f x (W x)
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X := by
  have ⟨_, _, _⟩ := manifold_low_reg (n := n) (X := X)
  let _ : IsLocallyFiniteMeasure (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡∂ (n + 1))
  have hfW : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% (fun x ↦ f x • W x)) :=
    hf.smul_section hW
  have hfWc : HasCompactSupport (β := Euc n) (fun x ↦ f x • W x) :=
    hfc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)
  have hfWint : tsupport (α := Euc n) (fun x ↦ f x • W x) ⊆ {x : X | 0 < ρ x} :=
    (tsupport_smul_subset_left _ _).trans hfint
  have hpt (x : X) : TauCeti.Manifold.divergence (𝓡∂ (n + 1)) (fun x ↦ f x • W x) x =
      f x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x + mvfderiv (𝓡∂ (n + 1)) f x (W x) :=
    TauCeti.Manifold.divergence_smul_function (𝓡∂ (n + 1)) f W x
      ((hf x).mdifferentiableAt one_ne_zero) ((hW x).mdifferentiableAt one_ne_zero)
  have hint1 : Integrable (fun x ↦ f x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X) :=
    (hf.continuous.mul (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1)
      (by norm_num) (by norm_num) (by simpa using hW)).continuous).integrable_of_hasCompactSupport
      hfc.mul_right
  have hint2 : Integrable (fun x ↦ mvfderiv (𝓡∂ (n + 1)) f x (W x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X) :=
    ((TauCeti.Manifold.integrable_divergence hfW hfWc).sub hint1).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, hpt]; ring)
  have h0 := integral_divergence_eq_zero_of_tsupport_subset_interior hρ hfW hfWc hfWint
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add hint1 hint2] at h0
  exact eq_neg_of_add_eq_zero_left h0

end InteriorDivergence

/-! ### Section 3: $\mathrm{b}$-Divergence and Formal Adjoints of $\mathrm{b}$-Vector Fields -/

section BDivergenceAdjoint

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Smooth normal coefficient `bCoeff δ hδ` satisfying `ρ * bCoeff δ hδ = δ ρ`. -/
@[expose] def bCoeff (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
  hδ.choose

@[simp]
lemma rho_mul_bCoeff (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) :
    ρ * bCoeff δ hδ = δ ρ :=
  hδ.choose_spec.symm

lemma bCoeff_unique [IsManifold (𝓡∂ (n + 1)) ∞ X] (hρ : IsSmoothBoundaryDefFun ρ)
    {δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (hδ : IsRealBVectorField ρ δ) {g : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (hg : δ ρ = ρ * g) :
    bCoeff δ hδ = g :=
  eq_of_rho_mul_eq_real hρ ((rho_mul_bCoeff δ hδ).trans hg)

/-- Skew-conjugate derivation `V ↦ -V.re + i V.im` giving the principal part of the formal adjoint
of a complex $\mathrm{b}$-vector field. -/
@[expose] def conjBVectorField
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  -Derivation.complexify V.re + Complex.I • Derivation.complexify V.im

lemma conjBVectorField_def
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    conjBVectorField V = -Derivation.complexify V.re + Complex.I • Derivation.complexify V.im := rfl

@[simp]
lemma conjBVectorField_re (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) :
    (conjBVectorField V).re = -V.re := by
  ext f x; simp [conjBVectorField]

@[simp]
lemma conjBVectorField_im (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) :
    (conjBVectorField V).im = V.im := by
  ext f x; simp [conjBVectorField]

lemma isBVectorField_conjBVectorField
    {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _} (hV : IsBVectorField ρ V) :
    IsBVectorField ρ (conjBVectorField V) := by
  rcases hV with ⟨g, hg⟩
  refine ⟨-ContMDiffMap.conj g, ?_⟩
  ext x
  have h1 := congrArg (fun k : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ k x) hg
  have hre : (V.re ρ) x = ρ x * (g x).re := by
    have := congrArg Complex.re h1
    simpa [Derivation.re_apply] using this
  have him : (V.im ρ) x = ρ x * (g x).im := by
    have := congrArg Complex.im h1
    simpa [Derivation.im_apply] using this
  apply Complex.ext
  · simp only [conjBVectorField, add_apply, neg_apply, smul_apply,
      Derivation.complexify_apply_ofReal, ContMDiffMap.coe_add, ContMDiffMap.coe_neg,
      ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply, ContMDiffMap.coe_mul,
      ContMDiffMap.conj_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Complex.add_re,
      Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re]
    linarith
  · simp only [conjBVectorField, add_apply, neg_apply, smul_apply,
      Derivation.complexify_apply_ofReal, ContMDiffMap.coe_add, ContMDiffMap.coe_neg,
      ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply, ContMDiffMap.coe_mul,
      ContMDiffMap.conj_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Complex.add_im,
      Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_im]
    linarith

private lemma deriv_smoothTransition_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hM t ht).trans (le_max_left _ _)
  · have hzero : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.mp ht with hlt | hgt
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (0 : ℝ)) :=
          Filter.eventually_of_mem (Iio_mem_nhds (not_le.mp hlt))
            fun s hs ↦ Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const]
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (1 : ℝ)) :=
          Filter.eventually_of_mem (Ioi_mem_nhds (not_le.mp hgt))
            fun s hs ↦ Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact le_max_right _ _

variable [IsManifold (𝓡∂ (n + 1)) ∞ X] [T2Space X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The $\mathrm{b}$-divergence $\mathrm{div}_{\mathrm{b}}(\delta) = \mathrm{div}(W_\delta) -
(\delta \rho) / \rho \in C^\infty(X; \mathbb{R})$ of a smooth real $\mathrm{b}$-vector field. -/
@[expose] def bDiv (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
  let _ : IsManifold (𝓡∂ (n + 1)) 2 X := IsManifold.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ⟨fun x ↦ TauCeti.Manifold.divergence (𝓡∂ (n + 1)) (realDerivationVectorField δ) x -
      bCoeff δ hδ x,
    (TauCeti.Manifold.contMDiff_divergence (I := 𝓡∂ (n + 1)) (n := ∞) (m := ∞) (k := ∞)
      (by simp) (by simp) (by simpa using contMDiff_realDerivationVectorField δ)).sub
      (bCoeff δ hδ).contMDiff⟩

lemma bDiv_apply (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (x : X) :
    let _ : IsManifold (𝓡∂ (n + 1)) 2 X := IsManifold.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc n)
        (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    bDiv δ hδ x =
      TauCeti.Manifold.divergence (𝓡∂ (n + 1)) (realDerivationVectorField δ) x -
        bCoeff δ hδ x := rfl

/-- Complex $\mathrm{b}$-divergence `bDiv V.re + i · bDiv V.im`. -/
@[expose] def complexBDiv (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
    (hV : IsBVectorField ρ V) : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ContMDiffMap.ofReal (bDiv V.re (isRealBVectorField_re hV)) +
    Complex.I • ContMDiffMap.ofReal (bDiv V.im (isRealBVectorField_im hV))

lemma complexBDiv_def (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
    (hV : IsBVectorField ρ V) :
    complexBDiv V hV = ContMDiffMap.ofReal (bDiv V.re (isRealBVectorField_re hV)) +
      Complex.I • ContMDiffMap.ofReal (bDiv V.im (isRealBVectorField_im hV)) := rfl

@[simp]
lemma complexBDiv_apply (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
    (hV : IsBVectorField ρ V) (x : X) :
    complexBDiv V hV x =
      (bDiv V.re (isRealBVectorField_re hV) x : ℂ) +
        Complex.I * (bDiv V.im (isRealBVectorField_im hV) x : ℂ) := by
  simp only [complexBDiv, ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply,
    ContMDiffMap.ofReal_apply, Pi.add_apply]

/-- Explicit formal adjoint of a complex $\mathrm{b}$-vector field with respect to `bInner`. -/
@[expose] def bVectorFieldFormalAdjoint (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
    (hV : IsBVectorField ρ V) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ :=
  bVectorFieldOnVanishing ρ (conjBVectorField V) (isBVectorField_conjBVectorField hV) -
    mulOnVanishing ρ (ContMDiffMap.conj (complexBDiv V hV))

lemma bVectorFieldFormalAdjoint_def (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
    (hV : IsBVectorField ρ V) :
    bVectorFieldFormalAdjoint V hV =
      bVectorFieldOnVanishing ρ (conjBVectorField V) (isBVectorField_conjBVectorField hV) -
        mulOnVanishing ρ (ContMDiffMap.conj (complexBDiv V hV)) := rfl

@[simp]
lemma bVectorFieldFormalAdjoint_apply (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
    (hV : IsBVectorField ρ V) (u : vanishingToInfiniteOrder ρ) :
    (bVectorFieldFormalAdjoint V hV u).1 =
      conjBVectorField V u.1 - ContMDiffMap.conj (complexBDiv V hV) * u.1 := rfl

lemma bVectorFieldFormalAdjoint_mem_bDiffOpSubmodule
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    bVectorFieldFormalAdjoint V hV ∈ bDiffOpSubmodule ρ 1 :=
  Submodule.sub_mem _
    (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ _ (isBVectorField_conjBVectorField hV))
    (bDiffOpSubmodule_mono ρ (Nat.zero_le 1) (mulOnVanishing_mem_bDiffOpSubmodule ρ _))

variable [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- Integration by parts for a smooth real $\mathrm{b}$-vector field against the ordinary
Riemannian volume: because $\delta$ is tangent to $\partial X$, there is no boundary term. -/
theorem integral_realBVectorField_eq_neg_mul_divergence (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (g : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 2 X := IsManifold.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc n)
        (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    ∫ x, δ g x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X =
      -∫ x, g x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) (realDerivationVectorField δ) x
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X := by
  have ⟨_, _, _⟩ := manifold_low_reg (n := n) (X := X)
  let μ := TauCeti.riemannianVolume (𝓡∂ (n + 1)) X
  let _ : IsLocallyFiniteMeasure μ :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡∂ (n + 1))
  let W := realDerivationVectorField δ
  have hW_sm : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% W) :=
    contMDiff_realDerivationVectorField δ
  have hdiv_cont : Continuous (TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W) :=
    (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1)
      (by norm_num) (by norm_num) (hW_sm.of_le (by simp))).continuous
  let χ : ℕ → ℝ → ℝ := fun k t ↦ Real.smoothTransition (2 * ((k : ℝ) + 1) * t - 1)
  have hχ_cd : ∀ k, ContDiff ℝ ∞ (χ k) := fun k ↦
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hχ_deriv : ∀ k t, deriv (χ k) t =
      2 * ((k : ℝ) + 1) * deriv Real.smoothTransition (2 * ((k : ℝ) + 1) * t - 1) := fun k t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * ((k : ℝ) + 1) * s - 1) (2 * ((k : ℝ) + 1)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * ((k : ℝ) + 1))).sub_const 1
    have h2 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (2 * ((k : ℝ) + 1) * t - 1))
        (2 * ((k : ℝ) + 1) * t - 1) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    exact (h2.comp t h1).deriv.trans (mul_comm _ _)
  have hstep : ∀ k : ℕ,
      ∫ x, χ k (ρ x) * g x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x ∂μ =
        -(∫ x, χ k (ρ x) * δ g x ∂μ +
          ∫ x, (deriv (χ k) (ρ x) * ρ x) * bCoeff δ hδ x * g x ∂μ) := fun k ↦ by
    let fk : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
      ⟨fun x ↦ χ k (ρ x) * g x, ((hχ_cd k).contMDiff.comp ρ.contMDiff).mul g.contMDiff⟩
    have hfk_int : tsupport (fk : X → ℝ) ⊆ {x : X | 0 < ρ x} := by
      have hsub : Function.support (fk : X → ℝ) ⊆
          {x : X | (2 * ((k : ℝ) + 1))⁻¹ ≤ ρ x} := by
        intro x hx
        by_contra hlt
        have hle : 2 * ((k : ℝ) + 1) * ρ x - 1 ≤ 0 := by
          have hkpos : 0 < 2 * ((k : ℝ) + 1) := by positivity
          have h1 : 2 * ((k : ℝ) + 1) * ρ x < 1 := by
            have := mul_lt_mul_of_pos_left (not_le.mp hlt) hkpos
            rwa [mul_inv_cancel₀ hkpos.ne'] at this
          linarith
        exact hx (by
          change χ k (ρ x) * g x = 0
          dsimp only [χ]
          rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul])
      have hcl : IsClosed {x : X | (2 * ((k : ℝ) + 1))⁻¹ ≤ ρ x} :=
        isClosed_le continuous_const ρ.contMDiff.continuous
      exact (closure_minimal hsub hcl).trans fun x hx ↦
        lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 * ((k : ℝ) + 1))⁻¹) hx
    have hibp := integral_mul_divergence_of_tsupport_subset_interior hρ
      (fk.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _) hfk_int
      (hW_sm.of_le (by simp))
    have hmvf : ∀ x, mvfderiv (𝓡∂ (n + 1)) fk x (W x) =
        χ k (ρ x) * δ g x + (deriv (χ k) (ρ x) * ρ x) * bCoeff δ hδ x * g x := fun x ↦ by
      have hd1 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (fun y ↦ χ k (ρ y)) x :=
        (((hχ_cd k).contMDiff.comp ρ.contMDiff) x).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) g x :=
        (g.contMDiff x).mdifferentiableAt (by simp)
      have hmul := congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ ↦ L (W x))
        (mvfderiv_mul hd1 hd2)
      have hcomp_d : mvfderiv (𝓡∂ (n + 1)) (fun y ↦ χ k (ρ y)) x (W x) =
          deriv (χ k) (ρ x) * mvfderiv (𝓡∂ (n + 1)) ρ x (W x) := by
        have hch := mfderiv_comp x
          (((hχ_cd k).differentiable (by simp) (ρ x)).mdifferentiableAt)
          ((ρ.contMDiff x).mdifferentiableAt (by simp))
        have happ := congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ ↦ L (W x)) hch
        rw [mfderiv_eq_fderiv] at happ
        change mvfderiv (𝓡∂ (n + 1)) (fun y ↦ χ k (ρ y)) x (W x) =
          fderiv ℝ (χ k) (ρ x) (mvfderiv (𝓡∂ (n + 1)) ρ x (W x)) at happ
        rw [happ, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
      have hW_g : mvfderiv (𝓡∂ (n + 1)) g x (W x) = δ g x :=
        mvfderiv_realDerivationVectorField δ g x
      have hW_ρ : mvfderiv (𝓡∂ (n + 1)) ρ x (W x) = ρ x * bCoeff δ hδ x := by
        rw [mvfderiv_realDerivationVectorField δ ρ x, ← rho_mul_bCoeff δ hδ]; rfl
      change mvfderiv (𝓡∂ (n + 1)) ((fun y ↦ χ k (ρ y)) * ⇑g) x (W x) = _
      rw [hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hcomp_d, hW_g, hW_ρ]
      ring
    have hi1 : Integrable (fun x ↦ χ k (ρ x) * δ g x) μ :=
      (((hχ_cd k).continuous.comp ρ.contMDiff.continuous).mul
        (δ g).contMDiff.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun x ↦ (deriv (χ k) (ρ x) * ρ x) * bCoeff δ hδ x * g x) μ :=
      (((((hχ_cd k).continuous_deriv (by simp)).comp ρ.contMDiff.continuous).mul
          ρ.contMDiff.continuous).mul (bCoeff δ hδ).contMDiff.continuous |>.mul
        g.contMDiff.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ x, fk x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x ∂
        TauCeti.riemannianVolume (𝓡∂ (n + 1)) X = _
    rw [hibp, integral_congr_ae (ae_of_all _ hmvf), integral_add hi1 hi2]
  have hbound_null : ∀ᵐ x ∂μ, 0 < ρ x := by
    let _ : MeasurableSpace (Euc n) := borel _
    have _ : BorelSpace (Euc n) := ⟨rfl⟩
    have hzero : μ ((𝓡∂ (n + 1)).boundary X) = 0 :=
      TauCeti.IsNullSet.riemannianVolume_eq_zero
        (TauCeti.isNullSet_boundary (I := 𝓡∂ (n + 1)) (M := X))
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hzero
    exact (hρ.eq_zero_iff x).mp (le_antisymm (not_lt.mp hx) (hρ.nonneg x))
  have hχ_tendsto : ∀ x : X, 0 < ρ x → Tendsto (fun k ↦ χ k (ρ x)) atTop (𝓝 1) := fun x hx ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (ρ x)⁻¹
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
    have hk1 : (ρ x)⁻¹ < (k : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
    have hmul : 1 < ((k : ℝ) + 1) * ρ x := by
      have := mul_lt_mul_of_pos_right hk1 hx
      rwa [inv_mul_cancel₀ hx.ne'] at this
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hlim_lhs : Tendsto (fun k ↦ ∫ x, χ k (ρ x) * g x *
        TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x ∂μ) atTop
      (𝓝 (∫ x, g x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |g x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x|)
      (fun k ↦ ((((hχ_cd k).continuous.comp ρ.contMDiff.continuous).mul g.contMDiff.continuous).mul
        hdiv_cont).aestronglyMeasurable)
      ((g.contMDiff.continuous.mul hdiv_cont).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul,
          abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _))
      ?_
    filter_upwards [hbound_null] with x hx
    simpa [one_mul, mul_assoc] using (hχ_tendsto x hx).mul_const
      (g x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x)
  have hlim_rhs1 : Tendsto (fun k ↦ ∫ x, χ k (ρ x) * δ g x ∂μ) atTop
      (𝓝 (∫ x, δ g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |δ g x|)
      (fun k ↦ (((hχ_cd k).continuous.comp ρ.contMDiff.continuous).mul
        (δ g).contMDiff.continuous).aestronglyMeasurable)
      ((δ g).contMDiff.continuous.abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _))
      ?_
    filter_upwards [hbound_null] with x hx
    simpa [one_mul] using (hχ_tendsto x hx).mul_const (δ g x)
  obtain ⟨M, hM0, hM⟩ := deriv_smoothTransition_bounded
  have hlim_rhs2 : Tendsto (fun k ↦ ∫ x, (deriv (χ k) (ρ x) * ρ x) *
        bCoeff δ hδ x * g x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 * M * |bCoeff δ hδ x * g x|)
      (fun k ↦ (((((hχ_cd k).continuous_deriv (by simp)).comp ρ.contMDiff.continuous).mul
          ρ.contMDiff.continuous).mul (bCoeff δ hδ).contMDiff.continuous |>.mul
        g.contMDiff.continuous).aestronglyMeasurable)
      ((continuous_const.mul ((bCoeff δ hδ).contMDiff.continuous.mul
        g.contMDiff.continuous).abs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [hχ_deriv]
        by_cases hle2 : 2 * ((k : ℝ) + 1) * ρ x - 1 ≤ 1
        · rw [mul_right_comm, abs_mul]
          have h1 : |2 * ((k : ℝ) + 1) * ρ x| ≤ 2 := by
            rw [abs_of_nonneg (by positivity [hρ.nonneg x])]; linarith
          exact mul_le_mul h1 (hM _) (abs_nonneg _) zero_le_two
        · have hev' : Real.smoothTransition =ᶠ[𝓝 (2 * ((k : ℝ) + 1) * ρ x - 1)]
              (fun _ ↦ (1 : ℝ)) :=
            Filter.eventually_of_mem (Ioi_mem_nhds (not_le.mp hle2))
              fun s hs ↦ Real.smoothTransition.one_of_one_le (le_of_lt hs)
          rw [hev'.deriv_eq, deriv_const, mul_zero, zero_mul, abs_zero]
          positivity)
      (ae_of_all _ fun x ↦ by
        by_cases hx : 0 < ρ x
        · obtain ⟨N, hN⟩ := exists_nat_gt (ρ x)⁻¹
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
          have hk1 : (ρ x)⁻¹ < (k : ℝ) + 1 :=
            lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
          have hmul : 1 < ((k : ℝ) + 1) * ρ x := by
            have := mul_lt_mul_of_pos_right hk1 hx
            rwa [inv_mul_cancel₀ hx.ne'] at this
          have hev : Real.smoothTransition =ᶠ[𝓝 (2 * ((k : ℝ) + 1) * ρ x - 1)]
              (fun _ ↦ (1 : ℝ)) :=
            Filter.eventually_of_mem (Ioi_mem_nhds (by linarith))
              fun s hs ↦ Real.smoothTransition.one_of_one_le (le_of_lt hs)
          rw [hχ_deriv, hev.deriv_eq, deriv_const, mul_zero, zero_mul, zero_mul, zero_mul]
        · have h0 : ρ x = 0 := le_antisymm (not_lt.mp hx) (hρ.nonneg x)
          simp [h0])
  have hlim_rhs : Tendsto (fun k ↦ -(∫ x, χ k (ρ x) * δ g x ∂μ +
        ∫ x, (deriv (χ k) (ρ x) * ρ x) * bCoeff δ hδ x * g x ∂μ)) atTop
      (𝓝 (-(∫ x, δ g x ∂μ))) := by
    simpa [add_zero] using (hlim_rhs1.add hlim_rhs2).neg
  have heq := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun k ↦ (hstep k).symm)
  linarith

/-- $\mathrm{b}$-integration by parts for a real $\mathrm{b}$-vector field on
$\dot{C}^\infty(X; \mathbb{C})$: $\int_X (\delta u) \, dV / \rho =
-\int_X \mathrm{div}_{\mathrm{b}}(\delta) \, u \, dV / \rho$. -/
theorem bInt_realBVectorField (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (u : vanishingToInfiniteOrder ρ) :
    have hV : IsBVectorField ρ (Derivation.complexify δ) := by
      rcases hδ with ⟨g, hg⟩
      exact ⟨ContMDiffMap.ofReal g, by rw [Derivation.complexify_apply_ofReal, hg, map_mul]⟩
    bInt hρ (bVectorFieldOnVanishing ρ (Derivation.complexify δ) hV u) =
      -bInt hρ (mulOnVanishing ρ (ContMDiffMap.ofReal (bDiv δ hδ)) u) := by
  intro hV
  let _ : IsManifold (𝓡∂ (n + 1)) 2 X := IsManifold.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let μ := TauCeti.riemannianVolume (𝓡∂ (n + 1)) X
  let _ : IsLocallyFiniteMeasure μ :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡∂ (n + 1))
  let v := divRho hρ u
  have hdiv_eq : (divRho hρ (bVectorFieldOnVanishing ρ (Derivation.complexify δ) hV u)).1 =
      Derivation.complexify δ v.1 + ContMDiffMap.ofReal (bCoeff δ hδ) * v.1 := by
    apply eq_of_rho_mul_eq hρ
    rw [mul_divRho hρ, bVectorFieldOnVanishing_apply, ← mul_divRho hρ u,
      (Derivation.complexify δ).leibniz, Derivation.complexify_apply_ofReal,
      ← rho_mul_bCoeff δ hδ, map_mul]
    simp only [smul_eq_mul]
    ring
  have hreal_ibp : ∀ g : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯,
      ∫ x, (δ g x + bCoeff δ hδ x * g x) ∂μ = -∫ x, bDiv δ hδ x * g x ∂μ := fun g ↦ by
    have h1 : Integrable (fun x ↦ δ g x) μ :=
      (δ g).contMDiff.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun x ↦ bCoeff δ hδ x * g x) μ :=
      ((bCoeff δ hδ).contMDiff.continuous.mul g.contMDiff.continuous)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable (fun x ↦ g x * TauCeti.Manifold.divergence (𝓡∂ (n + 1))
        (realDerivationVectorField δ) x) μ :=
      (g.contMDiff.continuous.mul (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1)
        (by norm_num) (by norm_num)
        ((contMDiff_realDerivationVectorField δ).of_le (by simp))).continuous)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add h1 h2, integral_realBVectorField_eq_neg_mul_divergence hρ δ hδ g]
    have heq : (fun x ↦ bDiv δ hδ x * g x) =
        fun x ↦ g x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) (realDerivationVectorField δ) x -
          bCoeff δ hδ x * g x := by
      ext x; rw [bDiv_apply]; ring
    rw [heq, integral_sub h3 h2]
    ring
  simp only [bInt, hdiv_eq, divRho_mulOnVanishing]
  have hiL : Integrable (fun x ↦ (Derivation.complexify δ v.1 +
      ContMDiffMap.ofReal (bCoeff δ hδ) * v.1) x) μ :=
    (Derivation.complexify δ v.1 +
      ContMDiffMap.ofReal (bCoeff δ hδ) * v.1).contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiR : Integrable (fun x ↦ (ContMDiffMap.ofReal (bDiv δ hδ) * v.1) x) μ :=
    (ContMDiffMap.ofReal (bDiv δ hδ) * v.1).contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · have hcre1 := Complex.reCLM.integral_comp_comm hiL
    have hcre2 := Complex.reCLM.integral_comp_comm hiR
    simp only [Complex.reCLM_apply] at hcre1 hcre2
    change (∫ x, (Derivation.complexify δ v.1 +
        ContMDiffMap.ofReal (bCoeff δ hδ) * v.1) x ∂μ).re =
      -(∫ x, (ContMDiffMap.ofReal (bDiv δ hδ) * v.1) x ∂μ).re
    rw [← hcre1, ← hcre2]
    simp_rw [show ∀ x, ((Derivation.complexify δ v.1 +
        ContMDiffMap.ofReal (bCoeff δ hδ) * v.1) x).re =
        δ v.1.re x + bCoeff δ hδ x * v.1.re x from fun x ↦ by simp [Derivation.complexify_apply],
      show ∀ x, ((ContMDiffMap.ofReal (bDiv δ hδ) * v.1) x).re =
        bDiv δ hδ x * v.1.re x from fun x ↦ by simp]
    exact hreal_ibp v.1.re
  · have hcim1 := Complex.imCLM.integral_comp_comm hiL
    have hcim2 := Complex.imCLM.integral_comp_comm hiR
    simp only [Complex.imCLM_apply] at hcim1 hcim2
    change (∫ x, (Derivation.complexify δ v.1 +
        ContMDiffMap.ofReal (bCoeff δ hδ) * v.1) x ∂μ).im =
      -(∫ x, (ContMDiffMap.ofReal (bDiv δ hδ) * v.1) x ∂μ).im
    rw [← hcim1, ← hcim2]
    simp_rw [show ∀ x, ((Derivation.complexify δ v.1 +
        ContMDiffMap.ofReal (bCoeff δ hδ) * v.1) x).im =
        δ v.1.im x + bCoeff δ hδ x * v.1.im x from fun x ↦ by simp [Derivation.complexify_apply],
      show ∀ x, ((ContMDiffMap.ofReal (bDiv δ hδ) * v.1) x).im =
        bDiv δ hδ x * v.1.im x from fun x ↦ by simp]
    exact hreal_ibp v.1.im

/-- Formal-adjoint identity for a complex $\mathrm{b}$-vector field with respect to `bInner`. -/
theorem bInner_bVectorField_eq (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V)
    (u v : vanishingToInfiniteOrder ρ) :
    bInner hρ u (bVectorFieldOnVanishing ρ V hV v) =
      bInner hρ (bVectorFieldFormalAdjoint V hV u) v := by
  have hreal : ∀ (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ _) (hδ : IsRealBVectorField ρ δ),
      have hC : IsBVectorField ρ (Derivation.complexify δ) := by
        rcases hδ with ⟨g, hg⟩
        exact ⟨ContMDiffMap.ofReal g, by rw [Derivation.complexify_apply_ofReal, hg, map_mul]⟩
      bInner hρ u (bVectorFieldOnVanishing ρ (Derivation.complexify δ) hC v) =
        bInner hρ (-bVectorFieldOnVanishing ρ (Derivation.complexify δ) hC u -
          mulOnVanishing ρ (ContMDiffMap.ofReal (bDiv δ hδ)) u) v := fun δ hδ ↦ by
    intro hC
    have hconj_deriv : Derivation.complexify δ (ContMDiffMap.conj u.1) =
        ContMDiffMap.conj (Derivation.complexify δ u.1) := by
      ext x
      apply Complex.ext <;> simp [Derivation.complexify_apply]
    have hleib : mulVanishing (conjOnVanishing u)
        (bVectorFieldOnVanishing ρ (Derivation.complexify δ) hC v) =
        bVectorFieldOnVanishing ρ (Derivation.complexify δ) hC
          (mulVanishing (conjOnVanishing u) v) -
        mulVanishing (conjOnVanishing
          (bVectorFieldOnVanishing ρ (Derivation.complexify δ) hC u)) v := by
      apply Subtype.ext
      simp only [mulVanishing_coe, conjOnVanishing_coe, bVectorFieldOnVanishing_apply,
        Submodule.coe_sub]
      rw [(Derivation.complexify δ).leibniz, hconj_deriv]
      simp only [smul_eq_mul]; ring
    have hsub : ∀ a b : vanishingToInfiniteOrder ρ, bInt hρ (a - b) = bInt hρ a - bInt hρ b := by
      intro a b
      have h := bInt_add hρ (a - b) b
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    rw [bInner, hleib, hsub, bInt_realBVectorField hρ δ hδ]
    have hrhs : mulVanishing (conjOnVanishing
        (-bVectorFieldOnVanishing ρ (Derivation.complexify δ) hC u -
          mulOnVanishing ρ (ContMDiffMap.ofReal (bDiv δ hδ)) u)) v =
        -mulOnVanishing ρ (ContMDiffMap.ofReal (bDiv δ hδ))
            (mulVanishing (conjOnVanishing u) v) -
          mulVanishing (conjOnVanishing
            (bVectorFieldOnVanishing ρ (Derivation.complexify δ) hC u)) v := by
      apply Subtype.ext; ext x
      simp only [mulVanishing_coe, conjOnVanishing_coe, Submodule.coe_sub, Submodule.coe_neg,
        bVectorFieldOnVanishing_apply, mulOnVanishing_apply, ContMDiffMap.coe_mul,
        ContMDiffMap.conj_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg,
        ContMDiffMap.ofReal_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply,
        star_sub, star_neg, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [bInner, hrhs, hsub]
    have hneg : ∀ a : vanishingToInfiniteOrder ρ, bInt hρ (-a) = -bInt hρ a := fun a ↦ by
      simpa using bInt_smul hρ (-1 : ℂ) a
    rw [hneg]
  have hV_eq : V = Derivation.complexify V.re + Complex.I • Derivation.complexify V.im := by
    apply Derivation.ext_re_im <;> simp
  have hre : IsRealBVectorField ρ V.re := isRealBVectorField_re hV
  have him : IsRealBVectorField ρ V.im := isRealBVectorField_im hV
  have hCre : IsBVectorField ρ (Derivation.complexify V.re) := by
    rcases hre with ⟨g, hg⟩
    exact ⟨ContMDiffMap.ofReal g, by rw [Derivation.complexify_apply_ofReal, hg, map_mul]⟩
  have hCim : IsBVectorField ρ (Derivation.complexify V.im) := by
    rcases him with ⟨g, hg⟩
    exact ⟨ContMDiffMap.ofReal g, by rw [Derivation.complexify_apply_ofReal, hg, map_mul]⟩
  have hsplit_v : bVectorFieldOnVanishing ρ V hV v =
      bVectorFieldOnVanishing ρ (Derivation.complexify V.re) hCre v +
        Complex.I • bVectorFieldOnVanishing ρ (Derivation.complexify V.im) hCim v := by
    apply Subtype.ext
    simp only [bVectorFieldOnVanishing_apply, Submodule.coe_add, Submodule.coe_smul_of_tower]
    conv_lhs => rw [hV_eq]
    rfl
  have hsplit_adj : bVectorFieldFormalAdjoint V hV u =
      (-bVectorFieldOnVanishing ρ (Derivation.complexify V.re) hCre u -
        mulOnVanishing ρ (ContMDiffMap.ofReal (bDiv V.re hre)) u) +
      (-Complex.I) • (-bVectorFieldOnVanishing ρ (Derivation.complexify V.im) hCim u -
        mulOnVanishing ρ (ContMDiffMap.ofReal (bDiv V.im him)) u) := by
    apply Subtype.ext; ext x
    simp only [bVectorFieldFormalAdjoint_apply, conjBVectorField, add_apply, neg_apply,
      smul_apply, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_neg,
      Submodule.coe_smul_of_tower, bVectorFieldOnVanishing_apply, mulOnVanishing_apply,
      ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul,
      ContMDiffMap.conj_apply, ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply,
      complexBDiv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply,
      star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hsplit_v, bInner_add_right hρ, bInner_smul_right hρ,
    hreal V.re hre, hreal V.im him, hsplit_adj, bInner_add_left hρ, bInner_smul_left hρ]
  simp

end BDivergenceAdjoint

end Microlocal
