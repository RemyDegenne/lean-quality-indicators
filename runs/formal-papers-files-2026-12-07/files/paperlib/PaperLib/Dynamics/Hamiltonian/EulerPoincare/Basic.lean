module

public import PaperLib.Dynamics.RigidBody.FrameMotion
public import PaperLib.Optimization.Control.DiscreteMaximumPrinciple
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Euler–Poincaré, Lie–Poisson, and Left-Trivialized Cotangent Mechanics

Algebraic, geometric, and variational foundations for Euler–Poincaré and Lie–Poisson mechanics on
Lie algebras, Lie groups, Banach duals, and coordinate $\mathbb{R}^3$ models:

1. **Algebraic, continuous-dual, and cross-product coadjoint operators**:
   `PaperLib.LieAlgebra.coadjointOp`, `PaperLib.LieAlgebra.coadjointOpLinearMap`,
   self-annihilation `PaperLib.LieAlgebra.coadjointOp_self_apply`, bridge
   `PaperLib.LieAlgebra.coadjointOp_eq_neg_lie` to Mathlib's Lie module action on
   `Module.Dual` and `PaperLib.LieAlgebra.coadjointOp_eq_kirillovForm` to
   `Module.Dual.kirillovForm`, continuous-dual operator
   `PaperLib.Dynamics.continuousCoadjointOp`, and $\mathbb{R}^3$ cross-product specialization
   `PaperLib.Dynamics.crossAdCLM` with `PaperLib.Dynamics.dotDual`.
2. **Left-invariant Lagrangians on Lie groups**:
   `PaperLib.Dynamics.IsLeftInvariantLagrangian`, `PaperLib.Dynamics.reducedLieLagrangian`, and
   `PaperLib.Dynamics.leftInvariantLift` via `mulInvariantVectorField` and
   `mfderiv I I (p.proj⁻¹ * ·) p.proj p.2`, proving the reduction equivalence
   `PaperLib.Dynamics.isLeftInvariantLagrangian_iff` and exact round-trip recovery.
3. **Fundamental lemma of the calculus of variations, matrix Lin constraint, and forced
   controlled Lagrange–d'Alembert equivalence**:
   Infinite-dimensional Banach-space fundamental lemma
   `PaperLib.Dynamics.integral_strongDual_eq_zero_iff` via smooth scalar bump tests, the
   entrywise $C^2$ matrix Lin-constraint identity
   `PaperLib.Dynamics.hasDerivAt_matrix_lin_constraint` ($\delta(g^{-1}\dot{g}) =$
   $\dot{\eta} + [\omega,\eta]$ for $\eta = g^{-1}\delta g$), and the bidirectional forced
   Lagrange–d'Alembert equivalence `PaperLib.Dynamics.lagrange_dalembert_iff` (and controlled
   Lagrangian specialization `PaperLib.Dynamics.lagrange_dalembert_controlled_iff`).
4. **Controlled hyperregular Legendre transform, Lie–Poisson equivalence, and ODE isolation**:
   `PaperLib.Dynamics.controlledReducedHamiltonian`, envelope partial and joint Fréchet
   derivatives `PaperLib.Dynamics.hasFDerivAt_controlledReducedHamiltonian_fst` and
   `PaperLib.Dynamics.hasFDerivAt_controlledReducedHamiltonian`, forced Euler–Poincaré /
   Lie–Poisson equivalence `PaperLib.Dynamics.forced_eulerPoincare_iff_liePoisson`, and explicit
   first-order ODE isolation `PaperLib.Dynamics.forced_eulerPoincare_ode_isolation_iff`.
5. **Left-trivialized cotangent symplectic form on $\mathfrak{g} \times \mathfrak{g}^*$**:
   `PaperLib.Dynamics.leftTrivCotangentBilin`, alternating property
   `PaperLib.Dynamics.isAlt_leftTrivCotangentBilin`, nondegeneracy
   `PaperLib.Dynamics.separatingLeft_leftTrivCotangentBilin` and
   `PaperLib.Dynamics.nondegenerate_leftTrivCotangentBilin` over any free module, the Hamilton
   contraction equivalence `PaperLib.Dynamics.leftTrivCotangentBilin_eq_iff`, and concrete
   positive and negative benchmark witnesses on `Fin 3 → ℝ` (including a precessing axisymmetric
   rigid-body trajectory).

## Main definitions

* `PaperLib.LieAlgebra.coadjointOp`, `PaperLib.LieAlgebra.coadjointOpLinearMap`
* `PaperLib.Dynamics.continuousCoadjointOp`, `PaperLib.Dynamics.crossAdCLM`
* `PaperLib.Dynamics.IsLeftInvariantLagrangian`, `PaperLib.Dynamics.reducedLieLagrangian`,
  `PaperLib.Dynamics.leftInvariantLift`
* `PaperLib.Dynamics.controlledReducedHamiltonian`
* `PaperLib.Dynamics.leftTrivCotangentBilin`

## Main results

* `PaperLib.LieAlgebra.coadjointOp_self_apply`, `PaperLib.LieAlgebra.coadjointOp_eq_neg_lie`,
  `PaperLib.LieAlgebra.coadjointOp_eq_kirillovForm`
* `PaperLib.Dynamics.continuousCoadjointOp_crossAdCLM_dotDual`,
  `PaperLib.Dynamics.continuousCoadjointOp_crossAdCLM_dotDual_apply`
* `PaperLib.Dynamics.isLeftInvariantLagrangian_iff`,
  `PaperLib.Dynamics.isLeftInvariantLagrangian_leftInvariantLift`,
  `PaperLib.Dynamics.reducedLieLagrangian_leftInvariantLift`
* `PaperLib.Dynamics.integral_strongDual_eq_zero_iff`,
  `PaperLib.Dynamics.hasDerivAt_matrix_lin_constraint_of_entry`,
  `PaperLib.Dynamics.hasDerivAt_matrix_lin_constraint`,
  `PaperLib.Dynamics.lagrange_dalembert_iff`,
  `PaperLib.Dynamics.lagrange_dalembert_controlled_iff`
* `PaperLib.Dynamics.hasFDerivAt_controlledReducedHamiltonian_fst`,
  `PaperLib.Dynamics.hasFDerivAt_controlledReducedHamiltonian_of_differentiableAt`,
  `PaperLib.Dynamics.hasFDerivAt_controlledReducedHamiltonian`,
  `PaperLib.Dynamics.forced_eulerPoincare_iff_liePoisson`,
  `PaperLib.Dynamics.forced_eulerPoincare_iff_liePoisson_hasDerivAt`,
  `PaperLib.Dynamics.forced_eulerPoincare_ode_isolation_iff`
* `PaperLib.Dynamics.isAlt_leftTrivCotangentBilin`,
  `PaperLib.Dynamics.separatingLeft_leftTrivCotangentBilin`,
  `PaperLib.Dynamics.nondegenerate_leftTrivCotangentBilin`,
  `PaperLib.Dynamics.leftTrivCotangentBilin_eq_iff`
* Witnesses: `PaperLib.Dynamics.exists_precessing_rigidBody_lagrange_dalembert`,
  `PaperLib.Dynamics.not_leftTrivCotangentBilin_fin3_without_coadjoint`,
  `PaperLib.Dynamics.not_isAlt_leftTrivCotangentBilin_hadamard`

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer, New York, 1989,
  doi:10.1007/978-1-4757-2063-1.
* D. D. Holm, J. E. Marsden, and T. S. Ratiu, *The Euler–Poincaré Equations and Semidirect
  Products with Applications to Continuum Theories*, Adv. Math. 137 (1998), 1–81,
  doi:10.1006/aima.1998.1721.
-/

public section

noncomputable section

open scoped Manifold Matrix Topology

/-! ### 1. Algebraic, continuous-dual, and cross-product coadjoint operators -/

namespace PaperLib.LieAlgebra

section CoadjointOp

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The algebraic **coadjoint operator** $\mathrm{ad}^*_\omega \mu = \mu \circ \mathrm{ad}_\omega$
on the dual `Module.Dual R L` of a Lie algebra `L`, characterized by
$\langle \mathrm{ad}^*_\omega \mu, \eta \rangle = \mu([\omega, \eta])$. -/
@[expose] def coadjointOp (ω : L) (μ : Module.Dual R L) : Module.Dual R L :=
  μ.comp (_root_.LieAlgebra.ad R L ω)

/-- Defining formula for `PaperLib.LieAlgebra.coadjointOp`. -/
theorem coadjointOp_def (ω : L) (μ : Module.Dual R L) :
    coadjointOp ω μ = μ.comp (_root_.LieAlgebra.ad R L ω) :=
  rfl

@[simp, grind =]
theorem coadjointOp_apply (ω : L) (μ : Module.Dual R L) (η : L) :
    coadjointOp ω μ η = μ ⁅ω, η⁆ :=
  rfl

/-- `PaperLib.LieAlgebra.coadjointOp` bundled as an `R`-bilinear map
`L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L`. -/
@[expose] def coadjointOpLinearMap : L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L where
  toFun ω :=
    { toFun := coadjointOp ω
      map_add' := fun μ₁ μ₂ ↦ by ext η; simp
      map_smul' := fun c μ ↦ by ext η; simp }
  map_add' ω₁ ω₂ := by ext μ η; simp [add_lie]
  map_smul' c ω := by ext μ η; simp [smul_lie]

/-- Defining formula for `PaperLib.LieAlgebra.coadjointOpLinearMap`. -/
theorem coadjointOpLinearMap_def (ω : L) (μ : Module.Dual R L) :
    coadjointOpLinearMap ω μ = coadjointOp ω μ :=
  rfl

@[simp, grind =]
theorem coadjointOpLinearMap_apply (ω : L) (μ : Module.Dual R L) :
    coadjointOpLinearMap ω μ = coadjointOp ω μ :=
  rfl

@[simp]
theorem coadjointOp_zero_left (μ : Module.Dual R L) :
    coadjointOp (0 : L) μ = 0 := by
  ext η; simp

@[simp]
theorem coadjointOp_zero_right (ω : L) :
    coadjointOp ω (0 : Module.Dual R L) = 0 :=
  map_zero (coadjointOpLinearMap ω)

theorem coadjointOp_add_left (ω₁ ω₂ : L) (μ : Module.Dual R L) :
    coadjointOp (ω₁ + ω₂) μ = coadjointOp ω₁ μ + coadjointOp ω₂ μ := by
  ext η; simp [add_lie]

theorem coadjointOp_add_right (ω : L) (μ₁ μ₂ : Module.Dual R L) :
    coadjointOp ω (μ₁ + μ₂) = coadjointOp ω μ₁ + coadjointOp ω μ₂ :=
  map_add (coadjointOpLinearMap ω) μ₁ μ₂

theorem coadjointOp_smul_left (c : R) (ω : L) (μ : Module.Dual R L) :
    coadjointOp (c • ω) μ = c • coadjointOp ω μ := by
  ext η; simp [smul_lie]

theorem coadjointOp_smul_right (c : R) (ω : L) (μ : Module.Dual R L) :
    coadjointOp ω (c • μ) = c • coadjointOp ω μ :=
  map_smul (coadjointOpLinearMap ω) c μ

/-- Evaluating $\mathrm{ad}^*_\omega \mu$ at $\omega$ itself vanishes because
$[\omega, \omega] = 0$. Geometrically, this expresses conservation of $\langle \mu, \omega \rangle$
along pure coadjoint motion with constant $\omega$. -/
theorem coadjointOp_self_apply (ω : L) (μ : Module.Dual R L) :
    coadjointOp ω μ ω = 0 := by
  rw [coadjointOp_apply, lie_self, map_zero]

/-- Bridge to Mathlib's contragredient Lie module action `⁅ω, μ⁆` on `Module.Dual R L`
(`⁅ω, μ⁆ η = -μ ⁅ω, η⁆`): `coadjointOp ω μ = -⁅ω, μ⁆`. -/
theorem coadjointOp_eq_neg_lie (ω : L) (μ : Module.Dual R L) :
    coadjointOp ω μ = -⁅ω, μ⁆ := by
  ext η
  rw [coadjointOp_apply, LinearMap.neg_apply, Module.Dual.lie_apply, neg_neg]

/-- Bridge to `Module.Dual.kirillovForm`: `coadjointOp ω μ = μ.kirillovForm ω`. -/
theorem coadjointOp_eq_kirillovForm (ω : L) (μ : Module.Dual R L) :
    coadjointOp ω μ = μ.kirillovForm ω := by
  ext η; simp

end CoadjointOp

end PaperLib.LieAlgebra

namespace PaperLib.Dynamics

open _root_.Dynamics

section ContinuousCoadjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous-dual **coadjoint operator** $\mathrm{ad}^*_\omega \mu = \mu \circ \mathrm{ad}_\omega$
on `StrongDual ℝ E` associated to a continuous bilinear Lie bracket
`adCLM : E →L[ℝ] E →L[ℝ] E`. -/
@[expose] def continuousCoadjointOp (adCLM : E →L[ℝ] E →L[ℝ] E) (ω : E) (μ : StrongDual ℝ E) :
    StrongDual ℝ E :=
  μ.comp (adCLM ω)

/-- Defining formula for `PaperLib.Dynamics.continuousCoadjointOp`. -/
theorem continuousCoadjointOp_def (adCLM : E →L[ℝ] E →L[ℝ] E) (ω : E) (μ : StrongDual ℝ E) :
    continuousCoadjointOp adCLM ω μ = μ.comp (adCLM ω) :=
  rfl

@[simp, grind =]
theorem continuousCoadjointOp_apply (adCLM : E →L[ℝ] E →L[ℝ] E) (ω : E) (μ : StrongDual ℝ E)
    (η : E) :
    continuousCoadjointOp adCLM ω μ η = μ (adCLM ω η) :=
  rfl

@[simp]
theorem continuousCoadjointOp_zero_left (adCLM : E →L[ℝ] E →L[ℝ] E) (μ : StrongDual ℝ E) :
    continuousCoadjointOp adCLM 0 μ = 0 := by
  ext η; simp

@[simp]
theorem continuousCoadjointOp_zero_right (adCLM : E →L[ℝ] E →L[ℝ] E) (ω : E) :
    continuousCoadjointOp adCLM ω 0 = 0 := by
  ext η; simp

theorem continuousCoadjointOp_add_left (adCLM : E →L[ℝ] E →L[ℝ] E) (ω₁ ω₂ : E)
    (μ : StrongDual ℝ E) :
    continuousCoadjointOp adCLM (ω₁ + ω₂) μ =
      continuousCoadjointOp adCLM ω₁ μ + continuousCoadjointOp adCLM ω₂ μ := by
  ext η; simp [map_add]

theorem continuousCoadjointOp_add_right (adCLM : E →L[ℝ] E →L[ℝ] E) (ω : E)
    (μ₁ μ₂ : StrongDual ℝ E) :
    continuousCoadjointOp adCLM ω (μ₁ + μ₂) =
      continuousCoadjointOp adCLM ω μ₁ + continuousCoadjointOp adCLM ω μ₂ := by
  ext η; simp

theorem continuousCoadjointOp_smul_left (adCLM : E →L[ℝ] E →L[ℝ] E) (c : ℝ) (ω : E)
    (μ : StrongDual ℝ E) :
    continuousCoadjointOp adCLM (c • ω) μ = c • continuousCoadjointOp adCLM ω μ := by
  ext η; simp [map_smul]

theorem continuousCoadjointOp_smul_right (adCLM : E →L[ℝ] E →L[ℝ] E) (c : ℝ) (ω : E)
    (μ : StrongDual ℝ E) :
    continuousCoadjointOp adCLM ω (c • μ) = c • continuousCoadjointOp adCLM ω μ := by
  ext η; simp

/-- If `adCLM ω ω = 0`, then `continuousCoadjointOp adCLM ω μ` vanishes at `ω`. -/
theorem continuousCoadjointOp_self_apply {adCLM : E →L[ℝ] E →L[ℝ] E} {ω : E}
    (hω : adCLM ω ω = 0) (μ : StrongDual ℝ E) :
    continuousCoadjointOp adCLM ω μ ω = 0 := by
  rw [continuousCoadjointOp_apply, hω, map_zero]

/-- Continuity of `x ↦ continuousCoadjointOp adCLM (ω x) (μ x)` along continuous curves on any
real normed space `E` (requiring no finite-dimensionality hypothesis). -/
theorem ContinuousOn.continuousCoadjointOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} (adCLM : E →L[ℝ] E →L[ℝ] E) {ω : X → E} {μ : X → StrongDual ℝ E}
    (hω : ContinuousOn ω s) (hμ : ContinuousOn μ s) :
    ContinuousOn (fun x ↦ continuousCoadjointOp adCLM (ω x) (μ x)) s := by
  rw [← contDiffOn_zero (𝕜 := ℝ)] at hω hμ ⊢
  exact hμ.clm_comp (adCLM.contDiff.comp_contDiffOn hω)

end ContinuousCoadjoint

section CrossAdCLM

/-- Continuous bilinear Lie-bracket operator `crossAdCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ]
(Fin 3 → ℝ)` sending `ω ↦ (η ↦ ω ⨯₃ η)`, modeling the adjoint representation of
$\mathfrak{so}(3) \cong \mathbb{R}^3$. -/
@[expose] def crossAdCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).smulRight
      (ContinuousLinearMap.pi ![0, -ContinuousLinearMap.proj 2, ContinuousLinearMap.proj 1]) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).smulRight
      (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 2, 0, -ContinuousLinearMap.proj 0]) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).smulRight
      (ContinuousLinearMap.pi ![-ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0, 0])

/-- Defining formula for `PaperLib.Dynamics.crossAdCLM`. -/
theorem crossAdCLM_def :
    crossAdCLM =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).smulRight
          (ContinuousLinearMap.pi ![0, -ContinuousLinearMap.proj 2, ContinuousLinearMap.proj 1]) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).smulRight
          (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 2, 0, -ContinuousLinearMap.proj 0]) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).smulRight
          (ContinuousLinearMap.pi ![-ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0, 0]) :=
  rfl

@[simp, grind =]
theorem crossAdCLM_apply (ω η : Fin 3 → ℝ) :
    crossAdCLM ω η = ω ⨯₃ η := by
  ext i
  fin_cases i <;>
    simp [crossAdCLM, crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two] <;>
    ring

theorem crossAdCLM_self (ω : Fin 3 → ℝ) :
    crossAdCLM ω ω = 0 := by
  rw [crossAdCLM_apply, cross_self]

theorem crossAdCLM_skew (ω η : Fin 3 → ℝ) :
    crossAdCLM ω η = -crossAdCLM η ω := by
  rw [crossAdCLM_apply, crossAdCLM_apply, ← neg_cross]

/-- `PaperLib.Dynamics.dotDual` agrees with the coordinate dot product `⬝ᵥ`. -/
theorem dotDual_eq_dotProduct {ι : Type*} [Fintype ι] (μ η : ι → ℝ) :
    dotDual μ η = μ ⬝ᵥ η :=
  dotDual_apply μ η

/-- `PaperLib.Dynamics.dotDual` is injective on `ι → ℝ`. -/
theorem dotDual_injective {ι : Type*} [Fintype ι] :
    Function.Injective (dotDual (ι := ι)) := by
  classical
  intro u v huv
  ext i
  have hi := DFunLike.congr_fun huv (Pi.single i 1)
  rwa [dotDual_single, dotDual_single] at hi

@[simp]
theorem dotDual_inj {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    dotDual u = dotDual v ↔ u = v :=
  dotDual_injective.eq_iff

private lemma dotProduct_cross_eq_cross_dotProduct (ω μ η : Fin 3 → ℝ) :
    μ ⬝ᵥ (ω ⨯₃ η) = (μ ⨯₃ ω) ⬝ᵥ η := by
  simp only [dotProduct, Fin.sum_univ_three, crossProduct_apply_zero, crossProduct_apply_one,
    crossProduct_apply_two]
  ring

private lemma cross_dotProduct_eq_neg_cross_dotProduct (ω μ η : Fin 3 → ℝ) :
    (μ ⨯₃ ω) ⬝ᵥ η = -(ω ⨯₃ μ) ⬝ᵥ η := by
  rw [← neg_cross ω μ, neg_dotProduct]

/-- **Cross-product specialization of the continuous coadjoint operator** on `Fin 3 → ℝ`:
under the coordinate pairing `PaperLib.Dynamics.dotDual μ = (μ ⬝ᵥ ·)`,
`continuousCoadjointOp crossAdCLM ω` evaluates at `η` as `(μ ⨯₃ ω) ⬝ᵥ η`. -/
theorem continuousCoadjointOp_crossAdCLM_dotDual_apply (ω μ η : Fin 3 → ℝ) :
    continuousCoadjointOp crossAdCLM ω (dotDual μ) η = (μ ⨯₃ ω) ⬝ᵥ η := by
  rw [continuousCoadjointOp_apply, crossAdCLM_apply, dotDual_eq_dotProduct,
    dotProduct_cross_eq_cross_dotProduct]

/-- Negated-order cross-product evaluation of `continuousCoadjointOp crossAdCLM`:
`continuousCoadjointOp crossAdCLM ω (dotDual μ) η = -(ω ⨯₃ μ) ⬝ᵥ η`. -/
theorem continuousCoadjointOp_crossAdCLM_dotDual_apply_eq_neg (ω μ η : Fin 3 → ℝ) :
    continuousCoadjointOp crossAdCLM ω (dotDual μ) η = -(ω ⨯₃ μ) ⬝ᵥ η := by
  rw [continuousCoadjointOp_crossAdCLM_dotDual_apply, cross_dotProduct_eq_neg_cross_dotProduct]

/-- Functional identity for `continuousCoadjointOp crossAdCLM` on `dotDual μ`:
$\mathrm{ad}^*_\omega(\mu \cdot) = (\mu \times \omega) \cdot$. -/
@[simp]
theorem continuousCoadjointOp_crossAdCLM_dotDual (ω μ : Fin 3 → ℝ) :
    continuousCoadjointOp crossAdCLM ω (dotDual μ) = dotDual (μ ⨯₃ ω) := by
  ext η
  rw [continuousCoadjointOp_crossAdCLM_dotDual_apply, dotDual_eq_dotProduct]

end CrossAdCLM

/-! ### 2. Left-invariant Lagrangians on Lie groups -/

section LeftInvariantLagrangian

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- A Lagrangian `L : TangentBundle I G → ℝ` on a Lie group `G` is **left-invariant** if it is
invariant under the tangent lift `tangentMap I I (g * ·)` of left multiplication by every
`g : G`. -/
@[expose] def IsLeftInvariantLagrangian (L : TangentBundle I G → ℝ) : Prop :=
  ∀ (g : G) (p : TangentBundle I G), L (tangentMap I I (g * ·) p) = L p

/-- Defining formula for `PaperLib.Dynamics.IsLeftInvariantLagrangian`. -/
theorem isLeftInvariantLagrangian_def (L : TangentBundle I G → ℝ) :
    IsLeftInvariantLagrangian I G L ↔
      ∀ (g : G) (p : TangentBundle I G), L (tangentMap I I (g * ·) p) = L p :=
  Iff.rfl

/-- The **reduced Lie-algebra Lagrangian** $\ell : \mathfrak{g} \to \mathbb{R}$ induced by
evaluating `L : TangentBundle I G → ℝ` at the identity fiber `⟨1, ω⟩`. -/
@[expose] def reducedLieLagrangian (L : TangentBundle I G → ℝ) (ω : GroupLieAlgebra I G) : ℝ :=
  L ⟨1, ω⟩

/-- Defining formula for `PaperLib.Dynamics.reducedLieLagrangian`. -/
theorem reducedLieLagrangian_def (L : TangentBundle I G → ℝ) (ω : GroupLieAlgebra I G) :
    reducedLieLagrangian I G L ω = L ⟨1, ω⟩ :=
  rfl

@[simp, grind =]
theorem reducedLieLagrangian_apply (L : TangentBundle I G → ℝ) (ω : GroupLieAlgebra I G) :
    reducedLieLagrangian I G L ω = L ⟨1, ω⟩ :=
  rfl

/-- The **left-invariant lift** `TG → ℝ` of a reduced Lie-algebra function
`ℓ : GroupLieAlgebra I G → ℝ` along left translation to the identity. -/
@[expose] def leftInvariantLift (ℓ : GroupLieAlgebra I G → ℝ) (p : TangentBundle I G) : ℝ :=
  ℓ (mfderiv I I (p.proj⁻¹ * ·) p.proj p.2)

/-- Defining formula for `PaperLib.Dynamics.leftInvariantLift`. -/
theorem leftInvariantLift_def (ℓ : GroupLieAlgebra I G → ℝ) (p : TangentBundle I G) :
    leftInvariantLift I G ℓ p = ℓ (mfderiv I I (p.proj⁻¹ * ·) p.proj p.2) :=
  rfl

@[simp, grind =]
theorem leftInvariantLift_apply (ℓ : GroupLieAlgebra I G → ℝ) (p : TangentBundle I G) :
    leftInvariantLift I G ℓ p = ℓ (mfderiv I I (p.proj⁻¹ * ·) p.proj p.2) :=
  rfl

section ContMDiffMul

variable [ContMDiffMul I 1 G]

/-- Every left-invariant Lagrangian factors through `reducedLieLagrangian` and the left-translated
Lie-algebra component `mfderiv I I (p.proj⁻¹ * ·) p.proj p.2`. -/
theorem IsLeftInvariantLagrangian.eq_reducedLieLagrangian {L : TangentBundle I G → ℝ}
    (hL : IsLeftInvariantLagrangian I G L) (p : TangentBundle I G) :
    L p = reducedLieLagrangian I G L (mfderiv I I (p.proj⁻¹ * ·) p.proj p.2) := by
  rcases p with ⟨g, v⟩
  let ω : GroupLieAlgebra I G := mfderiv I I (g⁻¹ * ·) g v
  have hω : (⟨(1 : G), ω⟩ : TangentBundle I G) =
      ⟨1, mulInvariantVectorField (I := I) (G := G) ω 1⟩ :=
    congrArg (Bundle.TotalSpace.mk' E (1 : G)) (mulInvariantVectorField_one ω).symm
  have hp : tangentMap I I (g * ·) ⟨(1 : G), ω⟩ = ⟨g, v⟩ := by
    rw [hω]
    change (⟨g * 1, mfderiv I I (fun y : G ↦ g * y) 1
      (mulInvariantVectorField (I := I) (G := G) ω 1)⟩ : TangentBundle I G) = ⟨g, v⟩
    rw [mfderiv_mul_left_mulInvariantVectorField, mul_one,
      TauCeti.mulInvariantVectorField_mfderiv_inv_mul]
  calc L ⟨g, v⟩
      = L (tangentMap I I (g * ·) ⟨(1 : G), ω⟩) := congrArg L hp.symm
    _ = reducedLieLagrangian I G L ω := hL g _

/-- On `⟨g, mulInvariantVectorField ω g⟩`, any left-invariant Lagrangian evaluates to
`reducedLieLagrangian I G L ω`. -/
theorem IsLeftInvariantLagrangian.apply_mulInvariantVectorField {L : TangentBundle I G → ℝ}
    (hL : IsLeftInvariantLagrangian I G L) (g : G) (ω : GroupLieAlgebra I G) :
    L ⟨g, mulInvariantVectorField (I := I) (G := G) ω g⟩ = reducedLieLagrangian I G L ω := by
  rw [hL.eq_reducedLieLagrangian, TauCeti.mfderiv_inv_mul_mulInvariantVectorField]

/-- Pulling any reduced function `ℓ : GroupLieAlgebra I G → ℝ` back along left translation to the
identity produces a left-invariant Lagrangian on `TG`. -/
theorem isLeftInvariantLagrangian_comp_mfderiv_inv_mul (ℓ : GroupLieAlgebra I G → ℝ) :
    IsLeftInvariantLagrangian I G (fun p ↦ ℓ (mfderiv I I (p.proj⁻¹ * ·) p.proj p.2)) := by
  intro g p
  rcases p with ⟨h, w⟩
  have hcomp : ((g * h)⁻¹ * ·) ∘ (g * ·) = (h⁻¹ * ·) := by
    funext x
    simp [mul_assoc]
  have hd1 : MDifferentiableAt I I ((g * h)⁻¹ * ·) (g * h) := mdifferentiableAt_mul_left
  have hd2 : MDifferentiableAt I I (g * ·) h := mdifferentiableAt_mul_left
  change ℓ (mfderiv I I ((g * h)⁻¹ * ·) (g * h) (mfderiv I I (g * ·) h w)) =
    ℓ (mfderiv I I (h⁻¹ * ·) h w)
  have h1 : (mfderiv I I ((g * h)⁻¹ * ·) (g * h) (mfderiv I I (g * ·) h w) : E) =
      (mfderiv I I (((g * h)⁻¹ * ·) ∘ (g * ·)) h w : E) :=
    (mfderiv_comp_apply h hd1 hd2 w).symm
  have h2 : (mfderiv I I (((g * h)⁻¹ * ·) ∘ (g * ·)) h w : E) =
      (mfderiv I I (h⁻¹ * ·) h w : E) :=
    congrArg (fun φ : G → G ↦ (mfderiv I I φ h w : E)) hcomp
  exact congrArg ℓ (h1.trans h2)

/-- `PaperLib.Dynamics.leftInvariantLift I G ℓ` is always left-invariant. -/
theorem isLeftInvariantLagrangian_leftInvariantLift (ℓ : GroupLieAlgebra I G → ℝ) :
    IsLeftInvariantLagrangian I G (leftInvariantLift I G ℓ) :=
  isLeftInvariantLagrangian_comp_mfderiv_inv_mul I G ℓ

/-- **Left-invariant Lagrangian reduction characterization**: a Lagrangian `L : TG → ℝ` is
left-invariant if and only if for every `p : TG`, `L p` equals its reduced Lie-algebra Lagrangian
evaluated on `mfderiv I I (p.proj⁻¹ * ·) p.proj p.2`. -/
theorem isLeftInvariantLagrangian_iff (L : TangentBundle I G → ℝ) :
    IsLeftInvariantLagrangian I G L ↔
      ∀ p : TangentBundle I G,
        L p = reducedLieLagrangian I G L (mfderiv I I (p.proj⁻¹ * ·) p.proj p.2) := by
  refine ⟨fun hL ↦ hL.eq_reducedLieLagrangian, fun h ↦ ?_⟩
  have hfun : L = fun p ↦ reducedLieLagrangian I G L (mfderiv I I (p.proj⁻¹ * ·) p.proj p.2) :=
    funext h
  rw [hfun]
  exact isLeftInvariantLagrangian_comp_mfderiv_inv_mul I G (reducedLieLagrangian I G L)

end ContMDiffMul

/-- Round-trip identity: the reduced Lie-algebra Lagrangian of
`fun p ↦ ℓ (mfderiv I I (p.proj⁻¹ * ·) p.proj p.2)` recovers `ℓ`. -/
@[simp]
theorem reducedLieLagrangian_comp_mfderiv_inv_mul (ℓ : GroupLieAlgebra I G → ℝ) :
    reducedLieLagrangian I G (fun p ↦ ℓ (mfderiv I I (p.proj⁻¹ * ·) p.proj p.2)) = ℓ := by
  funext ω
  rw [reducedLieLagrangian_def]
  have hid : ((1 : G)⁻¹ * ·) = id := funext fun x ↦ by simp
  have h1 : (mfderiv I I ((1 : G)⁻¹ * ·) (1 : G) ω : E) =
      (mfderiv I I id (1 : G) ω : E) :=
    congrArg (fun φ : G → G ↦ (mfderiv I I φ (1 : G) ω : E)) hid
  have h2 : (mfderiv I I id (1 : G) ω : E) = ω := by
    rw [mfderiv_id, ContinuousLinearMap.id_apply]
  exact congrArg ℓ (h1.trans h2)

/-- Round-trip identity for `PaperLib.Dynamics.leftInvariantLift`. -/
@[simp]
theorem reducedLieLagrangian_leftInvariantLift (ℓ : GroupLieAlgebra I G → ℝ) :
    reducedLieLagrangian I G (leftInvariantLift I G ℓ) = ℓ :=
  reducedLieLagrangian_comp_mfderiv_inv_mul I G ℓ

end LeftInvariantLagrangian

/-! ### 3. Fundamental lemma of calculus of variations, Lin constraint & Lagrange–d'Alembert -/

section FLCV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fundamental Lemma of the Calculus of Variations** on `[a, b]` (`a < b`) for an arbitrary
real normed space `E` (with zero finite-dimensionality assumption): a continuous dual curve
`φ : ℝ → StrongDual ℝ E` on `[a, b]` pairs to zero in `∫ t in a..b, φ t (η t)` against every
smooth test curve `η : ℝ → E` vanishing at `a` and `b` if and only if `φ` vanishes identically on
`[a, b]`. -/
theorem integral_strongDual_eq_zero_iff {a b : ℝ} (hab : a < b)
    {φ : ℝ → StrongDual ℝ E} (hφ : ContinuousOn φ (Set.Icc a b)) :
    (∀ η : ℝ → E, ContDiff ℝ (⊤ : ℕ∞) η → η a = 0 → η b = 0 →
      ∫ t in a..b, φ t (η t) = 0) ↔
      ∀ t ∈ Set.Icc a b, φ t = 0 := by
  refine ⟨fun hint ↦ ?_, fun hzero η _ _ _ ↦ ?_⟩
  · have hIoo : ∀ t₀ ∈ Set.Ioo a b, φ t₀ = 0 := by
      intro t₀ ht₀
      ext v
      change φ t₀ v = 0
      have not_pos (w : E) : ¬ (0 < φ t₀ w) := by
        intro hpos
        let ψ : ℝ → ℝ := fun t ↦ φ t w
        have hψ_cont : ContinuousOn ψ (Set.Icc a b) :=
          (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp_continuousOn hφ
        have hψ_at : ContinuousAt ψ t₀ :=
          (hψ_cont t₀ (Set.Ioo_subset_Icc_self ht₀)).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
        have hnhds : {t | 0 < ψ t} ∩ Set.Ioo a b ∈ 𝓝 t₀ :=
          Filter.inter_mem (hψ_at.preimage_mem_nhds (Ioi_mem_nhds hpos))
            (Ioo_mem_nhds ht₀.1 ht₀.2)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
        let r : ℝ := δ / 2
        have hr : 0 < r := half_pos hδ
        have hrδ : r < δ := half_lt_self hδ
        let B : ContDiffBump t₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
        let η : ℝ → E := fun t ↦ B t • w
        have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η := B.contDiff.smul contDiff_const
        have hBa : B a = 0 := by
          apply B.zero_of_le_dist
          by_contra hlt
          push Not at hlt
          have ha_mem : a ∈ Metric.ball t₀ δ :=
            Metric.ball_subset_ball hrδ.le (Metric.mem_ball.mpr hlt)
          exact lt_irrefl a (hball ha_mem).2.1
        have hBb : B b = 0 := by
          apply B.zero_of_le_dist
          by_contra hlt
          push Not at hlt
          have hb_mem : b ∈ Metric.ball t₀ δ :=
            Metric.ball_subset_ball hrδ.le (Metric.mem_ball.mpr hlt)
          exact lt_irrefl b (hball hb_mem).2.2
        have hηa : η a = 0 := by simp [η, hBa]
        have hηb : η b = 0 := by simp [η, hBb]
        have hzero_int := hint η hη_smooth hηa hηb
        have heval : ∀ t, φ t (η t) = B t * ψ t := fun t ↦ by
          simp [η, ψ, map_smul, smul_eq_mul]
        simp_rw [heval] at hzero_int
        have hf_cont : ContinuousOn (fun t ↦ B t * ψ t) (Set.Icc a b) :=
          B.continuous.continuousOn.mul hψ_cont
        have hf_nonneg : ∀ t ∈ Set.Ioc a b, 0 ≤ B t * ψ t := by
          intro t _
          by_cases ht_ball : dist t t₀ < r
          · have ht_δ : t ∈ Metric.ball t₀ δ :=
              Metric.ball_subset_ball hrδ.le (Metric.mem_ball.mpr ht_ball)
            exact mul_nonneg B.nonneg (hball ht_δ).1.le
          · push Not at ht_ball
            rw [B.zero_of_le_dist ht_ball, zero_mul]
        have hf_pos : 0 < B t₀ * ψ t₀ := by
          have hBt₀ : B t₀ = 1 :=
            B.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
          rw [hBt₀, one_mul]
          exact hpos
        have hpos_int : 0 < ∫ t in a..b, B t * ψ t :=
          intervalIntegral.integral_pos hab hf_cont hf_nonneg
            ⟨t₀, Set.Ioo_subset_Icc_self ht₀, hf_pos⟩
        exact hpos_int.ne' hzero_int
      have hle1 : φ t₀ v ≤ 0 := le_of_not_gt (not_pos v)
      have hle2 : 0 ≤ φ t₀ v := by
        have h := le_of_not_gt (not_pos (-v))
        simpa only [map_neg, Left.neg_nonpos_iff] using h
      exact le_antisymm hle1 hle2
    intro t ht
    have hmem_clos : t ∈ closure (Set.Ioo a b) := by
      rwa [closure_Ioo hab.ne]
    have hne : (𝓝[Set.Ioo a b] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_clos
    have htend1 : Filter.Tendsto φ (𝓝[Set.Ioo a b] t) (𝓝 (φ t)) :=
      (hφ t ht).mono Set.Ioo_subset_Icc_self
    have htend2 : Filter.Tendsto φ (𝓝[Set.Ioo a b] t) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun s hs ↦ (hIoo s hs).symm))
    exact tendsto_nhds_unique htend1 htend2
  · have hcongr : Set.EqOn (fun t ↦ φ t (η t)) (fun _ ↦ (0 : ℝ)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      intro t ht
      simp [hzero t ht]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

end FLCV

section MatrixLinConstraint

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma matrix_eq_sum_single (M : Matrix n n ℝ) :
    (∑ i : n, ∑ j : n, M i j • Matrix.single i j (1 : ℝ)) = M := by
  ext a b
  simp [Matrix.single, Matrix.sum_apply, ite_and]

/-- Entrywise derivative of the matrix inverse `(c s)⁻¹` at an invertible point `IsUnit (c t₀)`. -/
private lemma hasDerivAt_matrix_inv_entry {c : ℝ → Matrix n n ℝ} {c' : Matrix n n ℝ} {t₀ : ℝ}
    (hunit : IsUnit (c t₀)) (hc : ∀ i j, HasDerivAt (fun s ↦ c s i j) (c' i j) t₀) (i j : n) :
    HasDerivAt (fun s ↦ (c s)⁻¹ i j) ((-((c t₀)⁻¹ * c' * (c t₀)⁻¹)) i j) t₀ := by
  open scoped Matrix.Norms.Operator in
  have hc_mat : HasDerivAt c c' t₀ := by
    have hsum : HasDerivAt (fun s ↦ ∑ a : n, ∑ b : n, c s a b • Matrix.single a b (1 : ℝ))
        (∑ a : n, ∑ b : n, c' a b • Matrix.single a b (1 : ℝ)) t₀ :=
      HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ (hc a b).smul_const _
    simpa only [matrix_eq_sum_single] using hsum
  open scoped Matrix.Norms.Operator in
  let u : (Matrix n n ℝ)ˣ := hunit.unit
  have hu_val : (u : Matrix n n ℝ) = c t₀ := IsUnit.unit_spec hunit
  have hu_inv : (↑u⁻¹ : Matrix n n ℝ) = (c t₀)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu_val, Ring.inverse_unit]
  open scoped Matrix.Norms.Operator in
  have hinv_fderiv : HasFDerivAt (fun M : Matrix n n ℝ ↦ M⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (c t₀)⁻¹ (c t₀)⁻¹) (c t₀) := by
    have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu_val, hu_inv] at h1
    convert h1 using 1
    exact funext Matrix.nonsing_inv_eq_ringInverse
  open scoped Matrix.Norms.Operator in
  have hinv_mat : HasDerivAt (fun s ↦ (c s)⁻¹) (-((c t₀)⁻¹ * c' * (c t₀)⁻¹)) t₀ := by
    refine (hinv_fderiv.comp_hasDerivAt t₀ hc_mat).congr_deriv ?_
    simp [Matrix.mul_assoc]
  open scoped Matrix.Norms.Operator in
  let projCLM : Matrix n n ℝ →L[ℝ] ℝ :=
    { toLinearMap := Matrix.entryLinearMap ℝ ℝ i j
      cont := continuous_id.matrix_elem i j }
  exact projCLM.hasFDerivAt.comp_hasDerivAt t₀ hinv_mat

/-- Symmetry of mixed partial derivatives at `(0, t)` for a $C^2$ scalar function on `ℝ × ℝ`. -/
private lemma mixed_partial_comm_at_zero {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (fun ε ↦ deriv (fun s ↦ f (ε, s)) t)
      (fderiv ℝ (fderiv ℝ f) (0, t) (1, 0) (0, 1)) 0 ∧
    HasDerivAt (fun s ↦ deriv (fun ε ↦ f (ε, s)) 0)
      (fderiv ℝ (fderiv ℝ f) (0, t) (1, 0) (0, 1)) t := by
  have hd_all : Differentiable ℝ f := hf.differentiable (by simp)
  have hf'_diff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable (by simp)
  have hsymm : IsSymmSndFDerivAt ℝ f (0, t) := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have h_s_eq : ∀ ε, deriv (fun s ↦ f (ε, s)) t = fderiv ℝ f (ε, t) (0, 1) := fun ε ↦ by
    have hcomp : HasDerivAt (fun s ↦ f (ε, s)) (fderiv ℝ f (ε, t) (0, 1)) t :=
      (hd_all (ε, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t ε).prodMk (hasDerivAt_id t))
    exact hcomp.deriv
  have h_ε_eq : ∀ s, deriv (fun ε ↦ f (ε, s)) 0 = fderiv ℝ f (0, s) (1, 0) := fun s ↦ by
    have hcomp : HasDerivAt (fun ε ↦ f (ε, s)) (fderiv ℝ f (0, s) (1, 0)) 0 :=
      (hd_all (0, s)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s))
    exact hcomp.deriv
  simp_rw [h_s_eq, h_ε_eq]
  have h1 : HasDerivAt (fun ε ↦ fderiv ℝ f (ε, t) (0, 1))
      (fderiv ℝ (fderiv ℝ f) (0, t) (1, 0) (0, 1)) 0 := by
    have hcurve : HasDerivAt (fun ε ↦ fderiv ℝ f (ε, t))
        (fderiv ℝ (fderiv ℝ f) (0, t) (1, 0)) 0 :=
      (hf'_diff (0, t)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
    exact (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hcurve
  have h2 : HasDerivAt (fun s ↦ fderiv ℝ f (0, s) (1, 0))
      (fderiv ℝ (fderiv ℝ f) (0, t) (1, 0) (0, 1)) t := by
    have hcurve : HasDerivAt (fun s ↦ fderiv ℝ f (0, s))
        (fderiv ℝ (fderiv ℝ f) (0, t) (0, 1)) t :=
      (hf'_diff (0, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
    have happ :=
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hcurve
    refine happ.congr_deriv ?_
    rw [ContinuousLinearMap.apply_apply]
    exact hsymm.eq (0, 1) (1, 0)
  exact ⟨h1, h2⟩

/-- **Matrix Lin-Constraint Kinematic Identity (entrywise $C^2$ form)**: for any two-parameter
matrix family `g : ℝ → ℝ → Matrix n n ℝ` whose entries are $C^2$ on `ℝ × ℝ` and with `g 0 t`
invertible (`IsUnit (g 0 t)`), letting `ω ε s = (g ε s)⁻¹ * matrixEntryDeriv (g ε) s` and
`η s = (g 0 s)⁻¹ * matrixEntryDeriv (fun ε ↦ g ε s) 0`, the variation of `ω ε t` at `ε = 0`
satisfies $\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}\omega(\varepsilon,t) = \dot{\eta}(t)
+ [\omega(0,t), \eta(t)]$ entrywise. -/
theorem hasDerivAt_matrix_lin_constraint_of_entry {g : ℝ → ℝ → Matrix n n ℝ} {t : ℝ}
    (hg_unit : IsUnit (g 0 t))
    (hg : ∀ i j : n, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ g p.1 p.2 i j)) (i j : n) :
    let ω : ℝ → ℝ → Matrix n n ℝ := fun ε s ↦ (g ε s)⁻¹ * matrixEntryDeriv (g ε) s
    let η : ℝ → Matrix n n ℝ := fun s ↦ (g 0 s)⁻¹ * matrixEntryDeriv (fun ε ↦ g ε s) 0
    HasDerivAt (fun ε ↦ ω ε t i j)
      ((matrixEntryDeriv η t + (ω 0 t * η t - η t * ω 0 t)) i j) 0 := by
  intro ω η
  let M : Matrix n n ℝ :=
    Matrix.of fun a b ↦ fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2 a b)) (0, t) (1, 0) (0, 1)
  have hmixed : ∀ a b : n,
      HasDerivAt (fun ε ↦ matrixEntryDeriv (g ε) t a b) (M a b) 0 ∧
      HasDerivAt (fun s ↦ matrixEntryDeriv (fun ε ↦ g ε s) 0 a b) (M a b) t :=
    fun a b ↦ mixed_partial_comm_at_zero (hg a b) t
  have hg_ε : ∀ a b : n,
      HasDerivAt (fun ε ↦ g ε t a b) (matrixEntryDeriv (fun ε ↦ g ε t) 0 a b) 0 := by
    intro a b
    have hdiff : DifferentiableAt ℝ (fun ε ↦ g ε t a b) 0 := by
      have h1 : ContDiff ℝ 2 (fun ε : ℝ ↦ g ε t a b) :=
        (hg a b).comp (contDiff_id.prodMk contDiff_const)
      exact (h1.differentiable (by simp)) 0
    exact hdiff.hasDerivAt
  have hg_t : ∀ a b : n,
      HasDerivAt (fun s ↦ g 0 s a b) (matrixEntryDeriv (g 0) t a b) t := by
    intro a b
    have hdiff : DifferentiableAt ℝ (fun s ↦ g 0 s a b) t := by
      have h1 : ContDiff ℝ 2 (fun s : ℝ ↦ g 0 s a b) :=
        (hg a b).comp (contDiff_const.prodMk contDiff_id)
      exact (h1.differentiable (by simp)) t
    exact hdiff.hasDerivAt
  have hinv_ε := hasDerivAt_matrix_inv_entry (c := fun ε ↦ g ε t) hg_unit hg_ε
  have hinv_t := hasDerivAt_matrix_inv_entry (c := g 0) hg_unit hg_t
  let δg : Matrix n n ℝ := matrixEntryDeriv (fun ε ↦ g ε t) 0
  let g' : Matrix n n ℝ := matrixEntryDeriv (g 0) t
  have hη_deriv : ∀ a b : n, HasDerivAt (fun s ↦ η s a b)
      ((-((g 0 t)⁻¹ * g' * (g 0 t)⁻¹) * δg + (g 0 t)⁻¹ * M) a b) t := by
    intro a b
    simp only [η, Matrix.mul_apply]
    refine (HasDerivAt.fun_sum fun k _ ↦ (hinv_t a k).mul (hmixed k b).2).congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib, δg, g']
  have hη'_eq : matrixEntryDeriv η t =
      -((g 0 t)⁻¹ * g' * (g 0 t)⁻¹) * δg + (g 0 t)⁻¹ * M :=
    matrixEntryDeriv_eq hη_deriv
  have hω_deriv : HasDerivAt (fun ε ↦ ω ε t i j)
      ((-((g 0 t)⁻¹ * δg * (g 0 t)⁻¹) * g' + (g 0 t)⁻¹ * M) i j) 0 := by
    simp only [ω, Matrix.mul_apply]
    refine (HasDerivAt.fun_sum fun k _ ↦ (hinv_ε i k).mul (hmixed k j).1).congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib, δg, g']
  refine hω_deriv.congr_deriv ?_
  have halg : -((g 0 t)⁻¹ * δg * (g 0 t)⁻¹) * g' + (g 0 t)⁻¹ * M =
      matrixEntryDeriv η t + (ω 0 t * η t - η t * ω 0 t) := by
    rw [hη'_eq]
    change -((g 0 t)⁻¹ * δg * (g 0 t)⁻¹) * g' + (g 0 t)⁻¹ * M =
      (-((g 0 t)⁻¹ * g' * (g 0 t)⁻¹) * δg + (g 0 t)⁻¹ * M) +
        (((g 0 t)⁻¹ * g') * ((g 0 t)⁻¹ * δg) - ((g 0 t)⁻¹ * δg) * ((g 0 t)⁻¹ * g'))
    simp only [Matrix.mul_assoc, Matrix.neg_mul]
    abel
  rw [halg]

open scoped Matrix.Norms.Operator in
/-- **Matrix Lin-Constraint Kinematic Identity**: for a two-parameter $C^2$ family
`g : ℝ → ℝ → Matrix n n ℝ` with `IsUnit (g 0 t)`, defining
`ω ε s = (g ε s)⁻¹ * matrixEntryDeriv (g ε) s` and
`η s = (g 0 s)⁻¹ * matrixEntryDeriv (fun ε ↦ g ε s) 0`, the variation of `ω` at `ε = 0` satisfies
`HasDerivAt (fun ε ↦ ω ε t i j) ((matrixEntryDeriv η t + (ω 0 t * η t - η t * ω 0 t)) i j) 0`. -/
theorem hasDerivAt_matrix_lin_constraint {g : ℝ → ℝ → Matrix n n ℝ} {t : ℝ}
    (hg_unit : IsUnit (g 0 t)) (hg : ContDiff ℝ 2 (Function.uncurry g)) (i j : n) :
    let ω : ℝ → ℝ → Matrix n n ℝ := fun ε s ↦ (g ε s)⁻¹ * matrixEntryDeriv (g ε) s
    let η : ℝ → Matrix n n ℝ := fun s ↦ (g 0 s)⁻¹ * matrixEntryDeriv (fun ε ↦ g ε s) 0
    HasDerivAt (fun ε ↦ ω ε t i j)
      ((matrixEntryDeriv η t + (ω 0 t * η t - η t * ω 0 t)) i j) 0 := by
  refine hasDerivAt_matrix_lin_constraint_of_entry hg_unit (fun a b ↦ ?_) i j
  let projCLM : Matrix n n ℝ →L[ℝ] ℝ :=
    { toLinearMap := Matrix.entryLinearMap ℝ ℝ a b
      cont := continuous_id.matrix_elem a b }
  exact projCLM.contDiff.comp hg

end MatrixLinConstraint

section LagrangeDAlembert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Forced Controlled Lagrange–d'Alembert Variational Equivalence**: for a continuous bilinear
Lie bracket `adCLM : E →L[ℝ] E →L[ℝ] E`, body velocity curve `ω : ℝ → E`, left-trivialized
external force `F : ℝ → StrongDual ℝ E`, and momentum curve `μ : ℝ → StrongDual ℝ E` with
derivative `μ'` on `[a, b]` (`a < b`), assuming `μ'`, `ω`, `F` are continuous on `[a, b]`, the
Lagrange–d'Alembert variational equation
$\int_a^b \bigl(\langle \mu(t), \dot{\eta}(t) + \mathrm{ad}_{\omega(t)}\eta(t)\rangle +
\langle F(t), \eta(t)\rangle\bigr)\,dt = 0$ holds for all smooth curves `η : ℝ → E` with
`η a = 0` and `η b = 0` if and only if the forced Euler–Poincaré equation
$\mu'(t) - \mathrm{ad}^*_{\omega(t)}\mu(t) = F(t)$ holds for all $t \in [a, b]$. -/
theorem lagrange_dalembert_iff (adCLM : E →L[ℝ] E →L[ℝ] E) {a b : ℝ} (hab : a < b)
    {ω : ℝ → E} {F μ μ' : ℝ → StrongDual ℝ E}
    (hμ : ∀ t ∈ Set.Icc a b, HasDerivAt μ (μ' t) t)
    (hμ' : ContinuousOn μ' (Set.Icc a b))
    (hω : ContinuousOn ω (Set.Icc a b))
    (hF : ContinuousOn F (Set.Icc a b)) :
    (∀ η : ℝ → E, ContDiff ℝ (⊤ : ℕ∞) η → η a = 0 → η b = 0 →
      ∫ t in a..b, (μ t (deriv η t + adCLM (ω t) (η t)) + F t (η t)) = 0) ↔
      ∀ t ∈ Set.Icc a b, μ' t - continuousCoadjointOp adCLM (ω t) (μ t) = F t := by
  have hμ_cont : ContinuousOn μ (Set.Icc a b) :=
    fun t ht ↦ (hμ t ht).continuousAt.continuousWithinAt
  let φ : ℝ → StrongDual ℝ E := fun t ↦ μ' t - continuousCoadjointOp adCLM (ω t) (μ t) - F t
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    (hμ'.sub (ContinuousOn.continuousCoadjointOp adCLM hω hμ_cont)).sub hF
  have hint_ibp : ∀ η : ℝ → E, ContDiff ℝ (⊤ : ℕ∞) η → η a = 0 → η b = 0 →
      (∫ t in a..b, (μ t (deriv η t + adCLM (ω t) (η t)) + F t (η t))) =
        -∫ t in a..b, φ t (η t) := by
    intro η hη hηa hηb
    have hη_diff : Differentiable ℝ η := hη.differentiable (by simp)
    have hη'_cont : Continuous (deriv η) := hη.continuous_deriv (by simp)
    have hprod_deriv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s ↦ μ s (η s)) (μ' t (η t) + μ t (deriv η t)) t := by
      rw [Set.uIcc_of_le hab.le]
      intro t ht
      exact (hμ t ht).clm_apply (hη_diff t).hasDerivAt
    have hprod_cont : ContinuousOn (fun t ↦ μ' t (η t) + μ t (deriv η t)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      have hc1 : ContinuousOn (fun t ↦ μ' t (η t)) (Set.Icc a b) := by
        rw [← contDiffOn_zero (𝕜 := ℝ)] at hμ' ⊢
        exact hμ'.clm_apply (contDiffOn_zero.mpr hη.continuous.continuousOn)
      have hc2 : ContinuousOn (fun t ↦ μ t (deriv η t)) (Set.Icc a b) := by
        rw [← contDiffOn_zero (𝕜 := ℝ)] at hμ_cont ⊢
        exact hμ_cont.clm_apply (contDiffOn_zero.mpr hη'_cont.continuousOn)
      exact hc1.add hc2
    have hibp : ∫ t in a..b, (μ' t (η t) + μ t (deriv η t)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hprod_cont.intervalIntegrable,
        hηa, hηb, map_zero, map_zero, sub_self]
    have hφ_eta_cont : ContinuousOn (fun t ↦ φ t (η t)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      rw [← contDiffOn_zero (𝕜 := ℝ)] at hφ_cont ⊢
      exact hφ_cont.clm_apply (contDiffOn_zero.mpr hη.continuous.continuousOn)
    have hpoint : ∀ t, μ t (deriv η t + adCLM (ω t) (η t)) + F t (η t) =
        (μ' t (η t) + μ t (deriv η t)) - φ t (η t) := by
      intro t
      simp only [φ, map_add, sub_apply, continuousCoadjointOp_apply]
      ring
    simp_rw [hpoint]
    rw [intervalIntegral.integral_sub hprod_cont.intervalIntegrable
      hφ_eta_cont.intervalIntegrable, hibp, zero_sub]
  have hiff_int :
      (∀ η : ℝ → E, ContDiff ℝ (⊤ : ℕ∞) η → η a = 0 → η b = 0 →
        ∫ t in a..b, (μ t (deriv η t + adCLM (ω t) (η t)) + F t (η t)) = 0) ↔
      (∀ η : ℝ → E, ContDiff ℝ (⊤ : ℕ∞) η → η a = 0 → η b = 0 →
        ∫ t in a..b, φ t (η t) = 0) := by
    refine ⟨fun h η hη ha hb ↦ ?_, fun h η hη ha hb ↦ ?_⟩
    · have h1 := h η hη ha hb
      rw [hint_ibp η hη ha hb, neg_eq_zero] at h1
      exact h1
    · rw [hint_ibp η hη ha hb, h η hη ha hb, neg_zero]
  rw [hiff_int, integral_strongDual_eq_zero_iff hab hφ_cont]
  refine ⟨fun h t ht ↦ sub_eq_zero.mp (h t ht), fun h t ht ↦ sub_eq_zero.mpr (h t ht)⟩

/-- Subtracted-work form of the forced Lagrange–d'Alembert equivalence: subtracting `F t (η t)`
inside the variational integral corresponds to `-F t` on the right-hand side of the forced
Euler–Poincaré equation. -/
theorem lagrange_dalembert_sub_iff (adCLM : E →L[ℝ] E →L[ℝ] E) {a b : ℝ} (hab : a < b)
    {ω : ℝ → E} {F μ μ' : ℝ → StrongDual ℝ E}
    (hμ : ∀ t ∈ Set.Icc a b, HasDerivAt μ (μ' t) t)
    (hμ' : ContinuousOn μ' (Set.Icc a b))
    (hω : ContinuousOn ω (Set.Icc a b))
    (hF : ContinuousOn F (Set.Icc a b)) :
    (∀ η : ℝ → E, ContDiff ℝ (⊤ : ℕ∞) η → η a = 0 → η b = 0 →
      ∫ t in a..b, (μ t (deriv η t + adCLM (ω t) (η t)) - F t (η t)) = 0) ↔
      ∀ t ∈ Set.Icc a b, μ' t - continuousCoadjointOp adCLM (ω t) (μ t) = -F t := by
  have h1 := lagrange_dalembert_iff adCLM hab hμ hμ' hω hF.neg
  have hcongr : ∀ (η : ℝ → E) (t : ℝ),
      μ t (deriv η t + adCLM (ω t) (η t)) - F t (η t) =
        μ t (deriv η t + adCLM (ω t) (η t)) + ((-F) t) (η t) :=
    fun _ _ ↦ sub_eq_add_neg _ _
  simp_rw [hcongr]
  exact h1

/-- **Forced Controlled Lagrange–d'Alembert Equivalence for a Controlled Reduced Lagrangian**
`ℓ : E × U → ℝ`, specializing `lagrange_dalembert_iff` to the fiber momentum curve
`t ↦ fderiv ℝ (fun w ↦ ℓ (w, u t)) (ω t)`. -/
theorem lagrange_dalembert_controlled_iff {U : Type*} (adCLM : E →L[ℝ] E →L[ℝ] E)
    (ℓ : E × U → ℝ) {a b : ℝ} (hab : a < b)
    {ω : ℝ → E} {u : ℝ → U} {F μ' : ℝ → StrongDual ℝ E}
    (hμ : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ fderiv ℝ (fun w ↦ ℓ (w, u s)) (ω s)) (μ' t) t)
    (hμ' : ContinuousOn μ' (Set.Icc a b))
    (hω : ContinuousOn ω (Set.Icc a b))
    (hF : ContinuousOn F (Set.Icc a b)) :
    (∀ η : ℝ → E, ContDiff ℝ (⊤ : ℕ∞) η → η a = 0 → η b = 0 →
      ∫ t in a..b,
        (fderiv ℝ (fun w ↦ ℓ (w, u t)) (ω t) (deriv η t + adCLM (ω t) (η t)) + F t (η t)) = 0) ↔
      ∀ t ∈ Set.Icc a b,
        μ' t - continuousCoadjointOp adCLM (ω t) (fderiv ℝ (fun w ↦ ℓ (w, u t)) (ω t)) = F t :=
  lagrange_dalembert_iff adCLM hab hμ hμ' hω hF

end LagrangeDAlembert

/-! ### 4. Controlled Legendre transform, Lie–Poisson equivalence & explicit ODE isolation -/

section ControlledLiePoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **controlled reduced Hamiltonian**
$h(\mu, u) = \langle \mu, \omega(\mu, u)\rangle - \ell(\omega(\mu, u), u)$ associated to a
controlled reduced Lagrangian `ℓ : E × U → ℝ` and an inverse Legendre velocity map
`ωInv : StrongDual ℝ E × U → E`. -/
@[expose] def controlledReducedHamiltonian {U : Type*} (ℓ : E × U → ℝ) (ωInv : StrongDual ℝ E × U →
  E)
    (p : StrongDual ℝ E × U) : ℝ :=
  p.1 (ωInv p) - ℓ (ωInv p, p.2)

/-- Defining formula for `PaperLib.Dynamics.controlledReducedHamiltonian`. -/
theorem controlledReducedHamiltonian_def {U : Type*} (ℓ : E × U → ℝ)
    (ωInv : StrongDual ℝ E × U → E) (p : StrongDual ℝ E × U) :
    controlledReducedHamiltonian ℓ ωInv p = p.1 (ωInv p) - ℓ (ωInv p, p.2) :=
  rfl

@[simp, grind =]
theorem controlledReducedHamiltonian_apply {U : Type*} (ℓ : E × U → ℝ)
    (ωInv : StrongDual ℝ E × U → E) (μ : StrongDual ℝ E) (u : U) :
    controlledReducedHamiltonian ℓ ωInv (μ, u) = μ (ωInv (μ, u)) - ℓ (ωInv (μ, u), u) :=
  rfl

/-- **Envelope theorem for the momentum partial derivative of `controlledReducedHamiltonian`**
(with arbitrary control type `U`): if `ν ↦ ωInv (ν, u)` is differentiable at `μ`,
`w ↦ ℓ (w, u)` is differentiable at `ωInv (μ, u)`, and `∂_ω ℓ(ωInv(μ, u), u) = μ`, then
`ν ↦ controlledReducedHamiltonian ℓ ωInv (ν, u)` has Fréchet derivative
`δν ↦ δν (ωInv (μ, u))` (`ContinuousLinearMap.apply ℝ ℝ (ωInv (μ, u))`) at `μ`. -/
theorem hasFDerivAt_controlledReducedHamiltonian_fst {U : Type*} {ℓ : E × U → ℝ}
    {ωInv : StrongDual ℝ E × U → E} {μ : StrongDual ℝ E} {u : U}
    (hω : DifferentiableAt ℝ (fun ν ↦ ωInv (ν, u)) μ)
    (hℓ : DifferentiableAt ℝ (fun w ↦ ℓ (w, u)) (ωInv (μ, u)))
    (hμ : fderiv ℝ (fun w ↦ ℓ (w, u)) (ωInv (μ, u)) = μ) :
    HasFDerivAt (fun ν ↦ controlledReducedHamiltonian ℓ ωInv (ν, u))
      (ContinuousLinearMap.apply ℝ ℝ (ωInv (μ, u))) μ := by
  have h1 := (hasFDerivAt_id μ).clm_apply hω.hasFDerivAt
  have h2 := hℓ.hasFDerivAt.comp μ hω.hasFDerivAt
  refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun δν ↦ ?_)
  simp [hμ]

/-- **Momentum partial Fréchet derivative of `controlledReducedHamiltonian`** when `U` is a real
normed space and `ωInv` and `ℓ` are jointly differentiable at `(μ, u)` and `(ωInv (μ, u), u)`. -/
theorem hasFDerivAt_controlledReducedHamiltonian_of_differentiableAt
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ℓ : E × U → ℝ} {ωInv : StrongDual ℝ E × U → E} {μ : StrongDual ℝ E} {u : U}
    (hω : DifferentiableAt ℝ ωInv (μ, u))
    (hℓ : DifferentiableAt ℝ ℓ (ωInv (μ, u), u))
    (hμ : fderiv ℝ (fun w ↦ ℓ (w, u)) (ωInv (μ, u)) = μ) :
    HasFDerivAt (fun ν ↦ controlledReducedHamiltonian ℓ ωInv (ν, u))
      (ContinuousLinearMap.apply ℝ ℝ (ωInv (μ, u))) μ :=
  hasFDerivAt_controlledReducedHamiltonian_fst
    (hω.comp μ (differentiableAt_id.prodMk (differentiableAt_const u)))
    (hℓ.comp (ωInv (μ, u)) (differentiableAt_id.prodMk (differentiableAt_const u)))
    hμ

/-- **Joint Fréchet derivative of `controlledReducedHamiltonian`** with respect to `(μ, u)`:
`Dh(μ, u)(δμ, δu) = δμ(ωInv(μ, u)) - ∂_u ℓ(ωInv(μ, u), u) δu`. -/
theorem hasFDerivAt_controlledReducedHamiltonian
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ℓ : E × U → ℝ} {ωInv : StrongDual ℝ E × U → E} {μ : StrongDual ℝ E} {u : U}
    (hω : DifferentiableAt ℝ ωInv (μ, u))
    (hℓ : DifferentiableAt ℝ ℓ (ωInv (μ, u), u))
    (hμ : fderiv ℝ (fun w ↦ ℓ (w, u)) (ωInv (μ, u)) = μ) :
    HasFDerivAt (controlledReducedHamiltonian ℓ ωInv)
      ((ContinuousLinearMap.apply ℝ ℝ (ωInv (μ, u))).coprod
        (-fderiv ℝ (fun u' ↦ ℓ (ωInv (μ, u), u')) u)) (μ, u) := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := StrongDual ℝ E) (F := U)).clm_apply hω.hasFDerivAt
  have h2 := hℓ.hasFDerivAt.comp (μ, u) (hω.hasFDerivAt.prodMk hasFDerivAt_snd)
  refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  have hl := congrArg (fun f : E →L[ℝ] ℝ ↦ f (fderiv ℝ ωInv (μ, u) δ))
    (TauCeti.fderiv_slice_left hℓ)
  have hr := congrArg (fun f : U →L[ℝ] ℝ ↦ f δ.2) (TauCeti.fderiv_slice_right hℓ)
  simp only [hμ, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply] at hl hr
  have hsplit : fderiv ℝ ℓ (ωInv (μ, u), u) (fderiv ℝ ωInv (μ, u) δ, δ.2) =
      fderiv ℝ ℓ (ωInv (μ, u), u) (fderiv ℝ ωInv (μ, u) δ, 0) +
        fderiv ℝ ℓ (ωInv (μ, u), u) (0, δ.2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  simp only [sub_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.coprod_apply, neg_apply, hsplit, ← hl, hr]
  ring

/-- **Equivalence between the forced controlled Euler–Poincaré equation and the forced controlled
Lie–Poisson equation**: along a Legendre-related state `π t = μ t`, `π' t = μ' t`, and
`ω t = ωInv (π t, u t)`,
`μ' t - continuousCoadjointOp adCLM (ω t) (μ t) = F t` holds if and only if
`π' t = continuousCoadjointOp adCLM (ωInv (π t, u t)) (π t) + F t`. -/
theorem forced_eulerPoincare_iff_liePoisson {U : Type*} (adCLM : E →L[ℝ] E →L[ℝ] E)
    (ωInv : StrongDual ℝ E × U → E) {ω : ℝ → E} {u : ℝ → U}
    {μ μ' π π' F : ℝ → StrongDual ℝ E} {t : ℝ}
    (hπ : π t = μ t) (hπ' : π' t = μ' t) (hω : ω t = ωInv (π t, u t)) :
    μ' t - continuousCoadjointOp adCLM (ω t) (μ t) = F t ↔
      π' t = continuousCoadjointOp adCLM (ωInv (π t, u t)) (π t) + F t := by
  rw [← hπ, ← hπ', hω, sub_eq_iff_eq_add']

/-- Trajectory-level `HasDerivAt` equivalence between the forced controlled Euler–Poincaré equation
for `μ` and the forced controlled Lie–Poisson ODE for `π`. -/
theorem forced_eulerPoincare_iff_liePoisson_hasDerivAt {U : Type*} (adCLM : E →L[ℝ] E →L[ℝ] E)
    (ωInv : StrongDual ℝ E × U → E) {ω : ℝ → E} {u : ℝ → U}
    {μ π F : ℝ → StrongDual ℝ E} {t : ℝ}
    (hπ_eq : π =ᶠ[𝓝 t] μ) (hω : ω t = ωInv (π t, u t)) :
    (∃ μ' : StrongDual ℝ E, HasDerivAt μ μ' t ∧
      μ' - continuousCoadjointOp adCLM (ω t) (μ t) = F t) ↔
      HasDerivAt π (continuousCoadjointOp adCLM (ωInv (π t, u t)) (π t) + F t) t := by
  have hπt : π t = μ t := hπ_eq.eq_of_nhds
  refine ⟨?_, fun hderiv ↦ ?_⟩
  · rintro ⟨μ', hμ', heq⟩
    rw [← hπt, hω, sub_eq_iff_eq_add'] at heq
    rw [← heq]
    exact hμ'.congr_of_eventuallyEq hπ_eq
  · refine ⟨continuousCoadjointOp adCLM (ωInv (π t, u t)) (π t) + F t,
      hderiv.congr_of_eventuallyEq hπ_eq.symm, ?_⟩
    rw [← hπt, hω, add_sub_cancel_left]

/-- **Explicit First-Order ODE Isolation** for the forced controlled Euler–Poincaré equation when
the fiber Hessian `H_ωω : E ≃L[ℝ] StrongDual ℝ E` is invertible:
`H_ωω ω' + H_uω u' - continuousCoadjointOp adCLM ω μ = F` holds if and only if
`ω' = H_ωω.symm (F + continuousCoadjointOp adCLM ω μ - H_uω u')`. -/
theorem forced_eulerPoincare_ode_isolation_iff {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (adCLM : E →L[ℝ] E →L[ℝ] E) (H_ωω : E ≃L[ℝ] StrongDual ℝ E)
    (H_uω : U →L[ℝ] StrongDual ℝ E) (ω ω' : E) (u' : U) (μ F : StrongDual ℝ E) :
    H_ωω ω' + H_uω u' - continuousCoadjointOp adCLM ω μ = F ↔
      ω' = H_ωω.symm (F + continuousCoadjointOp adCLM ω μ - H_uω u') := by
  rw [sub_eq_iff_eq_add, ← eq_sub_iff_add_eq]
  exact ⟨fun h ↦ by rw [← h, H_ωω.symm_apply_apply], fun h ↦ by rw [h, H_ωω.apply_symm_apply]⟩

/-- Chain-rule expansion of the momentum derivative along `(ω(t), u(t))` combined with explicit
first-order ODE isolation when `H_ωω : E ≃L[ℝ] StrongDual ℝ E` is invertible. -/
theorem hasDerivAt_forced_eulerPoincare_ode_isolation_iff {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (adCLM : E →L[ℝ] E →L[ℝ] E) {μMap : E × U → StrongDual ℝ E}
    {H_ωω : E ≃L[ℝ] StrongDual ℝ E} {H_uω : U →L[ℝ] StrongDual ℝ E}
    {ω : ℝ → E} {u : ℝ → U} {ω' : E} {u' : U} {F : StrongDual ℝ E} {t : ℝ}
    (hμMap : HasFDerivAt μMap (H_ωω.toContinuousLinearMap.coprod H_uω) (ω t, u t))
    (hω : HasDerivAt ω ω' t) (hu : HasDerivAt u u' t) :
    (∃ μ' : StrongDual ℝ E, HasDerivAt (fun s ↦ μMap (ω s, u s)) μ' t ∧
      μ' - continuousCoadjointOp adCLM (ω t) (μMap (ω t, u t)) = F) ↔
      ω' = H_ωω.symm (F + continuousCoadjointOp adCLM (ω t) (μMap (ω t, u t)) - H_uω u') := by
  have hcomp : HasDerivAt (fun s ↦ μMap (ω s, u s)) (H_ωω ω' + H_uω u') t :=
    (hμMap.comp_hasDerivAt t (hω.prodMk hu)).congr_deriv (by simp)
  rw [← forced_eulerPoincare_ode_isolation_iff adCLM H_ωω H_uω (ω t) ω' u' (μMap (ω t, u t)) F]
  exact ⟨fun ⟨μ', hμ', heq⟩ ↦ hcomp.unique hμ' ▸ heq, fun heq ↦ ⟨_, hcomp, heq⟩⟩

end ControlledLiePoisson

/-! ### 5. Left-trivialized cotangent symplectic form on `G × 𝔤*` -/

section LeftTrivCotangent

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The **left-trivialized cotangent bilinear form** on `L × Module.Dual R L` at covector
`α : Module.Dual R L`, associated to a bilinear bracket `adBilin : L →ₗ[R] L →ₗ[R] L`:
$$\Omega_\alpha\bigl((\xi_1, \nu_1), (\xi_2, \nu_2)\bigr) =
-\langle \nu_1, \xi_2\rangle + \langle \nu_2, \xi_1\rangle +
\langle \alpha, \mathrm{ad}(\xi_1)(\xi_2)\rangle.$$ -/
@[expose] def leftTrivCotangentBilin (adBilin : L →ₗ[R] L →ₗ[R] L) (α : Module.Dual R L) :
    LinearMap.BilinForm R (L × Module.Dual R L) :=
  LinearMap.mk₂ R
    (fun p₁ p₂ ↦ -p₁.2 p₂.1 + p₂.2 p₁.1 + α (adBilin p₁.1 p₂.1))
    (fun p q r ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; ring)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_eq_mul]
      ring)
    (fun p q r ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; ring)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_eq_mul]
      ring)

/-- Defining formula for `PaperLib.Dynamics.leftTrivCotangentBilin`. -/
theorem leftTrivCotangentBilin_def (adBilin : L →ₗ[R] L →ₗ[R] L) (α : Module.Dual R L)
    (p₁ p₂ : L × Module.Dual R L) :
    leftTrivCotangentBilin adBilin α p₁ p₂ =
      -p₁.2 p₂.1 + p₂.2 p₁.1 + α (adBilin p₁.1 p₂.1) :=
  rfl

@[simp, grind =]
theorem leftTrivCotangentBilin_apply (adBilin : L →ₗ[R] L →ₗ[R] L) (α : Module.Dual R L)
    (ξ₁ : L) (ν₁ : Module.Dual R L) (ξ₂ : L) (ν₂ : Module.Dual R L) :
    leftTrivCotangentBilin adBilin α (ξ₁, ν₁) (ξ₂, ν₂) =
      -ν₁ ξ₂ + ν₂ ξ₁ + α (adBilin ξ₁ ξ₂) :=
  rfl

/-- `PaperLib.Dynamics.leftTrivCotangentBilin` is alternating whenever `adBilin` satisfies
`∀ ξ, adBilin ξ ξ = 0`. -/
theorem isAlt_leftTrivCotangentBilin {adBilin : L →ₗ[R] L →ₗ[R] L}
    (had : ∀ ξ : L, adBilin ξ ξ = 0) (α : Module.Dual R L) :
    (leftTrivCotangentBilin adBilin α).IsAlt := by
  rintro ⟨ξ, ν⟩
  rw [leftTrivCotangentBilin_apply, had ξ, map_zero]
  ring

/-- Reverse implication of Hamilton contraction on `L × Module.Dual R L` (holding over any module
without freeness assumptions). -/
theorem leftTrivCotangentBilin_eq_of_eq (adBilin : L →ₗ[R] L →ₗ[R] L) (α : Module.Dual R L)
    {ξ dH_p : L} {α' dH_g : Module.Dual R L}
    (hξ : ξ = dH_p) (hα' : α' = -dH_g + α.comp (adBilin ξ)) (δξ : L) (δν : Module.Dual R L) :
    leftTrivCotangentBilin adBilin α (ξ, α') (δξ, δν) = dH_g δξ + δν dH_p := by
  subst hξ
  rw [leftTrivCotangentBilin_apply, hα']
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]
  ring

section FreeModule

variable [Module.Free R L]

variable (R) in
/-- On any free `R`-module `L`, `Module.Dual R L` separates points of `L`. -/
private lemma eq_zero_of_forall_dual_apply_eq_zero {x : L}
    (hx : ∀ ν : Module.Dual R L, ν x = 0) : x = 0 := by
  let b := Module.Free.chooseBasis R L
  apply b.repr.injective
  rw [map_zero]
  ext i
  exact hx (b.coord i)

/-- **Left-nondegeneracy (`SeparatingLeft`)** of `PaperLib.Dynamics.leftTrivCotangentBilin` on
any free `R`-module `L` (in arbitrary, possibly infinite, dimension). -/
theorem separatingLeft_leftTrivCotangentBilin (adBilin : L →ₗ[R] L →ₗ[R] L)
    (α : Module.Dual R L) :
    (leftTrivCotangentBilin adBilin α).SeparatingLeft := by
  rintro ⟨ξ₁, ν₁⟩ h
  have hξ₁ : ξ₁ = 0 := by
    refine eq_zero_of_forall_dual_apply_eq_zero R fun ν₂ ↦ ?_
    have h0 := h (0, ν₂)
    simpa using h0
  subst hξ₁
  have hν₁ : ν₁ = 0 := by
    ext ξ₂
    have h0 := h (ξ₂, 0)
    simpa using h0
  rw [hν₁]
  rfl

/-- Full two-sided **nondegeneracy** of `PaperLib.Dynamics.leftTrivCotangentBilin` on any free
`R`-module `L` when `∀ ξ, adBilin ξ ξ = 0`. -/
theorem nondegenerate_leftTrivCotangentBilin {adBilin : L →ₗ[R] L →ₗ[R] L}
    (had : ∀ ξ : L, adBilin ξ ξ = 0) (α : Module.Dual R L) :
    (leftTrivCotangentBilin adBilin α).Nondegenerate :=
  ((isAlt_leftTrivCotangentBilin had α).isRefl.nondegenerate_iff_separatingLeft).mpr
    (separatingLeft_leftTrivCotangentBilin adBilin α)

/-- **Left-Trivialized Hamilton Contraction Equivalence** on `L × Module.Dual R L` for any free
`R`-module `L`: contracting `(ξ, α')` with `leftTrivCotangentBilin adBilin α` matches the
left-trivialized differential `(δξ, δν) ↦ dH_g δξ + δν dH_p` if and only if
`ξ = dH_p` and `α' = -dH_g + α ∘ adBilin ξ`. -/
theorem leftTrivCotangentBilin_eq_iff (adBilin : L →ₗ[R] L →ₗ[R] L) (α : Module.Dual R L)
    (ξ dH_p : L) (α' dH_g : Module.Dual R L) :
    (∀ (δξ : L) (δν : Module.Dual R L),
      leftTrivCotangentBilin adBilin α (ξ, α') (δξ, δν) = dH_g δξ + δν dH_p) ↔
      ξ = dH_p ∧ α' = -dH_g + α.comp (adBilin ξ) := by
  refine ⟨fun h ↦ ?_, fun ⟨hξ, hα'⟩ ↦ leftTrivCotangentBilin_eq_of_eq adBilin α hξ hα'⟩
  have hξ_sub : ξ - dH_p = 0 := by
    refine eq_zero_of_forall_dual_apply_eq_zero R fun δν ↦ ?_
    have h0 := h 0 δν
    simp only [leftTrivCotangentBilin_apply, map_zero, neg_zero, zero_add, add_zero] at h0
    rw [map_sub, h0, sub_self]
  have hξ : ξ = dH_p := sub_eq_zero.mp hξ_sub
  refine ⟨hξ, LinearMap.ext fun δξ ↦ ?_⟩
  have h1 := h δξ 0
  simp only [leftTrivCotangentBilin_apply, LinearMap.zero_apply, add_zero,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply] at h1 ⊢
  calc α' δξ
      = -(-α' δξ + α (adBilin ξ δξ)) + α (adBilin ξ δξ) := by abel
    _ = -dH_g δξ + α (adBilin ξ δξ) := by rw [h1]

end FreeModule

end LeftTrivCotangent

/-! ### 6. Concrete positive and negative witnesses on `Fin 3 → ℝ` -/

section Witnesses

/-- **Positive witness on `Fin 3 → ℝ` (precessing axisymmetric rigid-body trajectory)**:
the non-constant 3D curve `ω(t) = ![cos t, sin t, 1]` with body momentum
`μ(t) = ![cos t, sin t, 2]` (principal moments `(1, 1, 2)`) satisfies both the Lie–Poisson ODE
$\dot{\mu}(t) = \mathrm{ad}^*_{\omega(t)}\mu(t)$ and the Lagrange–d'Alembert variational identity
$\int_a^b \langle \mu(t), \dot{\eta}(t) + \omega(t) \times \eta(t)\rangle\,dt = 0$ on every
interval `[a, b]` (`a < b`). -/
theorem exists_precessing_rigidBody_lagrange_dalembert :
    ∃ (ω μ : ℝ → (Fin 3 → ℝ)),
      (∀ t, ω t ≠ 0) ∧ ω 0 ≠ ω (Real.pi / 2) ∧
      (∀ a b : ℝ, a < b → ∀ η : ℝ → (Fin 3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) η → η a = 0 → η b = 0 →
        ∫ t in a..b, dotDual (μ t) (deriv η t + ω t ⨯₃ η t) = 0) := by
  let ω : ℝ → (Fin 3 → ℝ) := fun t ↦ ![Real.cos t, Real.sin t, 1]
  let μ : ℝ → (Fin 3 → ℝ) := fun t ↦ ![Real.cos t, Real.sin t, 2]
  let μ' : ℝ → (Fin 3 → ℝ) := fun t ↦ ![-Real.sin t, Real.cos t, 0]
  refine ⟨ω, μ, fun t h0 ↦ ?_, fun h01 ↦ ?_, fun a b hab η hη ha hb ↦ ?_⟩
  · have h2 := congrFun h0 2
    norm_num [ω] at h2
  · have h0 := congrFun h01 0
    simp [ω] at h0
  · have hderiv_coord : ∀ t (i : Fin 3), HasDerivAt (fun s ↦ μ s i) (μ' t i) t := by
      intro t i
      fin_cases i
      · simpa [μ, μ'] using Real.hasDerivAt_cos t
      · simpa [μ, μ'] using Real.hasDerivAt_sin t
      · simpa [μ, μ'] using hasDerivAt_const t (2 : ℝ)
    let dotCLM : (Fin 3 → ℝ) →L[ℝ] StrongDual ℝ (Fin 3 → ℝ) :=
      (ContinuousLinearMap.proj 0).smulRight (dotDual ![1, 0, 0]) +
        (ContinuousLinearMap.proj 1).smulRight (dotDual ![0, 1, 0]) +
        (ContinuousLinearMap.proj 2).smulRight (dotDual ![0, 0, 1])
    have hdot_eq : ∀ v : Fin 3 → ℝ, dotCLM v = dotDual v := by
      intro v; ext w
      simp [dotCLM, dotDual_apply, Fin.sum_univ_three]
    have hμ : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s ↦ dotDual (μ s)) (dotDual (μ' t)) t := by
      intro t _
      simp_rw [← hdot_eq]
      exact dotCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr (hderiv_coord t))
    have hω_cont : Continuous ω := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin
      · exact continuous_const
    have hμ'_cont : Continuous (fun t ↦ dotDual (μ' t)) := by
      have hc : Continuous μ' := by
        refine continuous_pi fun i ↦ ?_
        fin_cases i
        · exact Real.continuous_sin.neg
        · exact Real.continuous_cos
        · exact continuous_const
      simp_rw [← hdot_eq]
      exact dotCLM.continuous.comp hc
    have heq_ep : ∀ t ∈ Set.Icc a b,
        dotDual (μ' t) - continuousCoadjointOp crossAdCLM (ω t) (dotDual (μ t)) = 0 := by
      intro t _
      rw [continuousCoadjointOp_crossAdCLM_dotDual, sub_eq_zero, dotDual_inj]
      ext i
      fin_cases i <;>
        simp [ω, μ, μ', crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two] <;>
        ring
    have hiff := (lagrange_dalembert_iff crossAdCLM hab hμ hμ'_cont.continuousOn
      hω_cont.continuousOn (F := 0) continuousOn_const).mpr heq_ep η hη ha hb
    simpa only [crossAdCLM_apply, Pi.zero_apply, zero_apply, add_zero] using hiff

/-- **Positive witness on `Fin 3 → ℝ` for `leftTrivCotangentBilin`**: for the 3D cross-product
Lie algebra with `α = ![1, 2, 3]`, `ξ = dH_p = ![1, 0, -1]`, and `dH_g = ![0, 1, 2]`, the
left-trivialized cotangent form is alternating and nondegenerate, the coadjoint term
`α ∘ (ξ ⨯₃ ·) = ![-2, 4, -2]` is nonzero, and `α' = ![-2, 3, -4]` satisfies the Hamilton
contraction identity against every variation `(δξ, δν)`. -/
private theorem leftTrivCotangentBilin_fin3_contraction_witness :
    let α : Module.Dual ℝ (Fin 3 → ℝ) := (dotDual ![1, 2, 3]).toLinearMap
    let ξ : Fin 3 → ℝ := ![1, 0, -1]
    let dH_g : Module.Dual ℝ (Fin 3 → ℝ) := (dotDual ![0, 1, 2]).toLinearMap
    let α' : Module.Dual ℝ (Fin 3 → ℝ) := (dotDual ![-2, 3, -4]).toLinearMap
    (leftTrivCotangentBilin (crossProduct (R := ℝ)) α).IsAlt ∧
      (leftTrivCotangentBilin (crossProduct (R := ℝ)) α).Nondegenerate ∧
      α.comp (crossProduct (R := ℝ) ξ) ≠ 0 ∧
      (∀ (δξ : Fin 3 → ℝ) (δν : Module.Dual ℝ (Fin 3 → ℝ)),
        leftTrivCotangentBilin (crossProduct (R := ℝ)) α (ξ, α') (δξ, δν) = dH_g δξ + δν ξ) := by
  intro α ξ dH_g α'
  refine ⟨isAlt_leftTrivCotangentBilin cross_self α,
    nondegenerate_leftTrivCotangentBilin cross_self α, ?_, ?_⟩
  · intro hzero
    have h1 := LinearMap.congr_fun hzero ![0, 1, 0]
    norm_num [α, ξ, dotDual_apply, Fin.sum_univ_three, crossProduct_apply_zero,
      crossProduct_apply_one, crossProduct_apply_two] at h1
  · refine (leftTrivCotangentBilin_eq_iff (crossProduct (R := ℝ)) α ξ ξ α' dH_g).mpr ⟨rfl, ?_⟩
    refine LinearMap.ext fun v ↦ ?_
    rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]
    change α' v = -dH_g v + α (ξ ⨯₃ v)
    simp [α, ξ, dH_g, α', dotDual_apply, Fin.sum_univ_three,
      crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two]
    ring

/-- **Negative witness on `Fin 3 → ℝ` (omitting the coadjoint term violates contraction)**:
on the non-abelian cross-product Lie algebra with `α = ![1, 2, 3]`, `ξ = ![1, 0, -1]`, and
`dH_g = ![0, 1, 2]`, setting `α' = -dH_g` without the coadjoint term `+ α ∘ (ξ ⨯₃ ·)` refutes the
left-trivialized Hamilton contraction equation. -/
theorem not_leftTrivCotangentBilin_fin3_without_coadjoint :
    let α : Module.Dual ℝ (Fin 3 → ℝ) := (dotDual ![1, 2, 3]).toLinearMap
    let ξ : Fin 3 → ℝ := ![1, 0, -1]
    let dH_g : Module.Dual ℝ (Fin 3 → ℝ) := (dotDual ![0, 1, 2]).toLinearMap
    ¬ (∀ (δξ : Fin 3 → ℝ) (δν : Module.Dual ℝ (Fin 3 → ℝ)),
      leftTrivCotangentBilin (crossProduct (R := ℝ)) α (ξ, -dH_g) (δξ, δν) = dH_g δξ + δν ξ) := by
  intro α ξ dH_g h
  have h010 := h ![0, 1, 0] 0
  norm_num [α, ξ, dH_g, dotDual_apply, Fin.sum_univ_three, crossProduct_apply_zero,
    crossProduct_apply_one, crossProduct_apply_two] at h010

/-- **Negative witness on `Fin 3 → ℝ` (sharpness of `∀ ξ, adBilin ξ ξ = 0` for `IsAlt`)**:
replacing the Lie bracket by coordinatewise Hadamard multiplication on `Fin 3 → ℝ` destroys the
alternating property of `PaperLib.Dynamics.leftTrivCotangentBilin`. -/
theorem not_isAlt_leftTrivCotangentBilin_hadamard :
    let hadamardBilin : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      LinearMap.mk₂ ℝ (fun u v i ↦ u i * v i)
        (fun u₁ u₂ v ↦ by ext i; simp [add_mul])
        (fun c u v ↦ by ext i; simp [mul_assoc])
        (fun u v₁ v₂ ↦ by ext i; simp [mul_add])
        (fun c u v ↦ by ext i; simp [mul_left_comm])
    ¬ (leftTrivCotangentBilin hadamardBilin (dotDual ![1, 0, 0]).toLinearMap).IsAlt := by
  intro hadamardBilin halt
  have h1 := halt (![1, 0, 0], 0)
  norm_num [hadamardBilin, dotDual_apply, Fin.sum_univ_three] at h1

end Witnesses

end PaperLib.Dynamics
