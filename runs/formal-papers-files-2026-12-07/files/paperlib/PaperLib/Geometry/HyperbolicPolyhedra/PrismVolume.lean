module

public import PaperLib.Geometry.HyperbolicPolyhedra.DistanceLike
public import PaperLib.Geometry.HyperbolicPolyhedra.TrapezoidPrism
public import PaperLib.Geometry.HyperbolicPolyhedra.SurfaceTriangulation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Semi-Ideal Prism Volume, Generalized Schläfli Variation, and Leibon Angle Structures

Analytic and combinatorial geometry of semi-ideal hyperbolic prisms $A_1A_2A_3B_3B_2B_1$ in
$\mathbb{H}^3$, horosphere link-triangle dihedral angle variations, the Lobachevsky function
$\Lambda(\theta)$ and Rivin--Leibon generalized Schläfli formula, single-prism Hilbert--Einstein
first variation and Legendre-dual Hessian negative definiteness, and Leibon angle structures.

## Main declarations

* `HyperbolicSurface.SemiIdealPrism`: semi-ideal prism `(l₁₂, l₂₃, l₃₁, r₁, r₂, r₃)` with horocycle
  arcs, lower edges, `IsAdmissible`, dihedral angles (`omega₁..₃`, `phi₁..₃`), swap invariance
  (`upperDihedralCos_eq_of_swap`, `phi₃_eq_at_vertex₂`), angle sums (`omega₁_add_phi₂_add_phi₃`),
  partial derivatives (`hasDerivAt_omega₁_r₁/₂/₃`), and `deriv_omega₁_r₂_eq_deriv_omega₂_r₁`.
* `HyperbolicSurface.lobachevsky`, `HyperbolicSurface.hasDerivAt_lobachevsky`,
  `HyperbolicSurface.SemiIdealPrism.volume`,
  `HyperbolicSurface.SemiIdealPrism.hasDerivAt_volume_r₁`,
  `HyperbolicSurface.prismHilbertEinstein`,
  `HyperbolicSurface.hasDerivAt_prismHilbertEinstein_iff_schlafli`,
  `HyperbolicSurface.quadraticForm_neg_of_legendreDual_inv`.
* `HyperbolicSurface.IdealTriangulation.edgesOf`, `HyperbolicSurface.IsDelaunayAngle`,
  `HyperbolicSurface.IsNonSingularAngle`, `HyperbolicSurface.IsFeasibleAngle`,
  `HyperbolicSurface.IsLeibonAngleAssignment`, `HyperbolicSurface.equilateralSemiIdealPrism`,
  `HyperbolicSurface.balancedGenusTwoTwoCuspTriangulation`.
-/

@[expose] public section

open Filter Set TauCeti.Hyperboloid
open scoped Topology

namespace HyperbolicSurface

section Helpers
private lemma hasDerivAt_fn {f g : ℝ → ℝ} {f' d x : ℝ} (h : HasDerivAt f f' x)
    (heq : ∀ t, f t = g t) (hd : f' = d) : HasDerivAt g d x := by
  rwa [show f = g from funext heq, hd] at h

private lemma strict_tri_of_abs_lt {a b c : ℝ} (hsub : |a - b| < c) (hadd : c < a + b) :
    a < b + c ∧ b < a + c ∧ c < a + b := by
  have habs := abs_lt.mp hsub; exact ⟨by linarith, by linarith, hadd⟩

private lemma two_side_deriv_linkTriangleAngle {f g : ℝ → ℝ} {f' g' c x₀ : ℝ}
    (hab : f x₀ < g x₀ + c) (hbc : g x₀ < f x₀ + c) (hca : c < f x₀ + g x₀)
    (hf : HasDerivAt f f' x₀) (hg : HasDerivAt g g' x₀) :
    HasDerivAt (fun x ↦ linkTriangleAngle (f x) (g x) c)
      (-Real.cot (linkTriangleAngle (f x₀) c (g x₀)) / f x₀ * f' +
        -Real.cot (linkTriangleAngle (g x₀) c (f x₀)) / g x₀ * g') x₀ := by
  have hpos : 0 < f x₀ ∧ 0 < g x₀ ∧ 0 < c := ⟨by linarith, by linarith, by linarith⟩
  have hnum := hasDerivAt_fn (((hf.mul hf).add (hg.mul hg)).sub_const (c ^ 2))
    (fun x ↦ show _ = f x ^ 2 + g x ^ 2 - c ^ 2 by dsimp; ring)
    (show _ = 2 * f x₀ * f' + 2 * g x₀ * g' by ring)
  have hden : HasDerivAt (fun x ↦ 2 * f x * g x) (2 * f' * g x₀ + 2 * f x₀ * g') x₀ :=
    hasDerivAt_fn ((hf.const_mul (2 : ℝ)).mul hg) (fun _ ↦ rfl) (by ring)
  have hlt := abs_lt.mp (abs_linkTriangleCos_lt_one hab hbc hca)
  have hcomp := (Real.hasDerivAt_arccos hlt.1.ne' hlt.2.ne).comp x₀
    (hnum.div hden (by nlinarith [hpos.1, hpos.2.1]))
  set Δ := (f x₀ + g x₀ + c) * (g x₀ + c - f x₀) * (f x₀ + c - g x₀) * (f x₀ + g x₀ - c)
  have hΔ : 0 < Δ :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hsqrt : √(1 - linkTriangleCos (f x₀) (g x₀) c ^ 2) = √Δ / (2 * f x₀ * g x₀) := by
    rw [show 1 - linkTriangleCos (f x₀) (g x₀) c ^ 2 = Δ / (2 * f x₀ * g x₀) ^ 2 by
      rw [linkTriangleCos_def]; field_simp [hpos.1.ne', hpos.2.1.ne']; ring,
      Real.sqrt_div hΔ.le, Real.sqrt_sq (by nlinarith [hpos.1, hpos.2.1])]
  have hsin₁ : Real.sin (linkTriangleAngle (f x₀) c (g x₀)) = √Δ / (2 * f x₀ * c) := by
    simpa [Δ, show (f x₀ + c + g x₀) * (c + g x₀ - f x₀) * (f x₀ + g x₀ - c) *
      (f x₀ + c - g x₀) = Δ by ring] using sin_linkTriangleAngle_eq (a := f x₀) (b := c)
        (c := g x₀) (by linarith) (by linarith) (by linarith)
  have hsin₂ : Real.sin (linkTriangleAngle (g x₀) c (f x₀)) = √Δ / (2 * g x₀ * c) := by
    simpa [Δ, show (g x₀ + c + f x₀) * (c + f x₀ - g x₀) * (g x₀ + f x₀ - c) *
      (g x₀ + c - f x₀) = Δ by ring] using sin_linkTriangleAngle_eq (a := g x₀) (b := c)
        (c := f x₀) (by linarith) (by linarith) (by linarith)
  refine hasDerivAt_fn hcomp (fun _ ↦ rfl) ?_
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    cos_linkTriangleAngle (a := f x₀) (b := c) (c := g x₀)
      (by linarith) (by linarith) (by linarith),
    cos_linkTriangleAngle (a := g x₀) (b := c) (c := f x₀)
      (by linarith) (by linarith) (by linarith),
    hsin₁, hsin₂, hsqrt, linkTriangleCos_def, linkTriangleCos_def]
  field_simp [hpos.1.ne', hpos.2.1.ne', hpos.2.2.ne', (Real.sqrt_pos.mpr hΔ).ne']; ring

private lemma hasDerivAt_trapezoidHorocycleArc_diag (t l : ℝ) :
    HasDerivAt (fun s ↦ trapezoidHorocycleArc s s l)
      (-Real.exp (-2 * t) / trapezoidHorocycleArc t t l) t := by
  have hlin := hasDerivAt_fn ((hasDerivAt_id t).const_mul (-2 : ℝ)) (fun _ ↦ rfl)
    (show (-2 : ℝ) * 1 = -2 by ring)
  have hexp := hasDerivAt_fn ((Real.hasDerivAt_exp (-2 * t)).comp t hlin) (fun _ ↦ rfl)
    (show Real.exp (-2 * t) * -2 = -2 * Real.exp (-2 * t) by ring)
  have hsq : HasDerivAt (fun s ↦ trapezoidHorocycleArcSq s s l) (-2 * Real.exp (-2 * t)) t :=
    hasDerivAt_fn ((hasDerivAt_const t (Real.exp (-l))).add hexp)
      (fun s ↦ by dsimp; rw [trapezoidHorocycleArcSq_def, sub_self, zero_sub]) (by ring)
  refine hasDerivAt_fn (hsq.sqrt (trapezoidHorocycleArcSq_pos t t l).ne')
    (fun s ↦ (trapezoidHorocycleArc_def s s l).symm) ?_
  rw [← trapezoidHorocycleArc_def]; field_simp [(trapezoidHorocycleArc_pos t t l).ne']

/-- Scaling symmetry `exp r₁ * α₁₂ = exp r₂ * α₂₁` across endpoints of a semi-ideal trapezoid. -/
theorem exp_mul_trapezoidHorocycleArc_comm (r₁ r₂ l₁₂ : ℝ) :
    Real.exp r₁ * trapezoidHorocycleArc r₁ r₂ l₁₂ =
      Real.exp r₂ * trapezoidHorocycleArc r₂ r₁ l₁₂ := by
  refine (sq_eq_sq₀ (mul_pos (Real.exp_pos _) (trapezoidHorocycleArc_pos _ _ _)).le
    (mul_pos (Real.exp_pos _) (trapezoidHorocycleArc_pos _ _ _)).le).mp ?_
  rw [mul_pow, mul_pow, sq_trapezoidHorocycleArc, sq_trapezoidHorocycleArc,
    trapezoidHorocycleArcSq_def, trapezoidHorocycleArcSq_def, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, mul_add, mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, show (2 : ℕ) * r₁ + (r₂ - r₁ - l₁₂) = r₁ + r₂ - l₁₂ by push_cast; ring,
    show (2 : ℕ) * r₁ + -2 * r₁ = 0 by push_cast; ring,
    show (2 : ℕ) * r₂ + (r₁ - r₂ - l₁₂) = r₁ + r₂ - l₁₂ by push_cast; ring,
    show (2 : ℕ) * r₂ + -2 * r₂ = 0 by push_cast; ring]

/-- Endpoint symmetry of the off-diagonal Hessian weight `exp (r₂ - r₁ - l₁₂) / α₁₂²`. -/
theorem exp_div_trapezoidHorocycleArc_sq_comm (r₁ r₂ l₁₂ : ℝ) :
    Real.exp (r₂ - r₁ - l₁₂) / trapezoidHorocycleArc r₁ r₂ l₁₂ ^ 2 =
      Real.exp (r₁ - r₂ - l₁₂) / trapezoidHorocycleArc r₂ r₁ l₁₂ ^ 2 := by
  have hcomm := congrArg (· ^ 2) (exp_mul_trapezoidHorocycleArc_comm r₁ r₂ l₁₂)
  rw [mul_pow, mul_pow] at hcomm
  rw [div_eq_div_iff (sq_pos_of_pos (trapezoidHorocycleArc_pos r₁ r₂ l₁₂)).ne'
    (sq_pos_of_pos (trapezoidHorocycleArc_pos r₂ r₁ l₁₂)).ne']
  have hexp : Real.exp (r₂ - r₁ - l₁₂) * Real.exp r₁ ^ 2 =
      Real.exp (r₁ - r₂ - l₁₂) * Real.exp r₂ ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  have heq : Real.exp (r₂ - r₁ - l₁₂) * (Real.exp r₁ ^ 2 * trapezoidHorocycleArc r₁ r₂ l₁₂ ^ 2) =
      Real.exp (r₁ - r₂ - l₁₂) * (Real.exp r₂ ^ 2 * trapezoidHorocycleArc r₁ r₂ l₁₂ ^ 2) := by
    linear_combination trapezoidHorocycleArc r₁ r₂ l₁₂ ^ 2 * hexp
  rw [hcomm] at heq; exact mul_left_cancel₀ (sq_pos_of_pos (Real.exp_pos r₂)).ne' (by linarith)
end Helpers

/-! ### 1. Semi-ideal hyperbolic prism geometry and angle variations -/

/-- A **semi-ideal hyperbolic prism** `A₁A₂A₃B₃B₂B₁` parametrized by signed horosphere distances
`(l₁₂, l₂₃, l₃₁)` along the upper ideal triangle and lateral cusp weights `(r₁, r₂, r₃)`. -/
@[ext]
structure SemiIdealPrism where
  /-- Signed horosphere-to-horosphere distance along upper edge `A₁A₂`. -/
  l₁₂ : ℝ
  /-- Signed horosphere-to-horosphere distance along upper edge `A₂A₃`. -/
  l₂₃ : ℝ
  /-- Signed horosphere-to-horosphere distance along upper edge `A₃A₁`. -/
  l₃₁ : ℝ
  /-- Signed distance from the canonical horosphere at `A₁` to the lower base plane. -/
  r₁ : ℝ
  /-- Signed distance from the canonical horosphere at `A₂` to the lower base plane. -/
  r₂ : ℝ
  /-- Signed distance from the canonical horosphere at `A₃` to the lower base plane. -/
  r₃ : ℝ

namespace SemiIdealPrism
section Defs
variable (P : SemiIdealPrism)
/-- Cyclic vertex permutation `(1, 2, 3) ↦ (2, 3, 1)` of a semi-ideal prism. -/
def cycle : SemiIdealPrism := ⟨P.l₂₃, P.l₃₁, P.l₁₂, P.r₂, P.r₃, P.r₁⟩

theorem cycle_def : P.cycle = ⟨P.l₂₃, P.l₃₁, P.l₁₂, P.r₂, P.r₃, P.r₁⟩ := rfl

private def swap₁₂ : SemiIdealPrism := ⟨P.l₁₂, P.l₃₁, P.l₂₃, P.r₂, P.r₁, P.r₃⟩

/-- Horocycle arc length `exp ((l₂₃ - l₁₂ - l₃₁) / 2)` on the upper ideal face at vertex `A₁`. -/
noncomputable def upperArc₁ : ℝ := Real.exp ((P.l₂₃ - P.l₁₂ - P.l₃₁) / 2)

/-- Horocycle arc length `exp ((l₃₁ - l₁₂ - l₂₃) / 2)` on the upper ideal face at vertex `A₂`. -/
noncomputable def upperArc₂ : ℝ := Real.exp ((P.l₃₁ - P.l₁₂ - P.l₂₃) / 2)

/-- Horocycle arc length `exp ((l₁₂ - l₂₃ - l₃₁) / 2)` on the upper ideal face at vertex `A₃`. -/
noncomputable def upperArc₃ : ℝ := Real.exp ((P.l₁₂ - P.l₂₃ - P.l₃₁) / 2)

theorem upperArc₁_def : P.upperArc₁ = Real.exp ((P.l₂₃ - P.l₁₂ - P.l₃₁) / 2) := rfl

theorem upperArc₂_def : P.upperArc₂ = Real.exp ((P.l₃₁ - P.l₁₂ - P.l₂₃) / 2) := rfl

theorem upperArc₃_def : P.upperArc₃ = Real.exp ((P.l₁₂ - P.l₂₃ - P.l₃₁) / 2) := rfl

theorem upperArc₁_pos : 0 < P.upperArc₁ := Real.exp_pos _

theorem upperArc₂_pos : 0 < P.upperArc₂ := Real.exp_pos _

theorem upperArc₃_pos : 0 < P.upperArc₃ := Real.exp_pos _

@[simp, grind =] theorem sq_upperArc₁ : P.upperArc₁ ^ 2 = Real.exp (P.l₂₃ - P.l₁₂ - P.l₃₁) := by
  rw [upperArc₁_def, ← Real.exp_nat_mul]; congr 1; push_cast; ring

@[simp, grind =] theorem sq_upperArc₂ : P.upperArc₂ ^ 2 = Real.exp (P.l₃₁ - P.l₁₂ - P.l₂₃) := by
  rw [upperArc₂_def, ← Real.exp_nat_mul]; congr 1; push_cast; ring

@[simp, grind =] theorem sq_upperArc₃ : P.upperArc₃ ^ 2 = Real.exp (P.l₁₂ - P.l₂₃ - P.l₃₁) := by
  rw [upperArc₃_def, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Lateral horocycle arc `α₁₂` at vertex `A₁` in lateral trapezoid `A₁A₂B₂B₁`. -/
noncomputable def latArc₁₂ : ℝ := trapezoidHorocycleArc P.r₁ P.r₂ P.l₁₂

/-- Lateral horocycle arc `α₁₃` at vertex `A₁` in lateral trapezoid `A₁A₃B₃B₁`. -/
noncomputable def latArc₁₃ : ℝ := trapezoidHorocycleArc P.r₁ P.r₃ P.l₃₁

/-- Lateral horocycle arc `α₂₁` at vertex `A₂` in lateral trapezoid `A₂A₁B₁B₂`. -/
noncomputable def latArc₂₁ : ℝ := trapezoidHorocycleArc P.r₂ P.r₁ P.l₁₂

/-- Lateral horocycle arc `α₂₃` at vertex `A₂` in lateral trapezoid `A₂A₃B₃B₂`. -/
noncomputable def latArc₂₃ : ℝ := trapezoidHorocycleArc P.r₂ P.r₃ P.l₂₃

/-- Lateral horocycle arc `α₃₁` at vertex `A₃` in lateral trapezoid `A₃A₁B₁B₃`. -/
noncomputable def latArc₃₁ : ℝ := trapezoidHorocycleArc P.r₃ P.r₁ P.l₃₁

/-- Lateral horocycle arc `α₃₂` at vertex `A₃` in lateral trapezoid `A₃A₂B₂B₃`. -/
noncomputable def latArc₃₂ : ℝ := trapezoidHorocycleArc P.r₃ P.r₂ P.l₂₃

theorem latArc₁₂_def : P.latArc₁₂ = trapezoidHorocycleArc P.r₁ P.r₂ P.l₁₂ := rfl

theorem latArc₁₃_def : P.latArc₁₃ = trapezoidHorocycleArc P.r₁ P.r₃ P.l₃₁ := rfl

theorem latArc₂₁_def : P.latArc₂₁ = trapezoidHorocycleArc P.r₂ P.r₁ P.l₁₂ := rfl

theorem latArc₂₃_def : P.latArc₂₃ = trapezoidHorocycleArc P.r₂ P.r₃ P.l₂₃ := rfl

theorem latArc₃₁_def : P.latArc₃₁ = trapezoidHorocycleArc P.r₃ P.r₁ P.l₃₁ := rfl

theorem latArc₃₂_def : P.latArc₃₂ = trapezoidHorocycleArc P.r₃ P.r₂ P.l₂₃ := rfl

theorem latArc₁₂_pos : 0 < P.latArc₁₂ := trapezoidHorocycleArc_pos _ _ _

theorem latArc₁₃_pos : 0 < P.latArc₁₃ := trapezoidHorocycleArc_pos _ _ _

theorem latArc₂₁_pos : 0 < P.latArc₂₁ := trapezoidHorocycleArc_pos _ _ _

theorem latArc₂₃_pos : 0 < P.latArc₂₃ := trapezoidHorocycleArc_pos _ _ _

theorem latArc₃₁_pos : 0 < P.latArc₃₁ := trapezoidHorocycleArc_pos _ _ _

theorem latArc₃₂_pos : 0 < P.latArc₃₂ := trapezoidHorocycleArc_pos _ _ _

/-- Lower hyperbolic base edge length `B₁B₂` of `P`. -/
noncomputable def lowerEdge₁₂ : ℝ := semiIdealLowerEdge P.r₁ P.r₂ P.l₁₂

/-- Lower hyperbolic base edge length `B₂B₃` of `P`. -/
noncomputable def lowerEdge₂₃ : ℝ := semiIdealLowerEdge P.r₂ P.r₃ P.l₂₃

/-- Lower hyperbolic base edge length `B₃B₁` of `P`. -/
noncomputable def lowerEdge₃₁ : ℝ := semiIdealLowerEdge P.r₃ P.r₁ P.l₃₁

theorem lowerEdge₁₂_def : P.lowerEdge₁₂ = semiIdealLowerEdge P.r₁ P.r₂ P.l₁₂ := rfl

theorem lowerEdge₂₃_def : P.lowerEdge₂₃ = semiIdealLowerEdge P.r₂ P.r₃ P.l₂₃ := rfl

theorem lowerEdge₃₁_def : P.lowerEdge₃₁ = semiIdealLowerEdge P.r₃ P.r₁ P.l₃₁ := rfl

theorem lowerEdge₁₂_pos : 0 < P.lowerEdge₁₂ := semiIdealLowerEdge_pos _ _ _

theorem lowerEdge₂₃_pos : 0 < P.lowerEdge₂₃ := semiIdealLowerEdge_pos _ _ _

theorem lowerEdge₃₁_pos : 0 < P.lowerEdge₃₁ := semiIdealLowerEdge_pos _ _ _

@[simp, grind =] theorem cycle_upperArc₁ : P.cycle.upperArc₁ = P.upperArc₂ := by
  simp only [upperArc₁_def, upperArc₂_def, cycle]; congr 1; ring

@[simp, grind =] theorem cycle_upperArc₂ : P.cycle.upperArc₂ = P.upperArc₃ := rfl

@[simp, grind =] theorem cycle_upperArc₃ : P.cycle.upperArc₃ = P.upperArc₁ := by
  simp only [upperArc₃_def, upperArc₁_def, cycle]; congr 1; ring

private lemma swap₁₂_upperArc₁ : P.swap₁₂.upperArc₁ = P.upperArc₂ := rfl

private lemma swap₁₂_upperArc₂ : P.swap₁₂.upperArc₂ = P.upperArc₁ := rfl

private lemma swap₁₂_upperArc₃ : P.swap₁₂.upperArc₃ = P.upperArc₃ := by
  simp only [upperArc₃_def, swap₁₂]; congr 1; ring

/-- Strict Euclidean horosphere link-triangle inequalities at `A₁, A₂, A₃`. -/
def IsAdmissible : Prop :=
  (|P.latArc₁₂ - P.latArc₁₃| < P.upperArc₁ ∧ P.upperArc₁ < P.latArc₁₂ + P.latArc₁₃) ∧
  (|P.latArc₂₃ - P.latArc₂₁| < P.upperArc₂ ∧ P.upperArc₂ < P.latArc₂₃ + P.latArc₂₁) ∧
  (|P.latArc₃₁ - P.latArc₃₂| < P.upperArc₃ ∧ P.upperArc₃ < P.latArc₃₁ + P.latArc₃₂)

theorem isAdmissible_def : P.IsAdmissible =
    ((|P.latArc₁₂ - P.latArc₁₃| < P.upperArc₁ ∧ P.upperArc₁ < P.latArc₁₂ + P.latArc₁₃) ∧
    (|P.latArc₂₃ - P.latArc₂₁| < P.upperArc₂ ∧ P.upperArc₂ < P.latArc₂₃ + P.latArc₂₁) ∧
    (|P.latArc₃₁ - P.latArc₃₂| < P.upperArc₃ ∧ P.upperArc₃ < P.latArc₃₁ + P.latArc₃₂)) := rfl

@[simp, grind =] theorem isAdmissible_iff : P.IsAdmissible ↔
    (|P.latArc₁₂ - P.latArc₁₃| < P.upperArc₁ ∧ P.upperArc₁ < P.latArc₁₂ + P.latArc₁₃) ∧
    (|P.latArc₂₃ - P.latArc₂₁| < P.upperArc₂ ∧ P.upperArc₂ < P.latArc₂₃ + P.latArc₂₁) ∧
    (|P.latArc₃₁ - P.latArc₃₂| < P.upperArc₃ ∧ P.upperArc₃ < P.latArc₃₁ + P.latArc₃₂) := Iff.rfl

/-- Lateral interior dihedral angle `ω₁` along `A₁B₁` (opposite `upperArc₁` at `A₁`). -/
noncomputable def omega₁ : ℝ := linkTriangleAngle P.latArc₁₂ P.latArc₁₃ P.upperArc₁

/-- Lateral interior dihedral angle `ω₂` along `A₂B₂` (opposite `upperArc₂` at `A₂`). -/
noncomputable def omega₂ : ℝ := linkTriangleAngle P.latArc₂₃ P.latArc₂₁ P.upperArc₂

/-- Lateral interior dihedral angle `ω₃` along `A₃B₃` (opposite `upperArc₃` at `A₃`). -/
noncomputable def omega₃ : ℝ := linkTriangleAngle P.latArc₃₁ P.latArc₃₂ P.upperArc₃

/-- Upper interior dihedral angle `φ₁` along `A₂A₃` (opposite vertex `A₁`). -/
noncomputable def phi₁ : ℝ := linkTriangleAngle P.latArc₂₃ P.upperArc₂ P.latArc₂₁

/-- Upper interior dihedral angle `φ₂` along `A₃A₁` (opposite vertex `A₂`). -/
noncomputable def phi₂ : ℝ := linkTriangleAngle P.latArc₃₁ P.upperArc₃ P.latArc₃₂

/-- Upper interior dihedral angle `φ₃` along `A₁A₂` (opposite vertex `A₃`). -/
noncomputable def phi₃ : ℝ := linkTriangleAngle P.latArc₁₂ P.upperArc₁ P.latArc₁₃

theorem omega₁_def : P.omega₁ = linkTriangleAngle P.latArc₁₂ P.latArc₁₃ P.upperArc₁ := rfl

theorem omega₂_def : P.omega₂ = linkTriangleAngle P.latArc₂₃ P.latArc₂₁ P.upperArc₂ := rfl

theorem omega₃_def : P.omega₃ = linkTriangleAngle P.latArc₃₁ P.latArc₃₂ P.upperArc₃ := rfl

theorem phi₁_def : P.phi₁ = linkTriangleAngle P.latArc₂₃ P.upperArc₂ P.latArc₂₁ := rfl

theorem phi₂_def : P.phi₂ = linkTriangleAngle P.latArc₃₁ P.upperArc₃ P.latArc₃₂ := rfl

theorem phi₃_def : P.phi₃ = linkTriangleAngle P.latArc₁₂ P.upperArc₁ P.latArc₁₃ := rfl

@[simp, grind =] theorem cycle_omega₁ : P.cycle.omega₁ = P.omega₂ := by
  rw [omega₁_def, cycle_upperArc₁]; rfl

@[simp, grind =] theorem cycle_omega₂ : P.cycle.omega₂ = P.omega₃ := rfl

@[simp, grind =] theorem cycle_omega₃ : P.cycle.omega₃ = P.omega₁ := by
  rw [omega₃_def, cycle_upperArc₃]; rfl

@[simp, grind =] theorem cycle_phi₁ : P.cycle.phi₁ = P.phi₂ := rfl

@[simp, grind =] theorem cycle_phi₂ : P.cycle.phi₂ = P.phi₃ := by
  rw [phi₂_def, cycle_upperArc₃]; rfl

@[simp, grind =] theorem cycle_phi₃ : P.cycle.phi₃ = P.phi₁ := by
  rw [phi₃_def, cycle_upperArc₁]; rfl

/-- Cyclic permutation preserves prism admissibility. -/
theorem IsAdmissible.cycle_prism {P : SemiIdealPrism} (h : P.IsAdmissible) :
    P.cycle.IsAdmissible := by
  rw [isAdmissible_iff] at h ⊢
  rw [cycle_upperArc₁, cycle_upperArc₃]; exact ⟨h.2.1, h.2.2, h.1⟩

private lemma swap₁₂_omega₁ : P.swap₁₂.omega₁ = P.omega₂ := by
  rw [omega₁_def, swap₁₂_upperArc₁]; exact linkTriangleAngle_comm _ _ _

/-- **Exact vertex-swap cosine identity**: link-triangle cosines of `φ₃` at `A₁` and `A₂` agree. -/
theorem upperDihedralCos_eq_of_swap :
    linkTriangleCos P.latArc₁₂ P.upperArc₁ P.latArc₁₃ =
      linkTriangleCos P.latArc₂₁ P.upperArc₂ P.latArc₂₃ := by
  have hscale : ∀ Q : SemiIdealPrism, linkTriangleCos Q.latArc₁₂ Q.upperArc₁ Q.latArc₁₃ =
      (Real.exp (Q.r₂ + (Q.l₃₁ - Q.l₁₂ - Q.l₂₃) / 2) +
          Real.exp (Q.r₁ + (Q.l₂₃ - Q.l₁₂ - Q.l₃₁) / 2) -
          Real.exp (Q.r₃ + (Q.l₁₂ - Q.l₂₃ - Q.l₃₁) / 2)) /
        (2 * (Real.exp Q.r₁ * Q.latArc₁₂)) := fun Q ↦ by
    set s := Real.exp (Q.r₁ - (Q.l₂₃ - Q.l₁₂ - Q.l₃₁) / 2)
    have hs : s ≠ 0 := (Real.exp_pos _).ne'
    have hs_den : Q.upperArc₁ * s = Real.exp Q.r₁ := by
      rw [upperArc₁_def, ← Real.exp_add]; congr 1; ring
    have hnum_diff : Q.latArc₁₂ ^ 2 + Q.upperArc₁ ^ 2 - Q.latArc₁₃ ^ 2 =
        Real.exp (Q.r₂ - Q.r₁ - Q.l₁₂) + Real.exp (Q.l₂₃ - Q.l₁₂ - Q.l₃₁) -
          Real.exp (Q.r₃ - Q.r₁ - Q.l₃₁) := by
      rw [latArc₁₂_def, latArc₁₃_def, sq_trapezoidHorocycleArc, sq_trapezoidHorocycleArc,
        trapezoidHorocycleArcSq_def, trapezoidHorocycleArcSq_def, sq_upperArc₁]; ring
    have hnum_mul : (Real.exp (Q.r₂ - Q.r₁ - Q.l₁₂) + Real.exp (Q.l₂₃ - Q.l₁₂ - Q.l₃₁) -
          Real.exp (Q.r₃ - Q.r₁ - Q.l₃₁)) * s =
        Real.exp (Q.r₂ + (Q.l₃₁ - Q.l₁₂ - Q.l₂₃) / 2) +
          Real.exp (Q.r₁ + (Q.l₂₃ - Q.l₁₂ - Q.l₃₁) / 2) -
          Real.exp (Q.r₃ + (Q.l₁₂ - Q.l₂₃ - Q.l₃₁) / 2) := by
      dsimp only [s]; rw [sub_mul, add_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        show Q.r₂ - Q.r₁ - Q.l₁₂ + (Q.r₁ - (Q.l₂₃ - Q.l₁₂ - Q.l₃₁) / 2) =
          Q.r₂ + (Q.l₃₁ - Q.l₁₂ - Q.l₂₃) / 2 by ring,
        show Q.l₂₃ - Q.l₁₂ - Q.l₃₁ + (Q.r₁ - (Q.l₂₃ - Q.l₁₂ - Q.l₃₁) / 2) =
          Q.r₁ + (Q.l₂₃ - Q.l₁₂ - Q.l₃₁) / 2 by ring,
        show Q.r₃ - Q.r₁ - Q.l₃₁ + (Q.r₁ - (Q.l₂₃ - Q.l₁₂ - Q.l₃₁) / 2) =
          Q.r₃ + (Q.l₁₂ - Q.l₂₃ - Q.l₃₁) / 2 by ring]
    rw [linkTriangleCos_def, hnum_diff, ← mul_div_mul_right _ _ hs, hnum_mul,
      show 2 * Q.latArc₁₂ * Q.upperArc₁ * s = 2 * (Q.upperArc₁ * s * Q.latArc₁₂) by ring, hs_den]
  have h1 := hscale P; have h2 := hscale P.swap₁₂; rw [swap₁₂_upperArc₁] at h2
  change linkTriangleCos P.latArc₂₁ P.upperArc₂ P.latArc₂₃ = _ at h2; rw [h1, h2]
  have hden : Real.exp P.r₁ * P.latArc₁₂ = Real.exp P.swap₁₂.r₁ * P.latArc₂₁ :=
    exp_mul_trapezoidHorocycleArc_comm P.r₁ P.r₂ P.l₁₂
  change _ = _ / (2 * (Real.exp P.swap₁₂.r₁ * P.latArc₂₁)); rw [← hden]; congr 1
  simp only [swap₁₂]
  rw [show P.r₃ + (P.l₁₂ - P.l₃₁ - P.l₂₃) / 2 = P.r₃ + (P.l₁₂ - P.l₂₃ - P.l₃₁) / 2 by ring]; ring

/-- The upper dihedral angle `φ₃` along `A₁A₂` agrees with the link-triangle angle at `A₂`. -/
theorem phi₃_eq_at_vertex₂ : P.phi₃ = linkTriangleAngle P.latArc₂₁ P.upperArc₂ P.latArc₂₃ := by
  rw [phi₃_def, linkTriangleAngle_def, linkTriangleAngle_def, upperDihedralCos_eq_of_swap]

theorem phi₁_eq_at_vertex₃ : P.phi₁ = linkTriangleAngle P.latArc₃₂ P.upperArc₃ P.latArc₃₁ := by
  have h := P.cycle.phi₃_eq_at_vertex₂; rw [cycle_phi₃, cycle_upperArc₂] at h; exact h

theorem phi₂_eq_at_vertex₁ : P.phi₂ = linkTriangleAngle P.latArc₁₃ P.upperArc₁ P.latArc₁₂ := by
  have h := P.cycle.cycle.phi₃_eq_at_vertex₂
  rw [cycle_phi₃, cycle_phi₁, cycle_upperArc₂, cycle_upperArc₃] at h; exact h

private lemma swap₁₂_phi₃ : P.swap₁₂.phi₃ = P.phi₃ := by
  rw [phi₃_def, swap₁₂_upperArc₁]; exact (phi₃_eq_at_vertex₂ P).symm
end Defs
section Admissible
variable {P : SemiIdealPrism}
private lemma IsAdmissible.cycle (h : P.IsAdmissible) : P.cycle.IsAdmissible :=
  ⟨by rw [cycle_upperArc₁]; exact h.2.1, by rw [cycle_upperArc₂]; exact h.2.2,
   by rw [cycle_upperArc₃]; exact h.1⟩

private lemma IsAdmissible.swap₁₂ (h : P.IsAdmissible) : P.swap₁₂.IsAdmissible :=
  ⟨by rw [swap₁₂_upperArc₁]; change |P.latArc₂₁ - P.latArc₂₃| < _ ∧ _ < P.latArc₂₁ + P.latArc₂₃
      rw [abs_sub_comm, add_comm]; exact h.2.1,
   by rw [swap₁₂_upperArc₂]; change |P.latArc₁₃ - P.latArc₁₂| < _ ∧ _ < P.latArc₁₃ + P.latArc₁₂
      rw [abs_sub_comm, add_comm]; exact h.1,
   by rw [swap₁₂_upperArc₃]; change |P.latArc₃₂ - P.latArc₃₁| < _ ∧ _ < P.latArc₃₂ + P.latArc₃₁
      rw [abs_sub_comm, add_comm]; exact h.2.2⟩

theorem omega₁_pos (h : P.IsAdmissible) : 0 < P.omega₁ :=
  let ht := strict_tri_of_abs_lt h.1.1 h.1.2; linkTriangleAngle_pos ht.1 ht.2.1 ht.2.2

theorem omega₁_lt_pi (h : P.IsAdmissible) : P.omega₁ < Real.pi :=
  let ht := strict_tri_of_abs_lt h.1.1 h.1.2; linkTriangleAngle_lt_pi ht.1 ht.2.1 ht.2.2

theorem omega₂_pos (h : P.IsAdmissible) : 0 < P.omega₂ := by
  rw [← cycle_omega₁]; exact omega₁_pos h.cycle

theorem omega₂_lt_pi (h : P.IsAdmissible) : P.omega₂ < Real.pi := by
  rw [← cycle_omega₁]; exact omega₁_lt_pi h.cycle

theorem omega₃_pos (h : P.IsAdmissible) : 0 < P.omega₃ := by
  rw [← cycle_omega₂, ← cycle_omega₁]; exact omega₁_pos h.cycle.cycle

theorem omega₃_lt_pi (h : P.IsAdmissible) : P.omega₃ < Real.pi := by
  rw [← cycle_omega₂, ← cycle_omega₁]; exact omega₁_lt_pi h.cycle.cycle

theorem phi₃_pos (h : P.IsAdmissible) : 0 < P.phi₃ := by
  have ht := strict_tri_of_abs_lt h.1.1 h.1.2
  exact linkTriangleAngle_pos (by linarith) (by linarith) (by linarith)

theorem phi₃_lt_pi (h : P.IsAdmissible) : P.phi₃ < Real.pi := by
  have ht := strict_tri_of_abs_lt h.1.1 h.1.2
  exact linkTriangleAngle_lt_pi (by linarith) (by linarith) (by linarith)

theorem phi₁_pos (h : P.IsAdmissible) : 0 < P.phi₁ := by rw [← cycle_phi₃]; exact phi₃_pos h.cycle

theorem phi₁_lt_pi (h : P.IsAdmissible) : P.phi₁ < Real.pi := by
  rw [← cycle_phi₃]; exact phi₃_lt_pi h.cycle

theorem phi₂_pos (h : P.IsAdmissible) : 0 < P.phi₂ := by
  rw [← cycle_phi₁, ← cycle_phi₃]; exact phi₃_pos h.cycle.cycle

theorem phi₂_lt_pi (h : P.IsAdmissible) : P.phi₂ < Real.pi := by
  rw [← cycle_phi₁, ← cycle_phi₃]; exact phi₃_lt_pi h.cycle.cycle

/-- Euclidean horosphere link angle-sum identity at ideal vertex `A₁`: `ω₁ + φ₂ + φ₃ = π`. -/
theorem omega₁_add_phi₂_add_phi₃ (h : P.IsAdmissible) : P.omega₁ + P.phi₂ + P.phi₃ = Real.pi := by
  have ht := strict_tri_of_abs_lt h.1.1 h.1.2
  rw [omega₁_def, phi₂_eq_at_vertex₁, phi₃_def,
    linkTriangleAngle_comm P.latArc₁₂ P.upperArc₁ P.latArc₁₃]
  exact linkTriangleAngle_sum_eq_pi ht.1 ht.2.1 ht.2.2

theorem omega₂_add_phi₃_add_phi₁ (h : P.IsAdmissible) : P.omega₂ + P.phi₃ + P.phi₁ = Real.pi := by
  rw [← cycle_omega₁, ← cycle_phi₂, ← cycle_phi₃]; exact omega₁_add_phi₂_add_phi₃ h.cycle

theorem omega₃_add_phi₁_add_phi₂ (h : P.IsAdmissible) : P.omega₃ + P.phi₁ + P.phi₂ = Real.pi := by
  rw [← cycle_omega₂, ← cycle_phi₃, ← cycle_phi₁]; exact omega₂_add_phi₃_add_phi₁ h.cycle

/-- Exact diagonal partial derivative `∂ω₁ / ∂r₁` of the lateral angle `ω₁` with respect to `r₁`. -/
theorem hasDerivAt_omega₁_r₁ (h : P.IsAdmissible) :
    HasDerivAt (fun x ↦ ({ P with r₁ := x } : SemiIdealPrism).omega₁)
      (Real.cot P.phi₃ / (2 * P.latArc₁₂ ^ 2) * (P.latArc₁₂ ^ 2 + Real.exp (-2 * P.r₁)) +
        Real.cot P.phi₂ / (2 * P.latArc₁₃ ^ 2) * (P.latArc₁₃ ^ 2 + Real.exp (-2 * P.r₁)))
      P.r₁ := by
  have ht := strict_tri_of_abs_lt h.1.1 h.1.2
  refine hasDerivAt_fn (two_side_deriv_linkTriangleAngle (c := P.upperArc₁) ht.1 ht.2.1 ht.2.2
    (hasDerivAt_trapezoidHorocycleArc_r₁ P.r₁ P.r₂ P.l₁₂)
    (hasDerivAt_trapezoidHorocycleArc_r₁ P.r₁ P.r₃ P.l₃₁)) (fun _ ↦ rfl) ?_
  rw [← latArc₁₂_def, ← latArc₁₃_def, ← phi₃_def, ← phi₂_eq_at_vertex₁]
  field_simp [P.latArc₁₂_pos.ne', P.latArc₁₃_pos.ne']; ring

/-- Exact off-diagonal partial derivative `∂ω₁ / ∂r₂` in horocycle-arc form. -/
theorem hasDerivAt_omega₁_r₂ (h : P.IsAdmissible) :
    HasDerivAt (fun y ↦ ({ P with r₂ := y } : SemiIdealPrism).omega₁)
      (Real.cot P.phi₃ / (2 * P.latArc₁₂ ^ 2) * (-P.latArc₁₂ ^ 2 + Real.exp (-2 * P.r₁))) P.r₂ := by
  have ht := strict_tri_of_abs_lt h.1.1 h.1.2
  refine hasDerivAt_fn (two_side_deriv_linkTriangleAngle (c := P.upperArc₁) ht.1 ht.2.1 ht.2.2
    (hasDerivAt_trapezoidHorocycleArc_r₂ P.r₁ P.r₂ P.l₁₂) (hasDerivAt_const P.r₂ P.latArc₁₃))
    (fun _ ↦ rfl) ?_
  rw [← latArc₁₂_def, ← phi₃_def]; field_simp [P.latArc₁₂_pos.ne']; ring

theorem hasDerivAt_omega₁_r₂_exp (h : P.IsAdmissible) :
    HasDerivAt (fun y ↦ ({ P with r₂ := y } : SemiIdealPrism).omega₁)
      (-Real.cot P.phi₃ / (2 * P.latArc₁₂ ^ 2) * Real.exp (P.r₂ - P.r₁ - P.l₁₂)) P.r₂ := by
  refine hasDerivAt_fn (hasDerivAt_omega₁_r₂ h) (fun _ ↦ rfl) ?_
  rw [show -P.latArc₁₂ ^ 2 + Real.exp (-2 * P.r₁) = -Real.exp (P.r₂ - P.r₁ - P.l₁₂) by
    rw [latArc₁₂_def, sq_trapezoidHorocycleArc, trapezoidHorocycleArcSq_def]; ring]; ring

/-- Exact off-diagonal partial derivative `∂ω₁ / ∂r₃` in horocycle-arc form. -/
theorem hasDerivAt_omega₁_r₃ (h : P.IsAdmissible) :
    HasDerivAt (fun z ↦ ({ P with r₃ := z } : SemiIdealPrism).omega₁)
      (Real.cot P.phi₂ / (2 * P.latArc₁₃ ^ 2) * (-P.latArc₁₃ ^ 2 + Real.exp (-2 * P.r₁))) P.r₃ := by
  have ht := strict_tri_of_abs_lt h.1.1 h.1.2
  refine hasDerivAt_fn (two_side_deriv_linkTriangleAngle (c := P.upperArc₁) ht.1 ht.2.1 ht.2.2
    (hasDerivAt_const P.r₃ P.latArc₁₂) (hasDerivAt_trapezoidHorocycleArc_r₂ P.r₁ P.r₃ P.l₃₁))
    (fun _ ↦ rfl) ?_
  rw [← latArc₁₃_def, ← phi₂_eq_at_vertex₁]; field_simp [P.latArc₁₃_pos.ne']; ring

theorem hasDerivAt_omega₁_r₃_exp (h : P.IsAdmissible) :
    HasDerivAt (fun z ↦ ({ P with r₃ := z } : SemiIdealPrism).omega₁)
      (-Real.cot P.phi₂ / (2 * P.latArc₁₃ ^ 2) * Real.exp (P.r₃ - P.r₁ - P.l₃₁)) P.r₃ := by
  refine hasDerivAt_fn (hasDerivAt_omega₁_r₃ h) (fun _ ↦ rfl) ?_
  rw [show -P.latArc₁₃ ^ 2 + Real.exp (-2 * P.r₁) = -Real.exp (P.r₃ - P.r₁ - P.l₃₁) by
    rw [latArc₁₃_def, sq_trapezoidHorocycleArc, trapezoidHorocycleArcSq_def]; ring]; ring

/-- Loop specialization of `∂ω₁`: when `r₁ = r₂ = t`, varying both simultaneously cancels `α₁₂²`. -/
theorem hasDerivAt_omega₁_loop_r₁₂ (h : P.IsAdmissible) (hr : P.r₁ = P.r₂) :
    HasDerivAt (fun t ↦ ({ P with r₁ := t, r₂ := t } : SemiIdealPrism).omega₁)
      (Real.cot P.phi₃ / P.latArc₁₂ ^ 2 * Real.exp (-2 * P.r₁) +
        Real.cot P.phi₂ / (2 * P.latArc₁₃ ^ 2) * (P.latArc₁₃ ^ 2 + Real.exp (-2 * P.r₁))) P.r₁ := by
  have ht : trapezoidHorocycleArc P.r₁ P.r₁ P.l₁₂ = P.latArc₁₂ := by rw [latArc₁₂_def, ← hr]
  have htri := strict_tri_of_abs_lt h.1.1 h.1.2
  refine hasDerivAt_fn (two_side_deriv_linkTriangleAngle
    (f := fun t ↦ trapezoidHorocycleArc t t P.l₁₂)
    (g := fun t ↦ trapezoidHorocycleArc t P.r₃ P.l₃₁) (c := P.upperArc₁)
    (by rw [ht]; exact htri.1) (by rw [ht]; exact htri.2.1) (by rw [ht]; exact htri.2.2)
    (hasDerivAt_trapezoidHorocycleArc_diag P.r₁ P.l₁₂)
    (hasDerivAt_trapezoidHorocycleArc_r₁ P.r₁ P.r₃ P.l₃₁)) (fun _ ↦ rfl) ?_
  rw [ht, ← latArc₁₃_def, ← phi₃_def, ← phi₂_eq_at_vertex₁]
  field_simp [P.latArc₁₂_pos.ne', P.latArc₁₃_pos.ne']; ring

theorem hasDerivAt_omega₂_r₂ (h : P.IsAdmissible) :
    HasDerivAt (fun y ↦ ({ P with r₂ := y } : SemiIdealPrism).omega₂)
      (Real.cot P.phi₁ / (2 * P.latArc₂₃ ^ 2) * (P.latArc₂₃ ^ 2 + Real.exp (-2 * P.r₂)) +
        Real.cot P.phi₃ / (2 * P.latArc₂₁ ^ 2) * (P.latArc₂₁ ^ 2 + Real.exp (-2 * P.r₂))) P.r₂ :=
  hasDerivAt_fn (hasDerivAt_omega₁_r₁ h.cycle)
    (fun y ↦ ({ P with r₂ := y } : SemiIdealPrism).cycle_omega₁)
    (by rw [cycle_phi₃, cycle_phi₂]; rfl)

theorem hasDerivAt_omega₂_r₁_exp (h : P.IsAdmissible) :
    HasDerivAt (fun x ↦ ({ P with r₁ := x } : SemiIdealPrism).omega₂)
      (-Real.cot P.phi₃ / (2 * P.latArc₂₁ ^ 2) * Real.exp (P.r₁ - P.r₂ - P.l₁₂)) P.r₁ :=
  hasDerivAt_fn (hasDerivAt_omega₁_r₂_exp h.swap₁₂)
    (fun x ↦ ({ P with r₁ := x } : SemiIdealPrism).swap₁₂_omega₁) (by rw [swap₁₂_phi₃]; rfl)

theorem hasDerivAt_omega₂_r₃_exp (h : P.IsAdmissible) :
    HasDerivAt (fun z ↦ ({ P with r₃ := z } : SemiIdealPrism).omega₂)
      (-Real.cot P.phi₁ / (2 * P.latArc₂₃ ^ 2) * Real.exp (P.r₃ - P.r₂ - P.l₂₃)) P.r₃ :=
  hasDerivAt_fn (hasDerivAt_omega₁_r₂_exp h.cycle)
    (fun z ↦ ({ P with r₃ := z } : SemiIdealPrism).cycle_omega₁) (by rw [cycle_phi₃]; rfl)

theorem hasDerivAt_omega₃_r₃ (h : P.IsAdmissible) :
    HasDerivAt (fun z ↦ ({ P with r₃ := z } : SemiIdealPrism).omega₃)
      (Real.cot P.phi₂ / (2 * P.latArc₃₁ ^ 2) * (P.latArc₃₁ ^ 2 + Real.exp (-2 * P.r₃)) +
        Real.cot P.phi₁ / (2 * P.latArc₃₂ ^ 2) * (P.latArc₃₂ ^ 2 + Real.exp (-2 * P.r₃))) P.r₃ :=
  hasDerivAt_fn (hasDerivAt_omega₁_r₁ h.cycle.cycle)
    (fun z ↦ (({ P with r₃ := z } : SemiIdealPrism).cycle.cycle_omega₁).trans
      (({ P with r₃ := z } : SemiIdealPrism).cycle_omega₂))
    (by rw [cycle_phi₃, cycle_phi₁, cycle_phi₂, cycle_phi₃]; rfl)

theorem hasDerivAt_omega₃_r₁_exp (h : P.IsAdmissible) :
    HasDerivAt (fun x ↦ ({ P with r₁ := x } : SemiIdealPrism).omega₃)
      (-Real.cot P.phi₂ / (2 * P.latArc₃₁ ^ 2) * Real.exp (P.r₁ - P.r₃ - P.l₃₁)) P.r₁ :=
  hasDerivAt_fn (hasDerivAt_omega₁_r₂_exp h.cycle.cycle)
    (fun x ↦ (({ P with r₁ := x } : SemiIdealPrism).cycle.cycle_omega₁).trans
      (({ P with r₁ := x } : SemiIdealPrism).cycle_omega₂)) (by rw [cycle_phi₃, cycle_phi₁]; rfl)

theorem hasDerivAt_omega₃_r₂_exp (h : P.IsAdmissible) :
    HasDerivAt (fun y ↦ ({ P with r₂ := y } : SemiIdealPrism).omega₃)
      (-Real.cot P.phi₁ / (2 * P.latArc₃₂ ^ 2) * Real.exp (P.r₂ - P.r₃ - P.l₂₃)) P.r₂ :=
  hasDerivAt_fn (hasDerivAt_omega₁_r₃_exp h.cycle.cycle)
    (fun y ↦ (({ P with r₂ := y } : SemiIdealPrism).cycle.cycle_omega₁).trans
      (({ P with r₂ := y } : SemiIdealPrism).cycle_omega₂)) (by rw [cycle_phi₂, cycle_phi₃]; rfl)

/-- **Symmetry of mixed off-diagonal partial derivatives**: `∂ω₁ / ∂r₂ = ∂ω₂ / ∂r₁`. -/
theorem deriv_omega₁_r₂_eq_deriv_omega₂_r₁ (h : P.IsAdmissible) :
    deriv (fun y ↦ ({ P with r₂ := y } : SemiIdealPrism).omega₁) P.r₂ =
      deriv (fun x ↦ ({ P with r₁ := x } : SemiIdealPrism).omega₂) P.r₁ := by
  rw [(hasDerivAt_omega₁_r₂_exp h).deriv, (hasDerivAt_omega₂_r₁_exp h).deriv]
  have hcomm := exp_div_trapezoidHorocycleArc_sq_comm P.r₁ P.r₂ P.l₁₂
  rw [← latArc₁₂_def, ← latArc₂₁_def] at hcomm
  linear_combination (-Real.cot P.phi₃ / 2) * hcomm

theorem deriv_omega₂_r₃_eq_deriv_omega₃_r₂ (h : P.IsAdmissible) :
    deriv (fun z ↦ ({ P with r₃ := z } : SemiIdealPrism).omega₂) P.r₃ =
      deriv (fun y ↦ ({ P with r₂ := y } : SemiIdealPrism).omega₃) P.r₂ := by
  rw [(hasDerivAt_omega₂_r₃_exp h).deriv, (hasDerivAt_omega₃_r₂_exp h).deriv]
  have hcomm := exp_div_trapezoidHorocycleArc_sq_comm P.r₂ P.r₃ P.l₂₃
  rw [← latArc₂₃_def, ← latArc₃₂_def] at hcomm
  linear_combination (-Real.cot P.phi₁ / 2) * hcomm

theorem deriv_omega₃_r₁_eq_deriv_omega₁_r₃ (h : P.IsAdmissible) :
    deriv (fun x ↦ ({ P with r₁ := x } : SemiIdealPrism).omega₃) P.r₁ =
      deriv (fun z ↦ ({ P with r₃ := z } : SemiIdealPrism).omega₁) P.r₃ := by
  rw [(hasDerivAt_omega₃_r₁_exp h).deriv, (hasDerivAt_omega₁_r₃_exp h).deriv]
  have hcomm := exp_div_trapezoidHorocycleArc_sq_comm P.r₃ P.r₁ P.l₃₁
  rw [← latArc₃₁_def, ← latArc₁₃_def] at hcomm
  linear_combination (-Real.cot P.phi₂ / 2) * hcomm
end Admissible
end SemiIdealPrism

/-! ### 2. Lobachevsky function, generalized Schläfli formula, and Legendre-dual Hessian -/

/-- The **Lobachevsky function** `Λ(θ) = -∫₀^θ log |2 sin t| dt`. -/
noncomputable def lobachevsky (θ : ℝ) : ℝ := -∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin t|

theorem lobachevsky_def (θ : ℝ) : lobachevsky θ = -∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin t| :=
  rfl

@[simp, grind =] theorem lobachevsky_zero : lobachevsky 0 = 0 := by simp [lobachevsky_def]

@[simp, grind =] theorem lobachevsky_neg (θ : ℝ) : lobachevsky (-θ) = -lobachevsky θ := by
  have hcomp := intervalIntegral.integral_comp_neg (fun t ↦ Real.log |2 * Real.sin t|)
    (a := 0) (b := -θ)
  simp only [neg_neg, neg_zero, Real.sin_neg, mul_neg, abs_neg] at hcomp
  rw [lobachevsky_def, lobachevsky_def, hcomp, intervalIntegral.integral_symm 0 θ]

private lemma intervalIntegrable_log_two_sin (a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.log |2 * Real.sin t|) MeasureTheory.volume a b := by
  rw [show (fun t ↦ Real.log |2 * Real.sin t|) = fun t ↦ Real.log (2 * Real.sin t) from
    funext fun _ ↦ Real.log_abs _]
  exact ((analyticOnNhd_const (v := (2 : ℝ))).mul
    Real.analyticOnNhd_sin).meromorphicOn.intervalIntegrable_log

/-- Fundamental theorem of calculus for `lobachevsky` on `(0, π)`: `Λ'(θ) = -log (2 sin θ)`. -/
theorem hasDerivAt_lobachevsky {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt lobachevsky (-Real.log (2 * Real.sin θ)) θ := by
  have hpos : 0 < 2 * Real.sin θ := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hmeas : Measurable (fun t : ℝ ↦ Real.log |2 * Real.sin t|) :=
    Real.measurable_log.comp (measurable_const.mul Real.measurable_sin).norm
  have hcont : ContinuousAt (fun t : ℝ ↦ Real.log |2 * Real.sin t|) θ :=
    ((continuousAt_const.mul Real.continuous_sin.continuousAt).abs).log (abs_pos_of_pos hpos).ne'
  have hint := intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_log_two_sin 0 θ)
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcont
  rw [abs_of_pos hpos] at hint; exact hasDerivAt_fn hint.neg (fun _ ↦ rfl) rfl

namespace SemiIdealPrism
/-- **Hyperbolic volume of a semi-ideal prism** via the Lobachevsky function:
`V(P) = (Λ(φ₁) + Λ(φ₂) + Λ(φ₃) + Λ(ω₁) + Λ(ω₂) + Λ(ω₃) + Λ(φ₁ + φ₂ + φ₃ - π)) / 2`. -/
noncomputable def volume (P : SemiIdealPrism) : ℝ :=
  (lobachevsky P.phi₁ + lobachevsky P.phi₂ + lobachevsky P.phi₃ +
    lobachevsky P.omega₁ + lobachevsky P.omega₂ + lobachevsky P.omega₃ +
    lobachevsky (P.phi₁ + P.phi₂ + P.phi₃ - Real.pi)) / 2

theorem volume_def (P : SemiIdealPrism) :
    P.volume = (lobachevsky P.phi₁ + lobachevsky P.phi₂ + lobachevsky P.phi₃ +
      lobachevsky P.omega₁ + lobachevsky P.omega₂ + lobachevsky P.omega₃ +
      lobachevsky (P.phi₁ + P.phi₂ + P.phi₃ - Real.pi)) / 2 := rfl

/-- Weight law `exp (l₁₂ - r₁ - r₂) = sin φ₃ sin (φ₁ + φ₂ + φ₃ - π) / (sin ω₁ sin ω₂)`. -/
theorem exp_upper_sub_weights_eq_sin {P : SemiIdealPrism} (h : P.IsAdmissible) :
    Real.exp (P.l₁₂ - P.r₁ - P.r₂) =
      Real.sin P.phi₃ * Real.sin (P.phi₁ + P.phi₂ + P.phi₃ - Real.pi) /
        (Real.sin P.omega₁ * Real.sin P.omega₂) := by
  have ht₁ := strict_tri_of_abs_lt h.1.1 h.1.2; have ht₂ := strict_tri_of_abs_lt h.2.1.1 h.2.1.2
  have hsines₁ : P.latArc₁₂ * Real.sin P.omega₁ = P.upperArc₁ * Real.sin P.phi₂ := by
    rw [omega₁_def, phi₂_eq_at_vertex₁, sin_linkTriangleAngle_eq ht₁.1 ht₁.2.1 ht₁.2.2,
      sin_linkTriangleAngle_eq (by linarith) (by linarith) (by linarith),
      show (P.latArc₁₃ + P.upperArc₁ + P.latArc₁₂) * (P.upperArc₁ + P.latArc₁₂ - P.latArc₁₃) *
          (P.latArc₁₃ + P.latArc₁₂ - P.upperArc₁) * (P.latArc₁₃ + P.upperArc₁ - P.latArc₁₂) =
        (P.latArc₁₂ + P.latArc₁₃ + P.upperArc₁) * (P.latArc₁₃ + P.upperArc₁ - P.latArc₁₂) *
          (P.latArc₁₂ + P.upperArc₁ - P.latArc₁₃) * (P.latArc₁₂ + P.latArc₁₃ - P.upperArc₁) by ring]
    field_simp [P.latArc₁₂_pos.ne', P.latArc₁₃_pos.ne', P.upperArc₁_pos.ne']
  have hsines₂ : P.latArc₂₁ * Real.sin P.omega₂ = P.upperArc₂ * Real.sin P.phi₁ := by
    rw [omega₂_def, phi₁_def, sin_linkTriangleAngle_eq ht₂.1 ht₂.2.1 ht₂.2.2,
      sin_linkTriangleAngle_eq (by linarith) (by linarith) (by linarith),
      show (P.latArc₂₃ + P.upperArc₂ + P.latArc₂₁) * (P.upperArc₂ + P.latArc₂₁ - P.latArc₂₃) *
          (P.latArc₂₃ + P.latArc₂₁ - P.upperArc₂) * (P.latArc₂₃ + P.upperArc₂ - P.latArc₂₁) =
        (P.latArc₂₃ + P.latArc₂₁ + P.upperArc₂) * (P.latArc₂₁ + P.upperArc₂ - P.latArc₂₃) *
          (P.latArc₂₃ + P.upperArc₂ - P.latArc₂₁) * (P.latArc₂₃ + P.latArc₂₁ - P.upperArc₂) by ring]
    field_simp [P.latArc₂₁_pos.ne', P.latArc₂₃_pos.ne', P.upperArc₂_pos.ne']
  have harc_prod : P.latArc₁₂ * P.latArc₂₁ =
      Real.exp (-P.l₁₂) * (1 + Real.exp (P.l₁₂ - P.r₁ - P.r₂)) := by
    have hcomm := exp_mul_trapezoidHorocycleArc_comm P.r₁ P.r₂ P.l₁₂
    rw [← latArc₁₂_def, ← latArc₂₁_def] at hcomm
    have hsq : Real.exp P.r₁ * Real.exp P.r₂ * (P.latArc₁₂ * P.latArc₂₁) =
        Real.exp P.r₁ * Real.exp P.r₂ *
          (Real.exp (-P.l₁₂) * (1 + Real.exp (P.l₁₂ - P.r₁ - P.r₂))) := by
      calc Real.exp P.r₁ * Real.exp P.r₂ * (P.latArc₁₂ * P.latArc₂₁)
        _ = Real.exp P.r₁ ^ 2 * P.latArc₁₂ ^ 2 := by
            linear_combination -Real.exp P.r₁ * P.latArc₁₂ * hcomm
        _ = Real.exp (P.r₁ + P.r₂ - P.l₁₂) + 1 := by
            rw [latArc₁₂_def, sq_trapezoidHorocycleArc, trapezoidHorocycleArcSq_def,
              ← Real.exp_nat_mul, mul_add, ← Real.exp_add, ← Real.exp_add,
              show (2 : ℕ) * P.r₁ + (P.r₂ - P.r₁ - P.l₁₂) = P.r₁ + P.r₂ - P.l₁₂ by push_cast; ring,
              show (2 : ℕ) * P.r₁ + -2 * P.r₁ = 0 by push_cast; ring, Real.exp_zero]
        _ = Real.exp P.r₁ * Real.exp P.r₂ *
              (Real.exp (-P.l₁₂) * (1 + Real.exp (P.l₁₂ - P.r₁ - P.r₂))) := by
            rw [← Real.exp_add P.r₁ P.r₂, ← mul_assoc, ← Real.exp_add, mul_add, mul_one,
              ← Real.exp_add, show P.r₁ + P.r₂ + -P.l₁₂ = P.r₁ + P.r₂ - P.l₁₂ by ring,
              show P.r₁ + P.r₂ - P.l₁₂ + (P.l₁₂ - P.r₁ - P.r₂) = 0 by ring, Real.exp_zero]
    exact mul_left_cancel₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne' hsq
  have hup_prod : P.upperArc₁ * P.upperArc₂ = Real.exp (-P.l₁₂) := by
    rw [upperArc₁_def, upperArc₂_def, ← Real.exp_add]; congr 1; ring
  have hprod : (1 + Real.exp (P.l₁₂ - P.r₁ - P.r₂)) * (Real.sin P.omega₁ * Real.sin P.omega₂) =
      Real.sin P.phi₁ * Real.sin P.phi₂ := by
    have hm : P.latArc₁₂ * P.latArc₂₁ * (Real.sin P.omega₁ * Real.sin P.omega₂) =
        P.upperArc₁ * P.upperArc₂ * (Real.sin P.phi₁ * Real.sin P.phi₂) := by
      linear_combination congrArg₂ (· * ·) hsines₁ hsines₂
    rw [harc_prod, hup_prod] at hm
    exact mul_left_cancel₀ (Real.exp_pos (-P.l₁₂)).ne' (by linarith)
  have hω₁ : Real.sin P.omega₁ = Real.sin (P.phi₂ + P.phi₃) := by
    rw [show P.omega₁ = Real.pi - (P.phi₂ + P.phi₃) by linarith [omega₁_add_phi₂_add_phi₃ h],
      Real.sin_pi_sub]
  have hω₂ : Real.sin P.omega₂ = Real.sin (P.phi₃ + P.phi₁) := by
    rw [show P.omega₂ = Real.pi - (P.phi₃ + P.phi₁) by linarith [omega₂_add_phi₃_add_phi₁ h],
      Real.sin_pi_sub]
  have htrig : Real.sin P.phi₁ * Real.sin P.phi₂ - Real.sin P.omega₁ * Real.sin P.omega₂ =
      Real.sin P.phi₃ * Real.sin (P.phi₁ + P.phi₂ + P.phi₃ - Real.pi) := by
    rw [hω₁, hω₂, Real.sin_sub_pi, Real.sin_add P.phi₂ P.phi₃, Real.sin_add P.phi₃ P.phi₁,
      Real.sin_add (P.phi₁ + P.phi₂) P.phi₃, Real.sin_add P.phi₁ P.phi₂,
      Real.cos_add P.phi₁ P.phi₂]
    linear_combination -Real.sin P.phi₁ * Real.sin P.phi₂ * Real.sin_sq_add_cos_sq P.phi₃
  rw [eq_div_iff (mul_pos (Real.sin_pos_of_pos_of_lt_pi (omega₁_pos h) (omega₁_lt_pi h))
    (Real.sin_pos_of_pos_of_lt_pi (omega₂_pos h) (omega₂_lt_pi h))).ne']; linarith

/-- In any admissible semi-ideal prism, `π < φ₁ + φ₂ + φ₃ < 3π / 2`. -/
theorem upper_dihedral_sum_sub_pi_mem_Ioo {P : SemiIdealPrism} (h : P.IsAdmissible) :
    P.phi₁ + P.phi₂ + P.phi₃ - Real.pi ∈ Ioo 0 (Real.pi / 2) := by
  have hsum3 : (P.omega₁ + P.omega₂ + P.omega₃) + 2 * (P.phi₁ + P.phi₂ + P.phi₃) =
      3 * Real.pi := by
    linarith [omega₁_add_phi₂_add_phi₃ h, omega₂_add_phi₃_add_phi₁ h, omega₃_add_phi₁_add_phi₂ h]
  refine ⟨?_, by linarith [omega₁_pos h, omega₂_pos h, omega₃_pos h]⟩
  by_contra hle; push Not at hle
  have hsin_nonpos : Real.sin (P.phi₁ + P.phi₂ + P.phi₃ - Real.pi) ≤ 0 := by
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [phi₁_pos h, phi₂_pos h, phi₃_pos h] : -(P.phi₁ + P.phi₂ + P.phi₃ - Real.pi) ≤ _)
    rw [Real.sin_neg] at hnn; linarith
  have hrhs : Real.sin P.phi₃ * Real.sin (P.phi₁ + P.phi₂ + P.phi₃ - Real.pi) /
      (Real.sin P.omega₁ * Real.sin P.omega₂) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos
        (Real.sin_pos_of_pos_of_lt_pi (phi₃_pos h) (phi₃_lt_pi h)).le hsin_nonpos)
      (mul_pos (Real.sin_pos_of_pos_of_lt_pi (omega₁_pos h) (omega₁_lt_pi h))
        (Real.sin_pos_of_pos_of_lt_pi (omega₂_pos h) (omega₂_lt_pi h))).le
  linarith [exp_upper_sub_weights_eq_sin h, Real.exp_pos (P.l₁₂ - P.r₁ - P.r₂)]

theorem omega_sum_lt_pi {P : SemiIdealPrism} (h : P.IsAdmissible) :
    P.omega₁ + P.omega₂ + P.omega₃ < Real.pi := by
  linarith [omega₁_add_phi₂_add_phi₃ h, omega₂_add_phi₃_add_phi₁ h, omega₃_add_phi₁_add_phi₂ h,
    (upper_dihedral_sum_sub_pi_mem_Ioo h).1]

private lemma log_sin_dihedral_eq {P : SemiIdealPrism} (h : P.IsAdmissible) :
    P.l₁₂ - P.r₁ - P.r₂ = Real.log (2 * Real.sin P.phi₃) +
      Real.log (2 * Real.sin (P.phi₁ + P.phi₂ + P.phi₃ - Real.pi)) -
      Real.log (2 * Real.sin P.omega₁) - Real.log (2 * Real.sin P.omega₂) := by
  have hsφ := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (phi₃_pos h) (phi₃_lt_pi h))
  have hsδ := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi
    (upper_dihedral_sum_sub_pi_mem_Ioo h).1
    ((upper_dihedral_sum_sub_pi_mem_Ioo h).2.trans (by linarith [Real.pi_pos])))
  have hsω₁ := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (omega₁_pos h) (omega₁_lt_pi h))
  have hsω₂ := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (omega₂_pos h) (omega₂_lt_pi h))
  have hrhs : Real.log (2 * Real.sin P.phi₃) +
        Real.log (2 * Real.sin (P.phi₁ + P.phi₂ + P.phi₃ - Real.pi)) -
        Real.log (2 * Real.sin P.omega₁) - Real.log (2 * Real.sin P.omega₂) =
      Real.log (Real.sin P.phi₃ * Real.sin (P.phi₁ + P.phi₂ + P.phi₃ - Real.pi) /
        (Real.sin P.omega₁ * Real.sin P.omega₂)) := by
    rw [sub_sub, ← Real.log_mul hsφ.ne' hsδ.ne', ← Real.log_mul hsω₁.ne' hsω₂.ne',
      ← Real.log_div (mul_pos hsφ hsδ).ne' (mul_pos hsω₁ hsω₂).ne']; congr 1; ring
  rw [hrhs, ← exp_upper_sub_weights_eq_sin h, Real.log_exp]

/-- **Rivin–Leibon Generalized Schläfli Formula** along `r₁`. -/
theorem hasDerivAt_volume_r₁ {P : SemiIdealPrism} (h : P.IsAdmissible) :
    let F := fun x : ℝ ↦ ({ P with r₁ := x } : SemiIdealPrism)
    HasDerivAt (fun x ↦ (F x).volume)
      (-((P.r₁ * deriv (fun x ↦ (F x).omega₁) P.r₁ + P.r₂ * deriv (fun x ↦ (F x).omega₂) P.r₁ +
          P.r₃ * deriv (fun x ↦ (F x).omega₃) P.r₁ + P.l₂₃ * deriv (fun x ↦ (F x).phi₁) P.r₁ +
          P.l₃₁ * deriv (fun x ↦ (F x).phi₂) P.r₁ +
          P.l₁₂ * deriv (fun x ↦ (F x).phi₃) P.r₁) / 2)) P.r₁ := by
  intro F; have hω₁ := hasDerivAt_omega₁_r₁ h; have hω₂ := hasDerivAt_omega₂_r₁_exp h
  have hω₃ := hasDerivAt_omega₃_r₁_exp h
  set ω₁' := Real.cot P.phi₃ / (2 * P.latArc₁₂ ^ 2) * (P.latArc₁₂ ^ 2 + Real.exp (-2 * P.r₁)) +
    Real.cot P.phi₂ / (2 * P.latArc₁₃ ^ 2) * (P.latArc₁₃ ^ 2 + Real.exp (-2 * P.r₁))
  set ω₂' := -Real.cot P.phi₃ / (2 * P.latArc₂₁ ^ 2) * Real.exp (P.r₁ - P.r₂ - P.l₁₂)
  set ω₃' := -Real.cot P.phi₂ / (2 * P.latArc₃₁ ^ 2) * Real.exp (P.r₁ - P.r₃ - P.l₃₁)
  set φ₁' := (ω₁' - ω₂' - ω₃') / 2; set φ₂' := (ω₂' - ω₃' - ω₁') / 2
  set φ₃' := (ω₃' - ω₁' - ω₂') / 2
  have hev_adm : ∀ᶠ x in 𝓝 P.r₁, (F x).IsAdmissible := by
    have hop {a b c : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
        (h1 : |a P.r₁ - b P.r₁| < c P.r₁) (h2 : c P.r₁ < a P.r₁ + b P.r₁) :
        ∀ᶠ x in 𝓝 P.r₁, |a x - b x| < c x ∧ c x < a x + b x :=
      ((isOpen_lt (ha.sub hb).abs hc).inter (isOpen_lt hc (ha.add hb))).mem_nhds ⟨h1, h2⟩
    exact (hop (continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_trapezoidHorocycleArc_r₁ x P.r₂ P.l₁₂).continuousAt)
        (continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_trapezoidHorocycleArc_r₁ x P.r₃ P.l₃₁).continuousAt)
        (continuous_const : Continuous fun _ : ℝ ↦ P.upperArc₁) h.1.1 h.1.2).and
      ((hop (continuous_const : Continuous fun _ : ℝ ↦ P.latArc₂₃)
          (continuous_iff_continuousAt.mpr fun x ↦
            (hasDerivAt_trapezoidHorocycleArc_r₂ P.r₂ x P.l₁₂).continuousAt)
          (continuous_const : Continuous fun _ : ℝ ↦ P.upperArc₂) h.2.1.1 h.2.1.2).and
        (hop (continuous_iff_continuousAt.mpr fun x ↦
            (hasDerivAt_trapezoidHorocycleArc_r₂ P.r₃ x P.l₃₁).continuousAt)
          (continuous_const : Continuous fun _ : ℝ ↦ P.latArc₃₂)
          (continuous_const : Continuous fun _ : ℝ ↦ P.upperArc₃) h.2.2.1 h.2.2.2))
  have hlin {u v w : SemiIdealPrism → ℝ} {u' v' w' : ℝ}
      (hu : HasDerivAt (fun x ↦ u (F x)) u' P.r₁) (hv : HasDerivAt (fun x ↦ v (F x)) v' P.r₁)
      (hw : HasDerivAt (fun x ↦ w (F x)) w' P.r₁) {φ : SemiIdealPrism → ℝ}
      (heq : ∀ Q, Q.IsAdmissible → φ Q = (Real.pi + u Q - v Q - w Q) / 2) :
      HasDerivAt (fun x ↦ φ (F x)) ((u' - v' - w') / 2) P.r₁ :=
    (hasDerivAt_fn (g := fun x ↦ (Real.pi + u (F x) - v (F x) - w (F x)) / 2)
      ((((hasDerivAt_const P.r₁ Real.pi).add hu).sub hv).sub hw |>.div_const 2)
      (fun _ ↦ rfl) (by ring)).congr_of_eventuallyEq (hev_adm.mono fun x hx ↦ heq (F x) hx)
  have hsum_all : ∀ Q : SemiIdealPrism, Q.IsAdmissible →
      (Q.omega₁ + Q.phi₂ + Q.phi₃ = Real.pi) ∧ (Q.omega₂ + Q.phi₃ + Q.phi₁ = Real.pi) ∧
      (Q.omega₃ + Q.phi₁ + Q.phi₂ = Real.pi) :=
    fun Q hQ ↦ ⟨omega₁_add_phi₂_add_phi₃ hQ, omega₂_add_phi₃_add_phi₁ hQ,
      omega₃_add_phi₁_add_phi₂ hQ⟩
  have hφ₁ : HasDerivAt (fun x ↦ (F x).phi₁) φ₁' P.r₁ :=
    hlin hω₁ hω₂ hω₃ fun Q hQ ↦ by linarith [hsum_all Q hQ]
  have hφ₂ : HasDerivAt (fun x ↦ (F x).phi₂) φ₂' P.r₁ :=
    hlin hω₂ hω₃ hω₁ fun Q hQ ↦ by linarith [hsum_all Q hQ]
  have hφ₃ : HasDerivAt (fun x ↦ (F x).phi₃) φ₃' P.r₁ :=
    hlin hω₃ hω₁ hω₂ fun Q hQ ↦ by linarith [hsum_all Q hQ]
  have hδ_mem : P.phi₁ + P.phi₂ + P.phi₃ - Real.pi ∈ Ioo 0 Real.pi :=
    ⟨(upper_dihedral_sum_sub_pi_mem_Ioo h).1,
      (upper_dihedral_sum_sub_pi_mem_Ioo h).2.trans (by linarith [Real.pi_pos])⟩
  have hLφ₁ := (hasDerivAt_lobachevsky ⟨phi₁_pos h, phi₁_lt_pi h⟩).comp P.r₁ hφ₁
  have hLφ₂ := (hasDerivAt_lobachevsky ⟨phi₂_pos h, phi₂_lt_pi h⟩).comp P.r₁ hφ₂
  have hLφ₃ := (hasDerivAt_lobachevsky ⟨phi₃_pos h, phi₃_lt_pi h⟩).comp P.r₁ hφ₃
  have hLω₁ := (hasDerivAt_lobachevsky ⟨omega₁_pos h, omega₁_lt_pi h⟩).comp P.r₁ hω₁
  have hLω₂ := (hasDerivAt_lobachevsky ⟨omega₂_pos h, omega₂_lt_pi h⟩).comp P.r₁ hω₂
  have hLω₃ := (hasDerivAt_lobachevsky ⟨omega₃_pos h, omega₃_lt_pi h⟩).comp P.r₁ hω₃
  have hLδ := (hasDerivAt_lobachevsky hδ_mem).comp P.r₁
    (hasDerivAt_fn (((hφ₁.add hφ₂).add hφ₃).sub_const Real.pi) (fun _ ↦ rfl) rfl)
  have hl₁₂ := log_sin_dihedral_eq h; have hl₂₃ := log_sin_dihedral_eq h.cycle
  rw [cycle_phi₁, cycle_phi₂, cycle_phi₃, cycle_omega₁, cycle_omega₂,
    show P.phi₂ + P.phi₃ + P.phi₁ = P.phi₁ + P.phi₂ + P.phi₃ by ring] at hl₂₃
  have hl₃₁ := log_sin_dihedral_eq h.cycle.cycle
  rw [cycle_phi₁, cycle_phi₂, cycle_phi₂, cycle_phi₃, cycle_phi₃, cycle_phi₁,
    cycle_omega₁, cycle_omega₂, cycle_omega₂, cycle_omega₃,
    show P.phi₃ + P.phi₁ + P.phi₂ = P.phi₁ + P.phi₂ + P.phi₃ by ring] at hl₃₁
  refine hasDerivAt_fn
    (((((((hLφ₁.add hLφ₂).add hLφ₃).add hLω₁).add hLω₂).add hLω₃).add hLδ).div_const 2)
    (fun _ ↦ rfl) ?_
  rw [show deriv (fun x ↦ (F x).omega₁) P.r₁ = ω₁' from hω₁.deriv,
    show deriv (fun x ↦ (F x).omega₂) P.r₁ = ω₂' from hω₂.deriv,
    show deriv (fun x ↦ (F x).omega₃) P.r₁ = ω₃' from hω₃.deriv,
    hφ₁.deriv, hφ₂.deriv, hφ₃.deriv]
  dsimp only [φ₁', φ₂', φ₃']; dsimp only [cycle] at hl₂₃ hl₃₁
  linear_combination ((ω₁' - ω₂' - ω₃') / 2 * hl₂₃ + (ω₂' - ω₃' - ω₁') / 2 * hl₃₁ +
    (ω₃' - ω₁' - ω₂') / 2 * hl₁₂) / 2
end SemiIdealPrism

/-- Single-prism discrete Hilbert–Einstein action `S₁₂₃(r)`. -/
noncomputable def prismHilbertEinstein (V : (Fin 3 → ℝ) → ℝ) (ω φ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (l r : Fin 3 → ℝ) : ℝ :=
  -2 * V r + (∑ m : Fin 3, r m * (2 * Real.pi - ω r m)) + ∑ m : Fin 3, l m * (Real.pi / 2 - φ r m)

theorem prismHilbertEinstein_def (V : (Fin 3 → ℝ) → ℝ) (ω φ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (l r : Fin 3 → ℝ) : prismHilbertEinstein V ω φ l r =
      -2 * V r + (∑ m : Fin 3, r m * (2 * Real.pi - ω r m)) +
        ∑ m : Fin 3, l m * (Real.pi / 2 - φ r m) := rfl

/-- **Schläfli / Hilbert–Einstein First-Variation Equivalence**: `∂S₁₂₃ / ∂r_k = 2π - ω_k` holds if
and only if `-2 ∂V / ∂r_k = ∑_m r_m ∂ω_m / ∂r_k + ∑_m l_m ∂φ_m / ∂r_k`. -/
theorem hasDerivAt_prismHilbertEinstein_iff_schlafli
    {V : (Fin 3 → ℝ) → ℝ} {ω φ : (Fin 3 → ℝ) → Fin 3 → ℝ} {l r : Fin 3 → ℝ}
    {k : Fin 3} {V' : ℝ} {ω' φ' : Fin 3 → ℝ}
    (hV : HasDerivAt (fun t ↦ V (Function.update r k t)) V' (r k))
    (hω : ∀ m, HasDerivAt (fun t ↦ ω (Function.update r k t) m) (ω' m) (r k))
    (hφ : ∀ m, HasDerivAt (fun t ↦ φ (Function.update r k t) m) (φ' m) (r k)) :
    HasDerivAt (fun t ↦ prismHilbertEinstein V ω φ l (Function.update r k t))
      (2 * Real.pi - ω r k) (r k) ↔ -2 * V' = (∑ m, r m * ω' m) + ∑ m, l m * φ' m := by
  have hterm_ω : ∀ m : Fin 3,
      HasDerivAt (fun t ↦ Function.update r k t m * (2 * Real.pi - ω (Function.update r k t) m))
        ((if m = k then 2 * Real.pi - ω r k else 0) - r m * ω' m) (r k) := fun m ↦ by
    have hsub := hasDerivAt_fn ((hasDerivAt_const (r k) (2 * Real.pi)).sub (hω m)) (fun _ ↦ rfl)
      (show 0 - ω' m = -ω' m by ring)
    by_cases hmk : m = k
    · subst hmk; exact hasDerivAt_fn ((hasDerivAt_id (r m)).mul hsub) (fun _ ↦ by simp)
        (by simp; ring)
    · exact hasDerivAt_fn (hsub.const_mul (r m)) (fun _ ↦ by simp [Function.update_of_ne hmk])
        (by simp [hmk])
  have hsum_ω := hasDerivAt_fn (HasDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦ hterm_ω m)
    (fun _ ↦ rfl) (show ∑ m : Fin 3, ((if m = k then 2 * Real.pi - ω r k else 0) - r m * ω' m) =
      (2 * Real.pi - ω r k) - ∑ m : Fin 3, r m * ω' m by simp [Finset.sum_sub_distrib])
  have hterm_φ : ∀ m : Fin 3,
      HasDerivAt (fun t ↦ l m * (Real.pi / 2 - φ (Function.update r k t) m))
        (-(l m * φ' m)) (r k) := fun m ↦
    hasDerivAt_fn (((hasDerivAt_const (r k) (Real.pi / 2)).sub (hφ m)).const_mul (l m))
      (fun _ ↦ rfl) (by ring)
  have hsum_φ := hasDerivAt_fn (HasDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦ hterm_φ m)
    (fun _ ↦ rfl) (by rw [Finset.sum_neg_distrib])
  have htot : HasDerivAt (fun t ↦ prismHilbertEinstein V ω φ l (Function.update r k t))
      (-2 * V' + ((2 * Real.pi - ω r k) - ∑ m, r m * ω' m) + -∑ m, l m * φ' m) (r k) :=
    hasDerivAt_fn (((hV.const_mul (-2 : ℝ)).add hsum_ω).add hsum_φ) (fun _ ↦ rfl) rfl
  exact ⟨fun h ↦ by linarith [h.unique htot], fun hsch ↦ by convert htot using 1; linarith⟩

/-- **Congruence invariance of Hessian negative definiteness** under `J : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)`. -/
theorem quadraticForm_neg_of_linearEquiv_congruence {ι : Type*} [Fintype ι]
    (H X : ι → ι → ℝ) (J : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (hH : ∀ u : ι → ℝ, u ≠ 0 → ∑ i, ∑ j, H i j * u i * u j < 0)
    (hX : ∀ v : ι → ℝ, ∑ i, ∑ j, X i j * v i * v j = ∑ i, ∑ j, H i j * J.symm v i * J.symm v j)
    {v : ι → ℝ} (hv : v ≠ 0) :
    ∑ i, ∑ j, X i j * v i * v j < 0 := by
  rw [hX v]; exact hH (J.symm v) (J.symm.map_ne_zero_iff.mpr hv)

/-- **Legendre-dual Hessian negative definiteness** (`X = -Jᵀ (-H)⁻¹ J`). -/
theorem quadraticForm_neg_of_legendreDual_inv {ι : Type*} [Fintype ι]
    (H Hinv J : ι → ι → ℝ) (hH_symm : ∀ i j, H i j = H j i)
    (hH_neg : ∀ u : ι → ℝ, u ≠ 0 → ∑ i, ∑ j, H i j * u i * u j < 0)
    (hHinv : ∀ (w : ι → ℝ) (a : ι), ∑ b, (-H a b) * (∑ c, Hinv b c * w c) = w a)
    (hJ_inj : ∀ v : ι → ℝ, v ≠ 0 → (fun a ↦ ∑ j, J a j * v j) ≠ 0)
    {v : ι → ℝ} (hv : v ≠ 0) :
    ∑ i, ∑ j, (-∑ a, ∑ b, J a i * Hinv a b * J b j) * v i * v j < 0 := by
  let w : ι → ℝ := fun a ↦ ∑ j, J a j * v j; let u : ι → ℝ := fun b ↦ ∑ c, Hinv b c * w c
  have hu_ne : u ≠ 0 := fun hu0 ↦ hJ_inj v hv <| funext fun a ↦ by
    have h0 := hHinv w a; change ∑ b, (-H a b) * u b = w a at h0; simp [hu0] at h0; exact h0.symm
  have h1 : ∑ i, ∑ j, (∑ a, ∑ b, J a i * Hinv a b * J b j) * v i * v j = ∑ a, w a * u a := by
    calc ∑ i, ∑ j, (∑ a, ∑ b, J a i * Hinv a b * J b j) * v i * v j
      _ = ∑ i, ∑ a, J a i * v i * u a := Finset.sum_congr rfl fun i _ ↦ by
          rw [show ∑ j, (∑ a, ∑ b, J a i * Hinv a b * J b j) * v i * v j =
              ∑ j, ∑ a, J a i * v i * ∑ b, Hinv a b * (J b j * v j) from
            Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ ↦ by
                rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun b _ ↦ by ring, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ a, w a * u a := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
  have hquad : ∑ i, ∑ j, (-∑ a, ∑ b, J a i * Hinv a b * J b j) * v i * v j =
      ∑ a, ∑ b, H a b * u a * u b := by
    simp only [neg_mul, Finset.sum_neg_distrib]; rw [h1]
    calc -∑ a, w a * u a = -∑ a, (∑ b, (-H a b) * u b) * u a := by
          congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [← hHinv w a]
      _ = ∑ a, ∑ b, H a b * u a * u b := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [hH_symm a b]; ring
  rw [hquad]; exact hH_neg u hu_ne

/-! ### 3. Leibon exterior dihedral angle structures on `IdealTriangulation` -/

namespace IdealTriangulation
section EdgesOf
variable {g n : ℕ} {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  (T : IdealTriangulation g n F E)
/-- The finset of undirected edges incident to at least one triangle in `X ⊆ F`. -/
def edgesOf (X : Finset F) : Finset E := (X ×ˢ (Finset.univ : Finset (Fin 3))).image T.edgeOf

theorem edgesOf_def (X : Finset F) :
    T.edgesOf X = (X ×ˢ (Finset.univ : Finset (Fin 3))).image T.edgeOf := rfl

@[simp, grind =] theorem mem_edgesOf {X : Finset F} {e : E} :
    e ∈ T.edgesOf X ↔ ∃ f ∈ X, ∃ k : Fin 3, T.edgeOf (f, k) = e := by simp [edgesOf_def]

@[simp, grind =] theorem edgesOf_empty : T.edgesOf ∅ = ∅ := by simp [edgesOf_def]

@[simp, grind =] theorem edgesOf_univ : T.edgesOf Finset.univ = Finset.univ := by
  ext e; simp only [mem_edgesOf, Finset.mem_univ, true_and, iff_true]
  obtain ⟨⟨f, k⟩, hfk⟩ := T.surjective_edgeOf e; exact ⟨f, k, hfk⟩

@[simp, grind =] theorem edgesOf_nonempty {X : Finset F} :
    (T.edgesOf X).Nonempty ↔ X.Nonempty :=
  ⟨fun ⟨_, he⟩ ↦ let ⟨f, hf, _, _⟩ := T.mem_edgesOf.mp he; ⟨f, hf⟩,
   fun ⟨f, hf⟩ ↦ ⟨T.edgeOf (f, 0), T.mem_edgesOf.mpr ⟨f, hf, 0, rfl⟩⟩⟩

/-- **Edge–face double-counting inequality**: `3 |X| ≤ 2 |edgesOf X|` for every `X ⊆ F`. -/
theorem three_mul_card_le_two_mul_card_edgesOf (X : Finset F) :
    3 * X.card ≤ 2 * (T.edgesOf X).card := by
  classical
  let S : Finset (F × Fin 3) := X ×ˢ Finset.univ
  have hle := Finset.card_le_mul_card_image (f := T.edgeOf) (s := S) 2 fun e _ ↦ by
    obtain ⟨s₀, rfl⟩ := T.surjective_edgeOf e
    have hsub : S.filter (fun s ↦ T.edgeOf s = T.edgeOf s₀) ⊆ {s₀, T.glue s₀} := fun s hs ↦ by
      rcases (T.edgeOf_eq_iff s₀ s).mp (Finset.mem_filter.mp hs).2.symm with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rwa [show S.card = 3 * X.card by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]] at hle
end EdgesOf
end IdealTriangulation

/-- An exterior dihedral angle assignment `θ : E → ℝ` is **Delaunay** if `θ e ∈ (0, π)`. -/
def IsDelaunayAngle {E : Type*} (θ : E → ℝ) : Prop := ∀ e : E, 0 < θ e ∧ θ e < Real.pi

theorem isDelaunayAngle_def {E : Type*} (θ : E → ℝ) :
    IsDelaunayAngle θ = ∀ e : E, 0 < θ e ∧ θ e < Real.pi := rfl

@[simp, grind =] theorem isDelaunayAngle_iff {E : Type*} {θ : E → ℝ} :
    IsDelaunayAngle θ ↔ ∀ e : E, 0 < θ e ∧ θ e < Real.pi := Iff.rfl

theorem IsDelaunayAngle.pos {E : Type*} {θ : E → ℝ} (h : IsDelaunayAngle θ) (e : E) : 0 < θ e :=
  (h e).1

theorem IsDelaunayAngle.lt_pi {E : Type*} {θ : E → ℝ} (h : IsDelaunayAngle θ) (e : E) :
    θ e < Real.pi := (h e).2

theorem IsDelaunayAngle.pi_sub_pos {E : Type*} {θ : E → ℝ} (h : IsDelaunayAngle θ) (e : E) :
    0 < Real.pi - θ e := sub_pos.mpr (h e).2

section LeibonAngles
variable {g n : ℕ} {F E : Type*} [Fintype F] [Fintype E]
/-- Outgoing oriented turning-angle sum at each cusp `i : Fin n` equals `2π`. -/
def IsNonSingularAngle (T : IdealTriangulation g n F E) (θ : E → ℝ) : Prop :=
  ∀ i : Fin n, ∑ e ∈ T.orientedEdgesFrom i, θ e.1 = 2 * Real.pi

theorem isNonSingularAngle_def (T : IdealTriangulation g n F E) (θ : E → ℝ) :
    IsNonSingularAngle T θ = ∀ i : Fin n, ∑ e ∈ T.orientedEdgesFrom i, θ e.1 = 2 * Real.pi := rfl

@[simp, grind =] theorem isNonSingularAngle_iff {T : IdealTriangulation g n F E} {θ : E → ℝ} :
    IsNonSingularAngle T θ ↔ ∀ i : Fin n, ∑ e ∈ T.orientedEdgesFrom i, θ e.1 = 2 * Real.pi :=
  Iff.rfl

/-- For any non-singular angle assignment on `T`, `∑_{e : E} θ e = n * π`. -/
theorem IsNonSingularAngle.sum_angle_eq {T : IdealTriangulation g n F E} {θ : E → ℝ}
    (h : IsNonSingularAngle T θ) : ∑ e : E, θ e = (n : ℝ) * Real.pi := by
  have hfiber : ∑ i : Fin n, ∑ oe ∈ T.orientedEdgesFrom i, θ oe.1 = ∑ oe : E × Bool, θ oe.1 :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun oe : E × Bool ↦ θ oe.1)
  have hprod : ∑ oe : E × Bool, θ oe.1 = 2 * ∑ e : E, θ e := by
    rw [Fintype.sum_prod_type]; simp [two_mul, Finset.sum_add_distrib]
  have hlhs : ∑ i : Fin n, ∑ oe ∈ T.orientedEdgesFrom i, θ oe.1 = (n : ℝ) * (2 * Real.pi) := by
    rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  linarith

theorem IsNonSingularAngle.sum_pi_sub_eq {T : IdealTriangulation g n F E} {θ : E → ℝ}
    (h : IsNonSingularAngle T θ) :
    ∑ e : E, (Real.pi - θ e) = (Fintype.card F : ℝ) * Real.pi + 2 * ((g : ℝ) - 1) * Real.pi := by
  have h2 : 2 ≤ n + 2 * g := by have := T.one_lt_genus; omega
  have hF : (Fintype.card F : ℝ) = 2 * ((n : ℝ) + 2 * (g : ℝ) - 2) := by
    rw [T.card_faces, idealTriangleCount_def, absEulerChar_def]
    push_cast; rw [Nat.cast_sub h2]; push_cast; ring
  have hE : (Fintype.card E : ℝ) = 3 * ((n : ℝ) + 2 * (g : ℝ) - 2) := by
    rw [T.card_edges, idealEdgeCount_def, absEulerChar_def]
    push_cast; rw [Nat.cast_sub h2]; push_cast; ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h.sum_angle_eq,
    hE, hF]; ring

/-- Subsurface Rivin–Leibon feasibility `∑_{e ∈ edgesOf X} (π - θ e) > |X| π` for `X ≠ ∅`. -/
def IsFeasibleAngle [DecidableEq E] (T : IdealTriangulation g n F E) (θ : E → ℝ) : Prop :=
  ∀ X : Finset F, X.Nonempty → (X.card : ℝ) * Real.pi < ∑ e ∈ T.edgesOf X, (Real.pi - θ e)

theorem isFeasibleAngle_def [DecidableEq E] (T : IdealTriangulation g n F E) (θ : E → ℝ) :
    IsFeasibleAngle T θ = ∀ X : Finset F, X.Nonempty →
      (X.card : ℝ) * Real.pi < ∑ e ∈ T.edgesOf X, (Real.pi - θ e) := rfl

@[simp, grind =] theorem isFeasibleAngle_iff [DecidableEq E] {T : IdealTriangulation g n F E}
    {θ : E → ℝ} : IsFeasibleAngle T θ ↔ ∀ X : Finset F, X.Nonempty →
      (X.card : ℝ) * Real.pi < ∑ e ∈ T.edgesOf X, (Real.pi - θ e) := Iff.rfl

/-- Sufficient condition for `IsFeasibleAngle`: `θ e < π / 3` for all `e : E`. -/
theorem isFeasibleAngle_of_lt_pi_div_three [DecidableEq E] (T : IdealTriangulation g n F E)
    {θ : E → ℝ} (hθ : ∀ e, θ e < Real.pi / 3) : IsFeasibleAngle T θ := fun X hX ↦ by
  have hsum_gt : ((T.edgesOf X).card : ℝ) * (2 * Real.pi / 3) <
      ∑ e ∈ T.edgesOf X, (Real.pi - θ e) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty (T.edgesOf_nonempty.mpr hX) fun e _ ↦
        show 2 * Real.pi / 3 < Real.pi - θ e by linarith [hθ e]
  have hcard : (3 : ℝ) * (X.card : ℝ) ≤ 2 * ((T.edgesOf X).card : ℝ) := by
    exact_mod_cast T.three_mul_card_le_two_mul_card_edgesOf X
  nlinarith [Real.pi_pos]

/-- **Leibon angle assignment** on `T`: Delaunay, non-singular, and feasible. -/
def IsLeibonAngleAssignment [DecidableEq E] (T : IdealTriangulation g n F E) (θ : E → ℝ) : Prop :=
  IsDelaunayAngle θ ∧ IsNonSingularAngle T θ ∧ IsFeasibleAngle T θ

theorem isLeibonAngleAssignment_def [DecidableEq E] (T : IdealTriangulation g n F E) (θ : E → ℝ) :
    IsLeibonAngleAssignment T θ =
      (IsDelaunayAngle θ ∧ IsNonSingularAngle T θ ∧ IsFeasibleAngle T θ) := rfl

@[simp, grind =] theorem isLeibonAngleAssignment_iff [DecidableEq E]
    {T : IdealTriangulation g n F E} {θ : E → ℝ} : IsLeibonAngleAssignment T θ ↔
      IsDelaunayAngle θ ∧ IsNonSingularAngle T θ ∧ IsFeasibleAngle T θ := Iff.rfl

/-- **Loop-asymmetry topological obstruction** on `2`-cusp ideal triangulations. -/
theorem not_exists_isLeibonAngleAssignment_of_loop_asymmetry [DecidableEq E]
    (T : IdealTriangulation g 2 F E) (hloop₁ : T.loopOrientedEdgesAt 1 = ∅)
    (hloop₀ : (T.loopOrientedEdgesAt 0).Nonempty) : ¬ ∃ θ : E → ℝ, IsLeibonAngleAssignment T θ := by
  rintro ⟨θ, hDel, hNS, _⟩
  have hne1 : ∀ y : Fin 2, y ≠ 1 → y = 0 := by decide
  have hne0 : ∀ y : Fin 2, y ≠ 0 → y = 1 := by decide
  have h1_prop : T.orientedEdgesFrom 1 = T.properOrientedEdgesFrom 1 := by
    rw [← T.properOrientedEdgesFrom_union_loopOrientedEdgesAt 1]; ext oe; simp [hloop₁]
  have hbij : ∑ oe ∈ T.properOrientedEdgesFrom 1, θ oe.1 =
      ∑ oe ∈ T.properOrientedEdgesFrom 0, θ oe.1 := by
    refine Finset.sum_bij (fun oe _ ↦ IdealTriangulation.orientedEdgeReverse oe) ?_ ?_ ?_ ?_
    · intro oe hoe; obtain ⟨hs, ht⟩ := T.mem_properOrientedEdgesFrom.mp hoe
      exact T.mem_properOrientedEdgesFrom.mpr
        ⟨by rw [T.orientedEdgeSource_reverse]; exact hne1 _ ht,
         by rw [T.orientedEdgeTarget_reverse, hs]; decide⟩
    · intro _ _ _ _ h; exact IdealTriangulation.orientedEdgeReverse_involutive.injective h
    · intro oe hoe; obtain ⟨hs, ht⟩ := T.mem_properOrientedEdgesFrom.mp hoe
      refine ⟨IdealTriangulation.orientedEdgeReverse oe, T.mem_properOrientedEdgesFrom.mpr
        ⟨by rw [T.orientedEdgeSource_reverse]; exact hne0 _ ht,
         by rw [T.orientedEdgeTarget_reverse, hs]; decide⟩,
        IdealTriangulation.orientedEdgeReverse_reverse oe⟩
    · intro _ _; rfl
  have h0_split : ∑ oe ∈ T.orientedEdgesFrom 0, θ oe.1 =
      (∑ oe ∈ T.properOrientedEdgesFrom 0, θ oe.1) + ∑ oe ∈ T.loopOrientedEdgesAt 0, θ oe.1 := by
    rw [← T.properOrientedEdgesFrom_union_loopOrientedEdgesAt 0, Finset.sum_disjUnion]
  have hloop_pos : 0 < ∑ oe ∈ T.loopOrientedEdgesAt 0, θ oe.1 :=
    Finset.sum_pos (fun oe _ ↦ (hDel oe.1).1) hloop₀
  have h1 := hNS 1; rw [h1_prop, hbij] at h1; linarith [hNS 0]
end LeibonAngles

/-! ### 4. Concrete witnesses for `SemiIdealPrism` and Leibon angle structures -/

/-- **Equilateral semi-ideal prism** with equal upper lengths `l` and equal cusp weights `r`. -/
def equilateralSemiIdealPrism (l r : ℝ) : SemiIdealPrism := ⟨l, l, l, r, r, r⟩

theorem equilateralSemiIdealPrism_def (l r : ℝ) :
    equilateralSemiIdealPrism l r = ⟨l, l, l, r, r, r⟩ := rfl

instance : Nontrivial SemiIdealPrism :=
  ⟨⟨equilateralSemiIdealPrism 0 0, equilateralSemiIdealPrism 1 0, fun h ↦ by
    have := congrArg SemiIdealPrism.l₁₂ h; norm_num [equilateralSemiIdealPrism] at this⟩⟩

theorem isAdmissible_equilateralSemiIdealPrism (l r : ℝ) :
    (equilateralSemiIdealPrism l r).IsAdmissible := by
  let P := equilateralSemiIdealPrism l r
  have hlt : P.upperArc₁ < 2 * P.latArc₁₂ := by
    refine (sq_lt_sq₀ P.upperArc₁_pos.le (by linarith [P.latArc₁₂_pos])).mp ?_
    rw [P.sq_upperArc₁, mul_pow, P.latArc₁₂_def, sq_trapezoidHorocycleArc,
      trapezoidHorocycleArcSq_def]; simp only [P, equilateralSemiIdealPrism]
    rw [show l - l - l = -l by ring, show r - r - l = -l by ring]
    linarith [Real.exp_pos (-l), Real.exp_pos (-2 * r)]
  have hlat : P.latArc₁₃ = P.latArc₁₂ ∧ P.latArc₂₃ = P.latArc₁₂ ∧ P.latArc₂₁ = P.latArc₁₂ ∧
      P.latArc₃₁ = P.latArc₁₂ ∧ P.latArc₃₂ = P.latArc₁₂ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hup : P.upperArc₂ = P.upperArc₁ ∧ P.upperArc₃ = P.upperArc₁ := ⟨rfl, rfl⟩
  rw [SemiIdealPrism.isAdmissible_iff, hlat.1, hlat.2.1, hlat.2.2.1, hlat.2.2.2.1, hlat.2.2.2.2,
    hup.1, hup.2, sub_self, abs_zero]
  exact ⟨⟨P.upperArc₁_pos, by linarith⟩, ⟨P.upperArc₁_pos, by linarith⟩,
    ⟨P.upperArc₁_pos, by linarith⟩⟩

theorem omega_eq_equilateralSemiIdealPrism (l r : ℝ) :
    (equilateralSemiIdealPrism l r).omega₁ = (equilateralSemiIdealPrism l r).omega₂ ∧
      (equilateralSemiIdealPrism l r).omega₂ = (equilateralSemiIdealPrism l r).omega₃ := ⟨rfl, rfl⟩

theorem phi_eq_equilateralSemiIdealPrism (l r : ℝ) :
    (equilateralSemiIdealPrism l r).phi₁ = (equilateralSemiIdealPrism l r).phi₂ ∧
      (equilateralSemiIdealPrism l r).phi₂ = (equilateralSemiIdealPrism l r).phi₃ := ⟨rfl, rfl⟩

theorem exists_not_isAdmissible_semiIdealPrism : ∃ P : SemiIdealPrism, ¬ P.IsAdmissible := by
  let P : SemiIdealPrism := ⟨0, 6, 0, 0, 0, 0⟩
  refine ⟨P, fun h ↦ ?_⟩
  have hup : (4 : ℝ) < P.upperArc₁ := by
    rw [SemiIdealPrism.upperArc₁_def]; simp only [P]; norm_num
    linarith [Real.add_one_lt_exp (show (3 : ℝ) ≠ 0 by norm_num)]
  have hlat : P.latArc₁₂ < 2 := (sq_lt_sq₀ P.latArc₁₂_pos.le (by norm_num)).mp (by
    rw [SemiIdealPrism.latArc₁₂_def, sq_trapezoidHorocycleArc, trapezoidHorocycleArcSq_def]
    simp [P]; norm_num)
  have hlat' : P.latArc₁₃ = P.latArc₁₂ := rfl; linarith [h.1.2]

theorem isDelaunayAngle_and_isFeasibleAngle_genusTwoTwoCuspTriangulation :
    IsDelaunayAngle (fun _ : Fin 12 ↦ Real.pi / 4) ∧
      IsFeasibleAngle genusTwoTwoCuspTriangulation (fun _ ↦ Real.pi / 4) ∧
      ¬ IsNonSingularAngle genusTwoTwoCuspTriangulation (fun _ ↦ Real.pi / 4) := by
  refine ⟨fun _ ↦ ⟨by positivity, by linarith [Real.pi_pos]⟩,
    isFeasibleAngle_of_lt_pi_div_three _ fun _ ↦ by linarith [Real.pi_pos], fun hNS ↦ ?_⟩
  have hsum := hNS.sum_angle_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith [Real.pi_pos]

theorem isDelaunayAngle_and_not_isFeasibleAngle_genusTwoTwoCuspTriangulation :
    IsDelaunayAngle (fun _ : Fin 12 ↦ 5 * Real.pi / 6) ∧
      ¬ IsFeasibleAngle genusTwoTwoCuspTriangulation (fun _ ↦ 5 * Real.pi / 6) := by
  refine ⟨fun _ ↦ ⟨by positivity, by linarith [Real.pi_pos]⟩, fun hFeas ↦ ?_⟩
  have huniv := hFeas Finset.univ Finset.univ_nonempty
  rw [IdealTriangulation.edgesOf_univ] at huniv
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul] at huniv
  linarith [Real.pi_pos]
end HyperbolicSurface
end

public section
namespace HyperbolicSurface
private def s22BalGlue (s : Fin 8 × Fin 3) : Fin 8 × Fin 3 :=
  if s.2 = 0 then (if s.1.val < 2 then s.1 + 2 else if s.1.val < 4 then s.1 - 2
    else if s.1.val < 6 then s.1 + 2 else s.1 - 2, 0)
  else if s.1.val < 4 then
    if s.2 = 1 then if s.1 = 3 then (4, 1) else (s.1 + 1, 2)
    else if s.1 = 0 then (7, 2) else (s.1 - 1, 1)
  else if s.2 = 1 then if s.1 = 4 then (3, 1) else (s.1 - 1, 2)
    else if s.1 = 7 then (0, 2) else (s.1 + 1, 1)

private def s22BalEdgeOf (s : Fin 8 × Fin 3) : Fin 12 :=
  if s.2 = 0 then if s.1.val = 0 ∨ s.1.val = 2 then 8 else if s.1.val = 1 ∨ s.1.val = 3 then 9
    else if s.1.val = 4 ∨ s.1.val = 6 then 10 else 11
  else if s.1.val < 4 then
    if s.2 = 1 then Fin.castLE (by decide) (s.1 + 1) else Fin.castLE (by decide) s.1
  else if s.2 = 1 then Fin.castLE (by decide) s.1
    else if s.1 = 7 then 0 else Fin.castLE (by decide) (s.1 + 1)

private theorem s22Bal_connected (f₁ f₂ : Fin 8) :
    Relation.ReflTransGen (fun a b : Fin 8 ↦ ∃ k : Fin 3, (s22BalGlue (a, k)).1 = b) f₁ f₂ := by
  let R : Fin 8 → Fin 8 → Prop := fun a b ↦ ∃ k : Fin 3, (s22BalGlue (a, k)).1 = b
  have hstep : ∀ i : Fin 8, R i (i + 1) := fun i ↦ by
    fin_cases i <;> first | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
  have hadd : ∀ a : Fin 8, ∀ d : ℕ, Relation.ReflTransGen R a (a + Fin.ofNat 8 d) := fun a d ↦ by
    induction d with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ d ih =>
      rw [show a + Fin.ofNat 8 (d + 1) = (a + Fin.ofNat 8 d) + 1 by
        ext; simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one']; omega]
      exact ih.trans (Relation.ReflTransGen.single (hstep _))
  rw [← show f₁ + Fin.ofNat 8 (f₂.val + 8 - f₁.val) = f₂ by
    ext; simp only [Fin.val_add, Fin.val_ofNat]; omega]
  exact hadd f₁ (f₂.val + 8 - f₁.val)

/-- Balanced ideal triangulation of `S_{2, 2}` (`8` proper edges, `2` loops per cusp). -/
def balancedGenusTwoTwoCuspTriangulation : IdealTriangulation 2 2 (Fin 8) (Fin 12) where
  one_lt_genus := by decide
  cusp_pos := by decide
  glue := s22BalGlue
  glue_involutive := fun s ↦ by revert s; decide
  glue_ne := by decide
  edgeOf := s22BalEdgeOf
  edgeOf_glue := by decide
  edgeOf_eq_iff := fun ⟨f, k⟩ t ↦ by revert t; fin_cases f <;> fin_cases k <;> decide
  surjective_edgeOf := fun e ↦ by revert e; decide
  sideDir := fun s ↦ if s.2 = 0 then !(s.1.val = 0 ∨ s.1.val = 1 ∨ s.1.val = 4 ∨ s.1.val = 5)
    else if s.1.val < 4 then !(s.2 = 1) else s.2 = 1
  sideDir_glue := by decide
  cornerVertex := fun s ↦ if s.1.val < 4 then (if s.2 = 0 then 1 else 0)
    else (if s.2 = 0 then 0 else 1)
  surjective_cornerVertex := fun i ↦ by revert i; decide
  edgeStart := fun e ↦ if e.val < 10 then 0 else 1
  edgeEnd := fun e ↦ if e.val < 8 then 1 else if e.val < 10 then 0 else 1
  cornerVertex_next := by decide
  cornerVertex_prev := by decide
  card_faces := by decide
  card_edges := by decide
  connected := s22Bal_connected

/-- **Positive non-vacuity witness for `IsLeibonAngleAssignment`** (`θ = π / 6`). -/
theorem isLeibonAngleAssignment_balancedGenusTwoTwoCuspTriangulation :
    IsLeibonAngleAssignment balancedGenusTwoTwoCuspTriangulation (fun _ ↦ Real.pi / 6) := by
  refine ⟨fun _ ↦ ⟨by positivity, by linarith [Real.pi_pos]⟩, fun i ↦ ?_,
    isFeasibleAngle_of_lt_pi_div_three _ fun _ ↦ by linarith [Real.pi_pos]⟩
  have hcard : (balancedGenusTwoTwoCuspTriangulation.orientedEdgesFrom i).card = 12 := by
    fin_cases i <;> decide
  simp only [Finset.sum_const, hcard, nsmul_eq_mul]; ring
end HyperbolicSurface
end
