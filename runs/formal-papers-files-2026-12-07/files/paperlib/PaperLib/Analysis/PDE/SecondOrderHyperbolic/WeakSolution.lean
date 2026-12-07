module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.MeasureTheory.Function.TimeReverse
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.Bochner.TemporalPoincare
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Abstract Second-Order Hyperbolic Weak and Strong $W(0, T)$ Solutions

Weak and strong solution theory on a finite time interval $(0, T)$ for abstract linear second-order
hyperbolic evolution equations
$$\rho \, u''(t) + A \, u(t) = f(t)$$
posed on a real Gelfand triple $\iota : V \to H$, where $V$ is a real Banach space, $H$ is a real
Hilbert pivot space, $\rho > 0$ is a scalar density parameter, and $a : V \times V \to \mathbb{R}$
is a continuous bilinear form representing $A : V \to V^*$.

## Main declarations

* `SecondOrderHyperbolic.IsWeakSolution`, `SecondOrderHyperbolic.IsBackwardWeakSolution`,
  `SecondOrderHyperbolic.IsStrongSolution`: forward weak, backward adjoint weak, and strong
  $W(0, T) = H^1(0, T; V) \cap H^2(0, T; H)$ solution predicates, with `_def`, `_iff`, `_zero`,
  `.add`, `.neg`, `.sub`, `.smul`, `SecondOrderHyperbolic.isBackwardWeakSolution_iff_timeReverse`,
  and `SecondOrderHyperbolic.IsStrongSolution.toIsWeakSolution`.
* `SecondOrderHyperbolic.energy_eq_zero_of_isWeakSolution_zero`,
  `SecondOrderHyperbolic.eq_zero_of_isWeakSolution_zero`,
  `SecondOrderHyperbolic.unique_isWeakSolution`,
  `SecondOrderHyperbolic.unique_isBackwardWeakSolution`,
  `SecondOrderHyperbolic.unique_isStrongSolution`: unconditional Ladyzhenskaya integrated test-
  function energy identity and Grönwall uniqueness for forward weak, backward weak, and strong
  solutions under Gårding coercivity $a(x, x) + \lambda \|\iota x\|_H^2 \ge \alpha \|x\|_V^2$.
* `SecondOrderHyperbolic.strong_weak_adjoint_reciprocity`,
  `SecondOrderHyperbolic.strong_weak_adjoint_reciprocity_zero`: continuous boundary-to-forcing
  integration-by-parts reciprocity pairing a strong forward solution with a backward weak adjoint
  solution for arbitrary continuous bilinear forms.
* `SecondOrderHyperbolic.isStrongSolution_oneDim_poly`,
  `SecondOrderHyperbolic.isWeakSolution_oneDim_poly`,
  `SecondOrderHyperbolic.isWeakSolution_oneDim_const`,
  `SecondOrderHyperbolic.isBackwardWeakSolution_oneDim_poly`,
  `SecondOrderHyperbolic.not_isWeakSolution_zero_of_const_forcing`,
  `SecondOrderHyperbolic.not_isWeakSolution_const_of_zero_initial`: concrete 1D positive and
  negative witnesses under standard Lean axioms.

## References

* O. A. Ladyzhenskaya, *The Boundary Value Problems of Mathematical Physics*, Springer, 1985.
* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer, 1972, Ch. 3, §8.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §7.2.
-/

@[expose] public section

noncomputable section

namespace SecondOrderHyperbolic

open MeasureTheory Set Filter Topology TopologicalSpace TauCeti
  PaperLib.Analysis.Bochner PaperLib.MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### Part 1: Private Bochner and weak-derivative helpers -/

section Helpers

private lemma intervalIntegrable_of_memLp_Ioc {E : Type*} [NormedAddCommGroup E]
    {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) : IntervalIntegrable w volume 0 t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (hw.integrable one_le_two)).mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)

private lemma intervalIntegrable_right_of_memLp_Ioc {E : Type*} [NormedAddCommGroup E]
    {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) : IntervalIntegrable w volume t T := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (hw.integrable one_le_two)).mono_set
    (by rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Icc_subset_Icc_left ht.1)

private lemma continuousOn_primitive_of_memLp_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, w s) (Icc 0 T) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hint : IntegrableOn w (Ioo 0 T) := by
    change Integrable w (volume.restrict (Ioo 0 T))
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hw.integrable one_le_two
  exact TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    hint (left_mem_Icc.mpr hT)

private lemma memLp_Ioo_of_Ioc {E : Type*} [NormedAddCommGroup E]
    {s T : ℝ} (hsT : s ≤ T) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) : MemLp w 2 (volume.restrict (Ioo 0 s)) :=
  hw.mono_measure (Measure.restrict_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hsT))
    le_rfl)

private lemma integrableOn_Ioo_of_memLp_Ioc {E : Type*} [NormedAddCommGroup E]
    {s T : ℝ} (hsT : s ≤ T) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) : IntegrableOn w (Ioo 0 s) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) s)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact (memLp_Ioo_of_Ioc hsT hw).integrable one_le_two

private lemma hasWeakLineDerivOn_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Opens ℝ}
    {y₁ y₁' y₂ y₂' : ℝ → H}
    (hy₁ : HasWeakLineDerivOn volume Ω y₁ y₁' 1)
    (hy₂ : HasWeakLineDerivOn volume Ω y₂ y₂' 1)
    (hy₁L : MemLp y₁ 2 (volume.restrict Ω)) (hy₁'L : MemLp y₁' 2 (volume.restrict Ω))
    (hy₂L : MemLp y₂ 2 (volume.restrict Ω)) (hy₂'L : MemLp y₂' 2 (volume.restrict Ω)) :
    HasWeakLineDerivOn volume Ω (fun t ↦ ⟪y₁ t, y₂ t⟫_ℝ)
      (fun t ↦ ⟪y₁' t, y₂ t⟫_ℝ + ⟪y₂' t, y₁ t⟫_ℝ) 1 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ 1 := by rw [ENNReal.inv_two_add_inv_two]
  have h := HasWeakLineDerivOn.bilin_of_memLp (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)
    h2ne h2ne h2ne h2ne hhalf hhalf hhalf hy₁ hy₂
    (fun K _ hK ↦ hy₁L.mono_measure (Measure.restrict_mono hK le_rfl))
    (fun K _ hK ↦ hy₁'L.mono_measure (Measure.restrict_mono hK le_rfl))
    (fun K _ hK ↦ hy₂L.mono_measure (Measure.restrict_mono hK le_rfl))
    (fun K _ hK ↦ hy₂'L.mono_measure (Measure.restrict_mono hK le_rfl))
  refine (h.congr_ae (Eventually.of_forall fun t ↦ ?_)).congr_ae_deriv
    (Eventually.of_forall fun t ↦ ?_)
  · dsimp only
    rw [innerSL_apply_apply]
  · dsimp only
    rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm (y₁ t) (y₂' t)]

private lemma hasWeakLineDerivOn_dual_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ω : Opens ℝ}
    {φ φ' : ℝ → StrongDual ℝ V} {x x' : ℝ → V}
    (hφ : HasWeakLineDerivOn volume Ω φ φ' 1)
    (hx : HasWeakLineDerivOn volume Ω x x' 1)
    (hφL : MemLp φ 2 (volume.restrict Ω)) (hφ'L : MemLp φ' 2 (volume.restrict Ω))
    (hxL : MemLp x 2 (volume.restrict Ω)) (hx'L : MemLp x' 2 (volume.restrict Ω)) :
    HasWeakLineDerivOn volume Ω (fun t ↦ φ t (x t)) (fun t ↦ φ' t (x t) + φ t (x' t)) 1 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ 1 := by rw [ENNReal.inv_two_add_inv_two]
  exact HasWeakLineDerivOn.bilin_of_memLp (ContinuousLinearMap.id ℝ (StrongDual ℝ V))
    h2ne h2ne h2ne h2ne hhalf hhalf hhalf hφ hx
    (fun K _ hK ↦ hφL.mono_measure (Measure.restrict_mono hK le_rfl))
    (fun K _ hK ↦ hφ'L.mono_measure (Measure.restrict_mono hK le_rfl))
    (fun K _ hK ↦ hxL.mono_measure (Measure.restrict_mono hK le_rfl))
    (fun K _ hK ↦ hx'L.mono_measure (Measure.restrict_mono hK le_rfl))

end Helpers

universe u v

/-! ### Part 2: Weak and strong $W(0, T)$ solution predicates -/

section Definitions

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Forward weak solution of the abstract second-order hyperbolic equation**
`ρ * u''(t) + A u(t) = f(t)` on `(0, T)` with initial data `(u₀, u₁) ∈ V × H`, where
`u ∈ L²(0, T; V)`, `v ∈ L²(0, T; H)`, `aDual ∈ L²(0, T; V*)`, `ι (u t) = ι u₀ + ∫₀ᵗ v`,
`ι* (v t) = ι* u₁ + ∫₀ᵗ aDual`, and `ρ * aDual(t)(φ) + aForm(u(t), φ) = f(t)(φ)` a.e. -/
def IsWeakSolution (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ) (ρ T : ℝ)
    (f : ℝ → StrongDual ℝ V) (u₀ : V) (u₁ : H)
    (u : ℝ → V) (v : ℝ → H) (aDual : ℝ → StrongDual ℝ V) : Prop :=
  MemLp u 2 (volume.restrict (Ioc 0 T)) ∧
  MemLp v 2 (volume.restrict (Ioc 0 T)) ∧
  MemLp aDual 2 (volume.restrict (Ioc 0 T)) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ι (u t) = ι u₀ + ∫ s in (0 : ℝ)..t, v s) ∧
  (∀ t ∈ Icc (0 : ℝ) T,
    ι.gelfandDual (v t) = ι.gelfandDual u₁ + ∫ s in (0 : ℝ)..t, aDual s) ∧
  (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V, ρ * aDual t φ + aForm (u t) φ = f t φ)

/-- Definitional unfolding of `IsWeakSolution`. -/
theorem isWeakSolution_def (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ) (ρ T : ℝ)
    (f : ℝ → StrongDual ℝ V) (u₀ : V) (u₁ : H)
    (u : ℝ → V) (v : ℝ → H) (aDual : ℝ → StrongDual ℝ V) :
    IsWeakSolution ι aForm ρ T f u₀ u₁ u v aDual =
      (MemLp u 2 (volume.restrict (Ioc 0 T)) ∧
      MemLp v 2 (volume.restrict (Ioc 0 T)) ∧
      MemLp aDual 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ι (u t) = ι u₀ + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        ι.gelfandDual (v t) = ι.gelfandDual u₁ + ∫ s in (0 : ℝ)..t, aDual s) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V, ρ * aDual t φ + aForm (u t) φ = f t φ)) := rfl

/-- Characterization of `IsWeakSolution` as a conjunction of regularity, primitive, and
variational conditions. -/
@[simp] theorem isWeakSolution_iff (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ) (ρ T : ℝ)
    (f : ℝ → StrongDual ℝ V) (u₀ : V) (u₁ : H)
    (u : ℝ → V) (v : ℝ → H) (aDual : ℝ → StrongDual ℝ V) :
    IsWeakSolution ι aForm ρ T f u₀ u₁ u v aDual ↔
      MemLp u 2 (volume.restrict (Ioc 0 T)) ∧
      MemLp v 2 (volume.restrict (Ioc 0 T)) ∧
      MemLp aDual 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ι (u t) = ι u₀ + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        ι.gelfandDual (v t) = ι.gelfandDual u₁ + ∫ s in (0 : ℝ)..t, aDual s) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V, ρ * aDual t φ + aForm (u t) φ = f t φ) :=
  Iff.rfl

/-- The zero trajectory `(0, 0, 0)` is a forward weak solution for zero data and zero forcing. -/
theorem isWeakSolution_zero (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ) (ρ T : ℝ) :
    IsWeakSolution ι aForm ρ T 0 0 0 0 0 0 := by
  refine ⟨MemLp.zero, MemLp.zero, MemLp.zero (ε := StrongDual ℝ V),
    fun _ _ ↦ by simp only [Pi.zero_apply, map_zero, intervalIntegral.integral_zero, add_zero],
    fun _ _ ↦ by simp only [Pi.zero_apply, map_zero, intervalIntegral.integral_zero, add_zero],
    Eventually.of_forall fun _ _ ↦ by
      simp only [Pi.zero_apply, zero_apply, mul_zero, map_zero, add_zero]⟩

/-- Sum of two forward weak solutions for the sum of their data and forcing. -/
theorem IsWeakSolution.add {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f₁ f₂ : ℝ → StrongDual ℝ V} {u₀₁ u₀₂ : V} {u₁₁ u₁₂ : H}
    {uₐ u_b : ℝ → V} {v₁ v₂ : ℝ → H} {aDual₁ aDual₂ : ℝ → StrongDual ℝ V}
    (h₁ : IsWeakSolution ι aForm ρ T f₁ u₀₁ u₁₁ uₐ v₁ aDual₁)
    (h₂ : IsWeakSolution ι aForm ρ T f₂ u₀₂ u₁₂ u_b v₂ aDual₂) :
    IsWeakSolution ι aForm ρ T (f₁ + f₂) (u₀₁ + u₀₂) (u₁₁ + u₁₂)
      (uₐ + u_b) (v₁ + v₂) (aDual₁ + aDual₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.1.add h₂.2.2.1, fun t ht ↦ ?_,
    fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, map_add, h₁.2.2.2.1 t ht, h₂.2.2.2.1 t ht,
      intervalIntegral.integral_add (intervalIntegrable_of_memLp_Ioc ht h₁.2.1)
        (intervalIntegrable_of_memLp_Ioc ht h₂.2.1)]
    abel
  · simp only [Pi.add_apply, map_add, h₁.2.2.2.2.1 t ht, h₂.2.2.2.2.1 t ht,
      intervalIntegral.integral_add (intervalIntegrable_of_memLp_Ioc ht h₁.2.2.1)
        (intervalIntegrable_of_memLp_Ioc ht h₂.2.2.1)]
    abel
  · filter_upwards [h₁.2.2.2.2.2, h₂.2.2.2.2.2] with t ht₁ ht₂ φ
    have e₁ := ht₁ φ
    have e₂ := ht₂ φ
    simp only [Pi.add_apply, add_apply, map_add]
    linarith

/-- Negation of a forward weak solution solves the negated problem. -/
theorem IsWeakSolution.neg {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f : ℝ → StrongDual ℝ V} {u₀ : V} {u₁ : H}
    {u : ℝ → V} {v : ℝ → H} {aDual : ℝ → StrongDual ℝ V}
    (h : IsWeakSolution ι aForm ρ T f u₀ u₁ u v aDual) :
    IsWeakSolution ι aForm ρ T (-f) (-u₀) (-u₁) (-u) (-v) (-aDual) := by
  refine ⟨h.1.neg, h.2.1.neg, h.2.2.1.neg, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.neg_apply, map_neg, h.2.2.2.1 t ht, intervalIntegral.integral_neg]; abel
  · simp only [Pi.neg_apply, map_neg, h.2.2.2.2.1 t ht, intervalIntegral.integral_neg]; abel
  · filter_upwards [h.2.2.2.2.2] with t ht φ
    have e := ht φ
    simp only [Pi.neg_apply, neg_apply, map_neg]
    linarith

/-- Difference of two forward weak solutions solves the difference problem. -/
theorem IsWeakSolution.sub {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f₁ f₂ : ℝ → StrongDual ℝ V} {u₀₁ u₀₂ : V} {u₁₁ u₁₂ : H}
    {uₐ u_b : ℝ → V} {v₁ v₂ : ℝ → H} {aDual₁ aDual₂ : ℝ → StrongDual ℝ V}
    (h₁ : IsWeakSolution ι aForm ρ T f₁ u₀₁ u₁₁ uₐ v₁ aDual₁)
    (h₂ : IsWeakSolution ι aForm ρ T f₂ u₀₂ u₁₂ u_b v₂ aDual₂) :
    IsWeakSolution ι aForm ρ T (f₁ - f₂) (u₀₁ - u₀₂) (u₁₁ - u₁₂)
      (uₐ - u_b) (v₁ - v₂) (aDual₁ - aDual₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiple of a forward weak solution solves the scaled problem. -/
theorem IsWeakSolution.smul {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f : ℝ → StrongDual ℝ V} {u₀ : V} {u₁ : H}
    {u : ℝ → V} {v : ℝ → H} {aDual : ℝ → StrongDual ℝ V}
    (h : IsWeakSolution ι aForm ρ T f u₀ u₁ u v aDual) (c : ℝ) :
    IsWeakSolution ι aForm ρ T (c • f) (c • u₀) (c • u₁) (c • u) (c • v) (c • aDual) := by
  refine ⟨h.1.const_smul c, h.2.1.const_smul c, h.2.2.1.const_smul c, fun t ht ↦ ?_,
    fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.smul_apply, map_smul, h.2.2.2.1 t ht, intervalIntegral.integral_smul, smul_add]
  · simp only [Pi.smul_apply, map_smul, h.2.2.2.2.1 t ht, intervalIntegral.integral_smul, smul_add]
  · filter_upwards [h.2.2.2.2.2] with t ht φ
    have e := ht φ
    simp only [Pi.smul_apply, smul_apply, map_smul, smul_eq_mul]
    calc ρ * (c * aDual t φ) + c * aForm (u t) φ
        = c * (ρ * aDual t φ + aForm (u t) φ) := by ring
      _ = c * f t φ := by rw [e]

/-- **Backward adjoint weak solution of the abstract second-order hyperbolic equation**
`ρ * p''(t) + A^* p(t) = f(t)` on `(0, T)` with terminal data `(uT, vT) ∈ V × H`, where
`ι (p t) = ι uT - ∫ₜᵀ q`, `ι* (q t) = ι* vT - ∫ₜᵀ bDual`, and
`ρ * bDual(t)(φ) + aForm(φ, p(t)) = f(t)(φ)` a.e. -/
def IsBackwardWeakSolution (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ) (ρ T : ℝ)
    (f : ℝ → StrongDual ℝ V) (uT : V) (vT : H)
    (p : ℝ → V) (q : ℝ → H) (bDual : ℝ → StrongDual ℝ V) : Prop :=
  MemLp p 2 (volume.restrict (Ioc 0 T)) ∧
  MemLp q 2 (volume.restrict (Ioc 0 T)) ∧
  MemLp bDual 2 (volume.restrict (Ioc 0 T)) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ι (p t) = ι uT - ∫ s in t..T, q s) ∧
  (∀ t ∈ Icc (0 : ℝ) T,
    ι.gelfandDual (q t) = ι.gelfandDual vT - ∫ s in t..T, bDual s) ∧
  (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V, ρ * bDual t φ + aForm φ (p t) = f t φ)

/-- Definitional unfolding of `IsBackwardWeakSolution`. -/
theorem isBackwardWeakSolution_def (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ) (ρ T : ℝ)
    (f : ℝ → StrongDual ℝ V) (uT : V) (vT : H)
    (p : ℝ → V) (q : ℝ → H) (bDual : ℝ → StrongDual ℝ V) :
    IsBackwardWeakSolution ι aForm ρ T f uT vT p q bDual =
      (MemLp p 2 (volume.restrict (Ioc 0 T)) ∧
      MemLp q 2 (volume.restrict (Ioc 0 T)) ∧
      MemLp bDual 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ι (p t) = ι uT - ∫ s in t..T, q s) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        ι.gelfandDual (q t) = ι.gelfandDual vT - ∫ s in t..T, bDual s) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V, ρ * bDual t φ + aForm φ (p t) = f t φ)) := rfl

/-- Characterization of `IsBackwardWeakSolution` as a conjunction of regularity, backward
primitive, and adjoint variational conditions. -/
@[simp] theorem isBackwardWeakSolution_iff (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ) (ρ T : ℝ)
    (f : ℝ → StrongDual ℝ V) (uT : V) (vT : H)
    (p : ℝ → V) (q : ℝ → H) (bDual : ℝ → StrongDual ℝ V) :
    IsBackwardWeakSolution ι aForm ρ T f uT vT p q bDual ↔
      MemLp p 2 (volume.restrict (Ioc 0 T)) ∧
      MemLp q 2 (volume.restrict (Ioc 0 T)) ∧
      MemLp bDual 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ι (p t) = ι uT - ∫ s in t..T, q s) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        ι.gelfandDual (q t) = ι.gelfandDual vT - ∫ s in t..T, bDual s) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V, ρ * bDual t φ + aForm φ (p t) = f t φ) :=
  Iff.rfl

/-- The zero trajectory `(0, 0, 0)` is a backward weak solution for zero terminal data and
forcing. -/
theorem isBackwardWeakSolution_zero (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ) (ρ T : ℝ) :
    IsBackwardWeakSolution ι aForm ρ T 0 0 0 0 0 0 := by
  refine ⟨MemLp.zero, MemLp.zero, MemLp.zero (ε := StrongDual ℝ V),
    fun _ _ ↦ by simp only [Pi.zero_apply, map_zero, intervalIntegral.integral_zero, sub_zero],
    fun _ _ ↦ by simp only [Pi.zero_apply, map_zero, intervalIntegral.integral_zero, sub_zero],
    Eventually.of_forall fun _ _ ↦ by
      simp only [Pi.zero_apply, zero_apply, mul_zero, map_zero, add_zero]⟩

/-- Sum of two backward weak solutions solves the summed backward problem. -/
theorem IsBackwardWeakSolution.add {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f₁ f₂ : ℝ → StrongDual ℝ V} {uT₁ uT₂ : V} {vT₁ vT₂ : H}
    {p₁ p₂ : ℝ → V} {q₁ q₂ : ℝ → H} {bDual₁ bDual₂ : ℝ → StrongDual ℝ V}
    (h₁ : IsBackwardWeakSolution ι aForm ρ T f₁ uT₁ vT₁ p₁ q₁ bDual₁)
    (h₂ : IsBackwardWeakSolution ι aForm ρ T f₂ uT₂ vT₂ p₂ q₂ bDual₂) :
    IsBackwardWeakSolution ι aForm ρ T (f₁ + f₂) (uT₁ + uT₂) (vT₁ + vT₂)
      (p₁ + p₂) (q₁ + q₂) (bDual₁ + bDual₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.1.add h₂.2.2.1, fun t ht ↦ ?_,
    fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, map_add, h₁.2.2.2.1 t ht, h₂.2.2.2.1 t ht,
      intervalIntegral.integral_add (intervalIntegrable_right_of_memLp_Ioc ht h₁.2.1)
        (intervalIntegrable_right_of_memLp_Ioc ht h₂.2.1)]
    abel
  · simp only [Pi.add_apply, map_add, h₁.2.2.2.2.1 t ht, h₂.2.2.2.2.1 t ht,
      intervalIntegral.integral_add (intervalIntegrable_right_of_memLp_Ioc ht h₁.2.2.1)
        (intervalIntegrable_right_of_memLp_Ioc ht h₂.2.2.1)]
    abel
  · filter_upwards [h₁.2.2.2.2.2, h₂.2.2.2.2.2] with t ht₁ ht₂ φ
    have e₁ := ht₁ φ
    have e₂ := ht₂ φ
    simp only [Pi.add_apply, add_apply, map_add]
    linarith

/-- Negation of a backward weak solution solves the negated backward problem. -/
theorem IsBackwardWeakSolution.neg {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f : ℝ → StrongDual ℝ V} {uT : V} {vT : H}
    {p : ℝ → V} {q : ℝ → H} {bDual : ℝ → StrongDual ℝ V}
    (h : IsBackwardWeakSolution ι aForm ρ T f uT vT p q bDual) :
    IsBackwardWeakSolution ι aForm ρ T (-f) (-uT) (-vT) (-p) (-q) (-bDual) := by
  refine ⟨h.1.neg, h.2.1.neg, h.2.2.1.neg, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.neg_apply, map_neg, h.2.2.2.1 t ht, intervalIntegral.integral_neg]; abel
  · simp only [Pi.neg_apply, map_neg, h.2.2.2.2.1 t ht, intervalIntegral.integral_neg]; abel
  · filter_upwards [h.2.2.2.2.2] with t ht φ
    have e := ht φ
    simp only [Pi.neg_apply, neg_apply, map_neg]
    linarith

/-- Difference of two backward weak solutions solves the difference backward problem. -/
theorem IsBackwardWeakSolution.sub {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f₁ f₂ : ℝ → StrongDual ℝ V} {uT₁ uT₂ : V} {vT₁ vT₂ : H}
    {p₁ p₂ : ℝ → V} {q₁ q₂ : ℝ → H} {bDual₁ bDual₂ : ℝ → StrongDual ℝ V}
    (h₁ : IsBackwardWeakSolution ι aForm ρ T f₁ uT₁ vT₁ p₁ q₁ bDual₁)
    (h₂ : IsBackwardWeakSolution ι aForm ρ T f₂ uT₂ vT₂ p₂ q₂ bDual₂) :
    IsBackwardWeakSolution ι aForm ρ T (f₁ - f₂) (uT₁ - uT₂) (vT₁ - vT₂)
      (p₁ - p₂) (q₁ - q₂) (bDual₁ - bDual₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiple of a backward weak solution solves the scaled backward problem. -/
theorem IsBackwardWeakSolution.smul {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f : ℝ → StrongDual ℝ V} {uT : V} {vT : H}
    {p : ℝ → V} {q : ℝ → H} {bDual : ℝ → StrongDual ℝ V}
    (h : IsBackwardWeakSolution ι aForm ρ T f uT vT p q bDual) (c : ℝ) :
    IsBackwardWeakSolution ι aForm ρ T (c • f) (c • uT) (c • vT) (c • p) (c • q) (c • bDual) := by
  refine ⟨h.1.const_smul c, h.2.1.const_smul c, h.2.2.1.const_smul c, fun t ht ↦ ?_,
    fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.smul_apply, map_smul, h.2.2.2.1 t ht, intervalIntegral.integral_smul, smul_sub]
  · simp only [Pi.smul_apply, map_smul, h.2.2.2.2.1 t ht, intervalIntegral.integral_smul, smul_sub]
  · filter_upwards [h.2.2.2.2.2] with t ht φ
    have e := ht φ
    simp only [Pi.smul_apply, smul_apply, map_smul, smul_eq_mul]
    calc ρ * (c * bDual t φ) + c * aForm φ (p t)
        = c * (ρ * bDual t φ + aForm φ (p t)) := by ring
      _ = c * f t φ := by rw [e]

/-- **Time-reversal equivalence** between backward adjoint weak solutions for `aForm` and forward
weak solutions for `aForm.flip`, sending `(p, q, bDual)` to
`(timeReverse T p, -timeReverse T q, timeReverse T bDual)` and terminal data `(uT, vT)` to
initial data `(uT, -vT)`. -/
theorem isBackwardWeakSolution_iff_timeReverse
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f : ℝ → StrongDual ℝ V} {uT : V} {vT : H}
    {p : ℝ → V} {q : ℝ → H} {bDual : ℝ → StrongDual ℝ V} :
    IsBackwardWeakSolution ι aForm ρ T f uT vT p q bDual ↔
      IsWeakSolution ι aForm.flip ρ T (timeReverse T f) uT (-vT)
        (timeReverse T p) (-timeReverse T q) (timeReverse T bDual) := by
  have hmp := measurePreserving_sub_left_Ioc T
  constructor
  · rintro ⟨hp, hq, hb, hp_int, hq_int, hpde⟩
    refine ⟨memLp_timeReverse_Ioc_iff.mpr hp, (memLp_timeReverse_Ioc_iff.mpr hq).neg,
      memLp_timeReverse_Ioc_iff.mpr hb, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
    · rw [timeReverse_apply, hp_int (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      simp only [Pi.neg_apply, timeReverse_apply, intervalIntegral.integral_neg]
      rw [intervalIntegral.integral_comp_sub_left, sub_zero]
      abel
    · rw [Pi.neg_apply, map_neg, timeReverse_apply,
        hq_int (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, map_neg]
      simp only [timeReverse_apply]
      rw [intervalIntegral.integral_comp_sub_left, sub_zero]
      abel
    · filter_upwards [hmp.quasiMeasurePreserving.ae hpde] with t ht φ
      simpa only [timeReverse_apply, ContinuousLinearMap.flip_apply] using ht φ
  · rintro ⟨hp, hq, hb, hp_int, hq_int, hpde⟩
    refine ⟨memLp_timeReverse_Ioc_iff.mp hp,
      memLp_timeReverse_Ioc_iff.mp (by simpa only [neg_neg] using hq.neg),
      memLp_timeReverse_Ioc_iff.mp hb, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
    · have h := hp_int (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simp only [timeReverse_apply, sub_sub_cancel, Pi.neg_apply,
        intervalIntegral.integral_neg] at h
      rw [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero] at h
      rw [h]; abel
    · have h := hq_int (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simp only [Pi.neg_apply, map_neg, timeReverse_apply, sub_sub_cancel] at h
      rw [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero] at h
      rw [← neg_neg (ι.gelfandDual (q t)), h]; abel
    · filter_upwards [hmp.quasiMeasurePreserving.ae hpde] with t ht φ
      have h := ht φ
      simpa only [timeReverse_apply, sub_sub_cancel, ContinuousLinearMap.flip_apply] using h

/-- **Strong $W(0, T) = H^1(0, T; V) \cap H^2(0, T; H)$ solution** of the abstract second-order
hyperbolic equation `ρ * u''(t) + A u(t) = f(t)` on `(0, T)` with initial data `(u₀, u₁) ∈ V × V`,
requiring `v ∈ L²(0, T; V)`, `aH ∈ L²(0, T; H)`, `u t = u₀ + ∫₀ᵗ v`, `ι (v t) = ι u₁ + ∫₀ᵗ aH`,
and `ρ * ⟪aH t, ι φ⟫ + aForm(u t, φ) = ⟪f t, ι φ⟫` a.e. -/
def IsStrongSolution (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ) (ρ T : ℝ)
    (f : ℝ → H) (u₀ u₁ : V) (u v : ℝ → V) (aH : ℝ → H) : Prop :=
  MemLp v 2 (volume.restrict (Ioc 0 T)) ∧
  MemLp aH 2 (volume.restrict (Ioc 0 T)) ∧
  (∀ t ∈ Icc (0 : ℝ) T, u t = u₀ + ∫ s in (0 : ℝ)..t, v s) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ι (v t) = ι u₁ + ∫ s in (0 : ℝ)..t, aH s) ∧
  (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V,
    ρ * ⟪aH t, ι φ⟫_ℝ + aForm (u t) φ = ⟪f t, ι φ⟫_ℝ)

/-- Definitional unfolding of `IsStrongSolution`. -/
theorem isStrongSolution_def (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ) (ρ T : ℝ)
    (f : ℝ → H) (u₀ u₁ : V) (u v : ℝ → V) (aH : ℝ → H) :
    IsStrongSolution ι aForm ρ T f u₀ u₁ u v aH =
      (MemLp v 2 (volume.restrict (Ioc 0 T)) ∧
      MemLp aH 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, u t = u₀ + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ι (v t) = ι u₁ + ∫ s in (0 : ℝ)..t, aH s) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V,
        ρ * ⟪aH t, ι φ⟫_ℝ + aForm (u t) φ = ⟪f t, ι φ⟫_ℝ)) := rfl

/-- Characterization of `IsStrongSolution` as a conjunction of $W(0, T)$ regularity, primitive
identities, and the tested variational equation. -/
@[simp] theorem isStrongSolution_iff (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ) (ρ T : ℝ)
    (f : ℝ → H) (u₀ u₁ : V) (u v : ℝ → V) (aH : ℝ → H) :
    IsStrongSolution ι aForm ρ T f u₀ u₁ u v aH ↔
      MemLp v 2 (volume.restrict (Ioc 0 T)) ∧
      MemLp aH 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, u t = u₀ + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ι (v t) = ι u₁ + ∫ s in (0 : ℝ)..t, aH s) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V,
        ρ * ⟪aH t, ι φ⟫_ℝ + aForm (u t) φ = ⟪f t, ι φ⟫_ℝ) :=
  Iff.rfl

/-- The zero trajectory `(0, 0, 0)` is a strong solution for zero data and zero forcing. -/
theorem isStrongSolution_zero (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ) (ρ T : ℝ) :
    IsStrongSolution ι aForm ρ T 0 0 0 0 0 0 :=
  ⟨MemLp.zero, MemLp.zero,
    fun _ _ ↦ by simp only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero],
    fun _ _ ↦ by simp only [Pi.zero_apply, map_zero, intervalIntegral.integral_zero, add_zero],
    Eventually.of_forall fun _ _ ↦ by simp only [Pi.zero_apply, inner_zero_left, mul_zero,
      map_zero, zero_apply, add_zero]⟩

/-- Sum of two strong solutions solves the summed problem. -/
theorem IsStrongSolution.add {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f₁ f₂ : ℝ → H} {u₀₁ u₀₂ u₁₁ u₁₂ : V}
    {uₐ u_b v₁ v₂ : ℝ → V} {aH₁ aH₂ : ℝ → H}
    (h₁ : IsStrongSolution ι aForm ρ T f₁ u₀₁ u₁₁ uₐ v₁ aH₁)
    (h₂ : IsStrongSolution ι aForm ρ T f₂ u₀₂ u₁₂ u_b v₂ aH₂) :
    IsStrongSolution ι aForm ρ T (f₁ + f₂) (u₀₁ + u₀₂) (u₁₁ + u₁₂)
      (uₐ + u_b) (v₁ + v₂) (aH₁ + aH₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, h₁.2.2.1 t ht, h₂.2.2.1 t ht,
      intervalIntegral.integral_add (intervalIntegrable_of_memLp_Ioc ht h₁.1)
        (intervalIntegrable_of_memLp_Ioc ht h₂.1)]
    abel
  · simp only [Pi.add_apply, map_add, h₁.2.2.2.1 t ht, h₂.2.2.2.1 t ht,
      intervalIntegral.integral_add (intervalIntegrable_of_memLp_Ioc ht h₁.2.1)
        (intervalIntegrable_of_memLp_Ioc ht h₂.2.1)]
    abel
  · filter_upwards [h₁.2.2.2.2, h₂.2.2.2.2] with t ht₁ ht₂ φ
    have e₁ := ht₁ φ
    have e₂ := ht₂ φ
    simp only [Pi.add_apply, inner_add_left, map_add, add_apply]
    linarith

/-- Negation of a strong solution solves the negated problem. -/
theorem IsStrongSolution.neg {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f : ℝ → H} {u₀ u₁ : V} {u v : ℝ → V} {aH : ℝ → H}
    (h : IsStrongSolution ι aForm ρ T f u₀ u₁ u v aH) :
    IsStrongSolution ι aForm ρ T (-f) (-u₀) (-u₁) (-u) (-v) (-aH) := by
  refine ⟨h.1.neg, h.2.1.neg, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.neg_apply, h.2.2.1 t ht, intervalIntegral.integral_neg]; abel
  · simp only [Pi.neg_apply, map_neg, h.2.2.2.1 t ht, intervalIntegral.integral_neg]; abel
  · filter_upwards [h.2.2.2.2] with t ht φ
    have e := ht φ
    simp only [Pi.neg_apply, inner_neg_left, map_neg, neg_apply]
    linarith

/-- Difference of two strong solutions solves the difference problem. -/
theorem IsStrongSolution.sub {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f₁ f₂ : ℝ → H} {u₀₁ u₀₂ u₁₁ u₁₂ : V}
    {uₐ u_b v₁ v₂ : ℝ → V} {aH₁ aH₂ : ℝ → H}
    (h₁ : IsStrongSolution ι aForm ρ T f₁ u₀₁ u₁₁ uₐ v₁ aH₁)
    (h₂ : IsStrongSolution ι aForm ρ T f₂ u₀₂ u₁₂ u_b v₂ aH₂) :
    IsStrongSolution ι aForm ρ T (f₁ - f₂) (u₀₁ - u₀₂) (u₁₁ - u₁₂)
      (uₐ - u_b) (v₁ - v₂) (aH₁ - aH₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiple of a strong solution solves the scaled problem. -/
theorem IsStrongSolution.smul {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f : ℝ → H} {u₀ u₁ : V} {u v : ℝ → V} {aH : ℝ → H}
    (h : IsStrongSolution ι aForm ρ T f u₀ u₁ u v aH) (c : ℝ) :
    IsStrongSolution ι aForm ρ T (c • f) (c • u₀) (c • u₁) (c • u) (c • v) (c • aH) := by
  refine ⟨h.1.const_smul c, h.2.1.const_smul c, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.smul_apply, h.2.2.1 t ht, intervalIntegral.integral_smul, smul_add]
  · simp only [Pi.smul_apply, map_smul, h.2.2.2.1 t ht, intervalIntegral.integral_smul, smul_add]
  · filter_upwards [h.2.2.2.2] with t ht φ
    have e := ht φ
    simp only [Pi.smul_apply, real_inner_smul_left, map_smul, smul_apply, smul_eq_mul]
    calc ρ * (c * ⟪aH t, ι φ⟫_ℝ) + c * aForm (u t) φ
        = c * (ρ * ⟪aH t, ι φ⟫_ℝ + aForm (u t) φ) := by ring
      _ = c * ⟪f t, ι φ⟫_ℝ := by rw [e]

/-- Any strong solution `u` lies in `L²(0, T; V)` since it agrees on `[0, T]` with the continuous
primitive `t ↦ u₀ + ∫₀ᵗ v`. -/
theorem IsStrongSolution.memLp_displacement {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ}
    {ρ T : ℝ} {f : ℝ → H} {u₀ u₁ : V} {u v : ℝ → V} {aH : ℝ → H}
    (h : IsStrongSolution ι aForm ρ T f u₀ u₁ u v aH) :
    MemLp u 2 (volume.restrict (Ioc 0 T)) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioc_eq_empty_of_le hT, Measure.restrict_empty]
    simp [MemLp]
  · have hcont : ContinuousOn (fun t ↦ u₀ + ∫ s in (0 : ℝ)..t, v s) (Icc 0 T) :=
      continuousOn_const.add (continuousOn_primitive_of_memLp_Ioc hT.le h.1)
    have hm : MemLp (fun t ↦ u₀ + ∫ s in (0 : ℝ)..t, v s) 2 (volume.restrict (Ioc 0 T)) := by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
        isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      exact (hcont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
        Ioc_subset_Icc_self).mono_exponent le_top
    exact hm.ae_eq ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      (h.2.2.1 t (Ioc_subset_Icc_self ht)).symm)

/-- Embedding of a strong $W(0, T)$ solution `(u, v, aH)` into `IsWeakSolution` with velocity
`ι ∘ v`, dual acceleration `ι.gelfandDual ∘ aH`, dual forcing `ι.gelfandDual ∘ f`, and initial
velocity `ι u₁`. -/
theorem IsStrongSolution.toIsWeakSolution [CompleteSpace V] [CompleteSpace H]
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f : ℝ → H} {u₀ u₁ : V} {u v : ℝ → V} {aH : ℝ → H}
    (h : IsStrongSolution ι aForm ρ T f u₀ u₁ u v aH) :
    IsWeakSolution ι aForm ρ T (ι.gelfandDual ∘ f) u₀ (ι u₁) u (ι ∘ v) (ι.gelfandDual ∘ aH) := by
  refine ⟨h.memLp_displacement, ι.comp_memLp' h.1, ι.gelfandDual.comp_memLp' h.2.1,
    fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simp only [h.2.2.1 t ht, map_add, Function.comp_apply,
      ι.intervalIntegral_comp_comm (intervalIntegrable_of_memLp_Ioc ht h.1)]
  · simp only [Function.comp_apply, h.2.2.2.1 t ht, map_add,
      ι.gelfandDual.intervalIntegral_comp_comm (intervalIntegrable_of_memLp_Ioc ht h.2.1)]
  · filter_upwards [h.2.2.2.2] with t ht φ
    simpa only [Function.comp_apply, ContinuousLinearMap.gelfandDual_apply] using ht φ

end Definitions

/-! ### Part 3: Unconditional Ladyzhenskaya + Grönwall uniqueness -/

section Uniqueness

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace V] [CompleteSpace H]

/-- **Ladyzhenskaya integrated energy identity** for a homogeneous forward weak solution: for
symmetric `aForm` and every `s ∈ [0, T]`,
`ρ * ‖ι (u s)‖ ^ 2 + aForm (∫₀ˢ u) (∫₀ˢ u) = 0`. -/
theorem energy_eq_zero_of_isWeakSolution_zero
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ} (hT : 0 < T)
    (ha_symm : ∀ x y, aForm x y = aForm y x)
    {u : ℝ → V} {v : ℝ → H} {aDual : ℝ → StrongDual ℝ V}
    (hsol : IsWeakSolution ι aForm ρ T 0 0 0 u v aDual) :
    ∀ s ∈ Icc (0 : ℝ) T,
      ρ * ‖ι (u s)‖ ^ 2 + aForm (∫ r in (0 : ℝ)..s, u r) (∫ r in (0 : ℝ)..s, u r) = 0 := by
  obtain ⟨hu, hv, ha, hu_int, hv_int, hpde⟩ := hsol
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · have hu0 : ι (u 0) = 0 := by simpa using hu_int 0 (left_mem_Icc.mpr hT.le)
    simp [hu0]
  have hsT : s ≤ T := hs.2
  have hu_Ioo : MemLp u 2 (volume.restrict (Ioo 0 s)) := memLp_Ioo_of_Ioc hsT hu
  have hv_Ioo : MemLp v 2 (volume.restrict (Ioo 0 s)) := memLp_Ioo_of_Ioc hsT hv
  have ha_Ioo : MemLp aDual 2 (volume.restrict (Ioo 0 s)) := memLp_Ioo_of_Ioc hsT ha
  let U : ℝ → V := fun t ↦ ∫ r in (0 : ℝ)..t, u r
  let ψ : ℝ → V := fun t ↦ ∫ r in t..s, u r
  have hψ_eq : ∀ t ∈ Icc (0 : ℝ) s, ψ t = U s - U t := fun t ht ↦ by
    have hsub_s : IntervalIntegrable u volume 0 s :=
      intervalIntegrable_of_memLp_Ioc hs hu
    have hsub_t : IntervalIntegrable u volume 0 t :=
      intervalIntegrable_of_memLp_Ioc ⟨ht.1, ht.2.trans hsT⟩ hu
    exact (intervalIntegral.integral_interval_sub_left hsub_s hsub_t).symm
  have hU_cont : ContinuousOn U (Icc 0 s) :=
    (continuousOn_primitive_of_memLp_Ioc hT.le hu).mono (Icc_subset_Icc_right hsT)
  have hψ_cont : ContinuousOn ψ (Icc 0 s) :=
    (continuousOn_const.sub hU_cont).congr fun t ht ↦ hψ_eq t ht
  have hψ_Ioo : MemLp ψ 2 (volume.restrict (Ioo 0 s)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) s)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    exact (hψ_cont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self).mono_exponent le_top
  have hU_wd : HasWeakLineDerivOn volume ⟨Ioo 0 s, isOpen_Ioo⟩ U u 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_Ioo_of_memLp_Ioc hsT hu)
  have hψ_wd : HasWeakLineDerivOn volume ⟨Ioo 0 s, isOpen_Ioo⟩ ψ (-u) 1 := by
    have hsub := (hasWeakLineDerivOn_const (U s)).sub hU_wd
    refine (hsub.congr_ae ?_).congr_ae_deriv (Eventually.of_forall fun t ↦ by simp)
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      (hψ_eq t (Ioo_subset_Icc_self ht)).symm
  have ha_symm' : aForm.flip = aForm := by ext x y; exact ha_symm y x
  have haψ_wd : HasWeakLineDerivOn volume ⟨Ioo 0 s, isOpen_Ioo⟩
      (fun t ↦ aForm (ψ t) (ψ t)) (fun t ↦ 2 * aForm (-u t) (ψ t)) 1 :=
    (hψ_wd.clm_comp aForm).bilin_self ha_symm' hψ_Ioo (aForm.comp_memLp' hu_Ioo.neg)
  have hιu_cont : ContinuousOn (fun t ↦ ι (u t)) (Icc 0 s) :=
    ((continuousOn_primitive_of_memLp_Ioc hT.le hv).congr fun t ht ↦ by
      simpa using hu_int t ht).mono (Icc_subset_Icc_right hsT)
  have hιu_Ioo : MemLp (fun t ↦ ι (u t)) 2 (volume.restrict (Ioo 0 s)) := ι.comp_memLp' hu_Ioo
  have hιu_wd : HasWeakLineDerivOn volume ⟨Ioo 0 s, isOpen_Ioo⟩ (fun t ↦ ι (u t)) v 1 := by
    refine (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
      (integrableOn_Ioo_of_memLp_Ioc hsT hv)).congr_ae ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      simpa using (hu_int t (Icc_subset_Icc_right hsT (Ioo_subset_Icc_self ht))).symm
  have hnorm_wd : HasWeakLineDerivOn volume ⟨Ioo 0 s, isOpen_Ioo⟩
      (fun t ↦ ‖ι (u t)‖ ^ 2) (fun t ↦ 2 * ⟪v t, ι (u t)⟫_ℝ) 1 := by
    have hi := hasWeakLineDerivOn_inner hιu_wd hιu_wd hιu_Ioo hv_Ioo hιu_Ioo hv_Ioo
    refine (hi.congr_ae (Eventually.of_forall fun t ↦ by simp)).congr_ae_deriv
      (Eventually.of_forall fun t ↦ ?_)
    ring
  have hgv_cont : ContinuousOn (fun t ↦ ι.gelfandDual (v t)) (Icc 0 s) :=
    ((continuousOn_primitive_of_memLp_Ioc hT.le ha).congr fun t ht ↦ by
      simpa using hv_int t ht).mono (Icc_subset_Icc_right hsT)
  have hgv_Ioo : MemLp (fun t ↦ ι.gelfandDual (v t)) 2 (volume.restrict (Ioo 0 s)) :=
    ι.gelfandDual.comp_memLp' hv_Ioo
  have hgv_wd : HasWeakLineDerivOn volume ⟨Ioo 0 s, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (v t)) aDual 1 := by
    refine (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
      (integrableOn_Ioo_of_memLp_Ioc hsT ha)).congr_ae ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      simpa using (hv_int t (Icc_subset_Icc_right hsT (Ioo_subset_Icc_self ht))).symm
  have hpair_wd := hasWeakLineDerivOn_dual_apply hgv_wd hψ_wd hgv_Ioo ha_Ioo hψ_Ioo hu_Ioo.neg
  let E : ℝ → ℝ := fun t ↦
    ρ * ‖ι (u t)‖ ^ 2 + 2 * ρ * ι.gelfandDual (v t) (ψ t) - aForm (ψ t) (ψ t)
  have hE_cont : ContinuousOn E (Icc 0 s) :=
    ((continuousOn_const.mul (hιu_cont.norm.pow 2)).add
      (continuousOn_const.mul
        ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).continuous₂.comp_continuousOn
          (hgv_cont.prodMk hψ_cont)))).sub
      (aForm.continuous₂.comp_continuousOn (hψ_cont.prodMk hψ_cont))
  have hE_wd : HasWeakLineDerivOn volume ⟨Ioo 0 s, isOpen_Ioo⟩ E 0 1 := by
    have hcomb := (((hnorm_wd.const_smul ρ).add (hpair_wd.const_smul (2 * ρ))).sub haψ_wd)
    refine hcomb.congr_ae_deriv ?_
    have hpde_Ioo : ∀ᵐ t ∂volume.restrict (Ioo 0 s), ∀ φ : V,
        ρ * aDual t φ + aForm (u t) φ = 0 := by
      have hsub : volume.restrict (Ioo 0 s) ≤ volume.restrict (Ioc 0 T) :=
        Measure.restrict_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hsT)) le_rfl
      filter_upwards [ae_mono hsub hpde] with t ht φ
      simpa using ht φ
    filter_upwards [hpde_Ioo] with t ht
    have htv := ht (ψ t)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      ContinuousLinearMap.gelfandDual_apply, Pi.neg_apply, map_neg, neg_apply]
    linarith
  have hftc := hE_wd.integral_eq_sub integrableOn_zero hE_cont EventuallyEq.rfl
    (left_mem_Icc.mpr hs_pos.le) (right_mem_Icc.mpr hs_pos.le)
  have hEs : E s = ρ * ‖ι (u s)‖ ^ 2 := by
    have hψs : ψ s = 0 := by simp [ψ]
    simp [E, hψs]
  have hE0 : E 0 = -aForm (ψ 0) (ψ 0) := by
    have hu0 : ι (u 0) = 0 := by simpa using hu_int 0 (left_mem_Icc.mpr hT.le)
    have hv0 : ι.gelfandDual (v 0) = 0 := by simpa using hv_int 0 (left_mem_Icc.mpr hT.le)
    dsimp only [E]
    rw [hu0, hv0]
    simp
  simp only [Pi.zero_apply, intervalIntegral.integral_zero] at hftc
  rw [hEs, hE0] at hftc
  have hres : ρ * ‖ι (u s)‖ ^ 2 + aForm (ψ 0) (ψ 0) = 0 := by linarith
  simpa [ψ] using hres

/-- **Unconditional uniqueness for homogeneous weak solutions** under Gårding coercivity
`α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2` with `α > 0`, `lam ≥ 0`, `ρ > 0`, `T > 0`,
symmetric `aForm`, and injective `ι`. -/
theorem eq_zero_of_isWeakSolution_zero
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    {u : ℝ → V} {v : ℝ → H} {aDual : ℝ → StrongDual ℝ V}
    (hsol : IsWeakSolution ι aForm ρ T 0 0 0 u v aDual) :
    (∀ t ∈ Icc (0 : ℝ) T, u t = 0) ∧
    (v =ᵐ[volume.restrict (Ioc 0 T)] 0) ∧
    (aDual =ᵐ[volume.restrict (Ioc 0 T)] 0) := by
  have henergy := energy_eq_zero_of_isWeakSolution_zero hT ha_symm hsol
  obtain ⟨hu, hv, ha, hu_int, hv_int, -⟩ := hsol
  have hιu_cont : ContinuousOn (fun t ↦ ι (u t)) (Icc 0 T) :=
    (continuousOn_primitive_of_memLp_Ioc hT.le hv).congr fun t ht ↦ by simpa using hu_int t ht
  have hnorm_cont : ContinuousOn (fun t ↦ ‖ι (u t)‖ ^ 2) (Icc 0 T) := hιu_cont.norm.pow 2
  have hgronwall : ∀ s ∈ Icc (0 : ℝ) T,
      ‖ι (u s)‖ ^ 2 ≤ 0 + ((lam * T) / ρ) * ∫ r in (0 : ℝ)..s, ‖ι (u r)‖ ^ 2 := by
    intro s hs
    have he := henergy s hs
    have hco := hcoer (∫ r in (0 : ℝ)..s, u r)
    have hψ_comm : ι (∫ r in (0 : ℝ)..s, u r) = ∫ r in (0 : ℝ)..s, ι (u r) :=
      (ι.intervalIntegral_comp_comm (intervalIntegrable_of_memLp_Ioc hs hu)).symm
    have hιu_sq_int : IntervalIntegrable (fun r ↦ ‖ι (u r)‖ ^ 2) volume 0 s :=
      ((hιu_cont.mono (Icc_subset_Icc_right hs.2)).norm.pow 2).intervalIntegrable_of_Icc hs.1
    have hpoinc : ‖ι (∫ r in (0 : ℝ)..s, u r)‖ ^ 2 ≤ s * ∫ r in (0 : ℝ)..s, ‖ι (u r)‖ ^ 2 := by
      rw [hψ_comm]
      exact norm_integral_sq_le_mul_integral_sq hs.1 hιu_sq_int
    have hmul : lam * ‖ι (∫ r in (0 : ℝ)..s, u r)‖ ^ 2 ≤
        lam * T * ∫ r in (0 : ℝ)..s, ‖ι (u r)‖ ^ 2 := by
      have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..s, ‖ι (u r)‖ ^ 2 :=
        intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _
      have hs_le : s * ∫ r in (0 : ℝ)..s, ‖ι (u r)‖ ^ 2 ≤ T * ∫ r in (0 : ℝ)..s, ‖ι (u r)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hs.2 hint_nn
      calc lam * ‖ι (∫ r in (0 : ℝ)..s, u r)‖ ^ 2
          ≤ lam * (s * ∫ r in (0 : ℝ)..s, ‖ι (u r)‖ ^ 2) := mul_le_mul_of_nonneg_left hpoinc hlam
        _ ≤ lam * (T * ∫ r in (0 : ℝ)..s, ‖ι (u r)‖ ^ 2) := mul_le_mul_of_nonneg_left hs_le hlam
        _ = lam * T * ∫ r in (0 : ℝ)..s, ‖ι (u r)‖ ^ 2 := by ring
    have hα_nn : 0 ≤ α * ‖∫ r in (0 : ℝ)..s, u r‖ ^ 2 := mul_nonneg hα.le (sq_nonneg _)
    have hle : ρ * ‖ι (u s)‖ ^ 2 ≤ lam * T * ∫ r in (0 : ℝ)..s, ‖ι (u r)‖ ^ 2 := by linarith
    have hdiv : ‖ι (u s)‖ ^ 2 ≤ (lam * T) / ρ * ∫ r in (0 : ℝ)..s, ‖ι (u r)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hρ]
      exact hle
    simpa only [zero_add] using hdiv
  have hle_zero := TauCeti.le_mul_exp_of_le_add_mul_integral hnorm_cont
    (div_nonneg (mul_nonneg hlam hT.le) hρ.le) hgronwall
  have hu0 : ∀ t ∈ Icc (0 : ℝ) T, u t = 0 := fun t ht ↦ by
    have h0 : ‖ι (u t)‖ ^ 2 ≤ 0 := by simpa using hle_zero t ht
    have hι0 : ι (u t) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
    exact hι_inj (hι0.trans (map_zero ι).symm)
  have hv_wd : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ∫ r in (0 : ℝ)..t, v r) v 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_Ioo_of_memLp_Ioc le_rfl hv)
  have hv_ae0 : v =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
    have hzero_prim : (fun t ↦ ∫ r in (0 : ℝ)..t, v r) =ᵐ[volume.restrict (Ioo 0 T)] 0 :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        have h := hu_int t (Ioo_subset_Icc_self ht)
        simp only [map_zero, zero_add] at h
        change ∫ r in (0 : ℝ)..t, v r = (0 : H)
        rw [← h, hu0 t (Ioo_subset_Icc_self ht), map_zero]
    have hae_Ioo := (hv_wd.congr_ae hzero_prim).ae_eq (hasWeakLineDerivOn_zero (μ := volume))
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have ha_wd : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ∫ r in (0 : ℝ)..t, aDual r) aDual 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_Ioo_of_memLp_Ioc le_rfl ha)
  have ha_ae0 : aDual =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
    have hv_Ioo0 : v =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hzero_prim : (fun t ↦ ∫ r in (0 : ℝ)..t, aDual r) =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hv_Ioo0] with t ht hvt
      have h := hv_int t (Ioo_subset_Icc_self ht)
      simp only [map_zero, zero_add] at h
      have hvt' : v t = 0 := hvt
      change ∫ r in (0 : ℝ)..t, aDual r = (0 : StrongDual ℝ V)
      rw [← h, hvt', map_zero]
    have hae_Ioo := (ha_wd.congr_ae hzero_prim).ae_eq (hasWeakLineDerivOn_zero (μ := volume))
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ⟨hu0, hv_ae0, ha_ae0⟩

/-- **Unconditional uniqueness for forward weak solutions.** -/
theorem unique_isWeakSolution
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    {f : ℝ → StrongDual ℝ V} {u₀ : V} {u₁ : H}
    {uₐ u_b : ℝ → V} {v₁ v₂ : ℝ → H} {aDual₁ aDual₂ : ℝ → StrongDual ℝ V}
    (h₁ : IsWeakSolution ι aForm ρ T f u₀ u₁ uₐ v₁ aDual₁)
    (h₂ : IsWeakSolution ι aForm ρ T f u₀ u₁ u_b v₂ aDual₂) :
    (∀ t ∈ Icc (0 : ℝ) T, uₐ t = u_b t) ∧
    (v₁ =ᵐ[volume.restrict (Ioc 0 T)] v₂) ∧
    (aDual₁ =ᵐ[volume.restrict (Ioc 0 T)] aDual₂) := by
  have hdiff : IsWeakSolution ι aForm ρ T 0 0 0 (uₐ - u_b) (v₁ - v₂) (aDual₁ - aDual₂) := by
    simpa only [sub_self] using h₁.sub h₂
  obtain ⟨hu, hv, ha⟩ := eq_zero_of_isWeakSolution_zero hT hρ hα hlam hι_inj ha_symm hcoer hdiff
  exact ⟨fun t ht ↦ sub_eq_zero.mp (hu t ht), hv.mono fun _ ht ↦ sub_eq_zero.mp ht,
    ha.mono fun _ ht ↦ sub_eq_zero.mp ht⟩

/-- **Unconditional uniqueness for backward adjoint weak solutions**, deduced via time reversal. -/
theorem unique_isBackwardWeakSolution
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    {f : ℝ → StrongDual ℝ V} {uT : V} {vT : H}
    {p₁ p₂ : ℝ → V} {q₁ q₂ : ℝ → H} {bDual₁ bDual₂ : ℝ → StrongDual ℝ V}
    (h₁ : IsBackwardWeakSolution ι aForm ρ T f uT vT p₁ q₁ bDual₁)
    (h₂ : IsBackwardWeakSolution ι aForm ρ T f uT vT p₂ q₂ bDual₂) :
    (∀ t ∈ Icc (0 : ℝ) T, p₁ t = p₂ t) ∧
    (q₁ =ᵐ[volume.restrict (Ioc 0 T)] q₂) ∧
    (bDual₁ =ᵐ[volume.restrict (Ioc 0 T)] bDual₂) := by
  have h₁' := isBackwardWeakSolution_iff_timeReverse.mp h₁
  have h₂' := isBackwardWeakSolution_iff_timeReverse.mp h₂
  have hflip_symm : ∀ x y, aForm.flip x y = aForm.flip y x := fun x y ↦ ha_symm y x
  have hflip_coer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm.flip x x + lam * ‖ι x‖ ^ 2 := fun x ↦ hcoer x
  obtain ⟨hp, hq, hb⟩ := unique_isWeakSolution hT hρ hα hlam hι_inj hflip_symm hflip_coer h₁' h₂'
  refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
  · simpa only [timeReverse_apply, sub_sub_cancel] using
      hp (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · filter_upwards [(measurePreserving_sub_left_Ioc T).quasiMeasurePreserving.ae hq] with t ht
    simpa only [Pi.neg_apply, timeReverse_apply, sub_sub_cancel, neg_inj] using ht
  · filter_upwards [(measurePreserving_sub_left_Ioc T).quasiMeasurePreserving.ae hb] with t ht
    simpa only [timeReverse_apply, sub_sub_cancel] using ht

/-- **Unconditional uniqueness for strong $W(0, T)$ solutions** when `ι` is injective and has
dense range. -/
theorem unique_isStrongSolution
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    {f : ℝ → H} {u₀ u₁ : V}
    {uₐ u_b v₁ v₂ : ℝ → V} {aH₁ aH₂ : ℝ → H}
    (h₁ : IsStrongSolution ι aForm ρ T f u₀ u₁ uₐ v₁ aH₁)
    (h₂ : IsStrongSolution ι aForm ρ T f u₀ u₁ u_b v₂ aH₂) :
    (∀ t ∈ Icc (0 : ℝ) T, uₐ t = u_b t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, v₁ t = v₂ t) ∧
    (aH₁ =ᵐ[volume.restrict (Ioc 0 T)] aH₂) := by
  obtain ⟨hu, -, ha⟩ := unique_isWeakSolution hT hρ hα hlam hι_inj ha_symm hcoer
    h₁.toIsWeakSolution h₂.toIsWeakSolution
  have haH : aH₁ =ᵐ[volume.restrict (Ioc 0 T)] aH₂ := by
    have hg_inj := ι.gelfandDual_injective hι_dense
    exact ha.mono fun t ht ↦ hg_inj ht
  refine ⟨hu, fun t ht ↦ hι_inj ?_, haH⟩
  rw [h₁.2.2.2.1 t ht, h₂.2.2.2.1 t ht]
  congr 1
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) haH)

end Uniqueness

/-! ### Part 4: Weak–strong integration-by-parts reciprocity -/

section Reciprocity

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma integrableOn_strong_forcing_pair
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f_u : ℝ → H} {u₀ u₁ : V} {u v_V : ℝ → V} {a_H : ℝ → H}
    {p : ℝ → V}
    (hu : IsStrongSolution ι aForm ρ T f_u u₀ u₁ u v_V a_H)
    (hp_mem : MemLp p 2 (volume.restrict (Ioc 0 T))) :
    IntegrableOn (fun t ↦ ⟪f_u t, ι (p t)⟫_ℝ) (Ioo 0 T) := by
  have hu_Ioo : MemLp u 2 (volume.restrict (Ioo 0 T)) :=
    memLp_Ioo_of_Ioc le_rfl hu.memLp_displacement
  have hp_Ioo : MemLp p 2 (volume.restrict (Ioo 0 T)) := memLp_Ioo_of_Ioc le_rfl hp_mem
  have ha_H_Ioo : MemLp a_H 2 (volume.restrict (Ioo 0 T)) := memLp_Ioo_of_Ioc le_rfl hu.2.1
  have h₁ : IntegrableOn (fun t ↦ ρ * ⟪a_H t, ι (p t)⟫_ℝ + aForm (u t) (p t)) (Ioo 0 T) :=
    ((memLp_one_iff_integrable.mp ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).memLp_of_bilin 1
      ha_H_Ioo (ι.comp_memLp' hp_Ioo))).const_mul ρ).add
      (memLp_one_iff_integrable.mp (aForm.memLp_of_bilin 1 hu_Ioo hp_Ioo))
  have hpde_Ioo : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ φ : V,
      ρ * ⟪a_H t, ι φ⟫_ℝ + aForm (u t) φ = ⟪f_u t, ι φ⟫_ℝ := by
    have h := hu.2.2.2.2
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  exact h₁.congr (hpde_Ioo.mono fun t ht ↦ ht (p t))

private lemma integrableOn_backward_forcing_pair
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f_p : ℝ → StrongDual ℝ V} {pT : V} {qT : H}
    {p : ℝ → V} {v_p : ℝ → H} {bDual : ℝ → StrongDual ℝ V}
    {u : ℝ → V}
    (hp : IsBackwardWeakSolution ι aForm ρ T f_p pT qT p v_p bDual)
    (hu_mem : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    IntegrableOn (fun t ↦ f_p t (u t)) (Ioo 0 T) := by
  have hu_Ioo : MemLp u 2 (volume.restrict (Ioo 0 T)) := memLp_Ioo_of_Ioc le_rfl hu_mem
  have hp_Ioo : MemLp p 2 (volume.restrict (Ioo 0 T)) := memLp_Ioo_of_Ioc le_rfl hp.1
  have hbDual_Ioo : MemLp bDual 2 (volume.restrict (Ioo 0 T)) :=
    memLp_Ioo_of_Ioc le_rfl hp.2.2.1
  have h₂ : IntegrableOn (fun t ↦ ρ * bDual t (u t) + aForm (u t) (p t)) (Ioo 0 T) :=
    ((memLp_one_iff_integrable.mp ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1
      hbDual_Ioo hu_Ioo)).const_mul ρ).add
      (memLp_one_iff_integrable.mp (aForm.memLp_of_bilin 1 hu_Ioo hp_Ioo))
  have hpde_Ioo : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ φ : V,
      ρ * bDual t φ + aForm φ (p t) = f_p t φ := by
    have h := hp.2.2.2.2.2
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  exact h₂.congr (hpde_Ioo.mono fun t ht ↦ ht (u t))

variable [CompleteSpace V] [CompleteSpace H]

/-- **Weak–strong integration-by-parts reciprocity** pairing a strong forward solution
`(u, v_V, a_H)` with a backward weak adjoint solution `(p, v_p, bDual)` on `[0, T]` for an
arbitrary continuous bilinear form `aForm` (no symmetry or coercivity required):
`∫₀ᵀ (⟪f_u t, ι (p t)⟫ - f_p t (u t)) dt =
  ρ * (⟪ι (v_V T), ι pT⟫ - ⟪ι u₁, ι (p 0)⟫ - (⟪qT, ι (u T)⟫ - ⟪v_p 0, ι u₀⟫))`. -/
theorem strong_weak_adjoint_reciprocity
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ} (hT : 0 ≤ T)
    {f_u : ℝ → H} {u₀ u₁ : V} {u v_V : ℝ → V} {a_H : ℝ → H}
    {f_p : ℝ → StrongDual ℝ V} {pT : V} {qT : H}
    {p : ℝ → V} {v_p : ℝ → H} {bDual : ℝ → StrongDual ℝ V}
    (hu : IsStrongSolution ι aForm ρ T f_u u₀ u₁ u v_V a_H)
    (hp : IsBackwardWeakSolution ι aForm ρ T f_p pT qT p v_p bDual) :
    ∫ t in (0 : ℝ)..T, (⟪f_u t, ι (p t)⟫_ℝ - f_p t (u t)) =
      ρ * (⟪ι (v_V T), ι pT⟫_ℝ - ⟪ι u₁, ι (p 0)⟫_ℝ -
        (⟪qT, ι (u T)⟫_ℝ - ⟪v_p 0, ι u₀⟫_ℝ)) := by
  have hu_mem : MemLp u 2 (volume.restrict (Ioc 0 T)) := hu.memLp_displacement
  have hint_f_u := integrableOn_strong_forcing_pair hu hp.1
  have hint_f_p := integrableOn_backward_forcing_pair hp hu_mem
  obtain ⟨hv_V, ha_H, hu_int, hv_V_int, hpde_u⟩ := hu
  obtain ⟨hp_mem, hv_p, hbDual, hp_int, hvp_int, hpde_p⟩ := hp
  have hp_Ioo : MemLp p 2 (volume.restrict (Ioo 0 T)) := memLp_Ioo_of_Ioc le_rfl hp_mem
  have hu_Ioo : MemLp u 2 (volume.restrict (Ioo 0 T)) := memLp_Ioo_of_Ioc le_rfl hu_mem
  have hv_V_Ioo : MemLp v_V 2 (volume.restrict (Ioo 0 T)) := memLp_Ioo_of_Ioc le_rfl hv_V
  have ha_H_Ioo : MemLp a_H 2 (volume.restrict (Ioo 0 T)) := memLp_Ioo_of_Ioc le_rfl ha_H
  have hv_p_Ioo : MemLp v_p 2 (volume.restrict (Ioo 0 T)) := memLp_Ioo_of_Ioc le_rfl hv_p
  have hbDual_Ioo : MemLp bDual 2 (volume.restrict (Ioo 0 T)) := memLp_Ioo_of_Ioc le_rfl hbDual
  have hιvV_cont : ContinuousOn (fun t ↦ ι (v_V t)) (Icc 0 T) :=
    (continuousOn_const.add (continuousOn_primitive_of_memLp_Ioc hT ha_H)).congr
      fun t ht ↦ hv_V_int t ht
  have hιp_cont : ContinuousOn (fun t ↦ ι (p t)) (Icc 0 T) := by
    have hprim : ContinuousOn (fun t ↦ ι pT - (∫ s in (0 : ℝ)..T, v_p s) +
        ∫ s in (0 : ℝ)..t, v_p s) (Icc 0 T) :=
      continuousOn_const.add (continuousOn_primitive_of_memLp_Ioc hT hv_p)
    refine hprim.congr fun t ht ↦ ?_
    rw [hp_int t ht]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_memLp_Ioc ht hv_p) (intervalIntegrable_right_of_memLp_Ioc ht hv_p)
    rw [← hadd]; abel_nf
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    (continuousOn_const.add (continuousOn_primitive_of_memLp_Ioc hT hv_V)).congr
      fun t ht ↦ hu_int t ht
  have hgvp_cont : ContinuousOn (fun t ↦ ι.gelfandDual (v_p t)) (Icc 0 T) := by
    have hprim : ContinuousOn (fun t ↦ ι.gelfandDual qT - (∫ s in (0 : ℝ)..T, bDual s) +
        ∫ s in (0 : ℝ)..t, bDual s) (Icc 0 T) :=
      continuousOn_const.add (continuousOn_primitive_of_memLp_Ioc hT hbDual)
    refine hprim.congr fun t ht ↦ ?_
    rw [hvp_int t ht]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_memLp_Ioc ht hbDual)
      (intervalIntegrable_right_of_memLp_Ioc ht hbDual)
    rw [← hadd]; abel_nf
  have hιvV_wd : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ ι (v_V t)) a_H 1 := by
    have h := (hasWeakLineDerivOn_const (ι u₁)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_Ioo_of_memLp_Ioc le_rfl ha_H))
    refine (h.congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)).congr_ae_deriv
      (Eventually.of_forall fun t ↦ by simp)
    exact (hv_V_int t (Ioo_subset_Icc_self ht)).symm
  have hιp_wd : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ ι (p t)) v_p 1 := by
    have h := (hasWeakLineDerivOn_const (ι pT - ∫ s in (0 : ℝ)..T, v_p s)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_Ioo_of_memLp_Ioc le_rfl hv_p))
    refine (h.congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)).congr_ae_deriv
      (Eventually.of_forall fun t ↦ by simp)
    rw [hp_int t (Ioo_subset_Icc_self ht)]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_memLp_Ioc (Ioo_subset_Icc_self ht) hv_p)
      (intervalIntegrable_right_of_memLp_Ioc (Ioo_subset_Icc_self ht) hv_p)
    dsimp only [Pi.add_apply]; rw [← hadd]; abel
  have hu_wd : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u v_V 1 := by
    have h := (hasWeakLineDerivOn_const u₀).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_Ioo_of_memLp_Ioc le_rfl hv_V))
    refine (h.congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)).congr_ae_deriv
      (Eventually.of_forall fun t ↦ by simp)
    exact (hu_int t (Ioo_subset_Icc_self ht)).symm
  have hgvp_wd : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (v_p t)) bDual 1 := by
    have h := (hasWeakLineDerivOn_const (ι.gelfandDual qT - ∫ s in (0 : ℝ)..T, bDual s)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        (integrableOn_Ioo_of_memLp_Ioc le_rfl hbDual))
    refine (h.congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)).congr_ae_deriv
      (Eventually.of_forall fun t ↦ by simp)
    rw [hvp_int t (Ioo_subset_Icc_self ht)]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_memLp_Ioc (Ioo_subset_Icc_self ht) hbDual)
      (intervalIntegrable_right_of_memLp_Ioc (Ioo_subset_Icc_self ht) hbDual)
    dsimp only [Pi.add_apply]; rw [← hadd]; abel
  have hterm1 := hasWeakLineDerivOn_inner hιvV_wd hιp_wd
    (ι.comp_memLp' hv_V_Ioo) ha_H_Ioo (ι.comp_memLp' hp_Ioo) hv_p_Ioo
  have hterm2 := hasWeakLineDerivOn_dual_apply hgvp_wd hu_wd
    (ι.gelfandDual.comp_memLp' hv_p_Ioo) hbDual_Ioo hu_Ioo hv_V_Ioo
  let E : ℝ → ℝ := fun t ↦ ρ * (⟪ι (v_V t), ι (p t)⟫_ℝ - ι.gelfandDual (v_p t) (u t))
  have hE_cont : ContinuousOn E (Icc 0 T) :=
    continuousOn_const.mul ((hιvV_cont.inner hιp_cont).sub
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).continuous₂.comp_continuousOn
        (hgvp_cont.prodMk hu_cont)))
  have hpde_u_Ioo : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ φ : V,
      ρ * ⟪a_H t, ι φ⟫_ℝ + aForm (u t) φ = ⟪f_u t, ι φ⟫_ℝ := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hpde_p_Ioo : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ φ : V,
      ρ * bDual t φ + aForm φ (p t) = f_p t φ := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hE_wd : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      E (fun t ↦ ⟪f_u t, ι (p t)⟫_ℝ - f_p t (u t)) 1 := by
    refine ((hterm1.sub hterm2).const_smul ρ).congr_ae_deriv ?_
    filter_upwards [hpde_u_Ioo, hpde_p_Ioo] with t htu htp
    have e₁ := htu (p t)
    have e₂ := htp (u t)
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      ContinuousLinearMap.gelfandDual_apply]
    have hcomm : ⟪v_p t, ι (v_V t)⟫_ℝ = ⟪ι (v_V t), v_p t⟫_ℝ := real_inner_comm _ _
    linarith
  have hftc := hE_wd.integral_eq_sub (hint_f_u.sub hint_f_p) hE_cont EventuallyEq.rfl
    (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
  have hET : E T = ρ * (⟪ι (v_V T), ι pT⟫_ℝ - ⟪qT, ι (u T)⟫_ℝ) := by
    have hpT' : ι (p T) = ι pT := by simpa using hp_int T (right_mem_Icc.mpr hT)
    have hvpT' : ι.gelfandDual (v_p T) = ι.gelfandDual qT := by
      simpa using hvp_int T (right_mem_Icc.mpr hT)
    dsimp only [E]
    rw [hpT', hvpT', ContinuousLinearMap.gelfandDual_apply]
  have hE0 : E 0 = ρ * (⟪ι u₁, ι (p 0)⟫_ℝ - ⟪v_p 0, ι u₀⟫_ℝ) := by
    have hu0' : u 0 = u₀ := by simpa using hu_int 0 (left_mem_Icc.mpr hT)
    have hv0' : ι (v_V 0) = ι u₁ := by simpa using hv_V_int 0 (left_mem_Icc.mpr hT)
    simp [E, hu0', hv0']
  rw [hftc, hET, hE0]
  ring

/-- **Zero-boundary weak–strong reciprocity**: when initial data `(u₀, u₁) = (0, 0)` and terminal
data `(pT, qT) = (0, 0)` vanish, `∫₀ᵀ ⟪f_u t, ι (p t)⟫ dt = ∫₀ᵀ f_p t (u t) dt`. -/
theorem strong_weak_adjoint_reciprocity_zero
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ} (hT : 0 ≤ T)
    {f_u : ℝ → H} {u v_V : ℝ → V} {a_H : ℝ → H}
    {f_p : ℝ → StrongDual ℝ V} {p : ℝ → V} {v_p : ℝ → H} {bDual : ℝ → StrongDual ℝ V}
    (hu : IsStrongSolution ι aForm ρ T f_u 0 0 u v_V a_H)
    (hp : IsBackwardWeakSolution ι aForm ρ T f_p 0 0 p v_p bDual) :
    ∫ t in (0 : ℝ)..T, ⟪f_u t, ι (p t)⟫_ℝ = ∫ t in (0 : ℝ)..T, f_p t (u t) := by
  have hrec := strong_weak_adjoint_reciprocity hT hu hp
  simp only [map_zero, inner_zero_left, inner_zero_right, sub_zero, mul_zero] at hrec
  have hi_u : IntervalIntegrable (fun t ↦ ⟪f_u t, ι (p t)⟫_ℝ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr
      (integrableOn_strong_forcing_pair hu hp.1)
  have hi_p : IntervalIntegrable (fun t ↦ f_p t (u t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr
      (integrableOn_backward_forcing_pair hp hu.memLp_displacement)
  rw [intervalIntegral.integral_sub hi_u hi_p] at hrec
  exact sub_eq_zero.mp hrec

end Reciprocity

/-! ### Part 5: Pure standard-axiom 1D witnesses -/

section Witnesses

/-- **Positive 1D polynomial witness for `IsStrongSolution`**: on `V = H = ℝ` with `ι = id`,
`aForm = mul`, `ρ = 1`, the quadratic trajectory `u(t) = t^2 / 2`, `v(t) = t`, `a_H(t) = 1`
is a strong $W(0, T)$ solution for forcing `f(t) = 1 + t^2 / 2` and zero initial data. -/
theorem isStrongSolution_oneDim_poly (T : ℝ) :
    IsStrongSolution (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) 1 T
      (fun t ↦ 1 + t ^ 2 / 2) 0 0 (fun t ↦ t ^ 2 / 2) id (fun _ ↦ 1) := by
  have hm_id : MemLp (id : ℝ → ℝ) 2 (volume.restrict (Ioc 0 T)) := by
    rcases le_or_gt T 0 with hT | hT
    · rw [Ioc_eq_empty_of_le hT, Measure.restrict_empty]; simp [MemLp]
    · have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
        isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      exact ((continuous_id.continuousOn).memLp_top_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Ioc Ioc_subset_Icc_self).mono_exponent le_top
  have hm_one : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc 0 T)) := by
    rcases le_or_gt T 0 with hT | hT
    · rw [Ioc_eq_empty_of_le hT, Measure.restrict_empty]; simp [MemLp]
    · have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
        isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      exact memLp_const (1 : ℝ)
  refine ⟨hm_id, hm_one, fun t _ ↦ ?_, fun t _ ↦ ?_, Eventually.of_forall fun t φ ↦ ?_⟩
  · simp [integral_id]
  · simp
  · simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.mul_apply', Real.inner_apply,
      one_mul]
    ring

/-- **Positive 1D polynomial witness for `IsWeakSolution`**: embedding
`isStrongSolution_oneDim_poly` yields a forward weak solution with nonzero acceleration
`aDual(t) = id`. -/
theorem isWeakSolution_oneDim_poly (T : ℝ) :
    IsWeakSolution (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) 1 T
      (fun t ↦ (ContinuousLinearMap.id ℝ ℝ).gelfandDual (1 + t ^ 2 / 2)) 0 0
      (fun t ↦ t ^ 2 / 2) id
      (fun _ ↦ (ContinuousLinearMap.id ℝ ℝ).gelfandDual 1) :=
  (isStrongSolution_oneDim_poly T).toIsWeakSolution

/-- **Positive 1D constant-solution witness for `IsWeakSolution`**: with nonzero initial
displacement `u₀ = 1` and constant forcing `f ≡ id`, the constant trajectory `(1, 0, 0)`
is a forward weak solution. -/
theorem isWeakSolution_oneDim_const (T : ℝ) :
    IsWeakSolution (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) 1 T
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 1 0 (fun _ ↦ 1) 0 0 := by
  have hm_one : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc 0 T)) := by
    rcases le_or_gt T 0 with hT | hT
    · rw [Ioc_eq_empty_of_le hT, Measure.restrict_empty]; simp [MemLp]
    · have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
        isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      exact memLp_const (1 : ℝ)
  refine ⟨hm_one, MemLp.zero, MemLp.zero (ε := StrongDual ℝ ℝ),
    fun _ _ ↦ by simp only [ContinuousLinearMap.id_apply, Pi.zero_apply,
      intervalIntegral.integral_zero, add_zero],
    fun _ _ ↦ by simp only [Pi.zero_apply, map_zero, intervalIntegral.integral_zero, add_zero],
    Eventually.of_forall fun _ φ ↦ by
      simp only [Pi.zero_apply, zero_apply, mul_zero, ContinuousLinearMap.mul_apply',
        one_mul, ContinuousLinearMap.id_apply, zero_add]⟩

/-- **Positive 1D polynomial witness for `IsBackwardWeakSolution`**, obtained by reversing time
in `isWeakSolution_oneDim_poly`. -/
theorem isBackwardWeakSolution_oneDim_poly (T : ℝ) :
    IsBackwardWeakSolution (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) 1 T
      (timeReverse T (fun t ↦ (ContinuousLinearMap.id ℝ ℝ).gelfandDual (1 + t ^ 2 / 2)))
      0 0 (timeReverse T (fun t ↦ t ^ 2 / 2)) (-timeReverse T id)
      (timeReverse T (fun _ ↦ (ContinuousLinearMap.id ℝ ℝ).gelfandDual 1)) := by
  rw [isBackwardWeakSolution_iff_timeReverse]
  have hflip : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ :=
    ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm y x
  have hid : -timeReverse T (-timeReverse T (id : ℝ → ℝ)) = id := by
    ext t
    simp
  simpa only [hflip, timeReverse_timeReverse, hid, neg_zero] using
    isWeakSolution_oneDim_poly T

/-- **Negative 1D witness for `IsWeakSolution` (PDE failure)**: on `T = 1`, the zero trajectory
`(0, 0, 0)` fails to satisfy `IsWeakSolution` with nonzero constant forcing `f ≡ id`. -/
theorem not_isWeakSolution_zero_of_const_forcing :
    ¬ IsWeakSolution (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) 1 1
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 0 0 0 0 0 := by
  rintro ⟨-, -, -, -, -, hpde⟩
  have hne : (ae (volume.restrict (Ioc (0 : ℝ) 1))).NeBot := by
    rw [ae_neBot]
    intro h
    have hval := congrArg (fun m : Measure ℝ ↦ m Set.univ) h
    simp only [Measure.restrict_apply_univ, Real.volume_Ioc, FunLike.coe_zero,
      Pi.zero_apply] at hval
    norm_num at hval
  obtain ⟨t, ht⟩ := hpde.exists
  have h1 := ht 1
  simp at h1

/-- **Negative 1D witness for `IsWeakSolution` (initial condition failure)**: on `T = 1`, the
constant trajectory `(1, 0, 0)` satisfies the PDE for `f ≡ id` yet fails `IsWeakSolution` when
`u₀ = 0`. -/
theorem not_isWeakSolution_const_of_zero_initial :
    ¬ IsWeakSolution (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) 1 1
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 0 0 (fun _ ↦ 1) 0 0 := by
  rintro ⟨-, -, -, hu_int, -, -⟩
  have h0 := hu_int 0 ⟨le_rfl, zero_le_one⟩
  simp at h0

end Witnesses

end SecondOrderHyperbolic
