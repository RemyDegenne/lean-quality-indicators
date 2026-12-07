/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.EllipticOperator

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PaperLib.Analysis.EllipticPDE.SchauderDirichletExistence
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Topology.Connected.Basic

/-!
# Potential Theory and Minimal Heat Kernels of Second-Order Elliptic Operators

Potential-theoretic structures and invariants for linear second-order elliptic operators `P`
(with `P 1 = 0`) on a Riemannian manifold `(M, g)`:

* `PaperLib.Manifold.conePositiveSolutions`, `PaperLib.Manifold.positiveSolutionSpectrum`,
  `PaperLib.Manifold.principalEigenvalue`, `PaperLib.Manifold.IsNonnegOp`: the cone of positive
  `C²` solutions, the generalized principal eigenvalue `λ₀(P, M)`, and local/strong extremum
  principles.
* `PaperLib.Manifold.IsSuperharmonicOp`: continuous superharmonic functions (supersolutions) of
  `P` on `M`, lattice/positive-cone closure, constant superharmonicity, and the strong minimum
  principle.
* `PaperLib.Manifold.minimalGreenFunction`, `PaperLib.Manifold.MinimalHeatKernel`,
  `PaperLib.Manifold.IsSubcritical`, `PaperLib.Manifold.IsCritical`: minimal positive heat kernel
  `k_P^M(x, y, t)`, subcriticality, criticality, and the minimal positive Green function
  `G_P^M(x, y) = ∫_0^∞ k_P^M(x, y, t) dt`.
* `PaperLib.Manifold.IsStochasticallyComplete`, `PaperLib.Manifold.IsStochasticallyIncomplete`,
  `PaperLib.Manifold.IsL1Liouville`: stochastic completeness/incompleteness and the `L¹`-Liouville
  property on `(M, g)`.

All results are proved under standard Lean axioms.

## Main declarations
* `PaperLib.Manifold.conePositiveSolutions`, `PaperLib.Manifold.positiveSolutionSpectrum`,
  `PaperLib.Manifold.principalEigenvalue`, `PaperLib.Manifold.IsNonnegOp`,
  `PaperLib.Manifold.isNonnegOp_of_bddAbove`,
  `PaperLib.Manifold.positiveSolutionSpectrum_eq_singleton_zero_of_compactSpace`,
  `PaperLib.Manifold.apply_nonpos_of_isLocalMin`,
  `PaperLib.Manifold.apply_nonneg_of_isLocalMax`,
  `PaperLib.Manifold.eq_const_of_contMDiff_apply_nonpos_of_isMaxOn`,
  `PaperLib.Manifold.eq_const_of_contMDiff_apply_nonneg_of_isMinOn`.
* `PaperLib.Manifold.IsSuperharmonicOp`, `PaperLib.Manifold.IsSuperharmonicOp.continuous`,
  `PaperLib.Manifold.IsSuperharmonicOp.min`, `PaperLib.Manifold.IsSuperharmonicOp.smul_pos`,
  `PaperLib.Manifold.IsSuperharmonicOp.add_const`,
  `PaperLib.Manifold.isSuperharmonicOp_of_contMDiff_apply_nonneg`,
  `PaperLib.Manifold.isSuperharmonicOp_const`,
  `PaperLib.Manifold.isSuperharmonicOp_const_one`,
  `PaperLib.Manifold.IsSuperharmonicOp.pos_of_exists_pos`.
* `PaperLib.Manifold.minimalGreenFunction`, `PaperLib.Manifold.MinimalHeatKernel`,
  `PaperLib.Manifold.IsSubcritical`, `PaperLib.Manifold.IsCritical`,
  `PaperLib.Manifold.IsStochasticallyComplete`,
  `PaperLib.Manifold.IsStochasticallyIncomplete`, `PaperLib.Manifold.IsL1Liouville`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module
  Riemannian.Tensor Set TauCeti TauCeti.Manifold TauCeti.PDE Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.Manifold

section FinrankZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
include I

private lemma discreteTopology_of_finrank_zero (hdim0 : Module.finrank ℝ E = 0) :
    DiscreteTopology M := by
  have hE : Subsingleton E := Module.finrank_zero_iff.mp hdim0
  have hH : Subsingleton H := by
    refine ⟨fun a b ↦ ?_⟩
    have ha : I.symm (I a) = a := I.left_inv a
    have hb : I.symm (I b) = b := I.left_inv b
    rw [← ha, ← hb, Subsingleton.elim (I a) (I b)]
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hsrc : (chartAt H x).source = {x} := by
    ext y
    constructor
    · intro hy
      have hx_src : x ∈ (chartAt H x).source := mem_chart_source H x
      have h_eq : chartAt H x y = chartAt H x x := Subsingleton.elim _ _
      exact (chartAt H x).injOn hy hx_src h_eq
    · rintro rfl
      exact mem_chart_source H _
  rw [← hsrc]
  exact (chartAt H x).open_source

private lemma compactSpace_of_connected_of_finrank_zero [ConnectedSpace M]
    (hdim0 : Module.finrank ℝ E = 0) : CompactSpace M := by
  have : DiscreteTopology M := discreteTopology_of_finrank_zero (I := I) (M := M) hdim0
  have : Subsingleton M := ⟨fun x y ↦ by
    have hcl : IsClopen ({x} : Set M) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    exact (((hcl.eq_univ (Set.singleton_nonempty x)) ▸ Set.mem_univ y : y ∈ ({x} : Set M))).symm⟩
  infer_instance

end FinrankZero

/-! ### 1. Generalized principal eigenvalue, extremum principles, and nonnegativity -/

section PrincipalEigenvalue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The cone of strictly positive `C²` solutions of `P u = 0` on `M`. -/
def conePositiveSolutions (P : SecondOrderEllipticOp I M) : Set (M → ℝ) :=
  {u : M → ℝ | ContMDiff I 𝓘(ℝ) 2 u ∧ (∀ x, 0 < u x) ∧ ∀ x, P.apply I u x = 0}

/-- The set of real spectral parameters `λ` for which `(P - λ) u = 0` admits a strictly positive
`C²` solution on `M`. -/
def positiveSolutionSpectrum (P : SecondOrderEllipticOp I M) : Set ℝ :=
  {lam : ℝ | ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u ∧ (∀ x, 0 < u x) ∧
    ∀ x, P.apply I u x - lam * u x = 0}

/-- The generalized principal eigenvalue `λ₀(P, M) = sup {λ ∈ ℝ | C_{P - λ}(M) ≠ ∅}`. -/
def principalEigenvalue (P : SecondOrderEllipticOp I M) : ℝ := sSup (positiveSolutionSpectrum I P)

/-- An operator `P` is nonnegative on `M` (`P ≥ 0`) if `0 ≤ λ₀(P, M)`. -/
def IsNonnegOp (P : SecondOrderEllipticOp I M) : Prop := 0 ≤ principalEigenvalue I P

variable {I}

theorem mem_conePositiveSolutions_iff {P : SecondOrderEllipticOp I M} {u : M → ℝ} :
    u ∈ conePositiveSolutions I P ↔
      ContMDiff I 𝓘(ℝ) 2 u ∧ (∀ x, 0 < u x) ∧ ∀ x, P.apply I u x = 0 := Iff.rfl

theorem mem_positiveSolutionSpectrum_iff {P : SecondOrderEllipticOp I M} {lam : ℝ} :
    lam ∈ positiveSolutionSpectrum I P ↔
      ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u ∧ (∀ x, 0 < u x) ∧
        ∀ x, P.apply I u x - lam * u x = 0 := Iff.rfl

theorem principalEigenvalue_def (P : SecondOrderEllipticOp I M) :
    principalEigenvalue I P = sSup (positiveSolutionSpectrum I P) := by rw [principalEigenvalue]

theorem isNonnegOp_def (P : SecondOrderEllipticOp I M) :
    IsNonnegOp I P ↔ 0 ≤ principalEigenvalue I P := Iff.rfl

/-- Every positive constant function lies in `conePositiveSolutions I P`. -/
theorem conePositiveSolutions_const_mem (P : SecondOrderEllipticOp I M) {c : ℝ} (hc : 0 < c) :
    (fun _ : M ↦ c) ∈ conePositiveSolutions I P :=
  ⟨contMDiff_const, fun _ ↦ hc, fun x ↦ P.apply_const c x⟩

/-- Since `P 1 = 0`, the constant function `1` lies in `C_P(M)` and
`0 ∈ positiveSolutionSpectrum`. -/
theorem zero_mem_positiveSolutionSpectrum (P : SecondOrderEllipticOp I M) :
    (0 : ℝ) ∈ positiveSolutionSpectrum I P :=
  ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ zero_lt_one, fun x ↦ by simp⟩

/-- When `positiveSolutionSpectrum I P` is bounded above, `P` is nonnegative (`0 ≤ λ₀(P, M)`). -/
theorem isNonnegOp_of_bddAbove {P : SecondOrderEllipticOp I M}
    (hbdd : BddAbove (positiveSolutionSpectrum I P)) : IsNonnegOp I P :=
  le_csSup hbdd (zero_mem_positiveSolutionSpectrum P)

/-- At an interior local minimum `y` of a `C²` function `u`, an elliptic operator `P` satisfies
`(P u)(y) ≤ 0`. -/
theorem apply_nonpos_of_isLocalMin [I.Boundaryless] [IsManifold I ∞ M]
    {P : SecondOrderEllipticOp I M} (hP : IsEllipticOp I P) {u : M → ℝ} {y : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u y) (hmin : IsLocalMin u y) :
    P.apply I u y ≤ 0 := by
  by_cases hdim0 : Module.finrank ℝ E = 0
  · have hE : Subsingleton E := Module.finrank_zero_iff.mp hdim0
    have hT : Subsingleton (TangentSpace I y) := hE
    rw [SecondOrderEllipticOp.apply_def]
    have htr : LinearMap.trace ℝ (TangentSpace I y)
        ((P.diffusion y).comp (leviCivitaConnection I M (mgradient I u) y)).toLinearMap = 0 := by
      have h0 : ((P.diffusion y).comp (leviCivitaConnection I M (mgradient I u) y)).toLinearMap =
          0 := Subsingleton.elim _ _
      rw [h0, map_zero]
    have hdr : mvfderiv I u y (P.drift y) = 0 := by
      rw [show P.drift y = 0 from Subsingleton.elim _ _, map_zero]
    rw [htr, hdr]; norm_num
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdim0
    let z := coordToEuc I hn y y
    have hy_src : y ∈ (chartAt H y).source := mem_chart_source H y
    have hz : z ∈ coordTarget I hn y := coordToEuc_mem_coordTarget hn hy_src
    have hfy : coordFromEuc I hn y z = y := coordFromEuc_coordToEuc hn hy_src
    have hu_comp : ContDiffAt ℝ 2 (u ∘ coordFromEuc I hn y) z :=
      contDiffAt_comp_coordFromEuc hn hz (by rwa [hfy])
    have hcont_at : ContinuousAt (coordFromEuc I hn y) z :=
      (contMDiffOn_coordFromEuc hn y).continuousOn.continuousAt
        ((isOpen_coordTarget hn y).mem_nhds hz)
    have hmin_euc : IsLocalMin (u ∘ coordFromEuc I hn y) z := by
      have hev : ∀ᶠ w in 𝓝 (coordFromEuc I hn y z), u (coordFromEuc I hn y z) ≤ u w := by
        rw [hfy]; exact hmin
      exact hcont_at.tendsto hev
    have hmax_neg : IsLocalMax (-(u ∘ coordFromEuc I hn y)) z := hmin_euc.neg
    have hposA : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        0 ≤ (chartDiffusionMatrix I P hn y z).toQuadraticForm' ξ := fun ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (posDef_chartDiffusionMatrix hP hn y hz).posSemidef).2 ξ.ofLp
    have hhess := TauCeti.PDE.sum_mul_fderiv_fderiv_nonpos_of_isLocalMax hposA
      hu_comp.neg hmax_neg
    have hgrad : fderiv ℝ (u ∘ coordFromEuc I hn y) z = 0 := hmin_euc.fderiv_eq_zero
    rw [← hfy, apply_eq_neg_nondivergence_coordFromEuc P hn y hz (by rwa [hfy]), hgrad,
      zero_apply, add_zero, neg_nonpos]
    have hf_neg : fderiv ℝ (fderiv ℝ (fun w ↦ -(u (coordFromEuc I hn y w)))) z =
        -fderiv ℝ (fderiv ℝ (fun w ↦ u (coordFromEuc I hn y w))) z := by
      have h1 : fderiv ℝ (fun w ↦ -(u (coordFromEuc I hn y w))) =
          -fderiv ℝ (fun w ↦ u (coordFromEuc I hn y w)) :=
        funext fun w ↦ fderiv_neg
      rw [h1, fderiv_neg]
    have heq : ∑ i, ∑ j, chartDiffusionMatrix I P hn y z i j *
        fderiv ℝ (fderiv ℝ (fun w ↦ -(u (coordFromEuc I hn y w)))) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      -(∑ i, ∑ j, chartDiffusionMatrix I P hn y z i j *
        fderiv ℝ (fderiv ℝ (fun w ↦ u (coordFromEuc I hn y w))) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      rw [hf_neg]
      simp only [neg_apply, mul_neg, Finset.sum_neg_distrib]
    exact neg_nonpos.mp (heq ▸ hhess)

/-- At an interior local maximum `y` of a `C²` function `u`, an elliptic operator `P` satisfies
`0 ≤ (P u)(y)`. -/
theorem apply_nonneg_of_isLocalMax [I.Boundaryless] [IsManifold I ∞ M]
    {P : SecondOrderEllipticOp I M} (hP : IsEllipticOp I P) {u : M → ℝ} {y : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u y) (hmax : IsLocalMax u y) :
    0 ≤ P.apply I u y := by
  have h1 : P.apply I (-u) y ≤ 0 := apply_nonpos_of_isLocalMin hP hu.neg hmax.neg
  rw [P.apply_neg hu] at h1
  linarith

/-- On a compact nonempty boundaryless smooth Riemannian manifold, the positive-solution
spectrum of an elliptic operator `P` (with `P 1 = 0`) is `{0}`. -/
theorem positiveSolutionSpectrum_eq_singleton_zero_of_compactSpace
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [Nonempty M]
    {P : SecondOrderEllipticOp I M} (hP : IsEllipticOp I P) :
    positiveSolutionSpectrum I P = {0} := by
  ext lam
  rw [mem_positiveSolutionSpectrum_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu_cd, hu_pos, hu_eq⟩
    obtain ⟨y_min, -, hy_min⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hu_cd.continuous.continuousOn
    obtain ⟨y_max, -, hy_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hu_cd.continuous.continuousOn
    have hmin_le : P.apply I u y_min ≤ 0 :=
      apply_nonpos_of_isLocalMin hP hu_cd.contMDiffAt
        (Filter.Eventually.of_forall (isMinOn_univ_iff.mp hy_min))
    have hmax_ge : 0 ≤ P.apply I u y_max :=
      apply_nonneg_of_isLocalMax hP hu_cd.contMDiffAt
        (Filter.Eventually.of_forall (isMaxOn_univ_iff.mp hy_max))
    have h1 : lam * u y_min ≤ 0 := by linarith [hu_eq y_min]
    have h2 : 0 ≤ lam * u y_max := by linarith [hu_eq y_max]
    have hle : lam ≤ 0 := nonpos_of_mul_nonpos_left h1 (hu_pos y_min)
    have hge : 0 ≤ lam := nonneg_of_mul_nonneg_left h2 (hu_pos y_max)
    exact le_antisymm hle hge
  · rintro rfl
    exact zero_mem_positiveSolutionSpectrum P

/-- On a compact nonempty boundaryless smooth Riemannian manifold, `λ₀(P, M) = 0`. -/
theorem principalEigenvalue_of_compactSpace
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [Nonempty M]
    {P : SecondOrderEllipticOp I M} (hP : IsEllipticOp I P) :
    principalEigenvalue I P = 0 := by
  rw [principalEigenvalue_def, positiveSolutionSpectrum_eq_singleton_zero_of_compactSpace hP,
    csSup_singleton]

/-- Every elliptic operator `P` with `P 1 = 0` is nonnegative on a compact nonempty boundaryless
smooth Riemannian manifold. -/
theorem isNonnegOp_of_compactSpace
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [Nonempty M]
    {P : SecondOrderEllipticOp I M} (hP : IsEllipticOp I P) :
    IsNonnegOp I P := by
  rw [isNonnegOp_def, principalEigenvalue_of_compactSpace hP]

private lemma exists_chart_nondivergence_bounds_on_compact [IsManifold I ∞ M]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {P : SecondOrderEllipticOp I M} (hP : IsEllipticOp I P) (α : M)
    (hdiff : ContinuousOn (chartTrivDiffusion I P α) (extChartAt I α).target)
    (hdrift : ContinuousOn (chartTrivDrift I P α) (extChartAt I α).target)
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    (hKsub : K ⊆ coordTarget I hdim α) :
    ∃ (lam Lam Λ β : ℝ), UniformlyEllipticOn K (chartDiffusionMatrix I P hdim α) lam Lam ∧
      (∀ z ∈ K, (chartDiffusionMatrix I P hdim α z).trace ≤ Λ) ∧
      (∀ z ∈ K, ‖chartOperatorDrift I P hdim α z‖ ≤ β) := by
  obtain ⟨lam, Lam, hUE⟩ := TauCeti.exists_uniformlyEllipticOn_of_compact_posDef hK
    (fun i j ↦ (continuousOn_chartDiffusionMatrix_entry hdim α hdiff i j).mono hKsub)
    (fun _ hz ↦ posDef_chartDiffusionMatrix hP hdim α (hKsub hz))
  have htr_cont : ContinuousOn (fun z ↦ (chartDiffusionMatrix I P hdim α z).trace) K := by
    have hfun : (fun z ↦ (chartDiffusionMatrix I P hdim α z).trace) =
        fun z ↦ ∑ i, chartDiffusionMatrix I P hdim α z i i := by funext z; rfl
    rw [hfun]
    exact continuousOn_finsetSum _ fun i _ ↦
      (continuousOn_chartDiffusionMatrix_entry hdim α hdiff i i).mono hKsub
  have hb_cont : ContinuousOn (fun z ↦ ‖chartOperatorDrift I P hdim α z‖) K :=
    ((continuousOn_chartOperatorDrift hdim α hdiff hdrift).mono hKsub).norm
  by_cases hKne : K.Nonempty
  · obtain ⟨z₁, -, hz₁⟩ := hK.exists_isMaxOn hKne htr_cont
    obtain ⟨z₂, -, hz₂⟩ := hK.exists_isMaxOn hKne hb_cont
    exact ⟨lam, Lam, (chartDiffusionMatrix I P hdim α z₁).trace,
      ‖chartOperatorDrift I P hdim α z₂‖, hUE, fun _ hz ↦ hz₁ hz, fun _ hz ↦ hz₂ hz⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨lam, Lam, 0, 0, hUE, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- **Strong maximum principle for `C²` subsolutions of `P` on connected manifolds.**
If `u ∈ C²(M)` satisfies `P u ≤ 0` everywhere on a connected smooth boundaryless Riemannian
manifold `(M, g)` and attains a global maximum at `x₀`, then `u` is constant. -/
theorem eq_const_of_contMDiff_apply_nonpos_of_isMaxOn
    [I.Boundaryless] [IsManifold I ∞ M] [ConnectedSpace M]
    {P : SecondOrderEllipticOp I M} (hP : IsLocallyHolderEllipticOp I P)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hsub : ∀ x, P.apply I u x ≤ 0) {x₀ : M} (hmax : IsMaxOn u Set.univ x₀) :
    ∀ x, u x = u x₀ := by
  have hPE : IsEllipticOp I P := (isLocallyHolderEllipticOp_iff P).mp hP |>.1
  by_cases hdim0 : Module.finrank ℝ E = 0
  · have : CompactSpace M := compactSpace_of_connected_of_finrank_zero (I := I) (M := M) hdim0
    have : DiscreteTopology M := discreteTopology_of_finrank_zero (I := I) (M := M) hdim0
    intro x
    have hcl : IsClopen ({x₀} : Set M) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    have hx : x ∈ ({x₀} : Set M) := (hcl.eq_univ (Set.singleton_nonempty x₀)) ▸ Set.mem_univ x
    rw [Set.mem_singleton_iff.mp hx]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdim0
    have heqOn := isPreconnected_univ.eqOn_const_of_eventually_eq (Set.mem_univ x₀)
      (fun _ _ ↦ hu.continuous.continuousAt) fun x _ hx ↦ ?_
    · intro x
      exact heqOn (Set.mem_univ x)
    · have hx_src : x ∈ (chartAt H x).source := mem_chart_source H x
      set φ := coordToEuc I hn x
      set φ_inv := coordFromEuc I hn x
      set z₀ := φ x
      have hz₀_mem : z₀ ∈ coordTarget I hn x := coordToEuc_mem_coordTarget hn hx_src
      obtain ⟨r, hr_pos, hr_sub⟩ :=
        Metric.isOpen_iff.mp (isOpen_coordTarget hn x) z₀ hz₀_mem
      have hcb_sub : closedBall z₀ (r / 2) ⊆ coordTarget I hn x :=
        closedBall_subset_ball (by linarith) |>.trans hr_sub
      obtain ⟨lam, _, Λ, β, hUE, htr_le, hb_le⟩ :=
        exists_chart_nondivergence_bounds_on_compact hn hPE x
          (hP.continuousOn_chartTrivDiffusion x) (hP.continuousOn_chartTrivDrift x)
          (isCompact_closedBall z₀ (r / 2)) hcb_sub
      have hUE_data := (TauCeti.PDE.uniformlyEllipticOn_iff).mp hUE
      set v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ u (φ_inv z) - u x₀ + 1
      have hv_cd : ContDiffAt ℝ 2 v z₀ := by
        have hcomp : ContDiffAt ℝ 2 (u ∘ φ_inv) z₀ :=
          contDiffAt_comp_coordFromEuc hn hz₀_mem (by
            rw [coordFromEuc_coordToEuc hn hx_src]; exact hu.contMDiffAt)
        exact (hcomp.sub contDiffAt_const).add contDiffAt_const
      have hv_nonneg : 0 ≤ v z₀ := by
        simp only [v, φ_inv, z₀, φ, coordFromEuc_coordToEuc hn hx_src, hx, sub_self, zero_add]
        norm_num
      have hv_max : IsLocalMax v z₀ := Filter.Eventually.of_forall fun z ↦ by
        simp only [v, φ_inv, z₀, φ, coordFromEuc_coordToEuc hn hx_src, hx, sub_self, zero_add]
        have hle : u (φ_inv z) ≤ u x₀ := hmax (Set.mem_univ (φ_inv z))
        linarith
      have hv_sub : ∀ᶠ z in 𝓝 z₀,
          (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (0 : ℝ)) z * v z ≤
            ∑ i, ∑ j, chartDiffusionMatrix I P hn x z i j *
                fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
              fderiv ℝ v z (chartOperatorDrift I P hn x z) := by
        filter_upwards [(isOpen_coordTarget hn x).mem_nhds hz₀_mem] with z hz
        rw [zero_mul]
        have heq_apply : P.apply I u (φ_inv z) =
            -(∑ i, ∑ j, chartDiffusionMatrix I P hn x z i j *
                fderiv ℝ (fderiv ℝ (u ∘ φ_inv)) z
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
              fderiv ℝ (u ∘ φ_inv) z (chartOperatorDrift I P hn x z)) :=
          apply_eq_neg_nondivergence_coordFromEuc P hn x hz hu.contMDiffAt
        have hfd1 : fderiv ℝ v z = fderiv ℝ (u ∘ φ_inv) z := by
          have hfun : v = fun w ↦ (u ∘ φ_inv) w + (1 - u x₀) := by
            funext w; dsimp [v]; ring
          rw [hfun, fderiv_add_const]
        have hfd2 : fderiv ℝ (fderiv ℝ v) z = fderiv ℝ (fderiv ℝ (u ∘ φ_inv)) z := by
          have hfun : fderiv ℝ v = fderiv ℝ (u ∘ φ_inv) := by
            funext w
            have hv' : v = fun y ↦ (u ∘ φ_inv) y + (1 - u x₀) := by
              funext y; dsimp [v]; ring
            rw [hv', fderiv_add_const]
          rw [hfun]
        rw [hfd1, hfd2]
        have hle0 := hsub (φ_inv z)
        linarith
      have hball_nhds : closedBall z₀ (r / 2) ∈ 𝓝 z₀ :=
        closedBall_mem_nhds z₀ (by positivity)
      have hv_eq :=
        TauCeti.PDE.eventually_eq_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isLocalMax
          hv_cd hUE_data.1
        (Filter.eventually_of_mem hball_nhds fun z hz ξ ↦ (hUE_data.2.2 hz).1 ξ)
        (Filter.eventually_of_mem hball_nhds fun z hz ↦ htr_le z hz)
        (Filter.eventually_of_mem hball_nhds fun z hz ↦ hb_le z hz)
        (Filter.Eventually.of_forall fun _ ↦ le_rfl)
        (Filter.Eventually.of_forall fun _ ↦ le_rfl)
        hv_sub hv_nonneg hv_max
      have hφ_cont : ContinuousAt φ x :=
        (contMDiffOn_coordToEuc hn x).continuousOn.continuousAt
          ((chartAt H x).open_source.mem_nhds hx_src)
      filter_upwards [(chartAt H x).open_source.mem_nhds hx_src,
        hφ_cont.preimage_mem_nhds hv_eq] with y hy_src hy_eq
      change v (φ y) = v z₀ at hy_eq
      simp only [v, φ_inv, z₀, φ, coordFromEuc_coordToEuc hn hy_src,
        coordFromEuc_coordToEuc hn hx_src] at hy_eq
      linarith

/-- **Strong minimum principle for `C²` supersolutions of `P` on connected manifolds.**
If `u ∈ C²(M)` satisfies `0 ≤ P u` everywhere on a connected smooth boundaryless Riemannian
manifold `(M, g)` and attains a global minimum at `x₀`, then `u` is constant. -/
theorem eq_const_of_contMDiff_apply_nonneg_of_isMinOn
    [I.Boundaryless] [IsManifold I ∞ M] [ConnectedSpace M]
    {P : SecondOrderEllipticOp I M} (hP : IsLocallyHolderEllipticOp I P)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hsup : ∀ x, 0 ≤ P.apply I u x) {x₀ : M} (hmin : IsMinOn u Set.univ x₀) :
    ∀ x, u x = u x₀ := by
  have hneg := eq_const_of_contMDiff_apply_nonpos_of_isMaxOn hP hu.neg
    (fun x ↦ by
      have h1 : P.apply I (-u) x = -P.apply I u x := P.apply_neg hu.contMDiffAt
      change P.apply I (-u) x ≤ 0
      linarith [hsup x])
    hmin.neg
  intro x
  have hx := hneg x
  change -u x = -u x₀ at hx
  linarith

end PrincipalEigenvalue

/-! ### 2. Continuous superharmonic functions (supersolutions) and strong minimum principle -/

section Superharmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A continuous function `u : M → ℝ` is `P`-superharmonic (`P`-supersolution in the barrier/
comparison sense) on `M` if on every precompact open set `U` (`IsOpen U`, `IsCompact (closure U)`),
any `C²` `P`-harmonic function `h` on `U` continuous on `closure U` with `h ≤ u` on `frontier U`
satisfies `h ≤ u` on `U`. -/
def IsSuperharmonicOp (P : SecondOrderEllipticOp I M) (u : M → ℝ) : Prop :=
  Continuous u ∧ ∀ U : Set M, IsOpen U → IsCompact (closure U) →
    ∀ h : M → ℝ, ContinuousOn h (closure U) → ContMDiffOn I 𝓘(ℝ) 2 h U →
      (∀ x ∈ U, P.apply I h x = 0) → (∀ x ∈ frontier U, h x ≤ u x) → ∀ x ∈ U, h x ≤ u x

variable {I}

theorem isSuperharmonicOp_def (P : SecondOrderEllipticOp I M) (u : M → ℝ) :
    IsSuperharmonicOp I P u ↔ Continuous u ∧ ∀ U : Set M, IsOpen U → IsCompact (closure U) →
      ∀ h : M → ℝ, ContinuousOn h (closure U) → ContMDiffOn I 𝓘(ℝ) 2 h U →
        (∀ x ∈ U, P.apply I h x = 0) → (∀ x ∈ frontier U, h x ≤ u x) → ∀ x ∈ U, h x ≤ u x :=
  Iff.rfl

theorem IsSuperharmonicOp.continuous {P : SecondOrderEllipticOp I M} {u : M → ℝ}
    (hu : IsSuperharmonicOp I P u) : Continuous u := hu.1

/-- The pointwise minimum of two `P`-superharmonic functions is `P`-superharmonic. -/
theorem IsSuperharmonicOp.min {P : SecondOrderEllipticOp I M} {u₁ u₂ : M → ℝ}
    (hu₁ : IsSuperharmonicOp I P u₁) (hu₂ : IsSuperharmonicOp I P u₂) :
    IsSuperharmonicOp I P (fun x ↦ Min.min (u₁ x) (u₂ x)) :=
  ⟨hu₁.1.min hu₂.1, fun U hU hK h hh_cont hh_cd hh_eq hh_bd x hx ↦
    le_min
      (hu₁.2 U hU hK h hh_cont hh_cd hh_eq
        (fun z hz ↦ (hh_bd z hz).trans (min_le_left _ _)) x hx)
      (hu₂.2 U hU hK h hh_cont hh_cd hh_eq
        (fun z hz ↦ (hh_bd z hz).trans (min_le_right _ _)) x hx)⟩

/-- Positive scalar multiples of `P`-superharmonic functions are `P`-superharmonic. -/
theorem IsSuperharmonicOp.smul_pos {P : SecondOrderEllipticOp I M} {u : M → ℝ}
    (hu : IsSuperharmonicOp I P u) {c : ℝ} (hc : 0 < c) :
    IsSuperharmonicOp I P (fun x ↦ c * u x) := by
  refine ⟨continuous_const.mul hu.1, fun U hU hK h hh_cont hh_cd hh_eq hh_bd x hx ↦ ?_⟩
  have h1 := hu.2 U hU hK (fun z ↦ c⁻¹ * h z) (continuousOn_const.mul hh_cont)
    (contMDiffOn_const.mul hh_cd) (fun z hz ↦ by
      have hcd : ContMDiffAt I 𝓘(ℝ) 2 h z := hh_cd.contMDiffAt (hU.mem_nhds hz)
      have hsm : (fun w ↦ c⁻¹ * h w) = c⁻¹ • h := rfl
      rw [hsm, P.apply_smul_fun c⁻¹ hcd, hh_eq z hz, mul_zero])
    (fun z hz ↦ by
      rw [inv_mul_le_iff₀ hc]
      exact hh_bd z hz) x hx
  rwa [inv_mul_le_iff₀ hc] at h1

/-- Adding a real constant preserves `P`-superharmonicity (since `P 1 = 0`). -/
theorem IsSuperharmonicOp.add_const {P : SecondOrderEllipticOp I M} {u : M → ℝ}
    (hu : IsSuperharmonicOp I P u) (c : ℝ) :
    IsSuperharmonicOp I P (fun x ↦ u x + c) := by
  refine ⟨hu.1.add continuous_const, fun U hU hK h hh_cont hh_cd hh_eq hh_bd x hx ↦ ?_⟩
  have h1 := hu.2 U hU hK (fun z ↦ h z - c) (hh_cont.sub continuousOn_const)
    (hh_cd.sub contMDiffOn_const) (fun z hz ↦ by
      have hcd : ContMDiffAt I 𝓘(ℝ) 2 h z := hh_cd.contMDiffAt (hU.mem_nhds hz)
      have hsub : (fun w ↦ h w - c) = h - (fun _ ↦ c) := rfl
      rw [hsub, P.apply_sub hcd contMDiffAt_const, hh_eq z hz, P.apply_const, sub_zero])
    (fun z hz ↦ by linarith [hh_bd z hz]) x hx
  linarith

private lemma apply_nonpos_comparison_on_precompact [I.Boundaryless] [IsManifold I ∞ M]
    [ConnectedSpace M] [NoncompactSpace M]
    {P : SecondOrderEllipticOp I M} (hP : IsLocallyHolderEllipticOp I P)
    {U : Set M} (hU : IsOpen U) (hK : IsCompact (closure U))
    {w : M → ℝ} (hw_cont : ContinuousOn w (closure U)) (hw_cd : ContMDiffOn I 𝓘(ℝ) 2 w U)
    (hw_sub : ∀ x ∈ U, P.apply I w x ≤ 0) (hw_bd : ∀ x ∈ frontier U, w x ≤ 0) :
    ∀ x ∈ U, w x ≤ 0 := by
  have hPE : IsEllipticOp I P := (isLocallyHolderEllipticOp_iff P).mp hP |>.1
  by_cases hdim0 : Module.finrank ℝ E = 0
  · exfalso
    have hc : CompactSpace M := compactSpace_of_connected_of_finrank_zero (I := I) (M := M) hdim0
    exact (not_compactSpace_iff.mpr inferInstance) hc
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdim0
    by_cases hUne : U.Nonempty
    · have hKne : (closure U).Nonempty := hUne.mono subset_closure
      obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hK.exists_isMaxOn hKne hw_cont
      by_cases hw₀ : w x₀ ≤ 0
      · exact fun x hx ↦ (hx₀_max (subset_closure hx)).trans hw₀
      · exfalso
        push Not at hw₀
        set A : Set M := closure U ∩ w ⁻¹' {w x₀}
        have hA_ne : A.Nonempty := ⟨x₀, hx₀_cl, rfl⟩
        have hA_sub_U : A ⊆ U := by
          intro x hx
          have hx_nfr : x ∉ frontier U := fun hfr ↦ by
            have := hw_bd x hfr
            have hwx : w x = w x₀ := hx.2
            linarith
          have hx_int : x ∈ interior U := by
            by_contra hnin
            exact hx_nfr ⟨hx.1, hnin⟩
          exact interior_subset hx_int
        have hA_closed : IsClosed A :=
          hw_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
        have hA_open : IsOpen A := by
          rw [isOpen_iff_mem_nhds]
          intro x hxA
          have hxU : x ∈ U := hA_sub_U hxA
          have hx_src : x ∈ (chartAt H x).source := mem_chart_source H x
          set φ := coordToEuc I hn x
          set φ_inv := coordFromEuc I hn x
          set z₀ := φ x
          have hfy : φ_inv z₀ = x := coordFromEuc_coordToEuc hn hx_src
          have hz₀_mem : z₀ ∈ coordTarget I hn x := coordToEuc_mem_coordTarget hn hx_src
          have hinv_cont : ContinuousAt φ_inv z₀ :=
            (contMDiffOn_coordFromEuc hn x).continuousOn.continuousAt
              ((isOpen_coordTarget hn x).mem_nhds hz₀_mem)
          have hU_euc_nhds : φ_inv ⁻¹' U ∈ 𝓝 z₀ :=
            hinv_cont.preimage_mem_nhds (by rw [hfy]; exact hU.mem_nhds hxU)
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
            (Filter.inter_mem hU_euc_nhds ((isOpen_coordTarget hn x).mem_nhds hz₀_mem))
          have hcb_sub_tgt : closedBall z₀ (r / 2) ⊆ coordTarget I hn x :=
            (closedBall_subset_ball (by linarith)).trans (hr_sub.trans Set.inter_subset_right)
          have hcb_sub_U : closedBall z₀ (r / 2) ⊆ φ_inv ⁻¹' U :=
            (closedBall_subset_ball (by linarith)).trans (hr_sub.trans Set.inter_subset_left)
          obtain ⟨lam, _, Λ, β, hUE, htr_le, hb_le⟩ :=
            exists_chart_nondivergence_bounds_on_compact hn hPE x
              (hP.continuousOn_chartTrivDiffusion x) (hP.continuousOn_chartTrivDrift x)
              (isCompact_closedBall z₀ (r / 2)) hcb_sub_tgt
          have hUE_data := (TauCeti.PDE.uniformlyEllipticOn_iff).mp hUE
          set v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ w (φ_inv z) - w x₀ + 1
          have hv_cd : ContDiffAt ℝ 2 v z₀ := by
            have hw_at : ContMDiffAt I 𝓘(ℝ) 2 w (φ_inv z₀) := by
              rw [hfy]; exact hw_cd.contMDiffAt (hU.mem_nhds hxU)
            exact ((contDiffAt_comp_coordFromEuc hn hz₀_mem hw_at).sub
              contDiffAt_const).add contDiffAt_const
          have hwx : w x = w x₀ := hxA.2
          have hv_nonneg : 0 ≤ v z₀ := by simp only [v, hfy, hwx, sub_self, zero_add]; norm_num
          have hv_max : IsLocalMax v z₀ := by
            filter_upwards [hU_euc_nhds] with z hz
            simp only [v, hfy, hwx, sub_self, zero_add]
            have hle : w (φ_inv z) ≤ w x₀ := hx₀_max (subset_closure hz)
            linarith
          have hball_nhds : closedBall z₀ (r / 2) ∈ 𝓝 z₀ :=
            closedBall_mem_nhds z₀ (by positivity)
          have hv_sub : ∀ᶠ z in 𝓝 z₀,
              (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (0 : ℝ)) z * v z ≤
                ∑ i, ∑ j, chartDiffusionMatrix I P hn x z i j *
                    fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single i 1)
                      (EuclideanSpace.single j 1) +
                  fderiv ℝ v z (chartOperatorDrift I P hn x z) := by
            filter_upwards [hball_nhds] with z hz
            rw [zero_mul]
            have hz_tgt : z ∈ coordTarget I hn x := hcb_sub_tgt hz
            have hz_U : φ_inv z ∈ U := hcb_sub_U hz
            have heq_apply := apply_eq_neg_nondivergence_coordFromEuc P hn x hz_tgt
              (hw_cd.contMDiffAt (hU.mem_nhds hz_U))
            have hv_eq_fun : v = fun y ↦ (w ∘ φ_inv) y + (1 - w x₀) := by
              funext y; dsimp [v]; ring
            have hfd1 : fderiv ℝ v z = fderiv ℝ (w ∘ φ_inv) z := by rw [hv_eq_fun, fderiv_add_const]
            have hfd2 : fderiv ℝ (fderiv ℝ v) z = fderiv ℝ (fderiv ℝ (w ∘ φ_inv)) z := by
              have hfun : fderiv ℝ v = fderiv ℝ (w ∘ φ_inv) := by
                funext y; rw [hv_eq_fun, fderiv_add_const]
              rw [hfun]
            rw [hfd1, hfd2]
            linarith [hw_sub (φ_inv z) hz_U]
          have hv_eq :=
            TauCeti.PDE.eventually_eq_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isLocalMax
              hv_cd hUE_data.1
              (Filter.eventually_of_mem hball_nhds fun z hz ξ ↦ (hUE_data.2.2 hz).1 ξ)
              (Filter.eventually_of_mem hball_nhds fun z hz ↦ htr_le z hz)
              (Filter.eventually_of_mem hball_nhds fun z hz ↦ hb_le z hz)
              (Filter.Eventually.of_forall fun _ ↦ le_rfl)
              (Filter.Eventually.of_forall fun _ ↦ le_rfl)
              hv_sub hv_nonneg hv_max
          have hφ_cont : ContinuousAt φ x :=
            (contMDiffOn_coordToEuc hn x).continuousOn.continuousAt
              ((chartAt H x).open_source.mem_nhds hx_src)
          filter_upwards [(chartAt H x).open_source.mem_nhds hx_src,
            hφ_cont.preimage_mem_nhds hv_eq, hU.mem_nhds hxU] with y hy_src hy_eq hyU
          refine ⟨subset_closure hyU, ?_⟩
          change v (φ y) = v z₀ at hy_eq
          simp only [v, φ_inv, φ, coordFromEuc_coordToEuc hn hy_src] at hy_eq
          rw [show coordFromEuc I hn x z₀ = x from hfy, hwx] at hy_eq
          change w y = w x₀
          linarith
        have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ hA_ne
        have hcl_univ : closure U = Set.univ :=
          Set.univ_subset_iff.mp (hA_univ ▸ fun _ h ↦ h.1)
        exact (not_compactSpace_iff.mpr inferInstance) (isCompact_univ_iff.mp (hcl_univ ▸ hK))
    · rw [Set.not_nonempty_iff_eq_empty] at hUne
      subst hUne
      exact fun _ hx ↦ hx.elim

/-- Any `C²` function `u : M → ℝ` satisfying `0 ≤ P u` everywhere on a connected noncompact
boundaryless smooth Riemannian manifold is `P`-superharmonic. -/
theorem isSuperharmonicOp_of_contMDiff_apply_nonneg
    [I.Boundaryless] [IsManifold I ∞ M] [ConnectedSpace M] [NoncompactSpace M]
    {P : SecondOrderEllipticOp I M} (hP : IsLocallyHolderEllipticOp I P)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hsup : ∀ x, 0 ≤ P.apply I u x) :
    IsSuperharmonicOp I P u := by
  refine ⟨hu.continuous, fun U hU hK h hh_cont hh_cd hh_eq hh_bd x hx ↦ ?_⟩
  have hle : ∀ y ∈ U, (h - u) y ≤ 0 := apply_nonpos_comparison_on_precompact hP hU hK
    (hh_cont.sub hu.continuous.continuousOn) (hh_cd.sub hu.contMDiffOn)
    (fun y hy ↦ by
      have h1 : P.apply I (h - u) y = P.apply I h y - P.apply I u y :=
        P.apply_sub (hh_cd.contMDiffAt (hU.mem_nhds hy)) hu.contMDiffAt
      rw [h1, hh_eq y hy, zero_sub]
      exact neg_nonpos.mpr (hsup y))
    (fun y hy ↦ by change h y - u y ≤ 0; linarith [hh_bd y hy])
  have hx' := hle x hx
  change h x - u x ≤ 0 at hx'
  linarith

/-- Every constant function is `P`-superharmonic on a connected noncompact boundaryless smooth
Riemannian manifold. -/
theorem isSuperharmonicOp_const
    [I.Boundaryless] [IsManifold I ∞ M] [ConnectedSpace M] [NoncompactSpace M]
    {P : SecondOrderEllipticOp I M} (hP : IsLocallyHolderEllipticOp I P) (c : ℝ) :
    IsSuperharmonicOp I P (fun _ : M ↦ c) :=
  isSuperharmonicOp_of_contMDiff_apply_nonneg hP contMDiff_const fun x ↦ by
    rw [P.apply_const]

/-- The constant function `1` is `P`-superharmonic on a connected noncompact boundaryless smooth
Riemannian manifold. -/
theorem isSuperharmonicOp_const_one
    [I.Boundaryless] [IsManifold I ∞ M] [ConnectedSpace M] [NoncompactSpace M]
    {P : SecondOrderEllipticOp I M} (hP : IsLocallyHolderEllipticOp I P) :
    IsSuperharmonicOp I P (fun _ : M ↦ (1 : ℝ)) :=
  isSuperharmonicOp_const hP 1

end Superharmonic

section StrongMinPrinciple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

private lemma holderOnWith_comp_lipschitzOnWith_lower {X E' F : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup E'] [NormedAddCommGroup F]
    {g : E' → F} {w : X → E'} {z₀ : X} {r₀ r₁ : ℝ} {Kw C αexp α : ℝ≥0}
    (hα_pos : 0 < α) (hα : α ≤ αexp)
    (hw_lip : LipschitzOnWith Kw w (closedBall z₀ r₀))
    (hmaps : ∀ z ∈ closedBall z₀ r₀, w z ∈ closedBall (w z₀) r₁)
    (hg : HolderOnWith C αexp g (closedBall (w z₀) r₁)) :
    ∃ C' : ℝ≥0, HolderOnWith C' α (fun z ↦ g (w z)) (closedBall z₀ r₀) := by
  let D : ℝ≥0 := ⟨max 1 (2 * r₀), by positivity⟩
  refine ⟨C * Kw ^ (αexp : ℝ) * D ^ ((αexp : ℝ) - (α : ℝ)), fun x hx y hy ↦ ?_⟩
  have hxy_le : nndist x y ≤ D := by
    have h1 : dist x y ≤ dist x z₀ + dist z₀ y := dist_triangle x z₀ y
    have h2 : dist x z₀ ≤ r₀ := mem_closedBall.mp hx
    have h3 : dist z₀ y ≤ r₀ := by rw [dist_comm]; exact mem_closedBall.mp hy
    change dist x y ≤ (D : ℝ)
    exact (h1.trans (by linarith)).trans (le_max_right 1 (2 * r₀))
  have hg_ed := hg (w x) (hmaps x hx) (w y) (hmaps y hy)
  have hpow1 : edist (w x) (w y) ^ (αexp : ℝ) ≤ (Kw * edist x y) ^ (αexp : ℝ) :=
    ENNReal.rpow_le_rpow (hw_lip hx hy) (NNReal.coe_nonneg αexp)
  have hpow_mul : (Kw * edist x y) ^ (αexp : ℝ) =
      (Kw : ℝ≥0∞) ^ (αexp : ℝ) * edist x y ^ (αexp : ℝ) :=
    ENNReal.mul_rpow_of_nonneg _ _ (NNReal.coe_nonneg αexp)
  have hsub_nn : (0 : ℝ) ≤ (αexp : ℝ) - (α : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hα)
  have hed_le_D : edist x y ≤ D := by rw [edist_nndist]; exact ENNReal.coe_le_coe.mpr hxy_le
  have hαexp_pos : (0 : ℝ) < αexp := (NNReal.coe_pos.mpr hα_pos).trans_le (NNReal.coe_le_coe.mpr hα)
  have hpow2 : edist x y ^ (αexp : ℝ) ≤
      (D : ℝ≥0∞) ^ ((αexp : ℝ) - (α : ℝ)) * edist x y ^ (α : ℝ) := by
    by_cases hxy0 : edist x y = 0
    · rw [hxy0, ENNReal.zero_rpow_of_pos hαexp_pos]; exact bot_le
    · have hadd : (αexp : ℝ) = ((αexp : ℝ) - (α : ℝ)) + (α : ℝ) := by ring
      conv_lhs => rw [hadd, ENNReal.rpow_add _ _ hxy0 (edist_ne_top x y)]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow hed_le_D hsub_nn) _
  calc edist (g (w x)) (g (w y))
      ≤ C * edist (w x) (w y) ^ (αexp : ℝ) := hg_ed
    _ ≤ C * ((Kw : ℝ≥0∞) ^ (αexp : ℝ) * edist x y ^ (αexp : ℝ)) := by
        gcongr; exact hpow_mul ▸ hpow1
    _ ≤ C * ((Kw : ℝ≥0∞) ^ (αexp : ℝ) *
          ((D : ℝ≥0∞) ^ ((αexp : ℝ) - (α : ℝ)) * edist x y ^ (α : ℝ))) := by gcongr
    _ = ↑(C * Kw ^ (αexp : ℝ) * D ^ ((αexp : ℝ) - (α : ℝ))) * edist x y ^ (α : ℝ) := by
        simp only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (NNReal.coe_nonneg _),
          ENNReal.coe_rpow_of_nonneg _ hsub_nn]
        ring

private lemma lipschitzOnWith_of_contDiffOn_closedBall {ι : Type*} [Fintype ι] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : EuclideanSpace ℝ ι → G} {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {z₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r) (hsub : closedBall z₀ r ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (closedBall z₀ r) := by
  have hdiff_on : ∀ z ∈ closedBall z₀ r, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsub hz))
  have hfd_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ f z‖₊) (closedBall z₀ r) :=
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub).nnNorm
  obtain ⟨z_m, -, hz_m⟩ :=
    (isCompact_closedBall z₀ r).exists_isMaxOn ⟨z₀, mem_closedBall_self hr.le⟩ hfd_cont
  exact ⟨‖fderiv ℝ f z_m‖₊, (convex_closedBall z₀ r).lipschitzOnWith_of_nnNorm_fderiv_le
    hdiff_on fun z hz ↦ hz_m hz⟩

private lemma holderOnWith_of_contDiffOn_closedBall {ι : Type*} [Fintype ι] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : EuclideanSpace ℝ ι → G} {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {z₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r) (hsub : closedBall z₀ r ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) {α : ℝ≥0} (hα_pos : 0 < α) (hα : α ≤ 1) :
    ∃ K : ℝ≥0, HolderOnWith K α f (closedBall z₀ r) := by
  obtain ⟨M, hLip⟩ := lipschitzOnWith_of_contDiffOn_closedBall hU hr hsub hf
  exact holderOnWith_comp_lipschitzOnWith_lower (w := id) hα_pos hα
    LipschitzWith.id.lipschitzOnWith (fun _ hz ↦ hz) hLip.holderOnWith

private lemma norm_le_of_continuousOn_closedBall {ι : Type*} [Fintype ι] {G : Type*}
    [NormedAddCommGroup G] {f : EuclideanSpace ℝ ι → G} {z₀ : EuclideanSpace ℝ ι} {r : ℝ}
    (hr : 0 ≤ r) (hf : ContinuousOn f (closedBall z₀ r)) :
    ∃ M : ℝ≥0, ∀ z ∈ closedBall z₀ r, ‖f z‖ ≤ M := by
  obtain ⟨zm, -, hzm⟩ := (isCompact_closedBall z₀ r).exists_isMaxOn
    ⟨z₀, mem_closedBall_self hr⟩ hf.norm
  exact ⟨⟨max 0 ‖f zm‖, le_max_left _ _⟩, fun z hz ↦ (hzm hz).trans (le_max_right _ _)⟩

private lemma holderOnWith_finsetSum {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {ι : Type*} (s : Finset ι) {α : ℝ≥0}
    {f : ι → X → Y} {C : ι → ℝ≥0} {t : Set X}
    (hf : ∀ i ∈ s, HolderOnWith (C i) α (f i) t) :
    HolderOnWith (∑ i ∈ s, C i) α (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x _ y _; simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine fun x hx y hy ↦ (hadd x hx y hy).trans_eq' ?_
    simp [Finset.sum_insert has]

private lemma holderOnWith_neg {X Y : Type*} [PseudoEMetricSpace X]
    [SeminormedAddCommGroup Y] {C α : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C α f s) :
    HolderOnWith C α (fun x ↦ -(f x)) s := fun x hx y hy ↦ by
  simpa only [edist_neg_neg] using hf x hx y hy

omit [T2Space M] in
private lemma exists_chart_nondivergence_holder_on_ball {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {P : SecondOrderEllipticOp I M} (hP : IsLocallyHolderEllipticOp I P) (y : M) :
    ∃ r > 0, closedBall (coordToEuc I hdim y y) r ⊆ coordTarget I hdim y ∧
      ∃ (lam Lam : ℝ) (α : ℝ≥0) (M_coeff : ℝ), 0 < α ∧ α < 1 ∧ 0 ≤ M_coeff ∧
        UniformlyEllipticOn (ball (coordToEuc I hdim y y) r) (chartDiffusionMatrix I P hdim y)
          lam Lam ∧
        (∀ i j, (∀ z ∈ ball (coordToEuc I hdim y y) r,
            |chartDiffusionMatrix I P hdim y z i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun z ↦ chartDiffusionMatrix I P hdim y z i j)
            (ball (coordToEuc I hdim y y) r)) ∧
        ((∀ z ∈ ball (coordToEuc I hdim y y) r,
            ‖chartOperatorDrift I P hdim y z‖ ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (chartOperatorDrift I P hdim y)
            (ball (coordToEuc I hdim y y) r)) := by
  have hPE : IsEllipticOp I P := (isLocallyHolderEllipticOp_iff P).mp hP |>.1
  have hHolder := (isLocallyHolderEllipticOp_iff P).mp hP |>.2
  have hy_src : y ∈ (chartAt H y).source := mem_chart_source H y
  obtain ⟨r₁, hr₁_pos, hr₁_sub, H₁, αexp, hαexp_pos, hαexp_le, hdiff₁, hdrift₁⟩ :=
    hHolder y (extChartAt I y y) (mem_extChartAt_target y)
  let α : ℝ≥0 := min αexp (1 / 2)
  have hα_pos : 0 < α := lt_min hαexp_pos (by norm_num)
  have hα_le : α ≤ αexp := min_le_left _ _
  have hα_lt1 : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let z₀ : EuclideanSpace ℝ (Fin (n + 1)) := coordToEuc I hdim y y
  let w : EuclideanSpace ℝ (Fin (n + 1)) → E := fun z ↦ extChartAt I y (coordFromEuc I hdim y z)
  have hw_z₀ : w z₀ = extChartAt I y y := by
    simp only [w, z₀, coordFromEuc_coordToEuc hdim hy_src]
  have hw_cd : ContDiffOn ℝ 1 w (coordTarget I hdim y) := by
    have hcomp := (contMDiffOn_extChartAt (I := I)).comp (contMDiffOn_coordFromEuc hdim y)
      fun _ hz ↦ coordFromEuc_mem_chart_source hdim hz
    exact contMDiffOn_iff_contDiffOn.mp (hcomp.of_le (by simp))
  have hz₀_mem : z₀ ∈ coordTarget I hdim y := coordToEuc_mem_coordTarget hdim hy_src
  have hw_cont : ContinuousAt w z₀ :=
    hw_cd.continuousOn.continuousAt ((isOpen_coordTarget hdim y).mem_nhds hz₀_mem)
  obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (hw_cont.preimage_mem_nhds (ball_mem_nhds _ hr₁_pos))
    ((isOpen_coordTarget hdim y).mem_nhds hz₀_mem))
  let r : ℝ := r' / 2
  have hr_pos : 0 < r := half_pos hr'_pos
  have hcb_sub_ball : closedBall z₀ r ⊆ ball z₀ r' := closedBall_subset_ball (half_lt_self hr'_pos)
  have hr_sub : closedBall z₀ r ⊆ coordTarget I hdim y :=
    hcb_sub_ball.trans (hr'_sub.trans Set.inter_subset_right)
  have hw_maps : ∀ z ∈ closedBall z₀ r, w z ∈ closedBall (w z₀) r₁ := fun z hz ↦
    ball_subset_closedBall (hr'_sub (hcb_sub_ball hz)).1
  obtain ⟨Kw, hw_lip⟩ :=
    lipschitzOnWith_of_contDiffOn_closedBall (isOpen_coordTarget hdim y) hr_pos hr_sub hw_cd
  obtain ⟨Cd, hCd_hol⟩ :=
    holderOnWith_comp_lipschitzOnWith_lower hα_pos hα_le hw_lip hw_maps (hw_z₀ ▸ hdiff₁)
  obtain ⟨Cb, hCb_hol⟩ :=
    holderOnWith_comp_lipschitzOnWith_lower hα_pos hα_le hw_lip hw_maps (hw_z₀ ▸ hdrift₁)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := 2) (by simp)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((2 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let e := trivializationAt E (TangentSpace I) y
  let b := Module.finBasis ℝ E
  let σ := (finCongr hdim).symm
  let dualCoord : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → E := fun j z ↦
    ∑ k, chartInvGramMatrix (I := I) y (coordFromEuc I hdim y z) (σ j) k • b k
  have hdual_cd : ∀ j, ContDiffOn ℝ 1 (dualCoord j) (coordTarget I hdim y) := fun j ↦ by
    refine ContDiffOn.sum fun k _ ↦ ContDiffOn.smul ?_ contDiffOn_const
    have hg : ContMDiffOn I 𝓘(ℝ, ℝ) 1
        (fun x ↦ chartInvGramMatrix (I := I) y x (σ j) k) (chartAt H y).source := by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        contMDiffOn_chartInvGramMatrix_entry (I := I) (n := 1) y (σ j) k
    have hcomp := hg.comp ((contMDiffOn_coordFromEuc hdim y).of_le (by simp)) fun _ hz ↦
      coordFromEuc_mem_chart_source hdim hz
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  choose Kdual hKdual using fun j ↦
    holderOnWith_of_contDiffOn_closedBall (isOpen_coordTarget hdim y) hr_pos hr_sub (hdual_cd j)
      hα_pos hα_lt1.le
  obtain ⟨Md, hMd⟩ := norm_le_of_continuousOn_closedBall hr_pos.le
    ((hP.continuousOn_chartTrivDiffusion y).comp (hw_cd.continuousOn.mono hr_sub) fun z hz ↦
      hr₁_sub (hw_z₀ ▸ hw_maps z hz))
  choose Mdual hMdual using fun j ↦
    norm_le_of_continuousOn_closedBall hr_pos.le ((hdual_cd j).continuousOn.mono hr_sub)
  let B_app : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := (ContinuousLinearMap.apply ℝ E).flip
  have hmat_hol : ∀ i j, ∃ Ka : ℝ≥0,
      HolderOnWith Ka α (fun z ↦ chartDiffusionMatrix I P hdim y z i j) (closedBall z₀ r) := by
    intro i j
    have hclm := B_app.holderOnWith_comp₂ hCd_hol (hKdual j) hMd (hMdual j)
    let φi : E →L[ℝ] ℝ := (b.coord (σ i)).toContinuousLinearMap
    have hφi := φi.lipschitzWith.holderWith.comp_holderOnWith hclm
    rw [one_mul] at hφi
    refine ⟨‖φi‖₊ * (‖B_app‖₊ * (Md * Kdual j + Mdual j * Cd)) ^ (1 : ℝ), fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    have heq : ∀ z ∈ closedBall z₀ r,
        chartDiffusionMatrix I P hdim y z i j =
          φi (B_app (chartTrivDiffusion I P y (w z)) (dualCoord j z)) := by
      intro z hz
      have hy_z : coordFromEuc I hdim y z ∈ (chartAt H y).source :=
        coordFromEuc_mem_chart_source hdim (hr_sub hz)
      have hy_base : coordFromEuc I hdim y z ∈ e.baseSet := by
        simpa only [e, TangentBundle.trivializationAt_baseSet] using hy_z
      have hdual_eq : dualCoord j z =
          e.continuousLinearMapAt ℝ (coordFromEuc I hdim y z)
            (chartDualFrame (I := I) y (σ j) (coordFromEuc I hdim y z)) := by
        dsimp only [dualCoord]
        rw [chartDualFrame_apply, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, chartLocalFrame_def, continuousLinearMapAt_localFrame b hy_base]
      change chartDiffusionMatrix I P hdim y z i j =
        b.repr (chartTrivDiffusion I P y (w z) (dualCoord j z)) (σ i)
      dsimp only [w]
      rw [hdual_eq, chartTrivDiffusion_def,
        (extChartAt I y).left_inv (by simpa only [extChartAt_source] using hy_z),
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        e.symmL_continuousLinearMapAt hy_base, chartDiffusionMatrix_def, Matrix.of_apply,
        SecondOrderEllipticOp.diffusionInner_def, real_inner_comm]
      set yz := coordFromEuc I hdim y z
      set X : TangentSpace I yz := P.diffusion yz (chartDualFrame (I := I) y (σ j) yz)
      have hcoeff : e.localFrameCoeff I b (σ i) yz X =
          inner ℝ (chartDualFrame (I := I) y (σ i) yz) X := by
        conv_lhs => rw [← (sum_inner_chartDualFrame_smul (I := I) y hy_z X).1, map_sum]
        have hterm : ∀ k, e.localFrameCoeff I b (σ i) yz
            (inner ℝ (chartDualFrame (I := I) y k yz) X • chartLocalFrame (I := I) y k yz) =
            if σ i = k then inner ℝ (chartDualFrame (I := I) y k yz) X else 0 := fun k ↦ by
          rw [map_smul, chartLocalFrame_def, localFrameCoeff_localFrame b hy_base]
          by_cases hkj : σ i = k <;> simp [hkj]
        simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← hcoeff]
      conv_lhs => rw [b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hy_base X, map_sum]
      have hterm2 : ∀ k, e.localFrameCoeff I b (σ i) yz
          (b.repr (e.continuousLinearMapAt ℝ yz X) k • e.localFrame b k yz) =
          if σ i = k then b.repr (e.continuousLinearMapAt ℝ yz X) k else 0 := fun k ↦ by
        rw [map_smul, localFrameCoeff_localFrame b hy_base]
        by_cases h : σ i = k <;> simp [h]
      simp only [hterm2, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rfl
    change edist (chartDiffusionMatrix I P hdim y z₁ i j)
        (chartDiffusionMatrix I P hdim y z₂ i j) ≤ _
    rw [heq z₁ hz₁, heq z₂ hz₂]
    exact hφi z₁ hz₁ z₂ hz₂
  choose Ka hKa using hmat_hol
  let covCoord : Fin (n + 1) → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → E := fun i j z ↦
    e.continuousLinearMapAt ℝ (coordFromEuc I hdim y z)
      (leviCivitaConnection I M (chartLocalFrame (I := I) y (σ j)) (coordFromEuc I hdim y z)
        (chartLocalFrame (I := I) y (σ i) (coordFromEuc I hdim y z)))
  have hcov_cd : ∀ i j, ContDiffOn ℝ 1 (covCoord i j) (coordTarget I hdim y) := fun i j ↦ by
    have hsec := (contMDiffOn_leviCivitaConnection (I := I) (n := 1) (m := ∞) (k := 2)
      (chartAt H y).open_source (by simp) le_rfl (by
        simpa only [one_add_one_eq_two, TangentBundle.trivializationAt_baseSet] using
          contMDiffOn_chartLocalFrame (I := I) (n := 2) y (σ j))).clm_bundle_apply (by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        contMDiffOn_chartLocalFrame (I := I) (n := 1) y (σ i))
    have hcoord := ((e.contMDiffOn_iff (fun w hw ↦ by
      rw [e.mem_source]; simpa only [e, TangentBundle.trivializationAt_baseSet] using hw)).1 hsec).2
    have hcomp := hcoord.comp ((contMDiffOn_coordFromEuc hdim y).of_le (by simp)) fun _ hz ↦
      coordFromEuc_mem_chart_source hdim hz
    refine (contMDiffOn_iff_contDiffOn.mp hcomp).congr fun z hz ↦ ?_
    dsimp only [covCoord]
    exact e.continuousLinearMapAt_apply_of_mem ℝ (by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using
        coordFromEuc_mem_chart_source hdim hz) _
  choose Kcov hKcov using fun i j ↦
    holderOnWith_of_contDiffOn_closedBall (isOpen_coordTarget hdim y) hr_pos hr_sub (hcov_cd i j)
      hα_pos hα_lt1.le
  choose Mmat hMmat using fun i j ↦
    norm_le_of_continuousOn_closedBall hr_pos.le
      ((continuousOn_chartDiffusionMatrix_entry hdim y
        (hP.continuousOn_chartTrivDiffusion y) i j).mono hr_sub)
  choose Mcov hMcov using fun i j ↦
    norm_le_of_continuousOn_closedBall hr_pos.le ((hcov_cd i j).continuousOn.mono hr_sub)
  let B_smul : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have hdrift_hol : ∃ Kb : ℝ≥0,
      HolderOnWith Kb α (chartOperatorDrift I P hdim y) (closedBall z₀ r) := by
    have hsum_out := holderOnWith_finsetSum Finset.univ fun i _ ↦
      holderOnWith_finsetSum Finset.univ fun j _ ↦
        B_smul.holderOnWith_comp₂ (hKa i j) (hKcov i j) (hMmat i j) (hMcov i j)
    let Ceq : E →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      (coordModelEquiv hdim).toContinuousLinearMap
    have hcomp :=
      Ceq.lipschitzWith.holderWith.comp_holderOnWith (holderOnWith_neg (hCb_hol.add hsum_out))
    rw [one_mul] at hcomp
    refine ⟨‖Ceq‖₊ * (Cb + ∑ i, ∑ j, ‖B_smul‖₊ * (Mmat i j * Kcov i j + Mcov i j * Ka i j)) ^
        (1 : ℝ), fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    have heq : ∀ z ∈ closedBall z₀ r, chartOperatorDrift I P hdim y z =
        Ceq (-(chartTrivDrift I P y (w z) +
          ∑ i, ∑ j, chartDiffusionMatrix I P hdim y z i j • covCoord i j z)) := fun z hz ↦ by
      have hy_z : coordFromEuc I hdim y z ∈ (chartAt H y).source :=
        coordFromEuc_mem_chart_source hdim (hr_sub hz)
      dsimp only [w, covCoord]
      rw [chartOperatorDrift_def, chartTrivDrift_def,
        (extChartAt I y).left_inv (by simpa only [extChartAt_source] using hy_z)]
      dsimp only [Ceq, ContinuousLinearEquiv.coe_coe, e, σ]
      simp only [map_neg, map_add, map_sum, map_smul]
    change edist (chartOperatorDrift I P hdim y z₁) (chartOperatorDrift I P hdim y z₂) ≤ _
    rw [heq z₁ hz₁, heq z₂ hz₂]
    exact hcomp z₁ hz₁ z₂ hz₂
  obtain ⟨Kb, hKb⟩ := hdrift_hol
  obtain ⟨Mb, hMb⟩ := norm_le_of_continuousOn_closedBall hr_pos.le
    ((continuousOn_chartOperatorDrift hdim y (hP.continuousOn_chartTrivDiffusion y)
      (hP.continuousOn_chartTrivDrift y)).mono hr_sub)
  obtain ⟨lam, Lam, _, _, hUE, _, _⟩ :=
    exists_chart_nondivergence_bounds_on_compact hdim hPE y
      (hP.continuousOn_chartTrivDiffusion y) (hP.continuousOn_chartTrivDrift y)
      (isCompact_closedBall z₀ r) hr_sub
  have hUE_data := (TauCeti.PDE.uniformlyEllipticOn_iff).mp hUE
  let Mnn : ℝ≥0 := max (max Kb Mb)
    (Finset.univ.sup fun p : Fin (n + 1) × Fin (n + 1) ↦ max (Ka p.1 p.2) (Mmat p.1 p.2))
  refine ⟨r, hr_pos, hr_sub, lam, Lam, α, (Mnn : ℝ), hα_pos, hα_lt1, Mnn.coe_nonneg,
    (TauCeti.PDE.uniformlyEllipticOn_iff).mpr ⟨hUE_data.1, hUE_data.2.1,
      fun _ hz ↦ hUE_data.2.2 (ball_subset_closedBall hz)⟩,
    fun i j ↦ ⟨fun z hz ↦ ?_, ?_⟩, ⟨fun z hz ↦ ?_, ?_⟩⟩
  · have h1 : |chartDiffusionMatrix I P hdim y z i j| ≤ Mmat i j := by
      simpa only [Real.norm_eq_abs] using hMmat i j z (ball_subset_closedBall hz)
    have h2 : Mmat i j ≤ Mnn := (le_max_right _ _).trans
      ((Finset.le_sup (f := fun p : Fin (n + 1) × Fin (n + 1) ↦ max (Ka p.1 p.2) (Mmat p.1 p.2))
        (Finset.mem_univ (i, j))).trans (le_max_right _ _))
    exact h1.trans (NNReal.coe_le_coe.mpr h2)
  · have hle : Ka i j ≤ (Mnn : ℝ).toNNReal := by
      have h1 : Ka i j ≤ Mnn := (le_max_left _ _).trans
        ((Finset.le_sup (f := fun p : Fin (n + 1) × Fin (n + 1) ↦ max (Ka p.1 p.2) (Mmat p.1 p.2))
          (Finset.mem_univ (i, j))).trans (le_max_right _ _))
      simpa only [Real.toNNReal_coe] using h1
    exact ((hKa i j).mono ball_subset_closedBall).mono_const hle
  · have h1 : ‖chartOperatorDrift I P hdim y z‖ ≤ Mb := hMb z (ball_subset_closedBall hz)
    have h2 : Mb ≤ Mnn := (le_max_right _ _).trans (le_max_left _ _)
    exact h1.trans (NNReal.coe_le_coe.mpr h2)
  · have hle : Kb ≤ (Mnn : ℝ).toNNReal := by
      simpa only [Real.toNNReal_coe] using (le_max_left _ _).trans (le_max_left _ _)
    exact (hKb.mono ball_subset_closedBall).mono_const hle

/-- **Strong minimum principle for continuous `P`-superharmonic functions.**
On a connected Hausdorff smooth boundaryless Riemannian manifold `(M, g)` with `C²` metric and
locally Hölder elliptic operator `P`, any nontrivial nonnegative `P`-superharmonic function is
strictly positive everywhere on `M`. -/
theorem IsSuperharmonicOp.pos_of_exists_pos [ConnectedSpace M]
    {P : SecondOrderEllipticOp I M} (hP : IsLocallyHolderEllipticOp I P)
    {u : M → ℝ}
    (hu : let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := 2) (by simp)
      IsSuperharmonicOp I P u)
    (hnn : ∀ x, 0 ≤ u x) (hne : ∃ x₀, 0 < u x₀) :
    ∀ x, 0 < u x := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := 2) (by simp)
  by_cases hdim0 : Module.finrank ℝ E = 0
  · have : CompactSpace M := compactSpace_of_connected_of_finrank_zero (I := I) (M := M) hdim0
    have : DiscreteTopology M := discreteTopology_of_finrank_zero (I := I) (M := M) hdim0
    obtain ⟨x₀, hx₀⟩ := hne
    intro x
    have hcl : IsClopen ({x₀} : Set M) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    have hx : x ∈ ({x₀} : Set M) := (hcl.eq_univ (Set.singleton_nonempty x₀)) ▸ Set.mem_univ x
    rwa [Set.mem_singleton_iff.mp hx]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdim0
    set S : Set M := {x | 0 < u x}
    have hS_open : IsOpen S := isOpen_lt continuous_const hu.continuous
    have hS_ne : S.Nonempty := hne
    suffices hS_closed : IsClosed S by
      have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
      intro x
      change x ∈ S
      rw [hS_univ]
      exact Set.mem_univ x
    rw [← closure_subset_iff_isClosed]
    intro y hy_cl
    by_contra hy_nS
    have hy0 : u y = 0 := le_antisymm (le_of_not_gt hy_nS) (hnn y)
    obtain ⟨r, hr_pos, hr_sub, lam, Lam, α, M_coeff, hα_pos, hα_lt1, hM_nn, hUE, ha_hol, hb_hol⟩ :=
      exists_chart_nondivergence_holder_on_ball hn hP y
    set φ := coordToEuc I hn y
    set φ_inv := coordFromEuc I hn y
    set z₀ := φ y
    have hy_src : y ∈ (chartAt H y).source := mem_chart_source H y
    have hz₀_mem : z₀ ∈ coordTarget I hn y := coordToEuc_mem_coordTarget hn hy_src
    have hinv_cont : ContinuousOn φ_inv (coordTarget I hn y) :=
      (contMDiffOn_coordFromEuc hn y).continuousOn
    have hφ_cont : ContinuousOn φ (chartAt H y).source :=
      (contMDiffOn_coordToEuc hn y).continuousOn
    have h_img_eq : ∀ s : Set (EuclideanSpace ℝ (Fin (n + 1))), s ⊆ coordTarget I hn y →
        φ_inv '' s = (chartAt H y).source ∩ φ ⁻¹' s := fun s hs ↦ by
      ext w
      constructor
      · rintro ⟨z, hzs, rfl⟩
        exact ⟨coordFromEuc_mem_chart_source hn (hs hzs),
          by simpa only [Set.mem_preimage, φ, φ_inv, coordToEuc_coordFromEuc hn (hs hzs)] using hzs⟩
      · rintro ⟨hw_src, hw_pre⟩
        exact ⟨φ w, hw_pre, coordFromEuc_coordToEuc hn hw_src⟩
    have h_isOpen_img : ∀ s : Set (EuclideanSpace ℝ (Fin (n + 1))),
        IsOpen s → s ⊆ coordTarget I hn y → IsOpen (φ_inv '' s) := fun s hs_open hs_sub ↦ by
      rw [h_img_eq s hs_sub, isOpen_iff_mem_nhds]
      intro w ⟨hw_src, hw_pre⟩
      exact Filter.inter_mem ((chartAt H y).open_source.mem_nhds hw_src)
        ((hφ_cont.continuousAt ((chartAt H y).open_source.mem_nhds hw_src)).preimage_mem_nhds
          (hs_open.mem_nhds hw_pre))
    have hU_nbhd : φ_inv '' ball z₀ r ∈ 𝓝 y :=
      (h_isOpen_img (ball z₀ r) isOpen_ball (ball_subset_closedBall.trans hr_sub)).mem_nhds
        ⟨z₀, mem_ball_self hr_pos, coordFromEuc_coordToEuc hn hy_src⟩
    obtain ⟨x₁, hx₁_mem, hx₁_S⟩ := mem_closure_iff_nhds.mp hy_cl (φ_inv '' ball z₀ r) hU_nbhd
    obtain ⟨z₁, hz₁_ball, rfl⟩ := hx₁_mem
    have hz₁_ne : z₁ ≠ z₀ := by
      rintro rfl
      have hfy : φ_inv z₀ = y := coordFromEuc_coordToEuc hn hy_src
      rw [hfy] at hx₁_S
      exact hy_nS hx₁_S
    set r' : ℝ := dist z₁ z₀
    have hr'_pos : 0 < r' := dist_pos.mpr hz₁_ne
    have hr'_lt : r' < r := mem_ball.mp hz₁_ball
    have hr'_cb_sub : closedBall z₀ r' ⊆ ball z₀ r := closedBall_subset_ball hr'_lt
    have hr'_sub_tgt : closedBall z₀ r' ⊆ coordTarget I hn y :=
      hr'_cb_sub.trans (ball_subset_closedBall.trans hr_sub)
    have h_u_cont : ContinuousAt (u ∘ φ_inv) z₁ :=
      hu.continuous.continuousAt.comp
        (hinv_cont.continuousAt ((isOpen_coordTarget hn y).mem_nhds
          (hr'_sub_tgt (mem_closedBall.mpr le_rfl))))
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp h_u_cont
      (u (φ_inv z₁) / 2) (half_pos hx₁_S)
    let bBump : ContDiffBump z₁ := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
    let ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ (u (φ_inv z₁) / 2) * bBump z
    have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_const.mul bBump.contDiff
    have hKne : (closedBall z₀ r').Nonempty := ⟨z₀, mem_closedBall_self hr'_pos.le⟩
    have hcb_comp : IsCompact (closedBall z₀ r') := isCompact_closedBall z₀ r'
    obtain ⟨zm₀, -, hzm₀⟩ := hcb_comp.exists_isMaxOn hKne hψ_cd.continuous.abs.continuousOn
    obtain ⟨zm₁, -, hzm₁⟩ := hcb_comp.exists_isMaxOn hKne
      ((hψ_cd.continuous_fderiv (by simp)).norm.continuousOn)
    obtain ⟨zm₂, -, hzm₂⟩ := hcb_comp.exists_isMaxOn hKne
      ((hψ_cd.continuous_iteratedFDeriv (by simp)).norm.continuousOn)
    have hiter_cd1 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 ψ) Set.univ :=
      (hψ_cd.iteratedFDeriv_right (by simp)).contDiffOn
    obtain ⟨Kψ, hKψ⟩ := holderOnWith_of_contDiffOn_closedBall isOpen_univ hr'_pos
      (Set.subset_univ _) hiter_cd1 hα_pos hα_lt1.le
    let Mψ : ℝ := max (max (max |ψ zm₀| ‖fderiv ℝ ψ zm₁‖) ‖iteratedFDeriv ℝ 2 ψ zm₂‖) (Kψ : ℝ)
    have hMψ_nn : 0 ≤ Mψ := (NNReal.coe_nonneg Kψ).trans (le_max_right _ _)
    have hΩ := TauCeti.PDE.isC2AlphaDomain_ball (Nat.succ_pos n) z₀ hr'_pos hα_lt1.le
    have hball_sub_r : ball z₀ r' ⊆ ball z₀ r := ball_subset_ball hr'_lt.le
    have hUE_data := (TauCeti.PDE.uniformlyEllipticOn_iff).mp hUE
    obtain ⟨v, hv_cont_cl, hv_cd, -, -, hv_pde, hv_bdy⟩ :=
      TauCeti.PDE.schauder_boundary_dirichlet_exists_aux (Nat.succ_pos n) hα_pos hα_lt1 hΩ
        (c := fun _ ↦ 0) (f := fun _ ↦ 0)
        ((TauCeti.PDE.uniformlyEllipticOn_iff).mpr ⟨hUE_data.1, hUE_data.2.1,
          fun _ hz ↦ hUE_data.2.2 (hball_sub_r hz)⟩)
        hM_nn le_rfl hMψ_nn
        (fun i j ↦ ⟨fun z hz ↦ (ha_hol i j).1 z (hball_sub_r hz),
          (ha_hol i j).2.mono hball_sub_r⟩)
        ⟨fun z hz ↦ hb_hol.1 z (hball_sub_r hz), hb_hol.2.mono hball_sub_r⟩
        ⟨fun _ _ ↦ by simpa only [abs_zero] using hM_nn,
          fun _ _ _ _ ↦ by simp⟩
        (fun _ _ ↦ le_rfl)
        ⟨fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
        hψ_cd.continuous.continuousOn
        (hψ_cd.of_le (by simp)).contDiffOn
        (fun z hz ↦
          ⟨(hzm₀ (ball_subset_closedBall hz)).trans
              ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
            (hzm₁ (ball_subset_closedBall hz)).trans
              ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
            (hzm₂ (ball_subset_closedBall hz)).trans
              ((le_max_right _ _).trans (le_max_left _ _))⟩)
        ((hKψ.mono ball_subset_closedBall).mono_const
          ((Real.le_toNNReal_iff_coe_le hMψ_nn).mpr (le_max_right _ _)))
    have hcl_ball : closure (ball z₀ r') = closedBall z₀ r' := closure_ball z₀ hr'_pos.ne'
    have hint_cb : interior (closedBall z₀ r') = ball z₀ r' := interior_closedBall z₀ hr'_pos.ne'
    have hfr_cb : frontier (closedBall z₀ r') = sphere z₀ r' := frontier_closedBall z₀ hr'_pos.ne'
    have hfr_ball : frontier (ball z₀ r') = sphere z₀ r' := frontier_ball z₀ hr'_pos.ne'
    have hv_cont_cb : ContinuousOn v (closedBall z₀ r') := hcl_ball ▸ hv_cont_cl
    have hψ_bdy_bounds : ∀ z ∈ sphere z₀ r', 0 ≤ ψ z ∧ ψ z ≤ u (φ_inv z) := fun z hz ↦ by
      refine ⟨mul_nonneg (half_pos hx₁_S).le bBump.nonneg, ?_⟩
      by_cases hzd : dist z z₁ < δ
      · have hdist : dist (u (φ_inv z)) (u (φ_inv z₁)) < u (φ_inv z₁) / 2 := hδ_ball hzd
        rw [Real.dist_eq, abs_lt] at hdist
        have h1 : ψ z ≤ u (φ_inv z₁) / 2 :=
          mul_le_of_le_one_right (half_pos hx₁_S).le bBump.le_one
        linarith
      · rw [not_lt] at hzd
        have hbout : bBump.rOut ≤ dist z z₁ := by dsimp [bBump]; linarith
        have hb0 : bBump z = 0 := bBump.zero_of_le_dist hbout
        simp only [ψ, hb0, mul_zero]
        exact hnn (φ_inv z)
    have hv_nonneg : ∀ z ∈ closedBall z₀ r', 0 ≤ v z := fun z hz ↦
      TauCeti.PDE.ge_of_sum_mul_fderiv_fderiv_add_fderiv_le_mul_ge_frontier
        hcb_comp hUE_data.1
        (fun w hw ξ ↦ (hUE_data.2.2 (hball_sub_r (hint_cb ▸ hw))).1 ξ)
        (fun w hw ↦ hb_hol.1 w (hball_sub_r (hint_cb ▸ hw)))
        (fun _ _ ↦ le_rfl) le_rfl hv_cont_cb
        (fun w hw ↦ hv_cd.contDiffAt (isOpen_ball.mem_nhds (hint_cb ▸ hw)))
        (fun w hw ↦ by
          have hw' : w ∈ ball z₀ r' := hint_cb ▸ hw
          have hpde := hv_pde w hw'
          simp only [TauCeti.PDE.nonDivergenceOp_apply, zero_mul, add_zero] at hpde
          linarith)
        (fun w hw ↦ by
          have hw_fr : w ∈ frontier (ball z₀ r') := hfr_ball.symm ▸ (hfr_cb ▸ hw)
          rw [hv_bdy w hw_fr]
          exact (hψ_bdy_bounds w (hfr_cb ▸ hw)).1)
        hz
    have hz₁_sph : z₁ ∈ sphere z₀ r' := mem_sphere.mpr rfl
    have hv_z₁_pos : 0 < v z₁ := by
      rw [hv_bdy z₁ (hfr_ball.symm ▸ hz₁_sph)]
      have hb1 : bBump z₁ = 1 := bBump.one_of_mem_closedBall (mem_closedBall_self (by positivity))
      simp only [ψ, hb1, mul_one]
      exact half_pos hx₁_S
    have hv_z₀_pos : 0 < v z₀ := by
      by_contra hv_le
      have hv0 : v z₀ = 0 := le_antisymm (le_of_not_gt hv_le)
        (hv_nonneg z₀ (mem_closedBall_self hr'_pos.le))
      have hconst := TauCeti.PDE.eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn
        isOpen_ball (mem_ball_self hr'_pos) (convex_ball z₀ r').isPreconnected
        (fun w hw ↦ (hv_cd.contDiffAt (isOpen_ball.mem_nhds hw)).neg)
        (fun w hw ↦ ⟨lam, hUE_data.1, Filter.eventually_of_mem (isOpen_ball.mem_nhds hw)
          fun z hz ξ ↦ (hUE_data.2.2 (hball_sub_r hz)).1 ξ⟩)
        (fun w hw ↦ by
          refine ⟨∑ _ : Fin (n + 1), M_coeff, Filter.eventually_map.mpr
            (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun z hz ↦ ?_)⟩
          change ∑ i, chartDiffusionMatrix I P hn y z i i ≤ ∑ _ : Fin (n + 1), M_coeff
          exact Finset.sum_le_sum fun i _ ↦
            (le_abs_self _).trans ((ha_hol i i).1 z (hball_sub_r hz)))
        (fun w hw ↦ ⟨M_coeff, Filter.eventually_map.mpr
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun z hz ↦
            hb_hol.1 z (hball_sub_r hz))⟩)
        (fun w hw ↦ by
          have hpde := hv_pde w hw
          simp only [TauCeti.PDE.nonDivergenceOp_apply, zero_mul, add_zero] at hpde
          have hfd1 : fderiv ℝ (-v) w = -fderiv ℝ v w := fderiv_neg
          have hfd2 : fderiv ℝ (fderiv ℝ (-v)) w = -fderiv ℝ (fderiv ℝ v) w := by
            have : fderiv ℝ (-v) = -fderiv ℝ v := funext fun _ ↦ fderiv_neg
            rw [this, fderiv_neg]
          change 0 ≤ ∑ i, ∑ j, chartDiffusionMatrix I P hn y w i j *
              fderiv ℝ (fderiv ℝ (-v)) w (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ (-v) w (chartOperatorDrift I P hn y w)
          rw [hfd1, hfd2]
          simp only [neg_apply, mul_neg, Finset.sum_neg_distrib]
          linarith)
        (fun w hw ↦ by
          change -v w ≤ -v z₀
          rw [hv0, neg_zero]
          exact neg_nonpos.mpr (hv_nonneg w (ball_subset_closedBall hw)))
      have hv_zero_ball : Set.EqOn v (Function.const _ (0 : ℝ)) (ball z₀ r') := fun w hw ↦ by
        have := hconst hw
        simp only [Function.const_apply, hv0, neg_zero, neg_eq_zero] at this
        exact this
      have hv_z₁_zero : v z₁ = 0 := by
        have hmem_cl : z₁ ∈ closure (ball z₀ r') := hcl_ball ▸ sphere_subset_closedBall hz₁_sph
        exact hv_zero_ball.of_subset_closure hv_cont_cl continuousOn_const
          subset_closure Subset.rfl hmem_cl
      linarith
    set U : Set M := φ_inv '' ball z₀ r'
    have hU_open : IsOpen U :=
      h_isOpen_img (ball z₀ r') isOpen_ball (ball_subset_closedBall.trans hr'_sub_tgt)
    have hU_cl_eq : closure U = φ_inv '' closedBall z₀ r' := by
      have himg_comp : IsCompact (φ_inv '' closedBall z₀ r') :=
        (isCompact_closedBall z₀ r').image_of_continuousOn (hinv_cont.mono hr'_sub_tgt)
      apply subset_antisymm
      · exact himg_comp.isClosed.closure_subset_iff.mpr (Set.image_mono ball_subset_closedBall)
      · rw [← hcl_ball]
        exact (hinv_cont.mono (hcl_ball ▸ hr'_sub_tgt)).image_closure
    have hU_comp : IsCompact (closure U) := by
      rw [hU_cl_eq]
      exact (isCompact_closedBall z₀ r').image_of_continuousOn (hinv_cont.mono hr'_sub_tgt)
    have hU_fr_sub : frontier U ⊆ φ_inv '' sphere z₀ r' := by
      intro w hw
      have hw_cl : w ∈ φ_inv '' closedBall z₀ r' := hU_cl_eq ▸ hw.1
      have hw_nU : w ∉ U := by have hw2 := hw.2; rwa [hU_open.interior_eq] at hw2
      obtain ⟨z, hz_cb, rfl⟩ := hw_cl
      refine ⟨z, ?_, rfl⟩
      by_contra hz_nsph
      have hz_ball : z ∈ ball z₀ r' := by
        rw [mem_ball]
        exact lt_of_le_of_ne (mem_closedBall.mp hz_cb) fun heq ↦ hz_nsph (mem_sphere.mpr heq)
      exact hw_nU ⟨z, hz_ball, rfl⟩
    let h : M → ℝ := fun w ↦ v (φ w)
    have hcl_sub_src : closure U ⊆ (chartAt H y).source := by
      rw [hU_cl_eq]
      rintro w ⟨z, hz_cb, rfl⟩
      exact coordFromEuc_mem_chart_source hn (hr'_sub_tgt hz_cb)
    have hh_cont : ContinuousOn h (closure U) := by
      refine hv_cont_cb.comp (hφ_cont.mono hcl_sub_src) fun w hw ↦ ?_
      rw [hU_cl_eq] at hw
      obtain ⟨z, hz_cb, rfl⟩ := hw
      simpa only [φ, φ_inv, coordToEuc_coordFromEuc hn (hr'_sub_tgt hz_cb)] using hz_cb
    have hh_cd : ContMDiffOn I 𝓘(ℝ) 2 h U := by
      intro w hw
      obtain ⟨z, hz_ball, rfl⟩ := hw
      have hz_tgt : z ∈ coordTarget I hn y := hr'_sub_tgt (ball_subset_closedBall hz_ball)
      have hw_src : φ_inv z ∈ (chartAt H y).source := coordFromEuc_mem_chart_source hn hz_tgt
      have hφw : φ (φ_inv z) = z := coordToEuc_coordFromEuc hn hz_tgt
      have hv_at : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ) 2 v (φ (φ_inv z)) := by
        rw [hφw, contMDiffAt_iff_contDiffAt]
        exact hv_cd.contDiffAt (isOpen_ball.mem_nhds hz_ball)
      have hφ_at : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 2 φ (φ_inv z) :=
        ((contMDiffOn_coordToEuc hn y).of_le (by simp)).contMDiffAt
          ((chartAt H y).open_source.mem_nhds hw_src)
      exact (hv_at.comp (φ_inv z) hφ_at).contMDiffWithinAt
    have hh_pde : ∀ w ∈ U, P.apply I h w = 0 := by
      intro w hw
      obtain ⟨z, hz_ball, rfl⟩ := hw
      have hz_tgt : z ∈ coordTarget I hn y := hr'_sub_tgt (ball_subset_closedBall hz_ball)
      have hw_cd : ContMDiffAt I 𝓘(ℝ) 2 h (φ_inv z) :=
        hh_cd.contMDiffAt (hU_open.mem_nhds ⟨z, hz_ball, rfl⟩)
      rw [apply_eq_neg_nondivergence_coordFromEuc P hn y hz_tgt hw_cd]
      have hev : h ∘ φ_inv =ᶠ[𝓝 z] v := by
        filter_upwards [(isOpen_coordTarget hn y).mem_nhds hz_tgt] with z' hz'
        simp only [Function.comp_apply, h, φ, φ_inv, coordToEuc_coordFromEuc hn hz']
      have hfd1 : fderiv ℝ (h ∘ φ_inv) z = fderiv ℝ v z := hev.fderiv_eq
      have hfd2 : fderiv ℝ (fderiv ℝ (h ∘ φ_inv)) z = fderiv ℝ (fderiv ℝ v) z :=
        Filter.EventuallyEq.fderiv_eq (hev.eventuallyEq_nhds.mono fun _ hz' ↦ hz'.fderiv_eq)
      rw [hfd1, hfd2]
      have hpde := hv_pde z hz_ball
      simp only [TauCeti.PDE.nonDivergenceOp_apply, zero_mul, add_zero] at hpde
      linarith
    have hh_bd : ∀ w ∈ frontier U, h w ≤ u w := by
      intro w hw
      obtain ⟨z, hz_sph, rfl⟩ := hU_fr_sub hw
      have hz_tgt : z ∈ coordTarget I hn y :=
        hr'_sub_tgt (sphere_subset_closedBall hz_sph)
      have hφw : φ (φ_inv z) = z := coordToEuc_coordFromEuc hn hz_tgt
      dsimp only [h]
      rw [hφw, hv_bdy z (hfr_ball.symm ▸ hz_sph)]
      exact (hψ_bdy_bounds z hz_sph).2
    have hyU : y ∈ U := ⟨z₀, mem_ball_self hr'_pos, coordFromEuc_coordToEuc hn hy_src⟩
    have hle := hu.2 U hU_open hU_comp h hh_cont hh_cd hh_pde hh_bd y hyU
    have hhy : h y = v z₀ := rfl
    linarith

end StrongMinPrinciple

/-! ### 3. Minimal heat kernel, subcriticality, stochastic completeness, and `L¹`-Liouville -/

section MinimalGreenFunction

variable {M : Type*}

/-- Minimal positive Green function `G_P^M(x, y) = ∫_0^∞ k_P^M(x, y, t) dt` associated with a
heat kernel `k : M → M → ℝ → ℝ`. -/
def minimalGreenFunction (k : M → M → ℝ → ℝ) (x y : M) : ℝ :=
  ∫ t in Ioi (0 : ℝ), k x y t

@[simp] theorem minimalGreenFunction_apply (k : M → M → ℝ → ℝ) (x y : M) :
    minimalGreenFunction k x y = ∫ t in Ioi (0 : ℝ), k x y t := by
  rw [minimalGreenFunction]

theorem minimalGreenFunction_nonneg {k : M → M → ℝ → ℝ}
    (hk : ∀ x y : M, ∀ {t : ℝ}, 0 < t → 0 ≤ k x y t) (x y : M) :
    0 ≤ minimalGreenFunction k x y := by
  rw [minimalGreenFunction_apply]
  exact setIntegral_nonneg measurableSet_Ioi fun _ ht ↦ hk x y ht

end MinimalGreenFunction

section HeatKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Minimal positive heat kernel `k_P^M(x, y, t)` of a second-order elliptic operator `P` (with
`P 1 = 0`) on `(M, g)` with respect to `riemannianVolume I M`. -/
structure MinimalHeatKernel (P : SecondOrderEllipticOp I M) where
  /-- Transition density `k_P^M(x, y, t)`. -/
  kernel : M → M → ℝ → ℝ
  /-- Nonnegativity for `t > 0`. -/
  nonneg : ∀ x y : M, ∀ {t : ℝ}, 0 < t → 0 ≤ kernel x y t
  /-- Joint spatial measurability for `t > 0`. -/
  measurable_prod : ∀ {t : ℝ}, 0 < t → Measurable (fun p : M × M ↦ kernel p.1 p.2 t)
  /-- Time measurability for each `(x, y)`. -/
  measurable_time : ∀ x y : M, Measurable (fun t : ℝ ↦ kernel x y t)
  /-- Spatial `C²` regularity for `t > 0`. -/
  contMDiff_left : ∀ (y : M) {t : ℝ}, 0 < t → ContMDiff I 𝓘(ℝ) 2 (fun x ↦ kernel x y t)
  /-- Time differentiability for `t > 0`. -/
  differentiableAt_time : ∀ (x y : M) {t : ℝ}, 0 < t →
    DifferentiableAt ℝ (fun s ↦ kernel x y s) t
  /-- Parabolic equation `∂_t k_P^M + P_x k_P^M = 0` for `t > 0`. -/
  parabolic_eq : ∀ (x y : M) {t : ℝ}, 0 < t →
    deriv (fun s ↦ kernel x y s) t + P.apply I (fun z ↦ kernel z y t) x = 0
  /-- Chapman–Kolmogorov semigroup identity. -/
  chapmanKolmogorov : ∀ (x y : M) {s t : ℝ}, 0 < s → 0 < t →
    kernel x y (s + t) = ∫ z, kernel x z s * kernel z y t ∂riemannianVolume I M
  /-- Sub-Markov extended-integral bound `∫⁻_M k_P^M(x, y, t) dV(y) ≤ 1` (since `P 1 = 0`). -/
  lintegral_le_one : ∀ (x : M) {t : ℝ}, 0 < t →
    (∫⁻ y, ENNReal.ofReal (kernel x y t) ∂riemannianVolume I M) ≤ 1
  /-- Dirac initial condition against compactly supported smooth test functions `φ ∈ C_c^∞(M)`. -/
  tendsto_integral : ∀ (x : M) {φ : M → ℝ},
    ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
    Tendsto (fun t : ℝ ↦ ∫ y, kernel x y t * φ y ∂riemannianVolume I M) (𝓝[>] 0) (𝓝 (φ x))
  /-- Minimality of `k_P^M` among nonnegative bounded classical solutions to the Cauchy problem on
  `M × (0, T)`. -/
  minimality_cauchy : ∀ (T : ℝ), 0 < T → ∀ (v : M → ℝ) (u : M → ℝ → ℝ),
    Continuous v → (∀ x, 0 ≤ v x) → Bornology.IsBounded (range v) →
    (∀ {t : ℝ}, t ∈ Ioo 0 T → ContMDiff I 𝓘(ℝ) 2 (fun x ↦ u x t)) →
    (∀ (x : M) {t : ℝ}, t ∈ Ioo 0 T →
      0 ≤ u x t ∧ deriv (fun s ↦ u x s) t + P.apply I (fun z ↦ u z t) x = 0) →
    (∀ x : M, Tendsto (fun t ↦ u x t) (𝓝[>] 0) (𝓝 (v x))) →
    ∀ (x : M) {t : ℝ}, t ∈ Ioo 0 T → ∫ y, kernel x y t * v y ∂riemannianVolume I M ≤ u x t

variable {I}

theorem MinimalHeatKernel.measurable_right {P : SecondOrderEllipticOp I M}
    (k : MinimalHeatKernel I P) (x : M) {t : ℝ} (ht : 0 < t) :
    Measurable (fun y ↦ k.kernel x y t) :=
  (k.measurable_prod ht).comp (measurable_const.prodMk measurable_id)

theorem MinimalHeatKernel.measurable_left {P : SecondOrderEllipticOp I M}
    (k : MinimalHeatKernel I P) (y : M) {t : ℝ} (ht : 0 < t) :
    Measurable (fun x ↦ k.kernel x y t) :=
  (k.measurable_prod ht).comp (measurable_id.prodMk measurable_const)

theorem MinimalHeatKernel.continuous_left {P : SecondOrderEllipticOp I M}
    (k : MinimalHeatKernel I P) (y : M) {t : ℝ} (ht : 0 < t) :
    Continuous (fun x ↦ k.kernel x y t) := (k.contMDiff_left y ht).continuous

theorem MinimalHeatKernel.continuousOn_time_Ioi {P : SecondOrderEllipticOp I M}
    (k : MinimalHeatKernel I P) (x y : M) : ContinuousOn (fun t ↦ k.kernel x y t) (Ioi 0) :=
  fun _ ht ↦ (k.differentiableAt_time x y ht).continuousAt.continuousWithinAt

theorem MinimalHeatKernel.integrable_right {P : SecondOrderEllipticOp I M}
    (k : MinimalHeatKernel I P) (x : M) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ k.kernel x y t) (riemannianVolume I M) := by
  refine ⟨(k.measurable_right x ht).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun y ↦ ‖k.kernel x y t‖ₑ) = fun y ↦ ENNReal.ofReal (k.kernel x y t)
    from funext fun y ↦ Real.eNorm_of_nonneg (k.nonneg x y ht)]
  exact (k.lintegral_le_one x ht).trans_lt ENNReal.one_lt_top

theorem MinimalHeatKernel.integral_nonneg {P : SecondOrderEllipticOp I M}
    (k : MinimalHeatKernel I P) (x : M) {t : ℝ} (ht : 0 < t) :
    0 ≤ ∫ y, k.kernel x y t ∂riemannianVolume I M :=
  MeasureTheory.integral_nonneg fun y ↦ k.nonneg x y ht

theorem MinimalHeatKernel.integral_le_one {P : SecondOrderEllipticOp I M}
    (k : MinimalHeatKernel I P) (x : M) {t : ℝ} (ht : 0 < t) :
    ∫ y, k.kernel x y t ∂riemannianVolume I M ≤ 1 := by
  have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (k.lintegral_le_one x ht)
  rwa [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y ↦ k.nonneg x y ht)
    (k.measurable_right x ht).aestronglyMeasurable, ENNReal.toReal_one] at h1

theorem MinimalHeatKernel.ofReal_integral_eq_lintegral {P : SecondOrderEllipticOp I M}
    (k : MinimalHeatKernel I P) (x : M) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (∫ y, k.kernel x y t ∂riemannianVolume I M) =
      ∫⁻ y, ENNReal.ofReal (k.kernel x y t) ∂riemannianVolume I M :=
  ofReal_integral_eq_lintegral_ofReal (k.integrable_right x ht)
    (Eventually.of_forall fun y ↦ k.nonneg x y ht)

/-- Subcriticality of `P` on `M`: `∫_0^∞ k_P^M(x, y, t) dt < ∞` for all `x ≠ y`. -/
def IsSubcritical {P : SecondOrderEllipticOp I M} (k : MinimalHeatKernel I P) : Prop :=
  ∀ x y : M, x ≠ y → IntegrableOn (fun t ↦ k.kernel x y t) (Ioi 0)

theorem isSubcritical_iff {P : SecondOrderEllipticOp I M} (k : MinimalHeatKernel I P) :
    IsSubcritical k ↔ ∀ x y : M, x ≠ y → IntegrableOn (fun t ↦ k.kernel x y t) (Ioi 0) :=
  Iff.rfl

theorem IsSubcritical.integrableOn {P : SecondOrderEllipticOp I M} {k : MinimalHeatKernel I P}
    (hk : IsSubcritical k) {x y : M} (hxy : x ≠ y) :
    IntegrableOn (fun t ↦ k.kernel x y t) (Ioi 0) :=
  hk x y hxy

/-- Criticality of `P` on `M`: `P` is nonnegative and `∫_0^∞ k_P^M(x, y, t) dt = ∞` for all
`x ≠ y`. -/
def IsCritical {P : SecondOrderEllipticOp I M} (k : MinimalHeatKernel I P) : Prop :=
  IsNonnegOp I P ∧ ∀ x y : M, x ≠ y → (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (k.kernel x y t)) = ⊤

theorem isCritical_iff {P : SecondOrderEllipticOp I M} (k : MinimalHeatKernel I P) :
    IsCritical k ↔ IsNonnegOp I P ∧
      ∀ x y : M, x ≠ y → (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (k.kernel x y t)) = ⊤ :=
  Iff.rfl

theorem IsCritical.isNonnegOp {P : SecondOrderEllipticOp I M} {k : MinimalHeatKernel I P}
    (hk : IsCritical k) : IsNonnegOp I P := hk.1

theorem IsCritical.lintegral_eq_top {P : SecondOrderEllipticOp I M} {k : MinimalHeatKernel I P}
    (hk : IsCritical k) {x y : M} (hxy : x ≠ y) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (k.kernel x y t)) = ⊤ :=
  hk.2 x y hxy

/-- On a manifold with at least two distinct points, subcriticality excludes criticality. -/
theorem IsSubcritical.not_isCritical [Nontrivial M] {P : SecondOrderEllipticOp I M}
    {k : MinimalHeatKernel I P} (hk : IsSubcritical k) : ¬ IsCritical k := by
  intro hcrit
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  have hfin := (hk x y hxy).2
  rw [HasFiniteIntegral] at hfin
  have hlt : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (k.kernel x y t)) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_) hfin
    rw [Real.eNorm_of_nonneg (k.nonneg x y ht)]
  rw [hcrit.2 x y hxy] at hlt
  exact lt_irrefl ⊤ hlt

/-- Stochastic completeness of `M` with respect to `P`: `∫_M k_P^M(x, y, t) dV(y) = 1` for all
`(x, t) ∈ M × (0, ∞)`. -/
def IsStochasticallyComplete {P : SecondOrderEllipticOp I M} (k : MinimalHeatKernel I P) : Prop :=
  ∀ (x : M) {t : ℝ}, 0 < t → ∫ y, k.kernel x y t ∂riemannianVolume I M = 1

theorem isStochasticallyComplete_iff {P : SecondOrderEllipticOp I M} (k : MinimalHeatKernel I P) :
    IsStochasticallyComplete k ↔
      ∀ (x : M) {t : ℝ}, 0 < t → ∫ y, k.kernel x y t ∂riemannianVolume I M = 1 :=
  Iff.rfl

/-- Stochastic incompleteness of `M` with respect to `P`: `∫_M k_P^M(x, y, t) dV(y) < 1` for all
`(x, t) ∈ M × (0, ∞)`. -/
def IsStochasticallyIncomplete {P : SecondOrderEllipticOp I M} (k : MinimalHeatKernel I P) : Prop :=
  ∀ (x : M) {t : ℝ}, 0 < t → ∫ y, k.kernel x y t ∂riemannianVolume I M < 1

theorem isStochasticallyIncomplete_iff {P : SecondOrderEllipticOp I M} (k : MinimalHeatKernel I P) :
    IsStochasticallyIncomplete k ↔
      ∀ (x : M) {t : ℝ}, 0 < t → ∫ y, k.kernel x y t ∂riemannianVolume I M < 1 :=
  Iff.rfl

/-- On a nonempty manifold, stochastic completeness and stochastic incompleteness are mutually
exclusive. -/
theorem IsStochasticallyComplete.not_isStochasticallyIncomplete [Nonempty M]
    {P : SecondOrderEllipticOp I M} {k : MinimalHeatKernel I P}
    (hSC : IsStochasticallyComplete k) : ¬ IsStochasticallyIncomplete k := fun hSI ↦ by
  obtain ⟨x⟩ := ‹Nonempty M›
  linarith [hSC x zero_lt_one, hSI x zero_lt_one]

/-- On a nonempty manifold, stochastic incompleteness and stochastic completeness are mutually
exclusive. -/
theorem IsStochasticallyIncomplete.not_isStochasticallyComplete [Nonempty M]
    {P : SecondOrderEllipticOp I M} {k : MinimalHeatKernel I P}
    (hSI : IsStochasticallyIncomplete k) : ¬ IsStochasticallyComplete k :=
  fun hSC ↦ hSC.not_isStochasticallyIncomplete hSI

/-- The `L¹`-Liouville property on `M` with respect to `P`: every nonnegative `P`-superharmonic
function in `L¹(M, dV)` is constant. -/
def IsL1Liouville (P : SecondOrderEllipticOp I M) : Prop :=
  ∀ u : M → ℝ, IsSuperharmonicOp I P u → (∀ x, 0 ≤ u x) →
    Integrable u (riemannianVolume I M) → ∃ c : ℝ, ∀ x, u x = c

theorem isL1Liouville_iff (P : SecondOrderEllipticOp I M) :
    IsL1Liouville P ↔ ∀ u : M → ℝ, IsSuperharmonicOp I P u → (∀ x, 0 ≤ u x) →
      Integrable u (riemannianVolume I M) → ∃ c : ℝ, ∀ x, u x = c :=
  Iff.rfl

end HeatKernel

end PaperLib.Manifold
end
