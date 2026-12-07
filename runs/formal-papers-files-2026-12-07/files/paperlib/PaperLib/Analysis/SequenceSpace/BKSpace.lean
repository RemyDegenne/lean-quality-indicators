module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.SequenceSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Analysis.Normed.Lp.Basis
public import TauCeti.Analysis.Normed.Module.Bases.Map

import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# BK-Spaces, AK-Spaces, Matrix Domain Banach Spaces, and Matrix Operators

This module builds the functional-analytic framework for BK-spaces (Banach coordinate spaces),
FK-spaces (Fréchet coordinate spaces), AK-spaces, triangular matrix domains
`MatrixDomain T hT ι`, Jarrah–Malkowsky metric-space basis transport, $\beta$-dual norms and
functionals via Banach–Steinhaus, automatic continuity of matrix transformations via the Closed
Graph Theorem (Banach-space and De Wilde FK-space forms), operator norm formulas into
$\ell_\infty$, $c$, and $c_0$, and the closed-subspace and triangular-target matrix
characterizations.

All concrete sequence spaces reuse canonical `Mathlib` and `TauCeti` carriers (`C₀(ℕ, 𝕜)`,
`ConvergentSeq 𝕜`, `lp (fun _ : ℕ ↦ 𝕜) p`) and `TauCeti`'s `GeneralSchauderBasis.map` and
`lp.unconditionalBasis`.

## Main declarations

* **BK-spaces and AK-spaces**: `SequenceSpace.IsBKSpace`, `SequenceSpace.IsBKSpace.coordCLM`,
  `SequenceSpace.isBKSpace_c0`, `SequenceSpace.isBKSpace_convergentSeq`,
  `SequenceSpace.isBKSpace_lp`, `SequenceSpace.isBKSpace_lp_infty`,
  `SequenceSpace.isBKSpace_lp_one`, `SequenceSpace.IsAKSpace`,
  `SequenceSpace.IsAKSpace.toSchauderBasis`, `SequenceSpace.isAKSpace_iff_exists_schauderBasis`,
  `SequenceSpace.isAKSpace_c0`, `SequenceSpace.isAKSpace_lp`, `SequenceSpace.isAKSpace_lp_one`,
  `SequenceSpace.not_isAKSpace_convergentSeq`, `SequenceSpace.not_isAKSpace_lp_infty`.
* **Matrix domain Banach BK-spaces**: `SequenceSpace.MatrixDomain`,
  `SequenceSpace.matrixDomainToSeqLM`, `SequenceSpace.range_matrixDomainToSeqLM`,
  `SequenceSpace.matrixDomainLinearEquiv`, `SequenceSpace.matrixDomainLinearIsometryEquiv`,
  `SequenceSpace.isBKSpace_matrixDomain`, `SequenceSpace.matrixDomainSchauderBasis`.
* **Jarrah–Malkowsky metric-space basis transport**: `SequenceSpace.IsMetricBasis`,
  `SequenceSpace.isMetricBasis_def`, `SequenceSpace.SchauderBasis.isMetricBasis`,
  `SequenceSpace.isMetricBasis_matrixDomain`, `SequenceSpace.isMetricBasis_iff_matrixDomain`.
* **$\beta$-dual norms and Closed-Graph matrix continuity**: `SequenceSpace.betaDualNorm`,
  `SequenceSpace.betaDualCLM`, `SequenceSpace.norm_betaDualCLM_eq_betaDualNorm`,
  `SequenceSpace.matrixTransformCLM`, `SequenceSpace.frechetMatrixTransformCLM`,
  `SequenceSpace.norm_matrixTransformCLM_of_supNorm`,
  `SequenceSpace.memMatrixClass_lp_infty_iff`, `SequenceSpace.norm_matrixTransformCLM_lp_infty`,
  `SequenceSpace.norm_matrixTransformCLM_convergentSeq`,
  `SequenceSpace.norm_matrixTransformCLM_c0`.
* **Closed-subspace and triangular-target matrix characterizations**:
  `SequenceSpace.memMatrixClass_submodule_iff_of_schauderBasis`,
  `SequenceSpace.memMatrixClass_submodule_iff_of_schauderBasis_of_isFrechetSpace`,
  `SequenceSpace.memMatrixClass_convergentSeq_iff_of_schauderBasis`,
  `SequenceSpace.memMatrixClass_c0_iff_of_schauderBasis`,
  `SequenceSpace.IsTriangleMatrix.memMatrixClass_matrixDomain_iff`,
  `SequenceSpace.matrixDomainLinearIsometryEquiv_comp_matrixTransformCLM`,
  `SequenceSpace.norm_matrixTransformCLM_matrixDomain`.
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace SequenceSpace

private theorem IsTriangleMatrix.isLowerTriangular {𝕜 : Type*} [Zero 𝕜] {T : ℕ → ℕ → 𝕜}
    (hT : IsTriangleMatrix T) : IsLowerTriangularMatrix T :=
  ((isTriangleMatrix_def T).1 hT).1

private theorem IsTriangleMatrix.diag_ne_zero {𝕜 : Type*} [Zero 𝕜] {T : ℕ → ℕ → 𝕜}
    (hT : IsTriangleMatrix T) (n : ℕ) : T n n ≠ 0 :=
  ((isTriangleMatrix_def T).1 hT).2 n

/-! ### Section 1: BK-spaces and AK-spaces -/

section BKAndAK

variable {𝕜 E : Type*}

/-- A topological module `E` equipped with a linear sequence embedding `ι : E →ₗ[𝕜] (ℕ → 𝕜)` is a
**BK-space** (Banach coordinate space, once `[CompleteSpace E]`) if `ι` is injective and every
coordinate evaluation `x ↦ ι x k` is continuous. -/
structure IsBKSpace [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : Prop where
  /-- The sequence embedding `ι` is injective. -/
  injective : Function.Injective ι
  /-- Every coordinate evaluation `x ↦ ι x k` is continuous. -/
  continuous_coord (k : ℕ) : Continuous fun x : E ↦ ι x k

/-- The `k`-th continuous coordinate evaluation functional `x ↦ ι x k` on a BK-space. -/
def IsBKSpace.coordCLM [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) (k : ℕ) : StrongDual 𝕜 E where
  toFun x := ι x k
  map_add' x y := by simp
  map_smul' c x := by simp
  cont := hE.continuous_coord k

@[simp]
theorem IsBKSpace.coordCLM_apply [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) (k : ℕ) (x : E) :
    hE.coordCLM k x = ι x k := (rfl)

/-- A BK-space `(E, ι)` has the **AK-property** (*Abschnittskonvergenz*) if it contains all unit
coordinate vectors `e⁽ᵏ⁾` and every `x : E` is the limit of its coordinate sections
`∑ k < n, (ι x k) • e⁽ᵏ⁾`. -/
structure IsAKSpace [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : Prop where
  /-- `(E, ι)` is a BK-space. -/
  isBKSpace : IsBKSpace ι
  /-- Every unit coordinate vector `unitSeq k` lies in `Set.range ι`. -/
  unitSeq_mem_range (k : ℕ) : unitSeq k ∈ Set.range ι
  /-- Every `x : E` is the limit of its finite coordinate sections. -/
  tendsto_section (x : E) :
    ∀ e : ℕ → E, (∀ k, ι (e k) = unitSeq k) →
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (ι x k) • e k) atTop (𝓝 x)

/-- The canonical `k`-th unit coordinate vector inside an AK-space. -/
noncomputable def IsAKSpace.unitVec [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hAK : IsAKSpace ι) (k : ℕ) : E :=
  (hAK.unitSeq_mem_range k).choose

@[simp]
theorem IsAKSpace.apply_unitVec [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hAK : IsAKSpace ι) (k : ℕ) :
    ι (hAK.unitVec k) = unitSeq k :=
  (hAK.unitSeq_mem_range k).choose_spec

/-- The finite coordinate sections converge to `x` in any AK-space. -/
theorem IsAKSpace.tendsto_sum_unitVec [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hAK : IsAKSpace ι) (x : E) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (ι x k) • hAK.unitVec k) atTop (𝓝 x) :=
  hAK.tendsto_section x hAK.unitVec hAK.apply_unitVec

section AKBasis

variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- In an AK-space, the unit coordinate vectors form a classical `SchauderBasis 𝕜 E`. -/
noncomputable def IsAKSpace.toSchauderBasis {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hAK : IsAKSpace ι) :
    SchauderBasis 𝕜 E where
  basis := hAK.unitVec
  coord := hAK.isBKSpace.coordCLM
  ortho i j := by
    simp [IsBKSpace.coordCLM_apply, hAK.apply_unitVec, unitSeq_apply, Pi.single_apply]
  expansion x := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    exact hAK.tendsto_sum_unitVec x

@[simp]
theorem IsAKSpace.toSchauderBasis_apply {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hAK : IsAKSpace ι) (k : ℕ) :
    hAK.toSchauderBasis k = hAK.unitVec k := (rfl)

@[simp]
theorem IsAKSpace.toSchauderBasis_coord {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hAK : IsAKSpace ι) (k : ℕ) :
    hAK.toSchauderBasis.coord k = hAK.isBKSpace.coordCLM k := (rfl)

/-- A BK-space whose unit coordinate vectors form a `SchauderBasis` has the AK-property. -/
theorem isAKSpace_of_schauderBasis {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    (b : SchauderBasis 𝕜 E) (hb : ∀ k, ι (b k) = unitSeq k) : IsAKSpace ι where
  isBKSpace := hE
  unitSeq_mem_range k := ⟨b k, hb k⟩
  tendsto_section x e he := by
    have heb : ∀ k, e k = b k := fun k ↦ hE.injective (by rw [he k, hb k])
    have hcoord : ∀ k, b.coord k x = ι x k := fun k ↦ by
      have h1 : Tendsto (fun n ↦ hE.coordCLM k (b.proj n x)) atTop (𝓝 (hE.coordCLM k x)) :=
        ((hE.coordCLM k).continuous.tendsto x).comp (b.tendsto_proj x)
      have h2 : Tendsto (fun n ↦ hE.coordCLM k (b.proj n x)) atTop (𝓝 (b.coord k x)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop k] with n hn
        simp only [IsBKSpace.coordCLM_apply, SchauderBasis.proj_apply, map_sum, map_smul, hb,
          smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [unitSeq_ne hjk.symm]
        · intro hk; exact (hk (Finset.mem_range.2 hn)).elim
      exact (tendsto_nhds_unique h1 h2).symm
    have hfun : (fun n ↦ ∑ k ∈ Finset.range n, (ι x k) • e k) = fun n ↦ b.proj n x := by
      ext n
      rw [SchauderBasis.proj_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [heb k, hcoord k]
    rw [hfun]
    exact b.tendsto_proj x

/-- A BK-space has the AK-property if and only if its unit coordinate vectors form a
`SchauderBasis`. -/
theorem isAKSpace_iff_exists_schauderBasis {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) :
    IsAKSpace ι ↔ ∃ b : SchauderBasis 𝕜 E, ∀ k, ι (b k) = unitSeq k :=
  ⟨fun hAK ↦ ⟨hAK.toSchauderBasis, hAK.apply_unitVec⟩,
    fun ⟨b, hb⟩ ↦ isAKSpace_of_schauderBasis hE b hb⟩

end AKBasis

section CanonicalBKAK

variable (𝕜 : Type*) [RCLike 𝕜]

/-- `C₀(ℕ, 𝕜)` (`c₀`) is a BK-space under `c0ToSeqLM 𝕜`. -/
theorem isBKSpace_c0 : IsBKSpace (c0ToSeqLM 𝕜) where
  injective := c0ToSeqLM_injective 𝕜
  continuous_coord k := by
    have hfn : (fun x : C₀(ℕ, 𝕜) ↦ c0ToSeqLM 𝕜 x k) = ZeroAtInftyContinuousMap.evalCLM 𝕜 k :=
      funext fun x ↦ by rw [c0ToSeqLM_apply, ZeroAtInftyContinuousMap.evalCLM_apply]
    rw [hfn]
    exact (ZeroAtInftyContinuousMap.evalCLM 𝕜 k).continuous

/-- `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) is a BK-space under `lpToSeqLM 𝕜 p`. -/
theorem isBKSpace_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] : IsBKSpace (lpToSeqLM 𝕜 p) where
  injective := lpToSeqLM_injective 𝕜 p
  continuous_coord k := by
    have hfn : (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ lpToSeqLM 𝕜 p x k) =
        lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p k :=
      funext fun x ↦ lpToSeqLM_apply 𝕜 p x k
    rw [hfn]
    exact (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p k).continuous

/-- `lp (fun _ : ℕ ↦ 𝕜) ∞` (`ℓ_∞`) is a BK-space under `lpToSeqLM 𝕜 ∞`. -/
theorem isBKSpace_lp_infty : IsBKSpace (lpToSeqLM 𝕜 ∞) := isBKSpace_lp 𝕜 ∞

/-- `lp (fun _ : ℕ ↦ 𝕜) 1` (`ℓ_1`) is a BK-space under `lpToSeqLM 𝕜 1`. -/
theorem isBKSpace_lp_one : IsBKSpace (lpToSeqLM 𝕜 1) := isBKSpace_lp 𝕜 1

/-- `ConvergentSeq 𝕜` (`c`) is a BK-space under `cToSeqLM 𝕜`. -/
theorem isBKSpace_convergentSeq : IsBKSpace (cToSeqLM 𝕜) where
  injective := cToSeqLM_injective 𝕜
  continuous_coord k := by
    have hfn : (fun x : ConvergentSeq 𝕜 ↦ cToSeqLM 𝕜 x k) =
        (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) ∞ k) ∘ Subtype.val :=
      funext fun x ↦ cToSeqLM_apply 𝕜 x k
    rw [hfn]
    exact (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) ∞ k).continuous.comp continuous_subtype_val

/-- `C₀(ℕ, 𝕜)` (`c₀`) has the AK-property. -/
theorem isAKSpace_c0 : IsAKSpace (c0ToSeqLM 𝕜) :=
  isAKSpace_of_schauderBasis (isBKSpace_c0 𝕜) (c0SchauderBasis 𝕜) fun k ↦ by
    ext n; simp [c0SchauderBasis_apply, ZeroAtInftyContinuousMap.single_apply, unitSeq_apply]

/-- `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p < ∞`) has the AK-property. -/
theorem isAKSpace_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) : IsAKSpace (lpToSeqLM 𝕜 p) :=
  isAKSpace_of_schauderBasis (isBKSpace_lp 𝕜 p) (lp.unconditionalBasis hp).toSchauderBasis
    fun k ↦ by ext n; simp [lpToSeqLM_apply, lp.single_apply, Pi.single_apply, unitSeq_apply]

/-- `lp (fun _ : ℕ ↦ 𝕜) 1` (`ℓ_1`) has the AK-property. -/
theorem isAKSpace_lp_one : IsAKSpace (lpToSeqLM 𝕜 1) := isAKSpace_lp 𝕜 1 ENNReal.one_ne_top

/-- Separation witness: `ConvergentSeq 𝕜` (`c`) does not have the AK-property. -/
theorem not_isAKSpace_convergentSeq : ¬ IsAKSpace (cToSeqLM 𝕜) := by
  intro hAK
  have he : ∀ k, cToSeqLM 𝕜 (cSingle 𝕜 k 1) = unitSeq k := fun k ↦ by
    ext n; simp [cToSeqLM_apply, cSingle_apply, unitSeq_apply]
  have ht := hAK.tendsto_section (cConstOne 𝕜) (fun k ↦ cSingle 𝕜 k 1) he
  have hlim := ((cLimCLM 𝕜).continuous.tendsto (cConstOne 𝕜)).comp ht
  have hzero : ∀ n, cLimCLM 𝕜 (∑ k ∈ Finset.range n,
      (cToSeqLM 𝕜 (cConstOne 𝕜) k) • cSingle 𝕜 k 1) = 0 := fun n ↦ by
    induction n with
    | zero => rw [Finset.sum_range_zero, (cLimCLM 𝕜).map_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, (cLimCLM 𝕜).map_add, ih, zero_add,
        (cLimCLM 𝕜).map_smul, cLimCLM_cSingle, smul_zero]
  have hconst : Tendsto (fun n ↦ cLimCLM 𝕜 (∑ k ∈ Finset.range n,
      (cToSeqLM 𝕜 (cConstOne 𝕜) k) • cSingle 𝕜 k 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ (hzero n).symm
  have h10 : (1 : 𝕜) = 0 := by
    rw [← cLimCLM_cConstOne 𝕜]
    exact tendsto_nhds_unique hlim hconst
  exact one_ne_zero h10

/-- Separation witness: `lp (fun _ : ℕ ↦ 𝕜) ∞` (`ℓ_∞`) does not have the AK-property. -/
theorem not_isAKSpace_lp_infty : ¬ IsAKSpace (lpToSeqLM 𝕜 ∞) := by
  intro hAK
  let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun k ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ k 1
  have he : ∀ k, lpToSeqLM 𝕜 ∞ (e k) = unitSeq k := fun k ↦ by
    ext n; simp [e, lp.single_apply, Pi.single_apply, unitSeq_apply]
  have ht := hAK.tendsto_section (cConstOne 𝕜).1 e he
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht 1 zero_lt_one
  have hlt := hN N le_rfl
  rw [dist_eq_norm] at hlt
  have hcoord : ((∑ k ∈ Finset.range N, (lpToSeqLM 𝕜 ∞ (cConstOne 𝕜).1 k) • e k) -
      (cConstOne 𝕜).1) N = -(1 : 𝕜) := by
    simp only [lp.coeFn_sub, lp.coeFn_sum, Pi.sub_apply, Finset.sum_apply, lpToSeqLM_apply,
      cConstOne_apply, one_smul, e, lp.single_apply, Pi.single_apply]
    rw [Finset.sum_eq_zero, zero_sub]
    intro k hk
    have hNk : N ≠ k := by have := Finset.mem_range.1 hk; omega
    simp [hNk]
  have hge : (1 : ℝ) ≤ ‖(∑ k ∈ Finset.range N, (lpToSeqLM 𝕜 ∞ (cConstOne 𝕜).1 k) • e k) -
      (cConstOne 𝕜).1‖ := by
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero
      ((∑ k ∈ Finset.range N, (lpToSeqLM 𝕜 ∞ (cConstOne 𝕜).1 k) • e k) - (cConstOne 𝕜).1) N
    rwa [hcoord, norm_neg, norm_one] at h
  linarith

end CanonicalBKAK

end BKAndAK

/-! ### Section 2: Matrix domain spaces `MatrixDomain T hT ι` -/

section MatrixDomainSpace

variable {𝕜 E : Type*}

/-- The triangular matrix domain `E_T = {x : ℕ → 𝕜 | T x ∈ range ι}` for a triangle matrix `T`
and a sequence space `(E, ι)`, represented canonically by `y = T x ∈ E` (`x = T⁻¹ (ι y)`). -/
@[ext]
structure MatrixDomain [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (T : ℕ → ℕ → 𝕜) (hT : IsTriangleMatrix T) (ι : E →ₗ[𝕜] (ℕ → 𝕜)) where
  /-- The image `T x ∈ E` of `x ∈ E_T`. -/
  toTarget : E

namespace MatrixDomain

section Algebra

variable [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {T : ℕ → ℕ → 𝕜} {hT : IsTriangleMatrix T} {ι : E →ₗ[𝕜] (ℕ → 𝕜)}

/-- Zero element of `MatrixDomain T hT ι`. -/
instance : Zero (MatrixDomain T hT ι) := ⟨⟨0⟩⟩

/-- Addition on `MatrixDomain T hT ι`. -/
instance : Add (MatrixDomain T hT ι) := ⟨fun x y ↦ ⟨x.toTarget + y.toTarget⟩⟩

/-- Negation on `MatrixDomain T hT ι`. -/
instance : Neg (MatrixDomain T hT ι) := ⟨fun x ↦ ⟨-x.toTarget⟩⟩

/-- Subtraction on `MatrixDomain T hT ι`. -/
instance : Sub (MatrixDomain T hT ι) := ⟨fun x y ↦ ⟨x.toTarget - y.toTarget⟩⟩

/-- Natural-number scalar multiplication on `MatrixDomain T hT ι`. -/
instance : SMul ℕ (MatrixDomain T hT ι) := ⟨fun n x ↦ ⟨n • x.toTarget⟩⟩

/-- Integer scalar multiplication on `MatrixDomain T hT ι`. -/
instance : SMul ℤ (MatrixDomain T hT ι) := ⟨fun n x ↦ ⟨n • x.toTarget⟩⟩

/-- Scalar multiplication on `MatrixDomain T hT ι`. -/
instance : SMul 𝕜 (MatrixDomain T hT ι) := ⟨fun c x ↦ ⟨c • x.toTarget⟩⟩

/-- `AddCommGroup` structure on `MatrixDomain T hT ι` transported from `E`. -/
instance instAddCommGroup : AddCommGroup (MatrixDomain T hT ι) :=
  Function.Injective.addCommGroup MatrixDomain.toTarget (fun _ _ h ↦ MatrixDomain.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module 𝕜` structure on `MatrixDomain T hT ι` transported from `E`. -/
instance instModule : Module 𝕜 (MatrixDomain T hT ι) :=
  Function.Injective.module 𝕜
    ({ toFun := MatrixDomain.toTarget, map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
    (fun _ _ h ↦ MatrixDomain.ext h) (fun _ _ ↦ rfl)

@[simp] theorem toTarget_zero : (0 : MatrixDomain T hT ι).toTarget = 0 := (rfl)

@[simp] theorem toTarget_add (x y : MatrixDomain T hT ι) :
    (x + y).toTarget = x.toTarget + y.toTarget := (rfl)

@[simp] theorem toTarget_neg (x : MatrixDomain T hT ι) : (-x).toTarget = -x.toTarget := (rfl)

@[simp] theorem toTarget_sub (x y : MatrixDomain T hT ι) :
    (x - y).toTarget = x.toTarget - y.toTarget := (rfl)

@[simp] theorem toTarget_smul (c : 𝕜) (x : MatrixDomain T hT ι) :
    (c • x).toTarget = c • x.toTarget := (rfl)

end Algebra

section MetricAndNorm

variable [DivisionRing 𝕜] {T : ℕ → ℕ → 𝕜} {hT : IsTriangleMatrix T}

/-- `MetricSpace` structure on `MatrixDomain T hT ι` induced by `toTarget : E_T → E`. -/
instance instMetricSpace [AddCommGroup E] [Module 𝕜 E] [MetricSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} : MetricSpace (MatrixDomain T hT ι) :=
  MetricSpace.induced MatrixDomain.toTarget (fun _ _ h ↦ MatrixDomain.ext h) inferInstance

/-- `toTarget` is an isometry `MatrixDomain T hT ι → E`. -/
theorem isometry_toTarget [AddCommGroup E] [Module 𝕜 E] [MetricSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} :
    Isometry (MatrixDomain.toTarget : MatrixDomain T hT ι → E) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `CompleteSpace` on `MatrixDomain T hT ι` transported from `[CompleteSpace E]`. -/
instance instCompleteSpace [AddCommGroup E] [Module 𝕜 E] [MetricSpace E] [CompleteSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} : CompleteSpace (MatrixDomain T hT ι) :=
  let e : MatrixDomain T hT ι ≃ᵢ E :=
    { toFun := MatrixDomain.toTarget
      invFun := MatrixDomain.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := isometry_toTarget }
  e.completeSpace_iff.2 inferInstance

/-- `Norm` on `MatrixDomain T hT ι` given by `‖x‖ = ‖T x‖_E`. -/
instance instNorm [AddCommGroup E] [Module 𝕜 E] [Norm E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)} :
    Norm (MatrixDomain T hT ι) :=
  ⟨fun x ↦ ‖x.toTarget‖⟩

theorem norm_def [AddCommGroup E] [Module 𝕜 E] [Norm E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (x : MatrixDomain T hT ι) : ‖x‖ = ‖x.toTarget‖ := (rfl)

/-- `NormedAddCommGroup` on `MatrixDomain T hT ι` (extending `instMetricSpace` with zero diamond).
-/
instance instNormedAddCommGroup [NormedAddCommGroup E] [Module 𝕜 E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)} :
    NormedAddCommGroup (MatrixDomain T hT ι) where
  dist_eq x y := dist_eq_norm_neg_add x.toTarget y.toTarget

/-- `NormedSpace 𝕜` on `MatrixDomain T hT ι` transported from `E`. -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {T : ℕ → ℕ → 𝕜} {hT : IsTriangleMatrix T} {ι : E →ₗ[𝕜] (ℕ → 𝕜)} :
    NormedSpace 𝕜 (MatrixDomain T hT ι) where
  norm_smul_le c x := norm_smul_le c x.toTarget

end MetricAndNorm

end MatrixDomain

section MatrixDomainAPI

variable [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [T2Space 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- Canonical sequence embedding `x ↦ T⁻¹ (ι (x.toTarget))` of `MatrixDomain T hT ι` into
`ℕ → 𝕜`. -/
noncomputable def matrixDomainToSeqLM (T : ℕ → ℕ → 𝕜) (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : MatrixDomain T hT ι →ₗ[𝕜] (ℕ → 𝕜) where
  toFun x := matrixTransform (triMatrixInv T) (ι x.toTarget)
  map_add' x y := by
    simp only [MatrixDomain.toTarget_add, map_add]
    exact matrixTransform_add (triMatrixInv T)
      (hT.triMatrixInv_isTriangleMatrix.isLowerTriangular.memCSSeq_mul _)
      (hT.triMatrixInv_isTriangleMatrix.isLowerTriangular.memCSSeq_mul _)
  map_smul' c x := by
    simp only [MatrixDomain.toTarget_smul, map_smul, RingHom.id_apply]
    exact matrixTransform_smul (triMatrixInv T) c
      (hT.triMatrixInv_isTriangleMatrix.isLowerTriangular.memCSSeq_mul _)

theorem matrixDomainToSeqLM_apply (T : ℕ → ℕ → 𝕜) (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (x : MatrixDomain T hT ι) :
    matrixDomainToSeqLM T hT ι x = matrixTransform (triMatrixInv T) (ι x.toTarget) := (rfl)

/-- Applying `T` to `matrixDomainToSeqLM T hT ι x` recovers `ι x.toTarget`. -/
@[simp]
theorem matrixTransform_matrixDomainToSeqLM (T : ℕ → ℕ → 𝕜) (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (x : MatrixDomain T hT ι) :
    matrixTransform T (matrixDomainToSeqLM T hT ι x) = ι x.toTarget :=
  hT.matrixTransform_triMatrixInv_right (ι x.toTarget)

/-- `matrixDomainToSeqLM` is injective whenever `ι` is injective. -/
theorem matrixDomainToSeqLM_injective {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T)
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hι : Function.Injective ι) :
    Function.Injective (matrixDomainToSeqLM T hT ι) := by
  intro x y hxy
  have hTxy := congrArg (matrixTransform T) hxy
  rw [matrixTransform_matrixDomainToSeqLM, matrixTransform_matrixDomainToSeqLM] at hTxy
  exact MatrixDomain.ext (hι hTxy)

/-- The sequence range of `MatrixDomain T hT ι` is precisely `matrixDomain T (Set.range ι)`. -/
theorem range_matrixDomainToSeqLM (T : ℕ → ℕ → 𝕜) (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) :
    Set.range (matrixDomainToSeqLM T hT ι) = matrixDomain T (Set.range ι) := by
  ext z
  rw [mem_matrixDomain_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨hT.isLowerTriangular.memCSSeq_mul _, x.toTarget,
      (matrixTransform_matrixDomainToSeqLM T hT ι x).symm⟩
  · rintro ⟨_, y, hy⟩
    refine ⟨⟨y⟩, ?_⟩
    rw [matrixDomainToSeqLM_apply, hy]
    exact hT.matrixTransform_triMatrixInv_left z

end MatrixDomainAPI

section MatrixDomainLinearEquiv

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The canonical linear equivalence `MatrixDomain T hT ι ≃ₗ[𝕜] E` (`x ↦ T x`). -/
def matrixDomainLinearEquiv (T : ℕ → ℕ → 𝕜) (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : MatrixDomain T hT ι ≃ₗ[𝕜] E where
  toFun := MatrixDomain.toTarget
  invFun := MatrixDomain.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem matrixDomainLinearEquiv_apply (T : ℕ → ℕ → 𝕜) (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (x : MatrixDomain T hT ι) :
    matrixDomainLinearEquiv T hT ι x = x.toTarget := (rfl)

@[simp]
theorem matrixDomainLinearEquiv_symm_apply (T : ℕ → ℕ → 𝕜) (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (y : E) :
    (matrixDomainLinearEquiv T hT ι).symm y = ⟨y⟩ := (rfl)

end MatrixDomainLinearEquiv

section MatrixDomainBanach

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Canonical isometric linear equivalence `MatrixDomain T hT ι ≃ₗᵢ[𝕜] E` (`x ↦ T x`,
inverse `y ↦ T⁻¹ (ι y)`). -/
def matrixDomainLinearIsometryEquiv (T : ℕ → ℕ → 𝕜) (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : MatrixDomain T hT ι ≃ₗᵢ[𝕜] E where
  toFun := MatrixDomain.toTarget
  invFun := MatrixDomain.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem matrixDomainLinearIsometryEquiv_apply (T : ℕ → ℕ → 𝕜) (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (x : MatrixDomain T hT ι) :
    matrixDomainLinearIsometryEquiv T hT ι x = x.toTarget := (rfl)

@[simp]
theorem matrixDomainLinearIsometryEquiv_symm_apply (T : ℕ → ℕ → 𝕜) (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (y : E) :
    (matrixDomainLinearIsometryEquiv T hT ι).symm y = ⟨y⟩ := (rfl)

/-- If `(E, ι)` is a BK-space and `T` is a triangle, then `MatrixDomain T hT ι` is a BK-space. -/
theorem isBKSpace_matrixDomain {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T)
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) :
    IsBKSpace (matrixDomainToSeqLM T hT ι) where
  injective := matrixDomainToSeqLM_injective hT hE.injective
  continuous_coord n := by
    have hfn : (fun x : MatrixDomain T hT ι ↦ matrixDomainToSeqLM T hT ι x n) =
        fun x ↦ ∑ k ∈ Finset.range (n + 1), triMatrixInv T n k * ι x.toTarget k := by
      ext x
      rw [matrixDomainToSeqLM_apply,
        hT.triMatrixInv_isTriangleMatrix.isLowerTriangular.matrixTransform_apply]
    rw [hfn]
    classical
    induction (Finset.range (n + 1)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hks ih =>
      have hterm : Continuous fun x : MatrixDomain T hT ι ↦
          triMatrixInv T n k * ι x.toTarget k :=
        continuous_const.mul
          ((hE.continuous_coord k).comp MatrixDomain.isometry_toTarget.continuous)
      simp_rw [Finset.sum_insert hks]
      exact hterm.add ih

/-- Transport a `SchauderBasis 𝕜 E` to a `SchauderBasis 𝕜 (MatrixDomain T hT ι)` via
`GeneralSchauderBasis.map`; the `k`-th basis vector has sequence `T⁻¹ (ι (b k))`. -/
noncomputable def matrixDomainSchauderBasis {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (b : SchauderBasis 𝕜 E) :
    SchauderBasis 𝕜 (MatrixDomain T hT ι) :=
  b.map (matrixDomainLinearIsometryEquiv T hT ι).symm.toContinuousLinearEquiv

@[simp]
theorem matrixDomainSchauderBasis_apply {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (b : SchauderBasis 𝕜 E) (k : ℕ) :
    matrixDomainSchauderBasis hT ι b k = ⟨b k⟩ := by
  simp [matrixDomainSchauderBasis]

/-- The sequence of the `k`-th transported basis vector is `T⁻¹ (ι (b k))`. -/
theorem matrixDomainToSeqLM_matrixDomainSchauderBasis {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (b : SchauderBasis 𝕜 E) (k : ℕ) :
    matrixDomainToSeqLM T hT ι (matrixDomainSchauderBasis hT ι b k) =
      matrixTransform (triMatrixInv T) (ι (b k)) := by
  rw [matrixDomainSchauderBasis_apply, matrixDomainToSeqLM_apply]

@[simp]
theorem matrixDomainSchauderBasis_coord_apply {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T)
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (b : SchauderBasis 𝕜 E) (k : ℕ) (x : MatrixDomain T hT ι) :
    (matrixDomainSchauderBasis hT ι b).coord k x = b.coord k x.toTarget := by
  simp [matrixDomainSchauderBasis]

end MatrixDomainBanach

end MatrixDomainSpace

/-! ### Section 3: Jarrah–Malkowsky metric-space basis transport -/

section MetricBasis

variable {𝕜 X Y : Type*}

/-- A sequence `b : ℕ → X` is a **topological / metric Schauder basis** of a topological module
`X` over `𝕜` if every `x : X` has a unique coefficient sequence `a : ℕ → 𝕜` whose partial sums
`∑ k < n, a k • b k` converge to `x`. -/
def IsMetricBasis [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    (b : ℕ → X) : Prop :=
  ∀ x : X, ∃! a : ℕ → 𝕜, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k • b k) atTop (𝓝 x)

/-- Definitional unfolding of `IsMetricBasis`. -/
theorem isMetricBasis_def [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    (b : ℕ → X) :
    IsMetricBasis (𝕜 := 𝕜) b ↔
      ∀ x : X, ∃! a : ℕ → 𝕜, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k • b k) atTop (𝓝 x) :=
  Iff.rfl

/-- Transport of `IsMetricBasis` along a linear homeomorphism. -/
theorem IsMetricBasis.map_of_linearHomeomorph [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {b : ℕ → X} (hb : IsMetricBasis (𝕜 := 𝕜) b) (e : X ≃ₗ[𝕜] Y)
    (he : Continuous e) (he' : Continuous e.symm) :
    IsMetricBasis (𝕜 := 𝕜) (fun k ↦ e (b k)) := by
  intro y
  obtain ⟨a, ha, huniq⟩ := hb (e.symm y)
  refine ⟨a, ?_, fun a' ha' ↦ ?_⟩
  · have h := (he.tendsto (e.symm y)).comp ha
    rw [e.apply_symm_apply] at h
    exact h.congr fun n ↦ by simp [map_sum, map_smul]
  · refine huniq a' ?_
    have h := (he'.tendsto y).comp ha'
    exact h.congr fun n ↦ by simp [map_sum, map_smul]

/-- Every `SchauderBasis 𝕜 E` on a normed space satisfies `IsMetricBasis`. -/
theorem SchauderBasis.isMetricBasis [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : SchauderBasis 𝕜 X) :
    IsMetricBasis (𝕜 := 𝕜) (b : ℕ → X) := by
  intro x
  refine ⟨fun k ↦ b.coord k x, by simpa only [SchauderBasis.proj_apply] using b.tendsto_proj x,
    fun a ha ↦ ?_⟩
  have hsum : HasSum (fun k ↦ a k • b k) x (SummationFilter.conditional ℕ) := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    exact ha
  exact funext fun k ↦ (b.coord_eq_of_hasSum hsum k).symm

/-- **Jarrah–Malkowsky metric-space basis transport**: for a triangle `T` and a linear metric
sequence space `(X, ι)`, transporting a basis `(b_k)` of `X` by `T⁻¹` produces a basis of
`MatrixDomain T hT ι`. -/
theorem isMetricBasis_matrixDomain [Field 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [MetricSpace X]
    {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T) (ι : X →ₗ[𝕜] (ℕ → 𝕜))
    {b : ℕ → X} (hb : IsMetricBasis (𝕜 := 𝕜) b) :
    IsMetricBasis (𝕜 := 𝕜) (fun k ↦ (⟨b k⟩ : MatrixDomain T hT ι)) := by
  let e : X ≃ₗ[𝕜] MatrixDomain T hT ι := (matrixDomainLinearEquiv T hT ι).symm
  have he : Continuous e := (Isometry.of_dist_eq (f := e) fun _ _ ↦ rfl).continuous
  have he' : Continuous e.symm := MatrixDomain.isometry_toTarget.continuous
  exact hb.map_of_linearHomeomorph e he he'

/-- Equivalence form of Jarrah–Malkowsky basis transport: `(b_k)` is a metric basis of `X` iff
`(T⁻¹ b_k)` is a metric basis of `MatrixDomain T hT ι`. -/
theorem isMetricBasis_iff_matrixDomain [Field 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [MetricSpace X]
    {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T) (ι : X →ₗ[𝕜] (ℕ → 𝕜)) (b : ℕ → X) :
    IsMetricBasis (𝕜 := 𝕜) b ↔
      IsMetricBasis (𝕜 := 𝕜) (fun k ↦ (⟨b k⟩ : MatrixDomain T hT ι)) := by
  constructor
  · exact isMetricBasis_matrixDomain hT ι
  · intro hb
    let e : MatrixDomain T hT ι ≃ₗ[𝕜] X := matrixDomainLinearEquiv T hT ι
    have he : Continuous e := MatrixDomain.isometry_toTarget.continuous
    have he' : Continuous e.symm :=
      (Isometry.of_dist_eq (f := e.symm) fun _ _ ↦ rfl).continuous
    simpa [e, matrixDomainLinearEquiv] using hb.map_of_linearHomeomorph e he he'

end MetricBasis

/-! ### Section 4: β-dual norms, Banach–Steinhaus functionals, and Closed-Graph matrix maps -/

section BetaDualAndMatrixCLM

variable {𝕜 E F : Type*}

/-- The `β`-dual norm `‖a‖_E^* = sup_{‖x‖ ≤ 1} ‖∑_{k=0}^∞ a_k x_k‖` of a sequence `a` relative
to a normed sequence space `(E, ι)`. -/
noncomputable def betaDualNorm [Semiring 𝕜] [TopologicalSpace 𝕜] [Norm 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (a : ℕ → 𝕜) : ℝ :=
  sSup ((fun x : E ↦ ‖seriesLim fun k ↦ a k * ι x k‖) '' Metric.closedBall (0 : E) 1)

theorem betaDualNorm_def [Semiring 𝕜] [TopologicalSpace 𝕜] [Norm 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (a : ℕ → 𝕜) :
    betaDualNorm ι a =
      sSup ((fun x : E ↦ ‖seriesLim fun k ↦ a k * ι x k‖) '' Metric.closedBall (0 : E) 1) :=
  (rfl)

/-- The `β`-dual norm is always nonnegative. -/
theorem betaDualNorm_nonneg [SeminormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (a : ℕ → 𝕜) : 0 ≤ betaDualNorm ι a :=
  Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _

section BetaDualClosure

variable [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]

/-- The `β`-dual is closed under pointwise addition. -/
theorem betaDual_add_mem {X : Set (ℕ → 𝕜)} {a b : ℕ → 𝕜}
    (ha : a ∈ betaDual X) (hb : b ∈ betaDual X) : a + b ∈ betaDual X :=
  mem_betaDual_iff.2 fun x hx ↦ by
    have hfn : (fun k ↦ (a + b) k * x k) = (fun k ↦ a k * x k) + (fun k ↦ b k * x k) := by
      ext k; simp [add_mul]
    rw [hfn]
    exact (mem_betaDual_iff.1 ha x hx).add (mem_betaDual_iff.1 hb x hx)

/-- The `β`-dual is closed under scalar multiplication. -/
theorem betaDual_smul_mem {X : Set (ℕ → 𝕜)} (c : 𝕜) {a : ℕ → 𝕜}
    (ha : a ∈ betaDual X) : c • a ∈ betaDual X :=
  mem_betaDual_iff.2 fun x hx ↦ by
    have hfn : (fun k ↦ (c • a) k * x k) = c • (fun k ↦ a k * x k) := by
      ext k; simp [mul_assoc]
    rw [hfn]
    exact (mem_betaDual_iff.1 ha x hx).smul c

end BetaDualClosure

private noncomputable def matrixTransformLM {𝕜 E F : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T2Space 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)} (hF : IsBKSpace ιF) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ιE) (Set.range ιF)) : E →ₗ[𝕜] F := by
  have hA' := memMatrixClass_iff.1 hA
  let f : E → F := fun x ↦ (hA'.2 (ιE x) ⟨x, rfl⟩).choose
  have hf (x : E) : ιF (f x) = matrixTransform A (ιE x) :=
    (hA'.2 (ιE x) ⟨x, rfl⟩).choose_spec
  exact
    { toFun := f
      map_add' x y := hF.injective <| by
        rw [map_add, hf, hf, hf, map_add]
        exact matrixTransform_add A (fun n ↦ mem_betaDual_iff.1 (hA'.1 n) (ιE x) ⟨x, rfl⟩)
          (fun n ↦ mem_betaDual_iff.1 (hA'.1 n) (ιE y) ⟨y, rfl⟩)
      map_smul' c x := hF.injective <| by
        rw [RingHom.id_apply, map_smul, hf, hf, map_smul]
        exact matrixTransform_smul A c (fun n ↦ mem_betaDual_iff.1 (hA'.1 n) (ιE x) ⟨x, rfl⟩) }

private theorem matrixTransformLM_apply {𝕜 E F : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T2Space 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)} (hF : IsBKSpace ιF) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ιE) (Set.range ιF)) (x : E) :
    ιF (matrixTransformLM hF hA x) = matrixTransform A (ιE x) :=
  ((memMatrixClass_iff.1 hA).2 (ιE x) ⟨x, rfl⟩).choose_spec

section BanachBetaDual

variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **Banach–Steinhaus continuity of `β`-dual functionals**: on a Banach BK-space `(E, ι)`,
every `a ∈ (range ι)^β` defines a continuous linear functional
`x ↦ seriesLim (fun k ↦ a k * ι x k)`. -/
noncomputable def betaDualCLM {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    {a : ℕ → 𝕜} (ha : a ∈ betaDual (Set.range ι)) : StrongDual 𝕜 E := by
  let f : ℕ → StrongDual 𝕜 E := fun N ↦ ∑ k ∈ Finset.range (N + 1), a k • hE.coordCLM k
  have hf_apply (N : ℕ) (x : E) : f N x = ∑ k ∈ Finset.range (N + 1), a k * ι x k := by
    simp [f, smul_eq_mul]
  have hf_tendsto (x : E) :
      Tendsto (fun N ↦ f N x) atTop (𝓝 (seriesLim fun k ↦ a k * ι x k)) := by
    simpa only [hf_apply] using (mem_betaDual_iff.1 ha (ι x) ⟨x, rfl⟩).tendsto_sum_seriesLim
  have hbdd : ∀ x : E, ∃ C : ℝ, ∀ N, ‖f N x‖ ≤ C := fun x ↦ by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _
      (hf_tendsto x))
    exact ⟨M, fun N ↦ hM (f N x) ⟨N, rfl⟩⟩
  let hC := banach_steinhaus hbdd
  let L : E →ₗ[𝕜] 𝕜 :=
    { toFun x := seriesLim fun k ↦ a k * ι x k
      map_add' x y := by
        have hfn : (fun k ↦ a k * ι (x + y) k) =
            (fun k ↦ a k * ι x k) + (fun k ↦ a k * ι y k) := by
          ext k; simp [mul_add]
        rw [hfn]
        exact seriesLim_add (mem_betaDual_iff.1 ha (ι x) ⟨x, rfl⟩)
          (mem_betaDual_iff.1 ha (ι y) ⟨y, rfl⟩)
      map_smul' c x := by
        have hfn : (fun k ↦ a k * ι (c • x) k) = c • (fun k ↦ a k * ι x k) := by
          ext k; simp [mul_left_comm]
        rw [hfn, RingHom.id_apply]
        exact seriesLim_smul c (mem_betaDual_iff.1 ha (ι x) ⟨x, rfl⟩) }
  exact LinearMap.mkContinuous L hC.choose fun x ↦
    le_of_tendsto (hf_tendsto x).norm <| Eventually.of_forall fun N ↦
      ((f N).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC.choose_spec N) (norm_nonneg x))

@[simp]
theorem betaDualCLM_apply {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    {a : ℕ → 𝕜} (ha : a ∈ betaDual (Set.range ι)) (x : E) :
    betaDualCLM hE ha x = seriesLim fun k ↦ a k * ι x k := (rfl)

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Closed-Graph Theorem for matrix operators between BK-spaces**: any matrix `A` mapping
`Set.range ιE` into `Set.range ιF` induces a continuous linear map `E →L[𝕜] F`. -/
noncomputable def matrixTransformCLM {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) (hF : IsBKSpace ιF) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ιE) (Set.range ιF)) : E →L[𝕜] F := by
  have hA' := memMatrixClass_iff.1 hA
  let L := matrixTransformLM hF hA
  refine { L with cont := L.continuous_of_seq_closed_graph fun u x y hux huy ↦ ?_ }
  refine hF.injective (funext fun n ↦ ?_)
  have h1 : Tendsto (fun m ↦ ιF (L (u m)) n) atTop (𝓝 (ιF y n)) :=
    ((hF.coordCLM n).continuous.tendsto y).comp huy
  have h2 : Tendsto (fun m ↦ ιF (L (u m)) n) atTop (𝓝 (ιF (L x) n)) := by
    have hrow : ∀ z : E, ιF (L z) n = betaDualCLM hE (hA'.1 n) z := fun z ↦ by
      rw [matrixTransformLM_apply, matrixTransform_apply, betaDualCLM_apply]
    simp_rw [hrow]
    exact ((betaDualCLM hE (hA'.1 n)).continuous.tendsto x).comp hux
  exact tendsto_nhds_unique h1 h2

@[simp]
theorem matrixTransformCLM_apply {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) (hF : IsBKSpace ιF) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ιE) (Set.range ιF)) (x : E) :
    ιF (matrixTransformCLM hE hF hA x) = matrixTransform A (ιE x) :=
  matrixTransformLM_apply hF hA x

end BanachBetaDual

section FrechetTarget

open scoped ComplexOrder

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsFrechetSpace 𝕜 F]

/-- **De Wilde Closed-Graph Theorem for matrix operators into FK-spaces**: any matrix `A` mapping a
Banach BK-space `(E, ιE)` into a Fréchet coordinate space (FK-space) `(F, ιF)` induces a continuous
linear map `E →L[𝕜] F`. -/
noncomputable def frechetMatrixTransformCLM
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) (hF : IsBKSpace ιF) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ιE) (Set.range ιF)) : E →L[𝕜] F := by
  have hFr : IsFrechetSpace 𝕜 F := inferInstance
  have hA' := memMatrixClass_iff.1 hA
  let L := matrixTransformLM hF hA
  have : IsUniformAddGroup F := hFr.isUniformAddGroup
  have : FirstCountableTopology F := hFr.firstCountableTopology
  have : T2Space F := hFr.t2Space
  have : CompleteSpace F := hFr.completeSpace
  let : Module ℝ F := Module.compHom F (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 F := ⟨fun r c x ↦ by
    rw [Algebra.smul_def]
    change (algebraMap ℝ 𝕜 r * c) • x = algebraMap ℝ 𝕜 r • (c • x)
    rw [mul_smul]⟩
  have : LocallyConvexSpace ℝ F := hFr.locallyConvexSpace
  have : WebbedSpace 𝕜 F := WebbedSpace.of_complete_firstCountable_polynormable
  let : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 E := ⟨fun r c x ↦ by
    rw [Algebra.smul_def]
    change (algebraMap ℝ 𝕜 r * c) • x = algebraMap ℝ 𝕜 r • (c • x)
    rw [mul_smul]⟩
  have hclosed : IsClosed (L.graph : Set (E × F)) := by
    have hgraph : (L.graph : Set (E × F)) =
        ⋂ n : ℕ, {p : E × F | betaDualCLM hE (hA'.1 n) p.1 = hF.coordCLM n p.2} := by
      ext ⟨x, y⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, betaDualCLM_apply, IsBKSpace.coordCLM_apply]
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
      constructor
      · intro h n
        dsimp only at h
        rw [h, matrixTransformLM_apply, matrixTransform_apply]
      · intro h
        refine hF.injective (funext fun n ↦ ?_)
        rw [matrixTransformLM_apply, matrixTransform_apply, ← h n]
    rw [hgraph]
    exact isClosed_iInter fun n ↦ isClosed_eq
      ((betaDualCLM hE (hA'.1 n)).continuous.comp continuous_fst)
      ((hF.coordCLM n).continuous.comp continuous_snd)
  exact { L with cont := L.continuous_of_isClosed_graph_webbed hclosed }

@[simp]
theorem frechetMatrixTransformCLM_apply
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) (hF : IsBKSpace ιF) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ιE) (Set.range ιF)) (x : E) :
    ιF (frechetMatrixTransformCLM hE hF hA x) = matrixTransform A (ιE x) :=
  matrixTransformLM_apply hF hA x

end FrechetTarget

section DenselyNormedBetaDual

variable [DenselyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- The operator norm of `betaDualCLM hE ha` equals `betaDualNorm ι a` over a densely normed
field (in particular over `ℝ` or `ℂ`). -/
theorem norm_betaDualCLM_eq_betaDualNorm {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    {a : ℕ → 𝕜} (ha : a ∈ betaDual (Set.range ι)) :
    ‖betaDualCLM hE ha‖ = betaDualNorm ι a := by
  have h := (betaDualCLM hE ha).sSup_unitClosedBall_eq_norm
  rw [← h, betaDualNorm_def]
  simp_rw [betaDualCLM_apply]

/-- `betaDualNorm ι a` equals the operator norm of `betaDualCLM hE ha`. -/
theorem betaDualNorm_eq_norm_betaDualCLM {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    {a : ℕ → 𝕜} (ha : a ∈ betaDual (Set.range ι)) :
    betaDualNorm ι a = ‖betaDualCLM hE ha‖ :=
  (norm_betaDualCLM_eq_betaDualNorm hE ha).symm

/-- Bound `‖∑ a_k x_k‖ ≤ betaDualNorm ι a * ‖x‖` for `a ∈ (range ι)^β`. -/
theorem norm_seriesLim_le_betaDualNorm_mul_norm {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    {a : ℕ → 𝕜} (ha : a ∈ betaDual (Set.range ι)) (x : E) :
    ‖seriesLim fun k ↦ a k * ι x k‖ ≤ betaDualNorm ι a * ‖x‖ := by
  rw [betaDualNorm_eq_norm_betaDualCLM hE ha, ← betaDualCLM_apply hE ha x]
  exact (betaDualCLM hE ha).le_opNorm x

/-- Positive homogeneity of `betaDualNorm` on `(range ι)^β`. -/
theorem betaDualNorm_smul {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) (c : 𝕜)
    {a : ℕ → 𝕜} (ha : a ∈ betaDual (Set.range ι)) :
    betaDualNorm ι (c • a) = ‖c‖ * betaDualNorm ι a := by
  have heq : betaDualCLM hE (betaDual_smul_mem c ha) = c • betaDualCLM hE ha := by
    ext x
    simp only [betaDualCLM_apply, smul_apply]
    have hfn : (fun k ↦ (c • a) k * ι x k) = c • (fun k ↦ a k * ι x k) := by
      ext k; simp [mul_assoc]
    rw [hfn]
    exact seriesLim_smul c (mem_betaDual_iff.1 ha (ι x) ⟨x, rfl⟩)
  rw [betaDualNorm_eq_norm_betaDualCLM hE (betaDual_smul_mem c ha),
    betaDualNorm_eq_norm_betaDualCLM hE ha, heq, norm_smul]

/-- Triangle inequality for `betaDualNorm` on `(range ι)^β`. -/
theorem betaDualNorm_add_le {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    {a b : ℕ → 𝕜} (ha : a ∈ betaDual (Set.range ι)) (hb : b ∈ betaDual (Set.range ι)) :
    betaDualNorm ι (a + b) ≤ betaDualNorm ι a + betaDualNorm ι b := by
  have heq : betaDualCLM hE (betaDual_add_mem ha hb) = betaDualCLM hE ha + betaDualCLM hE hb := by
    ext x
    simp only [betaDualCLM_apply, add_apply]
    have hfn : (fun k ↦ (a + b) k * ι x k) =
        (fun k ↦ a k * ι x k) + (fun k ↦ b k * ι x k) := by
      ext k; simp [add_mul]
    rw [hfn]
    exact seriesLim_add (mem_betaDual_iff.1 ha (ι x) ⟨x, rfl⟩)
      (mem_betaDual_iff.1 hb (ι x) ⟨x, rfl⟩)
  rw [betaDualNorm_eq_norm_betaDualCLM hE (betaDual_add_mem ha hb),
    betaDualNorm_eq_norm_betaDualCLM hE ha, betaDualNorm_eq_norm_betaDualCLM hE hb, heq]
  exact norm_add_le _ _

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Operator norm of a matrix map into any BK-space `(F, ιF)` carrying the supremum coordinate
norm: `‖L_A‖ = ⨆ n, betaDualNorm ιE (A n)`, and the row `β`-dual norms are bounded above. -/
theorem norm_matrixTransformCLM_of_supNorm {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) (hF : IsBKSpace ιF) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ιE) (Set.range ιF))
    (hsup : ∀ (y : F) (C : ℝ), 0 ≤ C → (‖y‖ ≤ C ↔ ∀ n, ‖ιF y n‖ ≤ C)) :
    BddAbove (Set.range fun n ↦ betaDualNorm ιE (A n)) ∧
      ‖matrixTransformCLM hE hF hA‖ = ⨆ n : ℕ, betaDualNorm ιE (A n) := by
  have hA' := memMatrixClass_iff.1 hA
  set L := matrixTransformCLM hE hF hA
  have hrow_le (n : ℕ) : betaDualNorm ιE (A n) ≤ ‖L‖ := by
    rw [betaDualNorm_eq_norm_betaDualCLM hE (hA'.1 n)]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x ↦ ?_
    have hcoord : ‖ιF (L x) n‖ ≤ ‖L x‖ := (hsup (L x) ‖L x‖ (norm_nonneg _)).1 le_rfl n
    rw [matrixTransformCLM_apply, matrixTransform_apply] at hcoord
    exact hcoord.trans (L.le_opNorm x)
  have hbdd : BddAbove (Set.range fun n ↦ betaDualNorm ιE (A n)) :=
    ⟨‖L‖, Set.forall_mem_range.2 hrow_le⟩
  refine ⟨hbdd, le_antisymm ?_ (ciSup_le hrow_le)⟩
  have hM0 : 0 ≤ ⨆ n : ℕ, betaDualNorm ιE (A n) :=
    (betaDualNorm_nonneg ιE (A 0)).trans (le_ciSup hbdd 0)
  refine ContinuousLinearMap.opNorm_le_bound L hM0 fun x ↦ ?_
  refine (hsup (L x) ((⨆ n : ℕ, betaDualNorm ιE (A n)) * ‖x‖) (by positivity)).2 fun n ↦ ?_
  rw [matrixTransformCLM_apply, matrixTransform_apply]
  exact (norm_seriesLim_le_betaDualNorm_mul_norm hE (hA'.1 n) x).trans
    (mul_le_mul_of_nonneg_right (le_ciSup hbdd n) (norm_nonneg x))

end DenselyNormedBetaDual

section SupNormTargets

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Boundedness of row `β`-dual norms for `A ∈ (E, ℓ_∞)`. -/
theorem bddAbove_betaDualNorm_of_memMatrixClass_lp_infty {ιE : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ιE) (Set.range (lpToSeqLM 𝕜 ∞))) :
    BddAbove (Set.range fun n ↦ betaDualNorm ιE (A n)) :=
  (norm_matrixTransformCLM_of_supNorm hE (isBKSpace_lp_infty 𝕜) hA fun y C hC ↦
    ⟨fun h n ↦ by
      rw [lpToSeqLM_apply]; exact (lp.norm_apply_le_norm ENNReal.top_ne_zero y n).trans h,
      fun h ↦ lp.norm_le_of_forall_le hC fun n ↦ by simpa [lpToSeqLM_apply] using h n⟩).1

/-- Characterization of `(E, ℓ_∞)` for any Banach BK-space `(E, ιE)`: `A ∈ (E, ℓ_∞)` iff every row
belongs to `E^β` and the row `β`-dual norms are uniformly bounded. -/
theorem memMatrixClass_lp_infty_iff {ιE : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A (Set.range ιE) (Set.range (lpToSeqLM 𝕜 ∞)) ↔
      (∀ n, A n ∈ betaDual (Set.range ιE)) ∧
        BddAbove (Set.range fun n ↦ betaDualNorm ιE (A n)) := by
  constructor
  · intro hA
    exact ⟨(memMatrixClass_iff.1 hA).1, bddAbove_betaDualNorm_of_memMatrixClass_lp_infty hE hA⟩
  · rintro ⟨hrow, M, hM⟩
    refine memMatrixClass_iff.2 ⟨hrow, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [range_lpToSeqLM_infty, Set.mem_ofPred_eq, memLInftySeq_def]
    refine ⟨M * ‖x‖, ?_⟩
    rintro _ ⟨n, rfl⟩; dsimp only; rw [matrixTransform_apply]
    exact (norm_seriesLim_le_betaDualNorm_mul_norm hE (hrow n) x).trans
      (mul_le_mul_of_nonneg_right (hM ⟨n, rfl⟩) (norm_nonneg x))

/-- Operator norm of `A ∈ (E, ℓ_∞)`: `‖L_A‖ = ⨆ n, betaDualNorm ιE (A n)`. -/
theorem norm_matrixTransformCLM_lp_infty {ιE : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ιE) (Set.range (lpToSeqLM 𝕜 ∞))) :
    ‖matrixTransformCLM hE (isBKSpace_lp_infty 𝕜) hA‖ = ⨆ n : ℕ, betaDualNorm ιE (A n) :=
  (norm_matrixTransformCLM_of_supNorm hE (isBKSpace_lp_infty 𝕜) hA fun y C hC ↦
    ⟨fun h n ↦ by
      rw [lpToSeqLM_apply]; exact (lp.norm_apply_le_norm ENNReal.top_ne_zero y n).trans h,
      fun h ↦ lp.norm_le_of_forall_le hC fun n ↦ by simpa [lpToSeqLM_apply] using h n⟩).2

/-- Operator norm of `A ∈ (E, c)`: `‖L_A‖ = ⨆ n, betaDualNorm ιE (A n)`. -/
theorem norm_matrixTransformCLM_convergentSeq {ιE : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ιE) (Set.range (cToSeqLM 𝕜))) :
    ‖matrixTransformCLM hE (isBKSpace_convergentSeq 𝕜) hA‖ = ⨆ n : ℕ, betaDualNorm ιE (A n) :=
  (norm_matrixTransformCLM_of_supNorm hE (isBKSpace_convergentSeq 𝕜) hA fun y C hC ↦
    ⟨fun h n ↦ by
      rw [cToSeqLM_apply]; exact (lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 n).trans h,
      fun h ↦ lp.norm_le_of_forall_le (f := y.1) hC fun n ↦ by
        simpa [cToSeqLM_apply] using h n⟩).2

/-- Operator norm of `A ∈ (E, c₀)`: `‖L_A‖ = ⨆ n, betaDualNorm ιE (A n)`. -/
theorem norm_matrixTransformCLM_c0 {ιE : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ιE) (Set.range (c0ToSeqLM 𝕜))) :
    ‖matrixTransformCLM hE (isBKSpace_c0 𝕜) hA‖ = ⨆ n : ℕ, betaDualNorm ιE (A n) :=
  (norm_matrixTransformCLM_of_supNorm hE (isBKSpace_c0 𝕜) hA fun y C hC ↦ by
    simpa only [c0ToSeqLM_apply] using ZeroAtInftyContinuousMap.norm_le (f := y) hC).2

end SupNormTargets

end BetaDualAndMatrixCLM

/-! ### Section 5: Closed-subspace criteria and triangular matrix-domain targets -/

section ClosedSubspaceAndTriangleTargets

section ClosedSubspaceCriterion

private theorem memMatrixClass_submodule_iff_of_schauderBasis_of_clm
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)}
    (hF : IsBKSpace ιF) (b : SchauderBasis 𝕜 E)
    {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F)) {A : ℕ → ℕ → 𝕜}
    (hCLM : MemMatrixClass A (Set.range ιE) (Set.range ιF) →
      ∃ L : E →L[𝕜] F, ∀ x, ιF (L x) = matrixTransform A (ιE x)) :
    MemMatrixClass A (Set.range ιE) (ιF '' (S : Set F)) ↔
      MemMatrixClass A (Set.range ιE) (Set.range ιF) ∧
        ∀ k : ℕ, matrixTransform A (ιE (b k)) ∈ ιF '' (S : Set F) := by
  constructor
  · intro hA
    have hA' := memMatrixClass_iff.1 hA
    refine ⟨memMatrixClass_iff.2 ⟨hA'.1, fun x hx ↦ let ⟨y, _, hy⟩ := hA'.2 x hx; ⟨y, hy⟩⟩,
      fun k ↦ hA'.2 (ιE (b k)) ⟨b k, rfl⟩⟩
  · rintro ⟨hAF, hb⟩
    obtain ⟨L, hL⟩ := hCLM hAF
    refine memMatrixClass_iff.2 ⟨(memMatrixClass_iff.1 hAF).1, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hLb (k : ℕ) : L (b k) ∈ S := by
      obtain ⟨y, hyS, hy⟩ := hb k
      have hEq : L (b k) = y := hF.injective (by rw [hL, hy])
      rwa [hEq]
    have hLproj (n : ℕ) : L (b.proj n x) ∈ S := by
      rw [SchauderBasis.proj_apply, map_sum]
      exact S.sum_mem fun k _ ↦ by
        rw [L.map_smul]; exact S.smul_mem _ (hLb k)
    have hLx : L x ∈ S :=
      hS.mem_of_tendsto ((L.continuous.tendsto x).comp (b.tendsto_proj x))
        (Eventually.of_forall hLproj)
    exact ⟨L x, hLx, hL x⟩

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **BK closed-subspace basis criterion**: if `(E, ιE)` has a `SchauderBasis`
`b` and `S` is a closed submodule of a Banach BK-space `(F, ιF)`, then `A ∈ (E, ιF '' S)` iff
`A ∈ (E, F)` and `A (ιE (b k)) ∈ ιF '' S` for all `k`. -/
theorem memMatrixClass_submodule_iff_of_schauderBasis
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) (hF : IsBKSpace ιF) (b : SchauderBasis 𝕜 E)
    {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F)) {A : ℕ → ℕ → 𝕜} :
    MemMatrixClass A (Set.range ιE) (ιF '' (S : Set F)) ↔
      MemMatrixClass A (Set.range ιE) (Set.range ιF) ∧
        ∀ k : ℕ, matrixTransform A (ιE (b k)) ∈ ιF '' (S : Set F) :=
  memMatrixClass_submodule_iff_of_schauderBasis_of_clm hF b hS fun hAF ↦
    ⟨matrixTransformCLM hE hF hAF, matrixTransformCLM_apply hE hF hAF⟩

end ClosedSubspaceCriterion

section FrechetClosedSubspaceCriterion

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsFrechetSpace 𝕜 F]

/-- **FK closed-subspace basis criterion**: if `(E, ιE)` is a Banach BK-space with a
`SchauderBasis` `b`, `(F, ιF)` is an FK-space (Fréchet coordinate space), and `S` is a closed
submodule of `F` (hence itself an FK-space by `IsFrechetSpace.submodule_of_isClosed`), then
`A ∈ (E, ιF '' S)` iff `A ∈ (E, F)` and `A (ιE (b k)) ∈ ιF '' S` for all `k`. -/
theorem memMatrixClass_submodule_iff_of_schauderBasis_of_isFrechetSpace
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) (hF : IsBKSpace ιF) (b : SchauderBasis 𝕜 E)
    {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F)) {A : ℕ → ℕ → 𝕜} :
    MemMatrixClass A (Set.range ιE) (ιF '' (S : Set F)) ↔
      MemMatrixClass A (Set.range ιE) (Set.range ιF) ∧
        ∀ k : ℕ, matrixTransform A (ιE (b k)) ∈ ιF '' (S : Set F) :=
  memMatrixClass_submodule_iff_of_schauderBasis_of_clm hF b hS fun hAF ↦
    ⟨frechetMatrixTransformCLM hE hF hAF,
      frechetMatrixTransformCLM_apply hE hF hAF⟩

end FrechetClosedSubspaceCriterion

section ClassicalClosedSubspaces

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Closed-subspace basis criterion for `c ⊂ ℓ_∞`: if `(E, ιE)` has a `SchauderBasis` `b`, then
`A ∈ (E, c)` iff `A ∈ (E, ℓ_∞)` and `A (ιE (b k)) ∈ c` for all `k`. -/
theorem memMatrixClass_convergentSeq_iff_of_schauderBasis
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ιE) (b : SchauderBasis 𝕜 E) {A : ℕ → ℕ → 𝕜} :
    MemMatrixClass A (Set.range ιE) {x | MemConvergentSeq x} ↔
      MemMatrixClass A (Set.range ιE) {x | MemLInftySeq x} ∧
        ∀ k : ℕ, MemConvergentSeq (matrixTransform A (ιE (b k))) := by
  have hImg : lpToSeqLM 𝕜 ∞ '' (ConvergentSeq 𝕜 : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) =
      {x | MemConvergentSeq x} := by
    rw [← range_cToSeqLM 𝕜]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, funext fun n ↦ by simp [cToSeqLM_apply, lpToSeqLM_apply]⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact ⟨y, hy, funext fun n ↦ by simp [cToSeqLM_apply, lpToSeqLM_apply]⟩
  rw [← hImg, ← range_lpToSeqLM_infty 𝕜]
  simpa only [hImg, Set.mem_ofPred_eq] using
    memMatrixClass_submodule_iff_of_schauderBasis hE (isBKSpace_lp_infty 𝕜) b
      (isClosed_convergentSeq 𝕜) (A := A)

/-- Closed-subspace basis criterion for `c₀ ⊂ ℓ_∞`: if `(E, ιE)` has a `SchauderBasis` `b`, then
`A ∈ (E, c₀)` iff `A ∈ (E, ℓ_∞)` and `A (ιE (b k)) ∈ c₀` for all `k`. -/
theorem memMatrixClass_c0_iff_of_schauderBasis
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ιE) (b : SchauderBasis 𝕜 E) {A : ℕ → ℕ → 𝕜} :
    MemMatrixClass A (Set.range ιE) {x | MemC0Seq x} ↔
      MemMatrixClass A (Set.range ιE) {x | MemLInftySeq x} ∧
        ∀ k : ℕ, MemC0Seq (matrixTransform A (ιE (b k))) := by
  let S₀ : Submodule 𝕜 (ConvergentSeq 𝕜) := LinearMap.ker (cLimCLM 𝕜).toLinearMap
  have hS₀_closed : IsClosed (S₀ : Set (ConvergentSeq 𝕜)) :=
    isClosed_eq (cLimCLM 𝕜).continuous continuous_const
  have hImg : cToSeqLM 𝕜 '' (S₀ : Set (ConvergentSeq 𝕜)) = {x | MemC0Seq x} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hfn : cToSeqLM 𝕜 y = (y.1 : ℕ → 𝕜) := funext fun n ↦ cToSeqLM_apply 𝕜 y n
      rw [Set.mem_ofPred_eq, memC0Seq_def, hfn]
      have h0 : cLimCLM 𝕜 y = 0 := hy
      simpa only [h0] using tendsto_cLimCLM 𝕜 y
    · intro hz
      rw [Set.mem_ofPred_eq] at hz
      have hconv : MemConvergentSeq z := hz.memConvergentSeq
      let y : ConvergentSeq 𝕜 :=
        ⟨⟨z, memℓp_infty ((memLInftySeq_def _).1 hconv.memLInftySeq)⟩,
          (mem_convergentSeq_iff 𝕜 _).2 hconv⟩
      refine ⟨y, cLimCLM_eq_of_tendsto 𝕜 ((memC0Seq_def z).1 hz),
        funext fun n ↦ cToSeqLM_apply 𝕜 y n⟩
  have hStep : MemMatrixClass A (Set.range ιE) {x | MemC0Seq x} ↔
      MemMatrixClass A (Set.range ιE) {x | MemConvergentSeq x} ∧
        ∀ k : ℕ, MemC0Seq (matrixTransform A (ιE (b k))) := by
    rw [← hImg, ← range_cToSeqLM 𝕜]
    simpa only [hImg, Set.mem_ofPred_eq] using
      memMatrixClass_submodule_iff_of_schauderBasis hE (isBKSpace_convergentSeq 𝕜) b
        hS₀_closed (A := A)
  rw [hStep, memMatrixClass_convergentSeq_iff_of_schauderBasis hE b]
  exact ⟨fun ⟨⟨hInf, _⟩, h0⟩ ↦ ⟨hInf, h0⟩,
    fun ⟨hInf, h0⟩ ↦ ⟨⟨hInf, fun k ↦ (h0 k).memConvergentSeq⟩, h0⟩⟩

end ClassicalClosedSubspaces

section TriangleTargetMatrixClass

variable {𝕜 : Type*}

private theorem memCSSeq_finset_sum [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    {ι : Type*} (s : Finset ι) (f : ι → ℕ → 𝕜) (hf : ∀ i ∈ s, MemCSSeq (f i)) :
    MemCSSeq fun k ↦ ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [memCSSeq_def]; exact ⟨0, by simp [tendsto_const_nhds]⟩
  | insert a s has ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun k ↦ ∑ i ∈ insert a s, f i k) = f a + fun k ↦ ∑ i ∈ s, f i k := by
      ext k; simp [Finset.sum_insert has]
    rw [hfn]
    exact h1.add h2

private theorem seriesLim_finset_sum [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [T2Space 𝕜] {ι : Type*} (s : Finset ι) (f : ι → ℕ → 𝕜) (hf : ∀ i ∈ s, MemCSSeq (f i)) :
    seriesLim (fun k ↦ ∑ i ∈ s, f i k) = ∑ i ∈ s, seriesLim (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using seriesLim_eq_of_tendsto (s := (0 : 𝕜)) (by simp)
  | insert a s has ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : MemCSSeq fun k ↦ ∑ i ∈ s, f i k :=
      memCSSeq_finset_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun k ↦ ∑ i ∈ insert a s, f i k) = f a + fun k ↦ ∑ i ∈ s, f i k := by
      ext k; simp [Finset.sum_insert has]
    rw [hfn, seriesLim_add h1 h2, Finset.sum_insert has,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

section TriangleTargetField

variable [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]

/-- If `T` is a triangle and every row of `triMatrixMul T A` belongs to `X^β`, then every row of
`A` automatically belongs to `X^β`. -/
theorem IsTriangleMatrix.row_mem_betaDual_of_triMatrixMul {T A : ℕ → ℕ → 𝕜}
    (hT : IsTriangleMatrix T) {X : Set (ℕ → 𝕜)}
    (hTA : ∀ n, SequenceSpace.triMatrixMul T A n ∈ betaDual X) (n : ℕ) :
    A n ∈ betaDual X := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine mem_betaDual_iff.2 fun x hx ↦ ?_
    have hsum_full : MemCSSeq fun k ↦ SequenceSpace.triMatrixMul T A n k * x k :=
      mem_betaDual_iff.1 (hTA n) x hx
    have hsum_prev : MemCSSeq fun k ↦ ∑ j ∈ Finset.range n, T n j * (A j k * x k) :=
      memCSSeq_finset_sum (Finset.range n) (fun j k ↦ T n j * (A j k * x k)) fun j hj ↦
        (mem_betaDual_iff.1 (ih j (Finset.mem_range.1 hj)) x hx).smul (T n j)
    have hsub : MemCSSeq fun k ↦ T n n * (A n k * x k) := by
      obtain ⟨s1, hs1⟩ := (memCSSeq_def _).1 hsum_full
      obtain ⟨s2, hs2⟩ := (memCSSeq_def _).1 hsum_prev
      refine (memCSSeq_def _).2 ⟨s1 - s2, (hs1.sub hs2).congr fun m ↦ ?_⟩
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [triMatrixMul_apply, Finset.sum_range_succ, add_mul, Finset.sum_mul]
      simp only [mul_assoc, add_sub_cancel_left]
    have hmul := hsub.smul (T n n)⁻¹
    have hfn : (T n n)⁻¹ • (fun k ↦ T n n * (A n k * x k)) = fun k ↦ A n k * x k := by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hT.diag_ne_zero n),
        one_mul]
    rwa [hfn] at hmul

variable [T2Space 𝕜]

/-- For lower-triangular `T`, `(T (A x))_n = ((T A) x)_n` whenever rows `j ≤ n` of `A` converge
on `x`. -/
theorem IsLowerTriangularMatrix.matrixTransform_matrixTransform_apply {T A : ℕ → ℕ → 𝕜}
    (hT : IsLowerTriangularMatrix T) {x : ℕ → 𝕜} {n : ℕ}
    (hx : ∀ j ≤ n, MemCSSeq fun k ↦ A j k * x k) :
    matrixTransform T (matrixTransform A x) n =
      matrixTransform (SequenceSpace.triMatrixMul T A) x n := by
  rw [hT.matrixTransform_apply, SequenceSpace.matrixTransform_apply]
  have hterms : ∀ j ∈ Finset.range (n + 1), MemCSSeq fun k ↦ T n j * (A j k * x k) :=
    fun j hj ↦ (hx j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))).smul (T n j)
  have h1 : (∑ j ∈ Finset.range (n + 1), T n j * matrixTransform A x j) =
      ∑ j ∈ Finset.range (n + 1), seriesLim fun k ↦ T n j * (A j k * x k) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [SequenceSpace.matrixTransform_apply, ← smul_eq_mul (T n j),
      ← seriesLim_smul (T n j) (hx j (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))]
    rfl
  rw [h1, ← seriesLim_finset_sum (Finset.range (n + 1)) _ hterms]
  exact congrArg seriesLim (funext fun k ↦ by
    simp only [triMatrixMul_apply, Finset.sum_mul, mul_assoc])

/-- **Triangle-target matrix equivalence**: for any triangle matrix `T`,
`A ∈ (X, Y_T)` if and only if `T A ∈ (X, Y)`. -/
theorem IsTriangleMatrix.memMatrixClass_matrixDomain_iff {T A : ℕ → ℕ → 𝕜}
    (hT : IsTriangleMatrix T) (X Y : Set (ℕ → 𝕜)) :
    MemMatrixClass A X (matrixDomain T Y) ↔
      MemMatrixClass (SequenceSpace.triMatrixMul T A) X Y := by
  constructor
  · intro hA
    have hA' := memMatrixClass_iff.1 hA
    refine memMatrixClass_iff.2 ⟨fun n ↦ mem_betaDual_iff.2 fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hterms : ∀ j ∈ Finset.range (n + 1), MemCSSeq fun k ↦ T n j * (A j k * x k) :=
        fun j _ ↦ (mem_betaDual_iff.1 (hA'.1 j) x hx).smul (T n j)
      have hfn : (fun k ↦ SequenceSpace.triMatrixMul T A n k * x k) =
          fun k ↦ ∑ j ∈ Finset.range (n + 1), T n j * (A j k * x k) := by
        ext k; simp only [triMatrixMul_apply, Finset.sum_mul, mul_assoc]
      rw [hfn]
      exact memCSSeq_finset_sum _ _ hterms
    · have heq : matrixTransform (SequenceSpace.triMatrixMul T A) x =
          matrixTransform T (matrixTransform A x) :=
        funext fun n ↦ (hT.isLowerTriangular.matrixTransform_matrixTransform_apply
          fun j _ ↦ mem_betaDual_iff.1 (hA'.1 j) x hx).symm
      rw [heq]
      exact (mem_matrixDomain_iff.1 (hA'.2 x hx)).2
  · intro hTA
    have hTA' := memMatrixClass_iff.1 hTA
    have hrow : ∀ n, A n ∈ betaDual X := hT.row_mem_betaDual_of_triMatrixMul hTA'.1
    refine memMatrixClass_iff.2 ⟨hrow, fun x hx ↦
      mem_matrixDomain_iff.2 ⟨hT.isLowerTriangular.memCSSeq_mul _, ?_⟩⟩
    have heq : matrixTransform T (matrixTransform A x) =
        matrixTransform (SequenceSpace.triMatrixMul T A) x :=
      funext fun n ↦ hT.isLowerTriangular.matrixTransform_matrixTransform_apply
        fun j _ ↦ mem_betaDual_iff.1 (hrow j) x hx
    rw [heq]
    exact hTA'.2 x hx

end TriangleTargetField

section TriangleTargetNorm

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Composing the matrix operator `E →L[𝕜] MatrixDomain T hT ιF` with the canonical isometry
`MatrixDomain T hT ιF ≃ₗᵢ[𝕜] F` yields the matrix operator `E →L[𝕜] F` for `triMatrixMul T A`. -/
theorem matrixDomainLinearIsometryEquiv_comp_matrixTransformCLM
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) (hF : IsBKSpace ιF)
    {T A : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T)
    (hA : MemMatrixClass A (Set.range ιE) (Set.range (matrixDomainToSeqLM T hT ιF)))
    (hTA : MemMatrixClass (triMatrixMul T A) (Set.range ιE) (Set.range ιF)) :
    (matrixDomainLinearIsometryEquiv T hT ιF).toLinearIsometry.toContinuousLinearMap.comp
        (matrixTransformCLM hE (isBKSpace_matrixDomain hT hF) hA) =
      matrixTransformCLM hE hF hTA := by
  ext x
  apply hF.injective
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, matrixDomainLinearIsometryEquiv_apply,
    matrixTransformCLM_apply]
  have h1 := matrixTransform_matrixDomainToSeqLM T hT ιF
    (matrixTransformCLM hE (isBKSpace_matrixDomain hT hF) hA x)
  rw [matrixTransformCLM_apply] at h1
  rw [← h1]
  exact funext fun n ↦ hT.isLowerTriangular.matrixTransform_matrixTransform_apply
    fun j _ ↦ mem_betaDual_iff.1 ((memMatrixClass_iff.1 hA).1 j) (ιE x) ⟨x, rfl⟩

/-- **Operator norm preservation for triangle targets**: the operator norm of `A : E → F_T` equals
the operator norm of `T A : E → F`. -/
theorem norm_matrixTransformCLM_matrixDomain
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) (hF : IsBKSpace ιF)
    {T A : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T)
    (hA : MemMatrixClass A (Set.range ιE) (Set.range (matrixDomainToSeqLM T hT ιF)))
    (hTA : MemMatrixClass (triMatrixMul T A) (Set.range ιE) (Set.range ιF)) :
    ‖matrixTransformCLM hE (isBKSpace_matrixDomain hT hF) hA‖ =
      ‖matrixTransformCLM hE hF hTA‖ := by
  let L := matrixTransformCLM hE (isBKSpace_matrixDomain hT hF) hA
  let e := matrixDomainLinearIsometryEquiv T hT ιF
  let eCLM := e.toLinearIsometry.toContinuousLinearMap
  rw [← matrixDomainLinearIsometryEquiv_comp_matrixTransformCLM hE hF hT hA hTA]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg (eCLM.comp L)) fun x ↦ ?_
    have h := (eCLM.comp L).le_opNorm x
    simpa only [eCLM, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, e.norm_map] using h
  · refine ContinuousLinearMap.opNorm_le_bound (eCLM.comp L) (norm_nonneg L) fun x ↦ ?_
    simpa only [eCLM, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, e.norm_map] using L.le_opNorm x

end TriangleTargetNorm

end TriangleTargetMatrixClass

end ClosedSubspaceAndTriangleTargets

end SequenceSpace
