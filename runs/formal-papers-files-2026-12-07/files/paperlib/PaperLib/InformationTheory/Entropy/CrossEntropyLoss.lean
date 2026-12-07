/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.MaxEnt.Gibbs
public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.SmoothActivations
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Binary and Categorical Cross-Entropy Loss Calculus

This module develops convexity, log-partition decomposition, nonnegativity, PMF bridge, and exact
preactivation gradient calculus for the canonical binary cross-entropy loss
`Optimization.binaryCrossEntropy`, categorical cross-entropy loss
`PaperLib.InformationTheory.crossEntropy`, and squared-error losses paired with the logistic
sigmoid and `PaperLib.InformationTheory.softmax` maps on finite state spaces:

1. **Sigmoid identities**: exponential-ratio formula `sigmoid_eq_exp_div` and derivative identity
   `deriv_sigmoid_eq` for `Real.sigmoid`.
2. **Convexity, decompositions, nonnegativity, and squared-error losses**:
   - `Optimization.convexOn_binaryCrossEntropy`: convexity of `Optimization.binaryCrossEntropy y`
     on `(0, 1)` for `y ∈ [0, 1]`.
   - `PaperLib.InformationTheory.crossEntropy` results: bridge to
     `InformationTheory.pmfCrossEntropy` via `pmfCrossEntropy_eq_ofReal_crossEntropy`,
     log-partition decomposition `crossEntropy_softmax_eq`, nonnegativity
     `crossEntropy_softmax_nonneg`, and non-degenerate witness
     `exists_crossEntropy_softmax_nonneg_witness`.
   - `InformationTheory.seLoss` and `InformationTheory.vecSeLoss`: scalar and finite-type squared
     error losses, nonnegativity, and vanishing on equal arguments.
3. **Activation–loss differentiability and exact gradients**:
   - Sigmoid + binary cross-entropy: `Optimization.hasDerivAt_binaryCrossEntropy_sigmoid`,
     `Optimization.differentiableAt_binaryCrossEntropy_sigmoid`, and
     `Optimization.deriv_binaryCrossEntropy_sigmoid`.
   - Softmax + categorical cross-entropy: `InformationTheory.hasFDerivAt_crossEntropy_softmax`,
     `InformationTheory.differentiableAt_crossEntropy_softmax`, and
     `InformationTheory.fderiv_crossEntropy_softmax_apply`.
   - Vector squared error: `InformationTheory.hasFDerivAt_vecSeLoss`,
     `InformationTheory.differentiableAt_vecSeLoss`, and `InformationTheory.fderiv_vecSeLoss_apply`.

## Main declarations

- `InformationTheory.sigmoid_eq_exp_div`, `InformationTheory.deriv_sigmoid_eq`
- `Optimization.convexOn_binaryCrossEntropy`
- `InformationTheory.pmfCrossEntropy_eq_ofReal_crossEntropy`,
  `InformationTheory.crossEntropy_softmax_eq`, `InformationTheory.crossEntropy_softmax_nonneg`,
  `InformationTheory.exists_crossEntropy_softmax_nonneg_witness`
- `InformationTheory.seLoss`, `InformationTheory.seLoss_def`, `InformationTheory.seLoss_apply`,
  `InformationTheory.seLoss_nonneg`, `InformationTheory.seLoss_self`
- `InformationTheory.vecSeLoss`, `InformationTheory.vecSeLoss_def`,
  `InformationTheory.vecSeLoss_apply`, `InformationTheory.vecSeLoss_nonneg`,
  `InformationTheory.vecSeLoss_self`
- `Optimization.hasDerivAt_binaryCrossEntropy_sigmoid`,
  `Optimization.differentiableAt_binaryCrossEntropy_sigmoid`,
  `Optimization.deriv_binaryCrossEntropy_sigmoid`
- `InformationTheory.hasFDerivAt_crossEntropy_softmax`,
  `InformationTheory.differentiableAt_crossEntropy_softmax`,
  `InformationTheory.fderiv_crossEntropy_softmax_apply`
- `InformationTheory.hasFDerivAt_vecSeLoss`, `InformationTheory.differentiableAt_vecSeLoss`,
  `InformationTheory.fderiv_vecSeLoss_apply`
-/

public section

open scoped BigOperators
open PaperLib.InformationTheory

namespace InformationTheory

/-! ### 1. Logistic Sigmoid Identities -/

section Sigmoid

/-- Exponential-ratio representation of the logistic sigmoid:
$\sigma(x) = e^x / (1 + e^x)$. -/
theorem sigmoid_eq_exp_div (x : ℝ) :
    Real.sigmoid x = Real.exp x / (1 + Real.exp x) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have hden : 1 + Real.exp x ≠ 0 := by positivity
  field_simp [hexp, hden]
  ring

/-- Derivative identity for the logistic sigmoid:
$\sigma'(x) = \sigma(x)(1 - \sigma(x))$. -/
theorem deriv_sigmoid_eq (x : ℝ) :
    deriv Real.sigmoid x = Real.sigmoid x * (1 - Real.sigmoid x) :=
  (Real.hasDerivAt_sigmoid x).deriv

end Sigmoid

end InformationTheory

/-! ### 2. Binary Cross-Entropy, Softmax Cross-Entropy, and Squared Error Losses -/

namespace Optimization

section BinaryCrossEntropy

/-- For any target $y \in [0, 1]$, $\hat{y} \mapsto \mathrm{BCE}(y, \hat{y})$ is convex on
the open interval $(0, 1)$. -/
theorem convexOn_binaryCrossEntropy {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (binaryCrossEntropy y) := by
  have hneglog : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ -Real.log t) := by
    refine neg_concaveOn_iff.mp ?_
    convert strictConcaveOn_log_Ioi.concaveOn using 1
    ext t
    exact neg_neg _
  have h1 : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ -Real.log t) :=
    hneglog.subset Set.Ioo_subset_Ioi_self (convex_Ioo 0 1)
  let g : ℝ →ᵃ[ℝ] ℝ :=
    { toFun := fun t ↦ 1 - t
      linear := -LinearMap.id
      map_vadd' := fun p v ↦ by simp [vadd_eq_add]; ring }
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ g ⁻¹' Set.Ioi (0 : ℝ) := fun t ht ↦ by
    simp [g, ht.2]
  have h2 : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ -Real.log (1 - t)) :=
    (hneglog.comp_affineMap g).subset hsub (convex_Ioo 0 1)
  have hcomb :
      ConvexOn ℝ (Set.Ioo (0 : ℝ) 1)
        ((fun t ↦ y • (-Real.log t)) + (fun t ↦ (1 - y) • (-Real.log (1 - t)))) :=
    (h1.smul hy0).add (h2.smul (sub_nonneg.mpr hy1))
  convert hcomb using 1
  ext t
  simp only [binaryCrossEntropy_eq_neg_add, Pi.add_apply, smul_eq_mul]
  ring

end BinaryCrossEntropy

end Optimization

namespace InformationTheory

section Losses

/-- Bridge from extended nonnegative PMF cross-entropy `pmfCrossEntropy` to `crossEntropy` on a
finite state space whenever `p.support ⊆ q.support`. -/
theorem pmfCrossEntropy_eq_ofReal_crossEntropy {X : Type*} [Fintype X] {p q : PMF X}
    (hsub : p.support ⊆ q.support) :
    pmfCrossEntropy p q =
      ENNReal.ofReal (crossEntropy (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)) := by
  rw [pmfCrossEntropy_fintype hsub, crossEntropy_def, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- When $\sum_{i \in Y} y_i = 1$, categorical cross-entropy composed with `softmax`
decomposes as $-\sum_{i \in Y} y_i u_i + \psi(1, u)$. -/
theorem crossEntropy_softmax_eq {Y : Type*} [Fintype Y] [Nonempty Y] {y : Y → ℝ}
    (hy : ∑ i : Y, y i = 1) (u : Y → ℝ) :
    crossEntropy y (softmax u) = -(∑ i : Y, y i * u i) + logPartition 1 u := by
  rw [crossEntropy_def]
  simp_rw [log_softmax, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy, one_mul]
  ring

/-- For any nonnegative target vector $y$ ($0 \le y_i$), categorical cross-entropy
evaluated at `softmax z` is nonnegative. -/
theorem crossEntropy_softmax_nonneg {Y : Type*} [Fintype Y] [Nonempty Y] {y : Y → ℝ}
    (hy : ∀ i : Y, 0 ≤ y i) (z : Y → ℝ) : 0 ≤ crossEntropy y (softmax z) := by
  rw [crossEntropy_def, neg_nonneg]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hlog : Real.log (softmax z i) ≤ 0 :=
    Real.log_nonpos (softmax_pos z i).le (softmax_le_one z i)
  exact mul_nonpos_of_nonneg_of_nonpos (hy i) hlog

/-- Scalar squared error loss: $\mathrm{SE}(y, \hat{y}) = (y - \hat{y})^2$. -/
@[expose] def seLoss (y yHat : ℝ) : ℝ :=
  (y - yHat) ^ 2

/-- Definitional unfolding of `InformationTheory.seLoss`. -/
lemma seLoss_def (y yHat : ℝ) : seLoss y yHat = (y - yHat) ^ 2 := rfl

/-- Pointwise evaluation of `InformationTheory.seLoss`. -/
@[simp, grind =] lemma seLoss_apply (y yHat : ℝ) : seLoss y yHat = (y - yHat) ^ 2 := rfl

/-- Scalar squared error is everywhere nonnegative. -/
theorem seLoss_nonneg (y yHat : ℝ) : 0 ≤ seLoss y yHat := by
  rw [seLoss_def]
  exact sq_nonneg _

/-- Squared error vanishes when the prediction equals the target. -/
theorem seLoss_self (y : ℝ) : seLoss y y = 0 := by
  simp

/-- Vector squared error loss on a finite label type $Y$:
$\mathrm{VSE}(y, \hat{y}) = \sum_{i \in Y} (y_i - \hat{y}_i)^2$. -/
@[expose] def vecSeLoss {Y : Type*} [Fintype Y] (y yHat : Y → ℝ) : ℝ :=
  ∑ i : Y, (y i - yHat i) ^ 2

/-- Definitional unfolding of `InformationTheory.vecSeLoss`. -/
lemma vecSeLoss_def {Y : Type*} [Fintype Y] (y yHat : Y → ℝ) :
    vecSeLoss y yHat = ∑ i : Y, (y i - yHat i) ^ 2 := rfl

/-- Pointwise evaluation of `InformationTheory.vecSeLoss`. -/
@[simp, grind =] lemma vecSeLoss_apply {Y : Type*} [Fintype Y] (y yHat : Y → ℝ) :
    vecSeLoss y yHat = ∑ i : Y, (y i - yHat i) ^ 2 := rfl

/-- Vector squared error is everywhere nonnegative. -/
theorem vecSeLoss_nonneg {Y : Type*} [Fintype Y] (y yHat : Y → ℝ) : 0 ≤ vecSeLoss y yHat := by
  rw [vecSeLoss_def]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Vector squared error vanishes when the prediction equals the target. -/
theorem vecSeLoss_self {Y : Type*} [Fintype Y] (y : Y → ℝ) : vecSeLoss y y = 0 := by
  simp

end Losses

end InformationTheory

/-! ### 3. Differentiability and Exact Gradient Formulas -/

namespace Optimization

section BinaryCrossEntropyDerivatives

/-- Exact derivative witness for `t ↦ binaryCrossEntropy y (Real.sigmoid t)` at `z`:
$\frac{d}{dz} \mathrm{BCE}(y, \sigma(z)) = -(y - \sigma(z))$. -/
theorem hasDerivAt_binaryCrossEntropy_sigmoid (y z : ℝ) :
    HasDerivAt (fun t ↦ binaryCrossEntropy y (Real.sigmoid t)) (-(y - Real.sigmoid z)) z := by
  have hsig : HasDerivAt Real.sigmoid (Real.sigmoid z * (1 - Real.sigmoid z)) z :=
    Real.hasDerivAt_sigmoid z
  have hpos : Real.sigmoid z ≠ 0 := (Real.sigmoid_pos z).ne'
  have hsub_pos : 1 - Real.sigmoid z ≠ 0 := sub_ne_zero.mpr (Real.sigmoid_lt_one z).ne'
  have hlog1 := (Real.hasDerivAt_log hpos).comp z hsig
  have hlog2 := (Real.hasDerivAt_log hsub_pos).comp z (hsig.const_sub 1)
  have hcomb :
      HasDerivAt (fun t ↦ binaryCrossEntropy y (Real.sigmoid t))
        (-(y * ((Real.sigmoid z)⁻¹ * (Real.sigmoid z * (1 - Real.sigmoid z))) +
          (1 - y) * ((1 - Real.sigmoid z)⁻¹ * -(Real.sigmoid z * (1 - Real.sigmoid z))))) z := by
    simp_rw [binaryCrossEntropy_eq_neg_add]
    exact ((hlog1.const_mul y).add (hlog2.const_mul (1 - y))).neg
  convert hcomb using 1
  field_simp [hpos, hsub_pos]
  ring

/-- Binary cross-entropy composed with `Real.sigmoid` is differentiable everywhere on `ℝ`. -/
theorem differentiableAt_binaryCrossEntropy_sigmoid (y z : ℝ) :
    DifferentiableAt ℝ (fun t ↦ binaryCrossEntropy y (Real.sigmoid t)) z :=
  (hasDerivAt_binaryCrossEntropy_sigmoid y z).differentiableAt

/-- Derivative of binary cross-entropy composed with `Real.sigmoid`:
$\frac{d}{dz} \mathrm{BCE}(y, \sigma(z)) = -(y - \sigma(z))$. -/
theorem deriv_binaryCrossEntropy_sigmoid (y z : ℝ) :
    deriv (fun t ↦ binaryCrossEntropy y (Real.sigmoid t)) z = -(y - Real.sigmoid z) :=
  (hasDerivAt_binaryCrossEntropy_sigmoid y z).deriv

end BinaryCrossEntropyDerivatives

end Optimization

namespace InformationTheory

section Derivatives

private lemma hasFDerivAt_coord {Y : Type*} (z : Y → ℝ) (i : Y) :
    HasFDerivAt (fun u : Y → ℝ ↦ u i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ ℝ) i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_partitionFun_one {Y : Type*} [Fintype Y] (z : Y → ℝ) :
    HasFDerivAt (fun u : Y → ℝ ↦ partitionFun 1 u)
      (∑ k : Y, Real.exp (z k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ ℝ) k) z := by
  have heq : (fun u : Y → ℝ ↦ partitionFun 1 u) = fun u ↦ ∑ k : Y, Real.exp (u k) := by
    ext u
    simp
  rw [heq]
  refine HasFDerivAt.fun_sum fun k _ ↦ ?_
  exact (Real.hasDerivAt_exp (z k)).comp_hasFDerivAt z (hasFDerivAt_coord z k)

/-- Exact Fréchet derivative of `u ↦ crossEntropy y (softmax u)` at `z` when `∑ i, y i = 1`. -/
theorem hasFDerivAt_crossEntropy_softmax {Y : Type*} [Fintype Y] [Nonempty Y]
    (y z : Y → ℝ) (hy : ∑ i : Y, y i = 1) :
    HasFDerivAt (fun u : Y → ℝ ↦ crossEntropy y (softmax u))
      ((-(∑ i : Y, y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ ℝ) i)) +
        (partitionFun 1 z)⁻¹ •
          (∑ k : Y, Real.exp (z k) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ ℝ) k)) z := by
  have heq :
      (fun u : Y → ℝ ↦ crossEntropy y (softmax u)) =
        fun u ↦ -(∑ i : Y, y i * u i) + logPartition 1 u :=
    funext (crossEntropy_softmax_eq hy)
  rw [heq]
  have hlin :
      HasFDerivAt (fun u : Y → ℝ ↦ -(∑ i : Y, y i * u i))
        (-(∑ i : Y, y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ ℝ) i)) z :=
    (HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_coord z i).const_mul (y i)).neg
  have hlse :
      HasFDerivAt (fun u : Y → ℝ ↦ logPartition 1 u)
        ((partitionFun 1 z)⁻¹ •
          (∑ k : Y, Real.exp (z k) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ ℝ) k)) z := by
    have hlogeq : (fun u : Y → ℝ ↦ logPartition 1 u) = fun u ↦ Real.log (partitionFun 1 u) :=
      funext (logPartition_def 1)
    rw [hlogeq]
    exact (Real.hasDerivAt_log (partitionFun_pos 1 z).ne').comp_hasFDerivAt z
      (hasFDerivAt_partitionFun_one z)
  exact hlin.add hlse

/-- Categorical cross-entropy composed with `softmax` is Fréchet differentiable at every logit
vector `z` whenever `∑ i, y i = 1`. -/
theorem differentiableAt_crossEntropy_softmax {Y : Type*} [Fintype Y] [Nonempty Y]
    (y z : Y → ℝ) (hy : ∑ i : Y, y i = 1) :
    DifferentiableAt ℝ (fun u : Y → ℝ ↦ crossEntropy y (softmax u)) z :=
  (hasFDerivAt_crossEntropy_softmax y z hy).differentiableAt

/-- Partial derivative of `u ↦ crossEntropy y (softmax u)` in the `j`-th coordinate direction
when `∑ i, y i = 1`:
$\partial_{z_j} H_\times(y, \sigma(z)) = -(y_j - \sigma(z)_j)$. -/
theorem fderiv_crossEntropy_softmax_apply {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (y z : Y → ℝ) (hy : ∑ i : Y, y i = 1) (j : Y) :
    fderiv ℝ (fun u : Y → ℝ ↦ crossEntropy y (softmax u)) z (Pi.single j 1) =
      -(y j - softmax z j) := by
  rw [(hasFDerivAt_crossEntropy_softmax y z hy).fderiv]
  simp only [add_apply, neg_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, softmax_apply, partitionFun_apply, one_mul]
  rw [inv_mul_eq_div]
  ring

/-- Exact Fréchet derivative of `u ↦ vecSeLoss y u` at `z`. -/
theorem hasFDerivAt_vecSeLoss {Y : Type*} [Fintype Y] (y z : Y → ℝ) :
    HasFDerivAt (fun u : Y → ℝ ↦ vecSeLoss y u)
      (∑ i : Y, (-2 * (y i - z i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ ℝ) i) z := by
  have heq : (fun u : Y → ℝ ↦ vecSeLoss y u) = fun u ↦ ∑ i : Y, (y i - u i) ^ 2 :=
    funext (vecSeLoss_def y)
  rw [heq]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hsub :
      HasFDerivAt (fun u : Y → ℝ ↦ y i - u i)
        (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ ℝ) i) z :=
    (hasFDerivAt_coord z i).const_sub (y i)
  have hpow := hsub.pow 2
  convert hpow using 1
  ext v
  simp only [smul_apply, neg_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Vector squared error `u ↦ vecSeLoss y u` is Fréchet differentiable everywhere. -/
theorem differentiableAt_vecSeLoss {Y : Type*} [Fintype Y] (y z : Y → ℝ) :
    DifferentiableAt ℝ (fun u : Y → ℝ ↦ vecSeLoss y u) z :=
  (hasFDerivAt_vecSeLoss y z).differentiableAt

/-- Partial derivative of `u ↦ vecSeLoss y u` in the `j`-th coordinate direction:
$\partial_{z_j} \mathrm{VSE}(y, z) = -2 (y_j - z_j)$. -/
theorem fderiv_vecSeLoss_apply {Y : Type*} [Fintype Y] [DecidableEq Y]
    (y z : Y → ℝ) (j : Y) :
    fderiv ℝ (fun u : Y → ℝ ↦ vecSeLoss y u) z (Pi.single j 1) = -2 * (y j - z j) := by
  rw [(hasFDerivAt_vecSeLoss y z).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Derivatives

/-! ### 4. Non-Degenerate Witness -/

section Witness

/-- Unconditional non-degenerate witness on `Fin 3` showing a valid probability target `y`
and logits `z` with strictly positive softmax cross-entropy `0 < crossEntropy y (softmax z)` and
nonnegative loss `0 ≤ crossEntropy y (softmax z)`. -/
theorem exists_crossEntropy_softmax_nonneg_witness :
    ∃ (y z : Fin 3 → ℝ),
      (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ 0 ≤ crossEntropy y (softmax z) ∧
        0 < crossEntropy y (softmax z) := by
  refine ⟨![1, 0, 0], ![0, 0, 0], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]
  · exact crossEntropy_softmax_nonneg (fun i ↦ by fin_cases i <;> norm_num) ![0, 0, 0]
  · have hsum : (∑ j : Fin 3, Real.exp ((![0, 0, 0] : Fin 3 → ℝ) j)) = 3 := by
      simp [Fin.sum_univ_three]
      norm_num
    have hsm : softmax ![0, 0, 0] (0 : Fin 3) = (3 : ℝ)⁻¹ := by
      rw [softmax_apply, hsum]
      norm_num
    rw [crossEntropy_def, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, one_mul, zero_mul, add_zero, hsm, Real.log_inv, neg_neg]
    exact Real.log_pos (by norm_num)

end Witness

end InformationTheory
