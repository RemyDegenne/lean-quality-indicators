module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Zimeng Wang, Xiaoming Yuan,
   Hangrui Yue, "A Single-Loop Stochastic Proximal Quasi-Newton Method for Large-Scale Nonsmooth
   Convex Optimization", arXiv:2409.16971, https://arxiv.org/abs/2409.16971 (Journal of Machine
   Learning Research, 2026). Original paper copyright (c) 2026 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.LimitedMemoryBFGS

import PaperLib.Optimization.FirstOrder.VariableMetricProx
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Dual Semismooth Newton Formulation and Spectral Bounds for Proximal Quasi-Newton Subproblems

This module formalizes Section 5.1 of `arXiv:2409.16971v3` (Song–Wang–Yuan–Yue, 2026, bundled
source `arxiv.tex`), together with the optimality residual characterization from Section 6.1.1
and the diagonal generalized Jacobian structural condition (Assumption 5.5).

## Main declarations

* **Subproblem and split reformulation**: `subproblemObj`, `splitObj`, `splitObj_self`,
  `isMinOn_splitObj_diag_iff`.
* **Counterexample and sharp repair for the shift threshold**: `paperAlphaBar`,
  `not_posDef_sub_smul_one_lt_paperAlphaBar`, `exists_norm_oblique_proj_gt_one`,
  `dotProduct_obliqueProj_mulVec_le`, `dotProduct_bfgsInvUpdate_mulVec_le`,
  `repairedInvUpperBound`, `repairedAlphaBar`, `posDef_sub_smul_one_of_inv_quad_le`,
  `posDef_sub_smul_one_of_lt_repairedAlphaBar`,
  `posDef_lbfgsCompact_sub_smul_one_of_lt_repairedAlphaBar`.
* **Dual objective, differentiability, and strong convexity**: `dualPsi`, `dualTheta`,
  `dualLambda`, `dualPsi_eq_neg_iInf`, `dualTheta_eq_neg_iInf`, `hasGradientAt_dualLambda`,
  `convexOn_dualLambda`, `strongConvexOn_dualLambda`.
* **Strong duality, primal recovery, line search, optimality residual, and generalized Jacobian**:
  `weak_duality_subproblem`, `primal_recovery_of_isMinOn_dualLambda`,
  `existsUnique_isMinOn_dualLambda`, `dualLineSearch`, `hasDerivAt_dualLineSearch`,
  `convexOn_dualLineSearch`, `optimalityResidual`, `isMinOn_subproblemObj_iff_fixedPoint`,
  `isMinOn_subproblemObj_iff_optimalityResidual_eq_zero`, `HasDiagZeroOneGenJacobian`.

## Source correspondence

Read against `arxiv.tex` (`arXiv:2409.16971v3`):

* Eq. (5.2) and Eq. (5.3) (Section 5.1):
  `subproblemObj`, `splitObj`, `splitObj_self`, `isMinOn_splitObj_diag_iff`.
* Proposition 5.1:
  `paperAlphaBar`, `not_posDef_sub_smul_one_lt_paperAlphaBar`,
  `exists_norm_oblique_proj_gt_one`, `dotProduct_obliqueProj_mulVec_le`,
  `dotProduct_bfgsInvUpdate_mulVec_le`, `repairedInvUpperBound`, `repairedAlphaBar`,
  `posDef_sub_smul_one_of_lt_repairedAlphaBar`,
  `posDef_lbfgsCompact_sub_smul_one_of_lt_repairedAlphaBar`.
* Eq. (5.7), Eq. (5.8), and Proposition 5.3:
  `dualPsi`, `dualTheta`, `dualLambda`, `dualPsi_eq_neg_iInf`, `dualTheta_eq_neg_iInf`,
  `hasGradientAt_dualLambda`, `convexOn_dualLambda`.
* Eq. (5.11) and Remark 5.4 after Algorithm 3:
  `weak_duality_subproblem`, `primal_recovery_of_isMinOn_dualLambda`,
  `existsUnique_isMinOn_dualLambda`, `dualLineSearch`, `hasDerivAt_dualLineSearch`,
  `convexOn_dualLineSearch`.
* Assumption 5.5:
  `HasDiagZeroOneGenJacobian`.
* Section 6.1.1:
  `optimalityResidual`, `isMinOn_subproblemObj_iff_fixedPoint`.

## Formalization notes

* Proposition 5.1 claims that for any `0 ≤ α < paperAlphaBar σ₀ s y`, the shifted
  L-BFGS Hessian `B - α • 1` is positive definite, asserting in its proof that the oblique
  projection `I - (y_i s_iᵀ) / (y_iᵀ s_i)` has singular values `{0, 1, …, 1}`. That singular-value
  claim holds only when `s_i` and `y_i` are collinear: in general the spectral norm squared of
  `I - (y sᵀ) / (yᵀ s)` equals `((sᵀ s) * (yᵀ y)) / (yᵀ s)² ≥ 1` (strictly greater than `1`
  whenever `s` and `y` are linearly independent). `not_posDef_sub_smul_one_lt_paperAlphaBar`
  exhibits an explicit strongly convex quadratic counterexample on `ℝ²` (`A = diag(9, 1)`,
  `s₀ = ![1, 3]`, `y₀ = ![9, 3]`, `σ₀ = 5`, `B₁ = A`, `paperAlphaBar = 45 / 34`, `α = 6 / 5`)
  where `0 < α < paperAlphaBar` yet `B₁ - α • 1` is indefinite, and
  `exists_norm_oblique_proj_gt_one` witnesses the failed contraction step directly. Incorporating
  the sharp oblique-projection factor `κ_i = ((s_iᵀ s_i) * (y_iᵀ y_i)) / (y_iᵀ s_i)²` yields the
  repaired threshold `repairedAlphaBar`, for which
  `posDef_lbfgsCompact_sub_smul_one_of_lt_repairedAlphaBar` establishes
  `(Optimization.lbfgsCompact σ₀ s y - α • 1).PosDef` unconditionally.
-/

public section

noncomputable section

open Matrix PaperLib.Optimization.FirstOrder Set
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_16971

/-! ### Helper lemmas for Euclidean inner products and positive definite matrices -/

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_toEuclideanLin_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
    dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    P.toEuclideanLin (Q.toEuclideanLin x) = (P * Q).toEuclideanLin x := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec]

private lemma inner_toEuclideanLin_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x.ofLp

private lemma inner_self_eq_dotProduct {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]

private lemma toEuclideanLin_mul_inv_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : EuclideanSpace ℝ ι) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin x) = x := by
  let _ : Invertible M := hM.isUnit.invertible
  rw [toEuclideanLin_mul_apply, Matrix.mul_inv_of_invertible]
  ext i
  simp [Matrix.toEuclideanLin]

/-! ### Primal subproblem and split reformulation -/

section Subproblem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The simplified proximal quasi-Newton subproblem objective
`x ↦ ⟪g, x⟫ + (1 / 2) * ⟪x, B x⟫ + θ(x)` in extended reals. -/
@[expose]
def subproblemObj (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι) : EReal :=
  ((⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, B.toEuclideanLin x⟫_ℝ : ℝ) : EReal) + θ x

/-- Defining formula for `subproblemObj`. -/
theorem subproblemObj_def (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι) :
    subproblemObj B g θ x =
      ((⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, B.toEuclideanLin x⟫_ℝ : ℝ) : EReal) + θ x := rfl

/-- The variable-splitting reformulation objective
`(x, z) ↦ ⟪g, x⟫ + (1 / 2) * ⟪x, (B - α • 1) x⟫ + (α / 2) * ‖z‖² + θ(z)`. -/
@[expose]
def splitObj (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (x z : EuclideanSpace ℝ ι) : EReal :=
  ((⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, (B - α • 1).toEuclideanLin x⟫_ℝ +
    (α / 2) * ‖z‖ ^ 2 : ℝ) : EReal) + θ z

/-- Defining formula for `splitObj`. -/
theorem splitObj_def (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (x z : EuclideanSpace ℝ ι) :
    splitObj B α g θ x z =
      ((⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, (B - α • 1).toEuclideanLin x⟫_ℝ +
        (α / 2) * ‖z‖ ^ 2 : ℝ) : EReal) + θ z := rfl

/-- On the diagonal `z = x`, the split objective `splitObj` coincides identically with
`subproblemObj`. -/
theorem splitObj_self (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι) :
    splitObj B α g θ x x = subproblemObj B g θ x := by
  unfold splitObj subproblemObj
  congr 2
  have hsub : (B - α • (1 : Matrix ι ι ℝ)).toEuclideanLin x = B.toEuclideanLin x - α • x := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Constrained minimization equivalence between Eq. (5.2) and Eq. (5.3):
`(xStar, xStar)` minimizes `(x, z) ↦ splitObj B α g θ x z` on `{p | p.1 = p.2}` iff `xStar`
minimizes `subproblemObj B g θ` on `Set.univ`. -/
theorem isMinOn_splitObj_diag_iff (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (xStar : EuclideanSpace ℝ ι) :
    IsMinOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ splitObj B α g θ p.1 p.2)
      {p | p.1 = p.2} (xStar, xStar) ↔
    IsMinOn (subproblemObj B g θ) Set.univ xStar := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_ofPred_eq,
    Set.mem_univ, true_implies]
  exact ⟨fun h x ↦ by simpa only [splitObj_self] using h (x, x) rfl,
    fun h ⟨x, z⟩ hxz ↦ by dsimp only at hxz ⊢; subst hxz; simpa only [splitObj_self] using h x⟩

end Subproblem

/-! ### Shift threshold: counterexample and sharp oblique-projection repair -/

section ShiftThreshold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unadjusted shift threshold formula
`(σ₀⁻¹ + ∑ i, (s i ⬝ᵥ s i) / (y i ⬝ᵥ s i))⁻¹` for selecting `α`. -/
@[expose]
def paperAlphaBar (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ)) : ℝ :=
  (σ₀⁻¹ + ∑ i : Fin m, (s i ⬝ᵥ s i) / (y i ⬝ᵥ s i))⁻¹

omit [DecidableEq ι] in
/-- Defining formula for `paperAlphaBar`. -/
theorem paperAlphaBar_def (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    paperAlphaBar σ₀ s y = (σ₀⁻¹ + ∑ i : Fin m, (s i ⬝ᵥ s i) / (y i ⬝ᵥ s i))⁻¹ := rfl

/-- Explicit counterexample showing that `0 < α < paperAlphaBar σ₀ s y` does not guarantee
positive definiteness of `B₁ - α • 1`, even for a strongly convex quadratic with `m = 1`
correction pair generated by the exact Hessian `A = diag(9, 1)`. -/
theorem not_posDef_sub_smul_one_lt_paperAlphaBar :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![9, 1]
    let s₀ : Fin 2 → ℝ := ![1, 3]
    let y₀ : Fin 2 → ℝ := A *ᵥ s₀
    let σ₀ : ℝ := (y₀ ⬝ᵥ y₀) / (y₀ ⬝ᵥ s₀)
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Optimization.bfgsUpdate (σ₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) s₀ y₀
    let α : ℝ := 6 / 5
    A.PosDef ∧
      0 < y₀ ⬝ᵥ s₀ ∧
      σ₀ = Optimization.lbfgsInitScale s₀ y₀ ∧
      σ₀ = 5 ∧
      B₁ = Optimization.lbfgsCompact σ₀ ![s₀] ![y₀] ∧
      B₁ = A ∧
      B₁⁻¹ = Optimization.bfgsInvUpdate (σ₀⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) s₀ y₀ ∧
      paperAlphaBar σ₀ ![s₀] ![y₀] = 45 / 34 ∧
      0 < α ∧
      α < paperAlphaBar σ₀ ![s₀] ![y₀] ∧
      (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ((B₁ - α • 1) *ᵥ ![0, 1]) = -1 / 5 ∧
      ¬ (B₁ - α • 1).PosDef := by
  intro A s₀ y₀ σ₀ B₁ α
  have hA_pd : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hy₀_eq : y₀ = ![9, 3] := by
    ext i
    fin_cases i <;> simp [y₀, A, s₀, mulVec_diagonal]
  have hys : y₀ ⬝ᵥ s₀ = 18 := by
    rw [hy₀_eq]; norm_num [s₀, dotProduct, Fin.sum_univ_two]
  have hyy : y₀ ⬝ᵥ y₀ = 90 := by
    rw [hy₀_eq]; norm_num [dotProduct, Fin.sum_univ_two]
  have hss : s₀ ⬝ᵥ s₀ = 10 := by
    norm_num [s₀, dotProduct, Fin.sum_univ_two]
  have hσ₀ : σ₀ = 5 := by
    dsimp only [σ₀]; rw [hyy, hys]; norm_num
  have hB₁_eq : B₁ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B₁, Optimization.bfgsUpdate_apply, hσ₀, hy₀_eq, s₀, A, dotProduct, mulVec,
        Fin.sum_univ_two] <;> norm_num
  have hB₀_pd : (σ₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    rw [hσ₀]
    exact (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
  have hs₀_ne : s₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp [s₀] at h0
  have hB₁_comp : B₁ = Optimization.lbfgsCompact σ₀ ![s₀] ![y₀] := by
    rw [Optimization.lbfgsCompact_eq_lbfgsPrimal (by linarith)
      (fun j ↦ by fin_cases j; exact hs₀_ne)
      (fun j ↦ by fin_cases j; simpa only [Fin.zero_eta, Matrix.cons_val_zero] using by linarith),
      Optimization.lbfgsPrimal_succ, Optimization.lbfgsPrimal_zero]
    rfl
  have hB₀_inv : (σ₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = σ₀⁻¹ • 1 := by
    rw [hσ₀]
    apply Matrix.inv_eq_left_inv
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    norm_num
  have hB₁_inv : B₁⁻¹ =
      Optimization.bfgsInvUpdate (σ₀⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) s₀ y₀ := by
    rw [← hB₀_inv]
    exact Optimization.inv_bfgsUpdate hB₀_pd hs₀_ne (by linarith)
  have hbar : paperAlphaBar σ₀ ![s₀] ![y₀] = 45 / 34 := by
    simp only [paperAlphaBar, Fin.sum_univ_one, Matrix.cons_val_zero, hσ₀, hss, hys]
    norm_num
  have hquad : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ((B₁ - α • 1) *ᵥ ![0, 1]) = -1 / 5 := by
    rw [hB₁_eq]
    simp only [A, α, sub_mulVec, smul_mulVec, one_mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mulVec_diagonal, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    norm_num
  have hnotpd : ¬ (B₁ - α • 1).PosDef := by
    intro hpd
    have he1_ne : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
      have h1 := congr_fun h 1
      simp at h1
    have hpos : 0 < (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ((B₁ - α • 1) *ᵥ ![0, 1]) := by
      simpa only [star_trivial] using hpd.dotProduct_mulVec_pos he1_ne
    linarith
  exact ⟨hA_pd, by linarith, rfl, hσ₀, hB₁_comp, hB₁_eq, hB₁_inv, hbar, by norm_num [α],
    by rw [hbar]; norm_num [α], hquad, hnotpd⟩

/-- Direct witness that the oblique projection `P = 1 - (1 / (y₀ ⬝ᵥ s₀)) • vecMulVec y₀ s₀`
is not nonexpansive in the Euclidean norm: at `u = ![0, 1]` (a unit vector),
`(P *ᵥ u) ⬝ᵥ (P *ᵥ u) = 5 / 2 > 1`. -/
theorem exists_norm_oblique_proj_gt_one :
    let s₀ : Fin 2 → ℝ := ![1, 3]
    let y₀ : Fin 2 → ℝ := ![9, 3]
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      1 - (1 / (y₀ ⬝ᵥ s₀)) • Matrix.vecMulVec y₀ s₀
    ∃ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 ∧ 1 < (P *ᵥ u) ⬝ᵥ (P *ᵥ u) := by
  intro s₀ y₀ P
  refine ⟨![0, 1], by norm_num [dotProduct, Fin.sum_univ_two], ?_⟩
  have hys : y₀ ⬝ᵥ s₀ = 18 := by norm_num [y₀, s₀, dotProduct, Fin.sum_univ_two]
  have hPu : P *ᵥ ![0, 1] = ![-3 / 2, 1 / 2] := by
    ext i
    fin_cases i <;>
      simp [P, y₀, s₀, sub_mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  rw [hPu]
  norm_num [dotProduct, Fin.sum_univ_two]

/-- **Sharp oblique-projection norm bound**: for `P = 1 - (1 / (y ⬝ᵥ s)) • vecMulVec y s` with
`y ⬝ᵥ s ≠ 0`, the squared Euclidean norm satisfies
`(P *ᵥ x) ⬝ᵥ (P *ᵥ x) ≤ (((s ⬝ᵥ s) * (y ⬝ᵥ y)) / (y ⬝ᵥ s) ^ 2) * (x ⬝ᵥ x)`. -/
theorem dotProduct_obliqueProj_mulVec_le {s y : ι → ℝ} (hys : y ⬝ᵥ s ≠ 0) (x : ι → ℝ) :
    let P : Matrix ι ι ℝ := 1 - (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y s
    let κ : ℝ := ((s ⬝ᵥ s) * (y ⬝ᵥ y)) / (y ⬝ᵥ s) ^ 2
    (P *ᵥ x) ⬝ᵥ (P *ᵥ x) ≤ κ * (x ⬝ᵥ x) := by
  intro P κ
  have hs_ne : s ≠ 0 := fun h ↦ hys (by simp [h])
  have hss : 0 < s ⬝ᵥ s := by
    have hnn : ∀ i, 0 ≤ s i * s i := fun i ↦ mul_self_nonneg (s i)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hs_ne
    exact Finset.sum_pos' (fun i _ ↦ hnn i) ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hPx : P *ᵥ x = x - ((s ⬝ᵥ x) / (y ⬝ᵥ s)) • y := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
    simp only [one_div, inv_mul_eq_div]
  set c : ℝ := (s ⬝ᵥ x) / (s ⬝ᵥ s)
  set w : ι → ℝ := x - c • s
  set a : ℝ := (y ⬝ᵥ s) / (s ⬝ᵥ s)
  set yperp : ι → ℝ := y - a • s
  have hsw : s ⬝ᵥ w = 0 := by
    simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, c]
    field_simp [hss.ne']
    ring
  have hsyperp : s ⬝ᵥ yperp = 0 := by
    simp only [yperp, dotProduct_sub, dotProduct_smul, smul_eq_mul, a, dotProduct_comm s y]
    field_simp [hss.ne']
    ring
  have hx_eq : x = c • s + w := by simp [w]
  have hy_eq : y = a • s + yperp := by simp [yperp]
  have hxx : x ⬝ᵥ x = c ^ 2 * (s ⬝ᵥ s) + w ⬝ᵥ w := by
    conv_lhs => rw [hx_eq]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hsw, dotProduct_comm w s, hsw]
    ring
  have hyy : y ⬝ᵥ y = a ^ 2 * (s ⬝ᵥ s) + yperp ⬝ᵥ yperp := by
    conv_lhs => rw [hy_eq]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hsyperp, dotProduct_comm yperp s, hsyperp]
    ring
  have hPx_simp : P *ᵥ x = w - (c / a) • yperp := by
    have ha_ne : a ≠ 0 := div_ne_zero hys hss.ne'
    have hcoeff : (s ⬝ᵥ x) / (y ⬝ᵥ s) = c / a := by
      simp only [c, a]; field_simp [hss.ne', hys]
    have hca : (c / a) * a = c := div_mul_cancel₀ c ha_ne
    rw [hPx, hcoeff, hx_eq, hy_eq, smul_add, smul_smul, hca]
    abel
  have hPx_sq : (P *ᵥ x) ⬝ᵥ (P *ᵥ x) =
      w ⬝ᵥ w - 2 * (c / a) * (yperp ⬝ᵥ w) + (c / a) ^ 2 * (yperp ⬝ᵥ yperp) := by
    simp only [hPx_simp, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, dotProduct_comm w yperp]
    ring
  have hcs : (yperp ⬝ᵥ w) ^ 2 ≤ (yperp ⬝ᵥ yperp) * (w ⬝ᵥ w) := by
    have h1 := Optimization.sq_dotProduct_mulVec_le_of_posDef
      (Matrix.PosDef.one (n := ι) (R := ℝ)) yperp w
    simpa only [one_mulVec] using h1
  have hys_sq : 0 < (y ⬝ᵥ s) ^ 2 := sq_pos_of_ne_zero hys
  rw [← sub_nonneg]
  have ha_eq : a * (s ⬝ᵥ s) = y ⬝ᵥ s := div_mul_cancel₀ (y ⬝ᵥ s) hss.ne'
  have ha_ne : a ≠ 0 := div_ne_zero hys hss.ne'
  have hident : (y ⬝ᵥ s) ^ 2 * (κ * (x ⬝ᵥ x) - (P *ᵥ x) ⬝ᵥ (P *ᵥ x)) =
      (s ⬝ᵥ s) * ((yperp ⬝ᵥ yperp) * (w ⬝ᵥ w) +
        (c * (y ⬝ᵥ s)) ^ 2 + 2 * (c * (y ⬝ᵥ s)) * (yperp ⬝ᵥ w)) := by
    dsimp only [κ]
    rw [hxx, hyy, hPx_sq]
    have hca : c / a * (y ⬝ᵥ s) = c * (s ⬝ᵥ s) := by
      rw [← ha_eq]; field_simp [ha_ne]
    calc (y ⬝ᵥ s) ^ 2 *
          ((s ⬝ᵥ s) * (a ^ 2 * (s ⬝ᵥ s) + yperp ⬝ᵥ yperp) / (y ⬝ᵥ s) ^ 2 *
            (c ^ 2 * (s ⬝ᵥ s) + w ⬝ᵥ w) -
          (w ⬝ᵥ w - 2 * (c / a) * (yperp ⬝ᵥ w) + (c / a) ^ 2 * (yperp ⬝ᵥ yperp)))
        = (s ⬝ᵥ s) * (a ^ 2 * (s ⬝ᵥ s) + yperp ⬝ᵥ yperp) * (c ^ 2 * (s ⬝ᵥ s) + w ⬝ᵥ w) -
            (y ⬝ᵥ s) ^ 2 * (w ⬝ᵥ w) +
            2 * ((c / a) * (y ⬝ᵥ s)) * (y ⬝ᵥ s) * (yperp ⬝ᵥ w) -
            ((c / a) * (y ⬝ᵥ s)) ^ 2 * (yperp ⬝ᵥ yperp) := by
          field_simp [hys]; ring
      _ = (s ⬝ᵥ s) * ((a * (s ⬝ᵥ s)) ^ 2 * c ^ 2 + (yperp ⬝ᵥ yperp) * (w ⬝ᵥ w)) +
            ((a * (s ⬝ᵥ s)) ^ 2 - (y ⬝ᵥ s) ^ 2) * (w ⬝ᵥ w) +
            2 * (c * (s ⬝ᵥ s)) * (y ⬝ᵥ s) * (yperp ⬝ᵥ w) := by
          rw [hca]; ring
      _ = (s ⬝ᵥ s) * ((yperp ⬝ᵥ yperp) * (w ⬝ᵥ w) +
            (c * (y ⬝ᵥ s)) ^ 2 + 2 * (c * (y ⬝ᵥ s)) * (yperp ⬝ᵥ w)) := by
          rw [ha_eq]; ring
  have hquad_nn : 0 ≤ (yperp ⬝ᵥ yperp) * (w ⬝ᵥ w) +
      (c * (y ⬝ᵥ s)) ^ 2 + 2 * (c * (y ⬝ᵥ s)) * (yperp ⬝ᵥ w) := by
    nlinarith [sq_nonneg (yperp ⬝ᵥ w + c * (y ⬝ᵥ s))]
  have hprod_nn : 0 ≤ (y ⬝ᵥ s) ^ 2 * (κ * (x ⬝ᵥ x) - (P *ᵥ x) ⬝ᵥ (P *ᵥ x)) := by
    rw [hident]
    exact mul_nonneg hss.le hquad_nn
  exact nonneg_of_mul_nonneg_right hprod_nn hys_sq

/-- **One-step inverse BFGS spectral upper bound**: if `H` is positive definite with
`x ⬝ᵥ (H *ᵥ x) ≤ M * (x ⬝ᵥ x)` for all `x` and `0 < y ⬝ᵥ s`, then for all `x`,
`x ⬝ᵥ (bfgsInvUpdate H s y *ᵥ x) ≤ (κ * M + (s ⬝ᵥ s) / (y ⬝ᵥ s)) * (x ⬝ᵥ x)` where
`κ = ((s ⬝ᵥ s) * (y ⬝ᵥ y)) / (y ⬝ᵥ s) ^ 2`. -/
theorem dotProduct_bfgsInvUpdate_mulVec_le {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {s y : ι → ℝ} {M : ℝ}
    (hH_ub : ∀ x : ι → ℝ, x ⬝ᵥ (H *ᵥ x) ≤ M * (x ⬝ᵥ x))
    (hys : 0 < y ⬝ᵥ s) (x : ι → ℝ) :
    let κ : ℝ := ((s ⬝ᵥ s) * (y ⬝ᵥ y)) / (y ⬝ᵥ s) ^ 2
    x ⬝ᵥ (Optimization.bfgsInvUpdate H s y *ᵥ x) ≤
      (κ * M + (s ⬝ᵥ s) / (y ⬝ᵥ s)) * (x ⬝ᵥ x) := by
  intro κ
  set P : Matrix ι ι ℝ := 1 - (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y s
  have hPz : P *ᵥ x = x - ((s ⬝ᵥ x) / (y ⬝ᵥ s)) • y := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
    simp only [one_div, inv_mul_eq_div]
  have hdecomp := Optimization.dotProduct_bfgsInvUpdate_mulVec_self H s y x
  dsimp only at hdecomp
  rw [hdecomp, ← hPz]
  have hM_nn : 0 ≤ M := by
    by_cases hs : s = 0
    · simp [hs] at hys
    · have hss_pos : 0 < s ⬝ᵥ s := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hs
        exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (s i))
          ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
      have hpos : 0 < s ⬝ᵥ (H *ᵥ s) := by
        simpa only [star_trivial] using hH.dotProduct_mulVec_pos hs
      have hle := hH_ub s
      nlinarith
  have h1 : (P *ᵥ x) ⬝ᵥ (H *ᵥ (P *ᵥ x)) ≤ M * ((P *ᵥ x) ⬝ᵥ (P *ᵥ x)) := hH_ub (P *ᵥ x)
  have h2 : (P *ᵥ x) ⬝ᵥ (P *ᵥ x) ≤ κ * (x ⬝ᵥ x) := dotProduct_obliqueProj_mulVec_le hys.ne' x
  have h3 : (s ⬝ᵥ x) ^ 2 / (y ⬝ᵥ s) ≤ ((s ⬝ᵥ s) / (y ⬝ᵥ s)) * (x ⬝ᵥ x) := by
    have hcs := Optimization.sq_dotProduct_mulVec_le_of_posDef
      (Matrix.PosDef.one (n := ι) (R := ℝ)) s x
    simp only [one_mulVec] at hcs
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hcs hys.le
  have h4 := mul_le_mul_of_nonneg_left h2 hM_nn
  linarith

/-- Sharp recursive upper bound on the largest eigenvalue of `Optimization.lbfgsInv σ₀ s y`. -/
@[expose]
def repairedInvUpperBound (σ₀ : ℝ) :
    ∀ {m : ℕ}, (Fin m → (ι → ℝ)) → (Fin m → (ι → ℝ)) → ℝ
  | 0, _, _ => σ₀⁻¹
  | m + 1, s, y =>
      let sLast := s (Fin.last m)
      let yLast := y (Fin.last m)
      let κ := ((sLast ⬝ᵥ sLast) * (yLast ⬝ᵥ yLast)) / (yLast ⬝ᵥ sLast) ^ 2
      κ * repairedInvUpperBound σ₀ (fun i : Fin m ↦ s i.castSucc)
        (fun i : Fin m ↦ y i.castSucc) + (sLast ⬝ᵥ sLast) / (yLast ⬝ᵥ sLast)

omit [DecidableEq ι] in
/-- Base case `m = 0` of `repairedInvUpperBound`. -/
theorem repairedInvUpperBound_zero (σ₀ : ℝ) (s y : Fin 0 → (ι → ℝ)) :
    repairedInvUpperBound σ₀ s y = σ₀⁻¹ := rfl

omit [DecidableEq ι] in
/-- Recursive step `m + 1` of `repairedInvUpperBound`. -/
theorem repairedInvUpperBound_succ (σ₀ : ℝ) {m : ℕ} (s y : Fin (m + 1) → (ι → ℝ)) :
    repairedInvUpperBound σ₀ s y =
      ((s (Fin.last m) ⬝ᵥ s (Fin.last m)) * (y (Fin.last m) ⬝ᵥ y (Fin.last m))) /
        (y (Fin.last m) ⬝ᵥ s (Fin.last m)) ^ 2 *
        repairedInvUpperBound σ₀ (fun i : Fin m ↦ s i.castSucc) (fun i : Fin m ↦ y i.castSucc) +
        (s (Fin.last m) ⬝ᵥ s (Fin.last m)) / (y (Fin.last m) ⬝ᵥ s (Fin.last m)) := rfl

/-- Repaired shift threshold `(repairedInvUpperBound σ₀ s y)⁻¹`. -/
@[expose]
def repairedAlphaBar (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ)) : ℝ :=
  (repairedInvUpperBound σ₀ s y)⁻¹

omit [DecidableEq ι] in
/-- Defining formula for `repairedAlphaBar`. -/
theorem repairedAlphaBar_def (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    repairedAlphaBar σ₀ s y = (repairedInvUpperBound σ₀ s y)⁻¹ := rfl

omit [DecidableEq ι] in
/-- Strict positivity of `repairedInvUpperBound` under `0 < σ₀` and positive curvature pairs. -/
theorem repairedInvUpperBound_pos {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ∀ {m : ℕ} (s y : Fin m → (ι → ℝ)),
      (∀ i, 0 < y i ⬝ᵥ s i) → 0 < repairedInvUpperBound σ₀ s y
  | 0, _, _, _ => inv_pos.mpr hσ₀
  | m + 1, s, y, hys => by
      dsimp only [repairedInvUpperBound]
      have hrec : 0 < repairedInvUpperBound σ₀ (fun i : Fin m ↦ s i.castSucc)
          (fun i : Fin m ↦ y i.castSucc) :=
        repairedInvUpperBound_pos hσ₀ _ _ fun i ↦ hys i.castSucc
      have hκ : 0 ≤ ((s (Fin.last m) ⬝ᵥ s (Fin.last m)) *
          (y (Fin.last m) ⬝ᵥ y (Fin.last m))) / (y (Fin.last m) ⬝ᵥ s (Fin.last m)) ^ 2 := by
        have hss : 0 ≤ s (Fin.last m) ⬝ᵥ s (Fin.last m) :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        have hyy : 0 ≤ y (Fin.last m) ⬝ᵥ y (Fin.last m) :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        positivity
      have hss_pos : 0 < s (Fin.last m) ⬝ᵥ s (Fin.last m) := by
        by_cases hs : s (Fin.last m) = 0
        · have h0 := hys (Fin.last m); simp [hs] at h0
        · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hs
          exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
            ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
      have hterm :
          0 < (s (Fin.last m) ⬝ᵥ s (Fin.last m)) / (y (Fin.last m) ⬝ᵥ s (Fin.last m)) :=
        div_pos hss_pos (hys (Fin.last m))
      nlinarith

omit [DecidableEq ι] in
/-- Strict positivity of `repairedAlphaBar`. -/
theorem repairedAlphaBar_pos {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {m : ℕ} (s y : Fin m → (ι → ℝ))
    (hys : ∀ i, 0 < y i ⬝ᵥ s i) : 0 < repairedAlphaBar σ₀ s y :=
  inv_pos.mpr (repairedInvUpperBound_pos hσ₀ s y hys)

/-- Recursive quadratic-form bound
`x ⬝ᵥ (Optimization.lbfgsInv σ₀ s y *ᵥ x) ≤ repairedInvUpperBound σ₀ s y * (x ⬝ᵥ x)`. -/
theorem dotProduct_lbfgsInv_mulVec_le {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ∀ {m : ℕ} (s y : Fin m → (ι → ℝ)),
      (∀ i, 0 < y i ⬝ᵥ s i) →
      ∀ x : ι → ℝ,
        x ⬝ᵥ (Optimization.lbfgsInv σ₀ s y *ᵥ x) ≤ repairedInvUpperBound σ₀ s y * (x ⬝ᵥ x)
  | 0, _, _, _, x => by
      simp only [Optimization.lbfgsInv_zero, repairedInvUpperBound, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul, le_refl]
  | m + 1, s, y, hys, x => by
      rw [Optimization.lbfgsInv_succ]
      have hH := Optimization.posDef_lbfgsInv hσ₀ (s := s ∘ Fin.castSucc) (y := y ∘ Fin.castSucc)
        (fun i ↦ hys i.castSucc)
      have hrec := dotProduct_lbfgsInv_mulVec_le hσ₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc)
        (fun i ↦ hys i.castSucc)
      exact dotProduct_bfgsInvUpdate_mulVec_le hH hrec (hys (Fin.last m)) x

/-- **General spectral shift characterization**: if `B.PosDef`, `0 < M`, and
`∀ x, x ⬝ᵥ (B⁻¹ *ᵥ x) ≤ M * (x ⬝ᵥ x)`, then `(B - α • 1).PosDef` for every `α < M⁻¹`. -/
theorem posDef_sub_smul_one_of_inv_quad_le {B : Matrix ι ι ℝ} (hB : B.PosDef) {M α : ℝ}
    (hM : 0 < M) (hinv : ∀ x : ι → ℝ, x ⬝ᵥ (B⁻¹ *ᵥ x) ≤ M * (x ⬝ᵥ x)) (hα : α < M⁻¹) :
    (B - α • 1).PosDef := by
  have hsymm : (B - α • (1 : Matrix ι ι ℝ)).IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, transpose_smul, transpose_one, hB.isHermitian.isSymm.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun x hx ↦ ?_
  rw [star_trivial]
  have hBx_pos : 0 < x ⬝ᵥ (B *ᵥ x) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hx
  have hxx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  let _ : Invertible B := hB.isUnit.invertible
  have hB_inv_B : B⁻¹ *ᵥ (B *ᵥ x) = x := by
    rw [mulVec_mulVec, Matrix.inv_mul_of_invertible, one_mulVec]
  have hcs := Optimization.sq_dotProduct_mulVec_le_of_posDef hB.inv x (B *ᵥ x)
  rw [hB_inv_B] at hcs
  have hmid : (B *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (B *ᵥ x) := dotProduct_comm _ _
  have hquad : (x ⬝ᵥ x) ^ 2 ≤ (M * (x ⬝ᵥ x)) * (x ⬝ᵥ (B *ᵥ x)) := by
    calc (x ⬝ᵥ x) ^ 2 ≤ (x ⬝ᵥ (B⁻¹ *ᵥ x)) * ((B *ᵥ x) ⬝ᵥ x) := hcs
      _ = (x ⬝ᵥ (B⁻¹ *ᵥ x)) * (x ⬝ᵥ (B *ᵥ x)) := by rw [hmid]
      _ ≤ (M * (x ⬝ᵥ x)) * (x ⬝ᵥ (B *ᵥ x)) :=
          mul_le_mul_of_nonneg_right (hinv x) hBx_pos.le
  have hMinv : M⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
    rw [← div_eq_inv_mul, div_le_iff₀ hM]
    have h1 : (x ⬝ᵥ x) * (x ⬝ᵥ x) ≤ (x ⬝ᵥ x) * (x ⬝ᵥ (B *ᵥ x) * M) := by
      linarith [show (x ⬝ᵥ x) ^ 2 = (x ⬝ᵥ x) * (x ⬝ᵥ x) by ring,
        show (M * (x ⬝ᵥ x)) * (x ⬝ᵥ (B *ᵥ x)) = (x ⬝ᵥ x) * (x ⬝ᵥ (B *ᵥ x) * M) by ring]
    exact le_of_mul_le_mul_left h1 hxx_pos
  have hsub : x ⬝ᵥ ((B - α • 1) *ᵥ x) = x ⬝ᵥ (B *ᵥ x) - α * (x ⬝ᵥ x) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hsub]
  nlinarith

/-- Positive definiteness of shifted inverse L-BFGS Hessian: for `0 < σ₀`, `∀ i, 0 < y i ⬝ᵥ s i`,
let `H_m = Optimization.lbfgsInv σ₀ s y` and `B_m = H_m⁻¹`. Then `0 < repairedAlphaBar σ₀ s y` and
for every `α < repairedAlphaBar σ₀ s y`, the shifted Hessian `B_m - α • 1` is positive definite. -/
theorem posDef_sub_smul_one_of_lt_repairedAlphaBar {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {m : ℕ} (s y : Fin m → (ι → ℝ)) (hys : ∀ i, 0 < y i ⬝ᵥ s i)
    {α : ℝ} (hα : α < repairedAlphaBar σ₀ s y) :
    let H_m := Optimization.lbfgsInv σ₀ s y
    let B_m := H_m⁻¹
    0 < repairedAlphaBar σ₀ s y ∧ (B_m - α • 1).PosDef := by
  intro H_m B_m
  refine ⟨repairedAlphaBar_pos hσ₀ s y hys, ?_⟩
  have hH_pd : H_m.PosDef := Optimization.posDef_lbfgsInv hσ₀ hys
  have hB_pd : B_m.PosDef := hH_pd.inv
  let _ : Invertible H_m := hH_pd.isUnit.invertible
  have hB_inv : B_m⁻¹ = H_m := Matrix.inv_inv_of_invertible H_m
  have hinv_ub : ∀ x : ι → ℝ, x ⬝ᵥ (B_m⁻¹ *ᵥ x) ≤ repairedInvUpperBound σ₀ s y * (x ⬝ᵥ x) := by
    intro x
    rw [hB_inv]
    exact dotProduct_lbfgsInv_mulVec_le hσ₀ s y hys x
  exact posDef_sub_smul_one_of_inv_quad_le hB_pd
    (repairedInvUpperBound_pos hσ₀ s y hys) hinv_ub hα

/-- Positive definiteness of shifted compact L-BFGS Hessian: for `0 < σ₀`, `∀ i, 0 < y i ⬝ᵥ s i`,
and `α < repairedAlphaBar σ₀ s y`, `0 < repairedAlphaBar σ₀ s y` and
`Optimization.lbfgsCompact σ₀ s y - α • 1` is positive definite. -/
theorem posDef_lbfgsCompact_sub_smul_one_of_lt_repairedAlphaBar {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {m : ℕ} (s y : Fin m → (ι → ℝ)) (hys : ∀ i, 0 < y i ⬝ᵥ s i)
    {α : ℝ} (hα : α < repairedAlphaBar σ₀ s y) :
    0 < repairedAlphaBar σ₀ s y ∧ (Optimization.lbfgsCompact σ₀ s y - α • 1).PosDef := by
  have hs : ∀ i, s i ≠ 0 := fun i hi ↦ by have h0 := hys i; simp [hi] at h0
  have hcomp : Optimization.lbfgsCompact σ₀ s y = Optimization.lbfgsPrimal σ₀ s y :=
    Optimization.lbfgsCompact_eq_lbfgsPrimal hσ₀ hs hys
  have hB_pd : (Optimization.lbfgsPrimal σ₀ s y).PosDef :=
    Optimization.posDef_lbfgsPrimal hσ₀ hs hys
  have hinv_eq : (Optimization.lbfgsPrimal σ₀ s y)⁻¹ = Optimization.lbfgsInv σ₀ s y :=
    Optimization.inv_lbfgsPrimal hσ₀ hs hys
  let _ : Invertible (Optimization.lbfgsPrimal σ₀ s y) := hB_pd.isUnit.invertible
  have heq : Optimization.lbfgsCompact σ₀ s y = (Optimization.lbfgsInv σ₀ s y)⁻¹ := by
    rw [hcomp, ← hinv_eq, Matrix.inv_inv_of_invertible]
  rw [heq]
  exact posDef_sub_smul_one_of_lt_repairedAlphaBar hσ₀ s y hys hα

end ShiftThreshold

/-! ### Dual objective, Moreau-Yosida representation, differentiability, and strong convexity -/

section DualObjective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Smooth quadratic dual component `Ψ(λ) = (1 / 2) * ⟪λ - g, (B - α • 1)⁻¹ (λ - g)⟫`. -/
@[expose]
def dualPsi (B : Matrix ι ι ℝ) (α : ℝ) (g lam : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪lam - g, (B - α • 1)⁻¹.toEuclideanLin (lam - g)⟫_ℝ

/-- Defining formula for `dualPsi`. -/
theorem dualPsi_def (B : Matrix ι ι ℝ) (α : ℝ) (g lam : EuclideanSpace ℝ ι) :
    dualPsi B α g lam = (1 / 2 : ℝ) * ⟪lam - g, (B - α • 1)⁻¹.toEuclideanLin (lam - g)⟫_ℝ := rfl

/-- Proximal dual component
`Θ(λ) = -moreauEnvelope θ α⁻¹ (-(α⁻¹ • λ)) + (1 / (2 * α)) * ‖λ‖²`. -/
@[expose]
def dualTheta (α : ℝ) (θ : EuclideanSpace ℝ ι → EReal) (lam : EuclideanSpace ℝ ι) : ℝ :=
  -TauCeti.moreauEnvelope θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lam)) + (1 / (2 * α)) * ‖lam‖ ^ 2

omit [DecidableEq ι] in
/-- Defining formula for `dualTheta`. -/
theorem dualTheta_def (α : ℝ) (θ : EuclideanSpace ℝ ι → EReal) (lam : EuclideanSpace ℝ ι) :
    dualTheta α θ lam =
      -TauCeti.moreauEnvelope θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lam)) + (1 / (2 * α)) * ‖lam‖ ^ 2 :=
  rfl

/-- Dual objective function `Λ(λ) = Ψ(λ) + Θ(λ)`. -/
@[expose]
def dualLambda (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (lam : EuclideanSpace ℝ ι) : ℝ :=
  dualPsi B α g lam + dualTheta α θ lam

/-- Defining formula for `dualLambda`. -/
theorem dualLambda_def (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (lam : EuclideanSpace ℝ ι) :
    dualLambda B α g θ lam = dualPsi B α g lam + dualTheta α θ lam := rfl

private lemma neg_dualPsi_le
    {B : Matrix ι ι ℝ} {α : ℝ} (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef)
    (g lam x : EuclideanSpace ℝ ι) :
    -dualPsi B α g lam ≤
      (1 / 2 : ℝ) * ⟪x, (B - α • 1).toEuclideanLin x⟫_ℝ + ⟪g, x⟫_ℝ - ⟪lam, x⟫_ℝ := by
  set Bα := B - α • (1 : Matrix ι ι ℝ)
  set xStar : EuclideanSpace ℝ ι := Bα⁻¹.toEuclideanLin (lam - g)
  have hsymm : Bα.IsSymm := hBα.isHermitian.isSymm
  have hsymm_inv : Bα⁻¹.IsSymm := hBα.inv.isHermitian.isSymm
  have hBαx : Bα.toEuclideanLin xStar = lam - g := toEuclideanLin_mul_inv_cancel hBα (lam - g)
  have hexpand : ⟪x - xStar, Bα.toEuclideanLin (x - xStar)⟫_ℝ =
      ⟪x, Bα.toEuclideanLin x⟫_ℝ - 2 * ⟪x, lam - g⟫_ℝ +
        ⟪lam - g, Bα⁻¹.toEuclideanLin (lam - g)⟫_ℝ := by
    have h1 : ⟪xStar, Bα.toEuclideanLin xStar⟫_ℝ =
        ⟪lam - g, Bα⁻¹.toEuclideanLin (lam - g)⟫_ℝ := by
      rw [hBαx, real_inner_comm]
    have h2 : ⟪x, Bα.toEuclideanLin xStar⟫_ℝ = ⟪x, lam - g⟫_ℝ := by rw [hBαx]
    have h3 : ⟪xStar, Bα.toEuclideanLin x⟫_ℝ = ⟪x, lam - g⟫_ℝ := by
      rw [inner_toEuclideanLin_comm hsymm xStar x, hBαx]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]
    ring
  have hlin : ⟪x, lam - g⟫_ℝ = ⟪lam, x⟫_ℝ - ⟪g, x⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm x lam, real_inner_comm x g]
  have hnn := inner_toEuclideanLin_nonneg hBα.posSemidef (x - xStar)
  rw [hexpand, hlin] at hnn
  have hdual : dualPsi B α g lam =
      (1 / 2 : ℝ) * ⟪lam - g, Bα⁻¹.toEuclideanLin (lam - g)⟫_ℝ := rfl
  linarith

/-- Variational characterization of `dualPsi`: when `(B - α • 1).PosDef`,
`-dualPsi B α g lam = ⨅ x, (1 / 2) * ⟪x, (B - α • 1) x⟫ + ⟪g, x⟫ - ⟪lam, x⟫`,
attained at `x* = (B - α • 1)⁻¹ (lam - g)`. -/
theorem dualPsi_eq_neg_iInf {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (g lam : EuclideanSpace ℝ ι) :
    -dualPsi B α g lam =
      ⨅ x : EuclideanSpace ℝ ι,
        (1 / 2 : ℝ) * ⟪x, (B - α • 1).toEuclideanLin x⟫_ℝ + ⟪g, x⟫_ℝ - ⟪lam, x⟫_ℝ := by
  set Bα := B - α • (1 : Matrix ι ι ℝ)
  set f : EuclideanSpace ℝ ι → ℝ := fun x ↦
    (1 / 2 : ℝ) * ⟪x, Bα.toEuclideanLin x⟫_ℝ + ⟪g, x⟫_ℝ - ⟪lam, x⟫_ℝ
  set xStar : EuclideanSpace ℝ ι := Bα⁻¹.toEuclideanLin (lam - g)
  have hBαx : Bα.toEuclideanLin xStar = lam - g := toEuclideanLin_mul_inv_cancel hBα (lam - g)
  have hfxStar : f xStar = -dualPsi B α g lam := by
    dsimp only [f]
    rw [hBαx]
    have h1 : ⟪g, xStar⟫_ℝ - ⟪lam, xStar⟫_ℝ = -⟪lam - g, xStar⟫_ℝ := by
      rw [inner_sub_left]; ring
    have h2 : ⟪xStar, lam - g⟫_ℝ = ⟪lam - g, xStar⟫_ℝ := real_inner_comm (lam - g) xStar
    have h3 : dualPsi B α g lam = (1 / 2 : ℝ) * ⟪lam - g, xStar⟫_ℝ := rfl
    linarith
  have hle : ∀ x : EuclideanSpace ℝ ι, -dualPsi B α g lam ≤ f x := neg_dualPsi_le hBα g lam
  symm
  refine le_antisymm ?_ (le_ciInf hle)
  calc ⨅ x : EuclideanSpace ℝ ι, f x ≤ f xStar :=
      ciInf_le ⟨-dualPsi B α g lam, Set.forall_mem_range.2 hle⟩ xStar
    _ = -dualPsi B α g lam := hfxStar

omit [DecidableEq ι] in
private lemma iInf_z_theta_eq
    {α : ℝ} (hα : 0 < α) (θ : EuclideanSpace ℝ ι → EReal) (lam : EuclideanSpace ℝ ι) :
    let τ : ℝ≥0 := Real.toNNReal α⁻¹
    let u : EuclideanSpace ℝ ι := -(α⁻¹ • lam)
    (⨅ z : EuclideanSpace ℝ ι, (((α / 2) * ‖z‖ ^ 2 + ⟪lam, z⟫_ℝ : ℝ) : EReal) + θ z) =
      TauCeti.moreauYosida θ τ u - ((1 / (2 * α) * ‖lam‖ ^ 2 : ℝ) : EReal) := by
  intro τ u
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hα)
  have hτ_coe : (τ : ℝ) = α⁻¹ := Real.coe_toNNReal _ (inv_pos.mpr hα).le
  set c : ℝ := 1 / (2 * α) * ‖lam‖ ^ 2
  have hident : ∀ z : EuclideanSpace ℝ ι,
      (((α / 2) * ‖z‖ ^ 2 + ⟪lam, z⟫_ℝ : ℝ) : EReal) + θ z =
        (θ z + ((‖u - z‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) - (c : EReal) := by
    intro z
    have hnorm : ‖u - z‖ ^ 2 = ‖z‖ ^ 2 + 2 * α⁻¹ * ⟪lam, z⟫_ℝ + α⁻¹ ^ 2 * ‖lam‖ ^ 2 := by
      rw [show u - z = -(z + α⁻¹ • lam) by simp [u]; abel, norm_neg, norm_add_sq_real,
        real_inner_smul_right, real_inner_comm z lam, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hα).le, mul_pow]
      ring
    have hreal : (α / 2) * ‖z‖ ^ 2 + ⟪lam, z⟫_ℝ = ‖u - z‖ ^ 2 / (2 * (τ : ℝ)) - c := by
      rw [hnorm, hτ_coe]
      dsimp only [c]
      field_simp [hα.ne']
      ring
    rw [hreal, EReal.coe_sub]
    calc (((‖u - z‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) - (c : EReal)) + θ z
        = ((‖u - z‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) + θ z - (c : EReal) :=
            EReal.sub_coe_add_eq_add_sub _ _ c
      _ = (θ z + ((‖u - z‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) - (c : EReal) := by
            rw [add_comm _ (θ z)]
  have hmy_eq : TauCeti.moreauYosida θ τ u =
      ⨅ z : EuclideanSpace ℝ ι, θ z + ((‖u - z‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    rw [TauCeti.moreauYosida_eq_iInf]
    refine iInf_congr fun z ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm]
  simp_rw [hident]
  rw [EReal.iInf_sub_coe, ← hmy_eq]

omit [DecidableEq ι] in
/-- **Moreau-Yosida variational characterization of `dualTheta`**: for `0 < α` and proper
lower semicontinuous `θ` with convex real epigraph,
`-dualTheta α θ lam = (⨅ z, ((α / 2) * ‖z‖² + ⟪lam, z⟫ : EReal) + θ z).toReal`,
attained at `z* = TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lam))`. -/
theorem dualTheta_eq_neg_iInf {α : ℝ} (hα : 0 < α) {θ : EuclideanSpace ℝ ι → EReal}
    (hθ : TauCeti.IsProper θ) (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) (lam : EuclideanSpace ℝ ι) :
    -dualTheta α θ lam =
      (⨅ z : EuclideanSpace ℝ ι,
        (((α / 2) * ‖z‖ ^ 2 + ⟪lam, z⟫_ℝ : ℝ) : EReal) + θ z).toReal := by
  set τ : ℝ≥0 := Real.toNNReal α⁻¹
  set u : EuclideanSpace ℝ ι := -(α⁻¹ • lam)
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hα)
  have hi := iInf_z_theta_eq hα θ lam
  dsimp only at hi
  rw [hi, ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hθ hconv hlsc hτ u, ← EReal.coe_sub,
    EReal.toReal_coe]
  simp only [dualTheta]
  ring

omit [DecidableEq ι] in
private lemma neg_dualTheta_le
    {α : ℝ} (hα : 0 < α) {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) (lam z : EuclideanSpace ℝ ι) (hz : θ z ≠ ⊤) :
    -dualTheta α θ lam ≤ (α / 2) * ‖z‖ ^ 2 + ⟪lam, z⟫_ℝ + (θ z).toReal := by
  set τ : ℝ≥0 := Real.toNNReal α⁻¹
  set u : EuclideanSpace ℝ ι := -(α⁻¹ • lam)
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hα)
  have hτ_coe : (τ : ℝ) = α⁻¹ := Real.coe_toNNReal _ (inv_pos.mpr hα).le
  have hle := TauCeti.moreauEnvelope_le_toReal_add_div hθ hconv hlsc hτ u hz
  have hnorm : ‖u - z‖ ^ 2 = ‖z‖ ^ 2 + 2 * α⁻¹ * ⟪lam, z⟫_ℝ + α⁻¹ ^ 2 * ‖lam‖ ^ 2 := by
    rw [show u - z = -(z + α⁻¹ • lam) by simp [u]; abel, norm_neg, norm_add_sq_real,
      real_inner_smul_right, real_inner_comm z lam, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hα).le, mul_pow]
    ring
  have hreal : ‖u - z‖ ^ 2 / (2 * (τ : ℝ)) =
      (α / 2) * ‖z‖ ^ 2 + ⟪lam, z⟫_ℝ + (1 / (2 * α)) * ‖lam‖ ^ 2 := by
    rw [hnorm, hτ_coe]
    field_simp [hα.ne']
  rw [hreal] at hle
  simp only [dualTheta]
  linarith

private lemma hasGradientAt_dualPsi {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (g lam : EuclideanSpace ℝ ι) :
    HasGradientAt (dualPsi B α g) ((B - α • 1)⁻¹.toEuclideanLin (lam - g)) lam := by
  set M := (B - α • (1 : Matrix ι ι ℝ))⁻¹
  have hM : M.IsSymm := hBα.inv.isHermitian.isSymm
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := M.toEuclideanLin.toContinuousLinearMap
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ h : EuclideanSpace ℝ ι,
      dualPsi B α g (lam + h) - dualPsi B α g lam -
        innerSL ℝ (M.toEuclideanLin (lam - g)) h =
      (1 / 2 : ℝ) * ⟪h, M.toEuclideanLin h⟫_ℝ := by
    intro h
    simp only [dualPsi, innerSL_apply_apply]
    have hadd : lam + h - g = (lam - g) + h := by abel
    have hM_eq : (B - α • (1 : Matrix ι ι ℝ))⁻¹ = M := rfl
    have hcomm : ⟪h, M.toEuclideanLin (lam - g)⟫_ℝ = ⟪lam - g, M.toEuclideanLin h⟫_ℝ :=
      inner_toEuclideanLin_comm hM h (lam - g)
    have hcomm2 : ⟪M.toEuclideanLin (lam - g), h⟫_ℝ = ⟪lam - g, M.toEuclideanLin h⟫_ℝ := by
      rw [real_inner_comm, hcomm]
    rw [hadd, map_add, inner_add_left, inner_add_right, inner_add_right, hM_eq, hcomm, hcomm2]
    ring
  simp_rw [hrem]
  have hbound : ∃ C : ℝ, ∀ h : EuclideanSpace ℝ ι,
      ‖(1 / 2 : ℝ) * ⟪h, M.toEuclideanLin h⟫_ℝ‖ ≤ C * ‖h‖ ^ 2 := by
    refine ⟨(1 / 2 : ℝ) * ‖L‖, fun h ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hcs : |⟪h, M.toEuclideanLin h⟫_ℝ| ≤ ‖h‖ * ‖L h‖ := abs_real_inner_le_norm h (L h)
    have hop : ‖L h‖ ≤ ‖L‖ * ‖h‖ := L.le_opNorm h
    nlinarith [norm_nonneg h, L.opNorm_nonneg]
  obtain ⟨C, hC⟩ := hbound
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set C' : ℝ := max C 0 + 1
  have hC'pos : 0 < C' := by positivity
  have hC' : ∀ h : EuclideanSpace ℝ ι,
      ‖(1 / 2 : ℝ) * ⟪h, M.toEuclideanLin h⟫_ℝ‖ ≤ C' * ‖h‖ ^ 2 := fun h ↦
    (hC h).trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0]) (sq_nonneg _))
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι) (div_pos hε hC'pos)] with h hh
  have hh_norm : ‖h‖ ≤ ε / C' := by
    simpa [dist_zero_right] using (Metric.mem_ball.1 hh).le
  calc ‖(1 / 2 : ℝ) * ⟪h, M.toEuclideanLin h⟫_ℝ‖
      ≤ C' * ‖h‖ ^ 2 := hC' h
    _ = (C' * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := by
        gcongr
        exact (mul_le_mul_of_nonneg_left hh_norm hC'pos.le).trans_eq
          (mul_div_cancel₀ ε hC'pos.ne')

omit [DecidableEq ι] in
private lemma hasGradientAt_dualTheta {α : ℝ} (hα : 0 < α) {θ : EuclideanSpace ℝ ι → EReal}
    (hθ : TauCeti.IsProper θ) (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) (lam : EuclideanSpace ℝ ι) :
    HasGradientAt (dualTheta α θ)
      (-TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lam))) lam := by
  set τ : ℝ≥0 := Real.toNNReal α⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hα)
  have hτ_coe : (τ : ℝ) = α⁻¹ := Real.coe_toNNReal _ (inv_pos.mpr hα).le
  have hτ_inv : (τ : ℝ)⁻¹ = α := by rw [hτ_coe, inv_inv]
  let A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := (-α⁻¹) • ContinuousLinearMap.id ℝ _
  have hA_apply (v : EuclideanSpace ℝ ι) : A v = -(α⁻¹ • v) := by
    simp [A, neg_smul]
  have hA_adj : ContinuousLinearMap.adjoint A = A := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [A, smul_apply, ContinuousLinearMap.coe_id', id_eq, real_inner_smul_left,
      real_inner_smul_right]
  have hM := TauCeti.hasGradientAt_moreauEnvelope hθ hconv hlsc hτ (A lam)
  rw [hasGradientAt_iff_hasFDerivAt_innerSL] at hM ⊢
  have hcomp : HasFDerivAt (fun v ↦ TauCeti.moreauEnvelope θ τ (A v))
      (innerSL ℝ (A.adjoint ((τ : ℝ)⁻¹ • (A lam - TauCeti.proximalMap θ τ (A lam)))))
      lam := by
    have h1 := hM.comp lam A.hasFDerivAt
    have h2 : (innerSL ℝ ((τ : ℝ)⁻¹ • (A lam - TauCeti.proximalMap θ τ (A lam)))).comp A =
        innerSL ℝ (A.adjoint ((τ : ℝ)⁻¹ • (A lam - TauCeti.proximalMap θ τ (A lam)))) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        ContinuousLinearMap.adjoint_inner_left]
    rwa [h2] at h1
  have hneg := hcomp.neg
  have hnorm : HasFDerivAt (fun v : EuclideanSpace ℝ ι ↦ (1 / (2 * α)) * ‖v‖ ^ 2)
      (innerSL ℝ (α⁻¹ • lam)) lam := by
    have hmul := (hasStrictFDerivAt_norm_sq lam).hasFDerivAt.const_mul (1 / (2 * α))
    refine hmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
    field_simp [hα.ne']
    ring
  have hsum := hneg.add hnorm
  have hgrad_eq :
      -(A.adjoint ((τ : ℝ)⁻¹ • (A lam - TauCeti.proximalMap θ τ (A lam)))) + α⁻¹ • lam =
        -TauCeti.proximalMap θ τ (-(α⁻¹ • lam)) := by
    rw [hA_adj, hA_apply, hA_apply, hτ_inv]
    simp only [smul_sub, smul_neg, smul_smul, neg_neg,
      inv_mul_cancel₀ hα.ne', mul_inv_cancel₀ hα.ne', one_smul]
    abel
  have hfderiv_eq :
      -(innerSL ℝ (A.adjoint ((τ : ℝ)⁻¹ • (A lam - TauCeti.proximalMap θ τ (A lam))))) +
          innerSL ℝ (α⁻¹ • lam) =
        innerSL ℝ (-TauCeti.proximalMap θ τ (-(α⁻¹ • lam))) := by
    ext v
    simp only [add_apply, neg_apply, innerSL_apply_apply, ← hgrad_eq, inner_add_left,
      inner_neg_left]
  rw [hfderiv_eq] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_)
  change -TauCeti.moreauEnvelope θ τ (-(α⁻¹ • v)) + 1 / (2 * α) * ‖v‖ ^ 2 =
    -TauCeti.moreauEnvelope θ τ (A v) + 1 / (2 * α) * ‖v‖ ^ 2
  rw [hA_apply]

/-- Fréchet differentiability and gradient of the dual objective: if `(B - α • 1).PosDef`, `0 < α`,
and `θ` is proper, lower semicontinuous, with convex real epigraph, then `dualLambda B α g θ` is
Fréchet differentiable everywhere with gradient
`∇ Λ(λ) = (B - α • 1)⁻¹ (λ - g) - prox_{α⁻¹ θ}(-(α⁻¹ • λ))`. -/
theorem hasGradientAt_dualLambda {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) (lam : EuclideanSpace ℝ ι) :
    HasGradientAt (dualLambda B α g θ)
      ((B - α • 1)⁻¹.toEuclideanLin (lam - g) -
        TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lam))) lam := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_dualPsi hBα g lam)
  have h2 := hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_dualTheta hα hθ hconv hlsc lam)
  have hsum := h1.add h2
  have heq : innerSL ℝ ((B - α • 1)⁻¹.toEuclideanLin (lam - g)) +
      innerSL ℝ (-TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lam))) =
      innerSL ℝ ((B - α • 1)⁻¹.toEuclideanLin (lam - g) -
        TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lam))) := by
    ext v
    simp only [add_apply, innerSL_apply_apply, sub_eq_add_neg, inner_add_left]
  rw [heq] at hsum
  exact hsum

omit [DecidableEq ι] in
/-- Global convexity of `dualTheta` on `Set.univ`, proved from firm nonexpansiveness of the
proximal operator. -/
theorem convexOn_dualTheta {α : ℝ} (hα : 0 < α) {θ : EuclideanSpace ℝ ι → EReal}
    (hθ : TauCeti.IsProper θ) (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) : ConvexOn ℝ Set.univ (dualTheta α θ) := by
  have hgrad : ∀ lam : EuclideanSpace ℝ ι,
      HasGradientAt (dualTheta α θ)
        (-TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lam))) lam :=
    hasGradientAt_dualTheta hα hθ hconv hlsc
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ (fun lam _ ↦ hgrad lam)]
  intro lam₁ _ lam₂ _
  set τ : ℝ≥0 := Real.toNNReal α⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hα)
  have hmono := TauCeti.norm_proximalMap_sub_sq_le_inner hθ hconv hlsc hτ
    (-(α⁻¹ • lam₂)) (-(α⁻¹ • lam₁))
  have hpos_sq : 0 ≤ ‖TauCeti.proximalMap θ τ (-(α⁻¹ • lam₂)) -
      TauCeti.proximalMap θ τ (-(α⁻¹ • lam₁))‖ ^ 2 := sq_nonneg _
  have hrhs : ⟪TauCeti.proximalMap θ τ (-(α⁻¹ • lam₂)) -
      TauCeti.proximalMap θ τ (-(α⁻¹ • lam₁)),
      -(α⁻¹ • lam₂) - -(α⁻¹ • lam₁)⟫_ℝ =
      α⁻¹ * ⟪-TauCeti.proximalMap θ τ (-(α⁻¹ • lam₂)) -
        -TauCeti.proximalMap θ τ (-(α⁻¹ • lam₁)), lam₂ - lam₁⟫_ℝ := by
    rw [show -(α⁻¹ • lam₂) - -(α⁻¹ • lam₁) = -(α⁻¹ • (lam₂ - lam₁)) by rw [smul_sub]; abel,
      inner_neg_right, real_inner_smul_right,
      show -TauCeti.proximalMap θ τ (-(α⁻¹ • lam₂)) -
          -TauCeti.proximalMap θ τ (-(α⁻¹ • lam₁)) =
        -(TauCeti.proximalMap θ τ (-(α⁻¹ • lam₂)) -
          TauCeti.proximalMap θ τ (-(α⁻¹ • lam₁))) by abel,
      inner_neg_left]
    ring
  have hle : 0 ≤ α⁻¹ * ⟪-TauCeti.proximalMap θ τ (-(α⁻¹ • lam₂)) -
      -TauCeti.proximalMap θ τ (-(α⁻¹ • lam₁)), lam₂ - lam₁⟫_ℝ := by
    linarith [hpos_sq.trans hmono]
  exact nonneg_of_mul_nonneg_right hle (inv_pos.mpr hα)

/-- Global strong convexity of `dualPsi B α g` on `Set.univ` with parameter
`μ = ((B - α • 1)⁻¹).isHermitian.isSymm.minEigenvalue` when `(B - α • 1).PosDef`. -/
theorem strongConvexOn_dualPsi {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (g : EuclideanSpace ℝ ι) :
    StrongConvexOn Set.univ hBα.inv.isHermitian.isSymm.minEigenvalue (dualPsi B α g) := by
  have hgrad := hasGradientAt_dualPsi hBα g
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ (fun lam _ ↦ hgrad lam)]
  intro lam₁ _ lam₂ _
  have hmap : (B - α • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (lam₂ - g) -
      (B - α • 1)⁻¹.toEuclideanLin (lam₁ - g) =
      (B - α • 1)⁻¹.toEuclideanLin (lam₂ - lam₁) := by
    rw [← map_sub]
    congr 1
    abel
  rw [hmap, real_inner_comm, inner_toEuclideanLin_eq_dotProduct, inner_self_eq_dotProduct]
  exact hBα.inv.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le (lam₂ - lam₁).ofLp

/-- Global convexity of `dualLambda B α g θ` on `Set.univ`. -/
theorem convexOn_dualLambda {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) : ConvexOn ℝ Set.univ (dualLambda B α g θ) := by
  have hpsi_conv : ConvexOn ℝ Set.univ (dualPsi B α g) := by
    rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun lam _ ↦ hasGradientAt_dualPsi hBα g lam)]
    intro lam₁ _ lam₂ _
    have hmap : (B - α • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (lam₂ - g) -
        (B - α • 1)⁻¹.toEuclideanLin (lam₁ - g) =
        (B - α • 1)⁻¹.toEuclideanLin (lam₂ - lam₁) := by
      rw [← map_sub]; congr 1; abel
    rw [hmap, real_inner_comm]
    exact inner_toEuclideanLin_nonneg hBα.inv.posSemidef (lam₂ - lam₁)
  exact hpsi_conv.add (convexOn_dualTheta hα hθ hconv hlsc)

/-- Global strong convexity of `dualLambda B α g θ` on `Set.univ` with parameter
`μ = ((B - α • 1)⁻¹).isHermitian.isSymm.minEigenvalue`. -/
theorem strongConvexOn_dualLambda {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) :
    StrongConvexOn Set.univ hBα.inv.isHermitian.isSymm.minEigenvalue
      (dualLambda B α g θ) := by
  have h1 := strongConvexOn_dualPsi hBα g
  have h2 := convexOn_dualTheta hα hθ hconv hlsc
  rw [strongConvexOn_iff_convex] at h1 ⊢
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1' := h1.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2' := h2.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [dualLambda, smul_eq_mul] at h1' h2' ⊢
  linarith

end DualObjective

/-! ### Strong duality, primal recovery, exact line search, and optimality residual -/

section DualityAndOptimality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma subproblemObj_eq_coe
    (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) {θ : EuclideanSpace ℝ ι → EReal}
    {x : EuclideanSpace ℝ ι} (hbot : θ x ≠ ⊥) (htop : θ x ≠ ⊤) :
    subproblemObj B g θ x =
      ((⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, B.toEuclideanLin x⟫_ℝ + (θ x).toReal : ℝ) : EReal) := by
  rw [subproblemObj, ← EReal.coe_toReal htop hbot, ← EReal.coe_add]
  rfl

private lemma toReal_subproblemObj
    (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) {θ : EuclideanSpace ℝ ι → EReal}
    {x : EuclideanSpace ℝ ι} (hbot : θ x ≠ ⊥) (htop : θ x ≠ ⊤) :
    (subproblemObj B g θ x).toReal =
      ⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, B.toEuclideanLin x⟫_ℝ + (θ x).toReal := by
  rw [subproblemObj_eq_coe B g hbot htop, EReal.toReal_coe]

/-- Weak duality between the primal subproblem `subproblemObj` and the dual minimization
`dualLambda`: for `(B - α • 1).PosDef`, `0 < α`, and proper convex l.s.c. `θ`,
`-dualLambda B α g θ lam ≤ (subproblemObj B g θ x).toReal` whenever `θ x ≠ ⊤`. -/
theorem weak_duality_subproblem {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) (x lam : EuclideanSpace ℝ ι) (hx : θ x ≠ ⊤) :
    -dualLambda B α g θ lam ≤ (subproblemObj B g θ x).toReal := by
  have hsub_eq : (subproblemObj B g θ x).toReal =
      ((1 / 2 : ℝ) * ⟪x, (B - α • 1).toEuclideanLin x⟫_ℝ + ⟪g, x⟫_ℝ - ⟪lam, x⟫_ℝ) +
        ((α / 2) * ‖x‖ ^ 2 + ⟪lam, x⟫_ℝ + (θ x).toReal) := by
    have hsplit : splitObj B α g θ x x = subproblemObj B g θ x := splitObj_self B α g θ x
    rw [← hsplit, splitObj, ← EReal.coe_toReal hx (hθ.ne_bot x), ← EReal.coe_add, EReal.toReal_coe,
      EReal.toReal_coe]
    ring
  have hpsi := neg_dualPsi_le hBα g lam x
  have htheta := neg_dualTheta_le hα hθ hconv hlsc lam x hx
  simp only [dualLambda]
  linarith

/-- Strong duality and primal recovery from a dual minimizer: if `lamStar` globally minimizes
`dualLambda B α g θ` (under `(B - α • 1).PosDef`, `0 < α`, and proper convex l.s.c. `θ`), then
`xStar := (B - α • 1)⁻¹ (lamStar - g)` satisfies:
1. `xStar = TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lamStar))`,
2. `xStar` is the unique global minimizer of `subproblemObj B g θ`, and
3. strong duality holds: `-dualLambda B α g θ lamStar = (subproblemObj B g θ xStar).toReal`. -/
theorem primal_recovery_of_isMinOn_dualLambda {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) {lamStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (dualLambda B α g θ) Set.univ lamStar) :
    let xStar : EuclideanSpace ℝ ι := (B - α • 1)⁻¹.toEuclideanLin (lamStar - g)
    xStar = TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lamStar)) ∧
      (∀ x : EuclideanSpace ℝ ι, subproblemObj B g θ xStar ≤ subproblemObj B g θ x) ∧
      (∀ x : EuclideanSpace ℝ ι,
        (∀ y, subproblemObj B g θ x ≤ subproblemObj B g θ y) → x = xStar) ∧
      -dualLambda B α g θ lamStar = (subproblemObj B g θ xStar).toReal := by
  intro xStar
  have hconv_lam := convexOn_dualLambda hBα hα g hθ hconv hlsc
  have hgrad := hasGradientAt_dualLambda hBα hα g hθ hconv hlsc
  have hgrad0 : (B - α • 1)⁻¹.toEuclideanLin (lamStar - g) -
      TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lamStar)) = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn hconv_lam hgrad lamStar).mp hmin
  have hprox_eq : xStar = TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lamStar)) :=
    sub_eq_zero.mp hgrad0
  set τ : ℝ≥0 := Real.toNNReal α⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hα)
  have hτ_coe : (τ : ℝ) = α⁻¹ := Real.coe_toNNReal _ (inv_pos.mpr hα).le
  have hxStar_top : θ xStar ≠ ⊤ := by
    rw [hprox_eq]
    exact TauCeti.apply_proximalMap_ne_top hθ hconv hlsc hτ _
  have hstrong : -dualLambda B α g θ lamStar = (subproblemObj B g θ xStar).toReal := by
    have hpsi_val : -dualPsi B α g lamStar =
        (1 / 2 : ℝ) * ⟪xStar, (B - α • 1).toEuclideanLin xStar⟫_ℝ +
          ⟪g, xStar⟫_ℝ - ⟪lamStar, xStar⟫_ℝ := by
      have hBαx : (B - α • 1).toEuclideanLin xStar = lamStar - g :=
        toEuclideanLin_mul_inv_cancel hBα (lamStar - g)
      rw [hBαx]
      have h1 : ⟪xStar, lamStar - g⟫_ℝ = ⟪lamStar - g, xStar⟫_ℝ := real_inner_comm _ _
      have h2 : ⟪g, xStar⟫_ℝ - ⟪lamStar, xStar⟫_ℝ = -⟪lamStar - g, xStar⟫_ℝ := by
        rw [inner_sub_left]; ring
      simp only [dualPsi, xStar]
      rw [h1]
      linarith
    have htheta_val : -dualTheta α θ lamStar =
        (α / 2) * ‖xStar‖ ^ 2 + ⟪lamStar, xStar⟫_ℝ + (θ xStar).toReal := by
      set u : EuclideanSpace ℝ ι := -(α⁻¹ • lamStar)
      have hm := TauCeti.moreauEnvelope_eq_toReal_add_div hθ hconv hlsc hτ u
      rw [← hprox_eq] at hm
      have hnorm : ‖u - xStar‖ ^ 2 =
          ‖xStar‖ ^ 2 + 2 * α⁻¹ * ⟪lamStar, xStar⟫_ℝ + α⁻¹ ^ 2 * ‖lamStar‖ ^ 2 := by
        rw [show u - xStar = -(xStar + α⁻¹ • lamStar) by simp [u]; abel, norm_neg,
          norm_add_sq_real, real_inner_smul_right, real_inner_comm xStar lamStar, norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr hα).le, mul_pow]
        ring
      have hreal : ‖u - xStar‖ ^ 2 / (2 * (τ : ℝ)) =
          (α / 2) * ‖xStar‖ ^ 2 + ⟪lamStar, xStar⟫_ℝ + (1 / (2 * α)) * ‖lamStar‖ ^ 2 := by
        rw [hnorm, hτ_coe]
        field_simp [hα.ne']
      rw [hreal] at hm
      simp only [dualTheta]
      change -(-TauCeti.moreauEnvelope θ τ u + 1 / (2 * α) * ‖lamStar‖ ^ 2) = _
      linarith
    have hsub_eq : (subproblemObj B g θ xStar).toReal =
        ((1 / 2 : ℝ) * ⟪xStar, (B - α • 1).toEuclideanLin xStar⟫_ℝ +
          ⟪g, xStar⟫_ℝ - ⟪lamStar, xStar⟫_ℝ) +
        ((α / 2) * ‖xStar‖ ^ 2 + ⟪lamStar, xStar⟫_ℝ + (θ xStar).toReal) := by
      have hsplit : splitObj B α g θ xStar xStar = subproblemObj B g θ xStar :=
        splitObj_self B α g θ xStar
      rw [← hsplit, splitObj, ← EReal.coe_toReal hxStar_top (hθ.ne_bot xStar), ← EReal.coe_add,
        EReal.toReal_coe, EReal.toReal_coe]
      ring
    simp only [dualLambda]
    linarith
  have hglobal : ∀ x : EuclideanSpace ℝ ι, subproblemObj B g θ xStar ≤ subproblemObj B g θ x := by
    intro x
    rcases eq_or_ne (θ x) ⊤ with hxtop | hxtop
    · have htop_eq : subproblemObj B g θ x = ⊤ := by
        rw [subproblemObj, hxtop, EReal.coe_add_top]
      exact htop_eq ▸ le_top
    · have hw := weak_duality_subproblem hBα hα g hθ hconv hlsc x lamStar hxtop
      rw [subproblemObj_eq_coe B g (hθ.ne_bot xStar) hxStar_top,
        subproblemObj_eq_coe B g (hθ.ne_bot x) hxtop, EReal.coe_le_coe_iff]
      rw [toReal_subproblemObj B g (hθ.ne_bot xStar) hxStar_top] at hstrong
      rw [toReal_subproblemObj B g (hθ.ne_bot x) hxtop] at hw
      linarith
  have hB_pd : B.PosDef := by
    have hα1 : (α • (1 : Matrix ι ι ℝ)).PosDef :=
      (Matrix.PosDef.one (n := ι) (R := ℝ)).smul hα
    simpa only [sub_add_cancel] using hBα.add hα1
  have huniq : ∀ x : EuclideanSpace ℝ ι,
      (∀ y, subproblemObj B g θ x ≤ subproblemObj B g θ y) → x = xStar := by
    intro x hx
    rcases eq_or_ne (θ x) ⊤ with hxtop | hxtop
    · have hle := hx xStar
      change _ ≤ subproblemObj B g θ xStar at hle
      rw [subproblemObj, hxtop, EReal.coe_add_top, top_le_iff] at hle
      rw [subproblemObj_eq_coe B g (hθ.ne_bot xStar) hxStar_top] at hle
      exact absurd hle (EReal.coe_ne_top _)
    · by_contra hne
      set mid : EuclideanSpace ℝ ι := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xStar
      have hmid_θ := TauCeti.le_coe_of_convex_epigraph hconv hxtop hxStar_top
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hquad_strict :
          ⟪g, mid⟫_ℝ + (1 / 2 : ℝ) * ⟪mid, B.toEuclideanLin mid⟫_ℝ <
            (1 / 2 : ℝ) * (⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, B.toEuclideanLin x⟫_ℝ) +
              (1 / 2 : ℝ) * (⟪g, xStar⟫_ℝ + (1 / 2 : ℝ) * ⟪xStar, B.toEuclideanLin xStar⟫_ℝ) := by
        have hpos : 0 < ⟪x - xStar, B.toEuclideanLin (x - xStar)⟫_ℝ := by
          rw [inner_toEuclideanLin_eq_dotProduct]
          have hsub_ne : (x - xStar).ofLp ≠ 0 := fun h ↦
            hne (sub_eq_zero.mp (by ext i; exact congr_fun h i))
          simpa only [star_trivial] using hB_pd.dotProduct_mulVec_pos hsub_ne
        have hid : (1 / 2 : ℝ) * (⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, B.toEuclideanLin x⟫_ℝ) +
              (1 / 2 : ℝ) * (⟪g, xStar⟫_ℝ + (1 / 2 : ℝ) * ⟪xStar, B.toEuclideanLin xStar⟫_ℝ) -
              (⟪g, mid⟫_ℝ + (1 / 2 : ℝ) * ⟪mid, B.toEuclideanLin mid⟫_ℝ) =
            (1 / 8 : ℝ) * ⟪x - xStar, B.toEuclideanLin (x - xStar)⟫_ℝ := by
          simp only [mid, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right, inner_toEuclideanLin_comm hB_pd.isHermitian.isSymm x xStar,
            map_sub, inner_sub_left, inner_sub_right]
          ring
        linarith
      have hmid_sub : subproblemObj B g θ mid <
          (((1 / 2 : ℝ) * (⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, B.toEuclideanLin x⟫_ℝ + (θ x).toReal) +
            (1 / 2 : ℝ) * (⟪g, xStar⟫_ℝ + (1 / 2 : ℝ) * ⟪xStar, B.toEuclideanLin xStar⟫_ℝ +
              (θ xStar).toReal) : ℝ) : EReal) := by
        have h1 : subproblemObj B g θ mid ≤
            (((⟪g, mid⟫_ℝ + (1 / 2 : ℝ) * ⟪mid, B.toEuclideanLin mid⟫_ℝ +
              (1 / 2 * (θ x).toReal + 1 / 2 * (θ xStar).toReal) : ℝ) : EReal)) := by
          rw [subproblemObj, EReal.coe_add]
          exact add_le_add_right hmid_θ _
        refine lt_of_le_of_lt h1 ?_
        rw [EReal.coe_lt_coe_iff]
        linarith
      have heq_val : (subproblemObj B g θ x).toReal = (subproblemObj B g θ xStar).toReal :=
        congrArg EReal.toReal (le_antisymm (hx xStar) (hglobal x))
      have hge_val :
          (((subproblemObj B g θ xStar).toReal : ℝ) : EReal) ≤ subproblemObj B g θ mid := by
        rw [toReal_subproblemObj B g (hθ.ne_bot xStar) hxStar_top,
          ← subproblemObj_eq_coe B g (hθ.ne_bot xStar) hxStar_top]
        exact hglobal mid
      have hrhs_eq :
          (1 / 2 : ℝ) * (⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, B.toEuclideanLin x⟫_ℝ + (θ x).toReal) +
            (1 / 2 : ℝ) * (⟪g, xStar⟫_ℝ + (1 / 2 : ℝ) * ⟪xStar, B.toEuclideanLin xStar⟫_ℝ +
              (θ xStar).toReal) = (subproblemObj B g θ xStar).toReal := by
        rw [← toReal_subproblemObj B g (hθ.ne_bot x) hxtop,
          ← toReal_subproblemObj B g (hθ.ne_bot xStar) hxStar_top, heq_val]
        ring
      rw [hrhs_eq] at hmid_sub
      exact not_le_of_gt hmid_sub hge_val
  exact ⟨hprox_eq, hglobal, huniq, hstrong⟩

/-- Exact line-search 1D objective `R(ρ) = Λ(λ + ρ d)`. -/
@[expose]
def dualLineSearch (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (lam d : EuclideanSpace ℝ ι) (ρ : ℝ) : ℝ :=
  dualLambda B α g θ (lam + ρ • d)

/-- Defining formula for `dualLineSearch`. -/
theorem dualLineSearch_def (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (lam d : EuclideanSpace ℝ ι) (ρ : ℝ) :
    dualLineSearch B α g θ lam d ρ = dualLambda B α g θ (lam + ρ • d) := rfl

/-- Exact line-search derivative formula:
`HasDerivAt (dualLineSearch B α g θ lam d)
  (⟪d, (B - α • 1)⁻¹ (lam - g)⟫ + ρ * ⟪d, (B - α • 1)⁻¹ d⟫ -
    ⟪d, prox_{α⁻¹ θ}(-(α⁻¹ • (lam + ρ • d)))⟫) ρ`. -/
theorem hasDerivAt_dualLineSearch {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) (lam d : EuclideanSpace ℝ ι) (ρ : ℝ) :
    HasDerivAt (dualLineSearch B α g θ lam d)
      (⟪d, (B - α • 1)⁻¹.toEuclideanLin (lam - g)⟫_ℝ +
        ρ * ⟪d, (B - α • 1)⁻¹.toEuclideanLin d⟫_ℝ -
        ⟪d, TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • (lam + ρ • d)))⟫_ℝ) ρ := by
  have hgrad := hasGradientAt_dualLambda hBα hα g hθ hconv hlsc (lam + ρ • d)
  have hfderiv := (hasGradientAt_iff_hasFDerivAt_innerSL.mp hgrad)
  have hline : HasDerivAt (fun t : ℝ ↦ lam + t • d) d ρ := by
    simpa using ((hasDerivAt_id ρ).smul_const d).const_add lam
  have hcomp := hfderiv.comp_hasDerivAt ρ hline
  have hderiv_val :
      (innerSL ℝ ((B - α • 1)⁻¹.toEuclideanLin ((lam + ρ • d) - g) -
          TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • (lam + ρ • d))))) d =
        ⟪d, (B - α • 1)⁻¹.toEuclideanLin (lam - g)⟫_ℝ +
          ρ * ⟪d, (B - α • 1)⁻¹.toEuclideanLin d⟫_ℝ -
          ⟪d, TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • (lam + ρ • d)))⟫_ℝ := by
    rw [innerSL_apply_apply, inner_sub_left,
      show (lam + ρ • d) - g = (lam - g) + ρ • d by abel,
      map_add, map_smul, inner_add_left, real_inner_smul_left,
      real_inner_comm ((B - α • 1)⁻¹.toEuclideanLin (lam - g)) d,
      real_inner_comm ((B - α • 1)⁻¹.toEuclideanLin d) d,
      real_inner_comm (TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • (lam + ρ • d)))) d]
  rw [hderiv_val] at hcomp
  exact hcomp

/-- Convexity of the exact line-search scalar objective `ρ ↦ dualLineSearch B α g θ lam d ρ`. -/
theorem convexOn_dualLineSearch {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) (lam d : EuclideanSpace ℝ ι) :
    ConvexOn ℝ Set.univ (dualLineSearch B α g θ lam d) := by
  have hconvΛ := convexOn_dualLambda hBα hα g hθ hconv hlsc
  refine ⟨convex_univ, fun ρ₁ _ ρ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [dualLineSearch, smul_eq_mul]
  have hpt : lam + (a * ρ₁ + b * ρ₂) • d = a • (lam + ρ₁ • d) + b • (lam + ρ₂ • d) := by
    calc lam + (a * ρ₁ + b * ρ₂) • d
        = (a + b) • lam + (a * ρ₁) • d + (b * ρ₂) • d := by
            rw [hab, one_smul, add_smul, add_assoc]
      _ = a • (lam + ρ₁ • d) + b • (lam + ρ₂ • d) := by
            rw [smul_add, smul_add, add_smul, smul_smul, smul_smul]
            abel
  rw [hpt]
  exact hconvΛ.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Optimality residual `E(x) = x - prox_θ(x - B x - g)` for `subproblemObj B g θ`. -/
@[expose]
def optimalityResidual (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - TauCeti.proximalMap θ 1 (x - B.toEuclideanLin x - g)

/-- Defining formula for `optimalityResidual`. -/
theorem optimalityResidual_def (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι) :
    optimalityResidual B g θ x = x - TauCeti.proximalMap θ 1 (x - B.toEuclideanLin x - g) := rfl

/-- Proximal fixed-point characterization of `subproblemObj`: for `B.PosDef` and proper lower
semicontinuous `θ` with convex real epigraph, `x` globally minimizes `subproblemObj B g θ` iff
`x = prox_θ(x - B x - g)` (equivalently `optimalityResidual B g θ x = 0`). -/
theorem isMinOn_subproblemObj_iff_fixedPoint {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (g : EuclideanSpace ℝ ι) {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) (x : EuclideanSpace ℝ ι) :
    IsMinOn (subproblemObj B g θ) Set.univ x ↔
      x = TauCeti.proximalMap θ 1 (x - B.toEuclideanLin x - g) := by
  have hsymm : B.IsSymm := hB.isHermitian.isSymm
  have hquad_id : ∀ y : EuclideanSpace ℝ ι,
      (⟪g, y⟫_ℝ + (1 / 2 : ℝ) * ⟪y, B.toEuclideanLin y⟫_ℝ) -
          (⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, B.toEuclideanLin x⟫_ℝ) =
        ⟪B.toEuclideanLin x + g, y - x⟫_ℝ +
          (1 / 2 : ℝ) * ⟪y - x, B.toEuclideanLin (y - x)⟫_ℝ := by
    intro y
    have hdiff : y = x + (y - x) := by abel
    conv_lhs => rw [hdiff]
    rw [inner_add_right, map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_toEuclideanLin_comm hsymm x (y - x), inner_add_left, real_inner_comm (y - x) _,
      real_inner_comm (B.toEuclideanLin x) (y - x)]
    ring
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hθ hconv hlsc zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hθ hconv zero_lt_one]
  simp only [NNReal.coe_one, inv_one, one_smul,
    show (x - B.toEuclideanLin x - g) - x = -(B.toEuclideanLin x + g) by abel]
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hx_top : θ x ≠ ⊤ := by
      rcases hθ.exists_ne_top with ⟨x₀, hx₀⟩
      have h0 := hmin x₀
      intro hxt
      rw [subproblemObj, hxt, EReal.coe_add_top, top_le_iff] at h0
      rw [subproblemObj_eq_coe B g (hθ.ne_bot x₀) hx₀] at h0
      exact EReal.coe_ne_top _ h0
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (innerₗ (EuclideanSpace ℝ ι)) hθ.ne_bot hx_top).2 fun z hz ↦ ?_
    rw [innerₗ_apply_apply, real_inner_comm]
    by_contra! hgt
    set δ : ℝ := (θ x).toReal + ⟪-(B.toEuclideanLin x + g), z - x⟫_ℝ - (θ z).toReal
    have hδ : 0 < δ := sub_pos.mpr hgt
    set C : ℝ := (1 / 2 : ℝ) * ⟪z - x, B.toEuclideanLin (z - x)⟫_ℝ
    have hC : 0 ≤ C := mul_nonneg (by positivity) (inner_toEuclideanLin_nonneg hB.posSemidef _)
    set t : ℝ := min (1 / 2 : ℝ) (δ / (2 * (C + 1)))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))
    set w : EuclideanSpace ℝ ι := (1 - t) • x + t • z
    have hw_epi := TauCeti.le_coe_of_convex_epigraph hconv hx_top hz h1t ht_pos.le (by ring)
    have hmin_w := hmin w
    have hw_sub : w - x = t • (z - x) := by
      dsimp only [w]
      rw [show (1 - t) • x + t • z - x = t • (z - x) by module]
    have hq_w := hquad_id w
    rw [hw_sub, inner_smul_right, map_smul, inner_smul_left, inner_smul_right, conj_trivial] at hq_w
    have hfw_le : subproblemObj B g θ w ≤
        ((⟪g, w⟫_ℝ + (1 / 2 : ℝ) * ⟪w, B.toEuclideanLin w⟫_ℝ +
          ((1 - t) * (θ x).toReal + t * (θ z).toReal) : ℝ) : EReal) := by
      rw [subproblemObj, EReal.coe_add]
      exact add_le_add_right hw_epi _
    have hchain := (subproblemObj_eq_coe B g (hθ.ne_bot x) hx_top ▸ hmin_w).trans hfw_le
    rw [EReal.coe_le_coe_iff] at hchain
    have hneg_inner :
        ⟪B.toEuclideanLin x + g, z - x⟫_ℝ = -⟪-(B.toEuclideanLin x + g), z - x⟫_ℝ := by
      rw [inner_neg_left, neg_neg]
    have hq' : (⟪g, w⟫_ℝ + 1 / 2 * ⟪w, B.toEuclideanLin w⟫_ℝ) -
        (⟪g, x⟫_ℝ + 1 / 2 * ⟪x, B.toEuclideanLin x⟫_ℝ) =
        t * ⟪B.toEuclideanLin x + g, z - x⟫_ℝ + t ^ 2 * C := by
      rw [hq_w]; dsimp only [C]; ring
    have hδ_le : δ ≤ t * C := by
      have h1 : t * δ ≤ t ^ 2 * C := by
        have hsum_w : ⟪g, w⟫_ℝ + 1 / 2 * ⟪w, B.toEuclideanLin w⟫_ℝ =
            ⟪g, x⟫_ℝ + 1 / 2 * ⟪x, B.toEuclideanLin x⟫_ℝ +
              (t * ⟪B.toEuclideanLin x + g, z - x⟫_ℝ + t ^ 2 * C) := by
          linarith [hq']
        dsimp only [δ]
        nlinarith [hchain, hsum_w, hneg_inner]
      exact le_of_mul_le_mul_left (by nlinarith) ht_pos
    have ht_bound : t * (2 * (C + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  · intro hsub z
    rcases eq_or_ne (θ z) ⊤ with hz | hz
    · rw [show subproblemObj B g θ z = ⊤ by rw [subproblemObj, hz, EReal.coe_add_top]]
      exact le_top
    · have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι)) hsub
      have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ ι)) hsub hz
      rw [innerₗ_apply_apply, real_inner_comm, inner_neg_left] at h1
      have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪z - x, B.toEuclideanLin (z - x)⟫_ℝ :=
        mul_nonneg (by positivity) (inner_toEuclideanLin_nonneg hB.posSemidef _)
      rw [subproblemObj_eq_coe B g (hθ.ne_bot x) hx_top,
        subproblemObj_eq_coe B g (hθ.ne_bot z) hz, EReal.coe_le_coe_iff]
      linarith [hquad_id z]

/-- Unconditional existence and uniqueness of the dual minimizer `lamStar` and zero-duality-gap
strong duality (Section 5.1, Remark 5.4 in `arxiv.tex`): when `(B - α • 1).PosDef`, `0 < α`,
and `θ` is proper, lower semicontinuous, with convex real epigraph, `dualLambda B α g θ` admits a
unique global minimizer `lamStar`, and `⨅ x, subproblemObj B g θ x` equals `-Λ(lamStar)`. -/
theorem existsUnique_isMinOn_dualLambda {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) :
    ∃! lamStar : EuclideanSpace ℝ ι,
      IsMinOn (dualLambda B α g θ) Set.univ lamStar ∧
        ⨅ x : EuclideanSpace ℝ ι, subproblemObj B g θ x =
          ((-dualLambda B α g θ lamStar : ℝ) : EReal) := by
  have hB : B.PosDef := by
    simpa only [sub_add_cancel] using hBα.add ((Matrix.PosDef.one (n := ι) (R := ℝ)).smul hα)
  set u : EuclideanSpace ℝ ι := -(B⁻¹.toEuclideanLin g)
  set xStar : EuclideanSpace ℝ ι := TauCeti.variableMetricProx B θ u
  have hx_sub : -(B.toEuclideanLin xStar + g) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) θ xStar := by
    have hm := TauCeti.toEuclideanLin_sub_variableMetricProx_mem_subdifferential hB hθ hconv hlsc u
    have hBu : B.toEuclideanLin u = -g := by simp [u, toEuclideanLin_mul_inv_cancel hB]
    rwa [map_sub, hBu, show -g - B.toEuclideanLin xStar = -(B.toEuclideanLin xStar + g) by abel]
      at hm
  set lamStar : EuclideanSpace ℝ ι := g + (B - α • (1 : Matrix ι ι ℝ)).toEuclideanLin xStar
  have hinv_lam : (B - α • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (lamStar - g) = xStar := by
    let _ : Invertible (B - α • (1 : Matrix ι ι ℝ)) := hBα.isUnit.invertible
    rw [show lamStar - g = (B - α • (1 : Matrix ι ι ℝ)).toEuclideanLin xStar by simp [lamStar],
      toEuclideanLin_mul_apply, Matrix.inv_mul_of_invertible]
    ext i; simp [Matrix.toEuclideanLin]
  set τ : ℝ≥0 := Real.toNNReal α⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hα)
  have hBαx : (B - α • (1 : Matrix ι ι ℝ)).toEuclideanLin xStar =
      B.toEuclideanLin xStar - α • xStar := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hprox : xStar = TauCeti.proximalMap θ τ (-(α⁻¹ • lamStar)) := by
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hθ hconv hlsc hτ,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hθ hconv hτ]
    have harg : (τ : ℝ)⁻¹ • (-(α⁻¹ • lamStar) - xStar) = -(B.toEuclideanLin xStar + g) := by
      rw [Real.coe_toNNReal _ (inv_pos.mpr hα).le, inv_inv, smul_sub, smul_neg, smul_smul,
        mul_inv_cancel₀ hα.ne', one_smul]
      dsimp only [lamStar]; rw [hBαx]; abel
    rwa [harg]
  have hmin : IsMinOn (dualLambda B α g θ) Set.univ lamStar :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn (convexOn_dualLambda hBα hα g hθ hconv hlsc)
      (hasGradientAt_dualLambda hBα hα g hθ hconv hlsc) lamStar).mpr
      (sub_eq_zero.mpr (hinv_lam.trans hprox))
  have hrec := primal_recovery_of_isMinOn_dualLambda hBα hα g hθ hconv hlsc hmin
  dsimp only at hrec; rw [hinv_lam] at hrec
  have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι)) hx_sub
  have hiInf : ⨅ x : EuclideanSpace ℝ ι, subproblemObj B g θ x =
      ((-dualLambda B α g θ lamStar : ℝ) : EReal) := by
    rw [show ((-dualLambda B α g θ lamStar : ℝ) : EReal) = subproblemObj B g θ xStar by
      rw [hrec.2.2.2, toReal_subproblemObj B g (hθ.ne_bot xStar) hx_top,
        subproblemObj_eq_coe B g (hθ.ne_bot xStar) hx_top]]
    exact le_antisymm (iInf_le _ xStar) (le_iInf hrec.2.1)
  refine ⟨lamStar, ⟨hmin, hiInf⟩, fun lam' hlam' ↦ ?_⟩
  have hrec' := primal_recovery_of_isMinOn_dualLambda hBα hα g hθ hconv hlsc hlam'.1
  have hx_eq : (B - α • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (lam' - g) = xStar :=
    hrec'.2.2.1 _ hrec'.2.1 ▸ (hrec.2.2.1 _ hrec'.2.1)
  have h1 := congrArg (B - α • (1 : Matrix ι ι ℝ)).toEuclideanLin hx_eq
  rw [toEuclideanLin_mul_inv_cancel hBα] at h1
  dsimp only [lamStar]; rw [← h1]; abel

/-- Optimality residual characterization: `x` globally minimizes `subproblemObj B g θ` iff
`optimalityResidual B g θ x = 0`. -/
theorem isMinOn_subproblemObj_iff_optimalityResidual_eq_zero {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (g : EuclideanSpace ℝ ι) {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) (x : EuclideanSpace ℝ ι) :
    IsMinOn (subproblemObj B g θ) Set.univ x ↔ optimalityResidual B g θ x = 0 := by
  rw [isMinOn_subproblemObj_iff_fixedPoint hB g hθ hconv hlsc x, optimalityResidual_def,
    sub_eq_zero]

/-- Structural predicate capturing that at every point `u`, a generalized Jacobian matrix `D u`
of a proximal operator is diagonal with entries in `{0, 1}`. -/
@[expose]
def HasDiagZeroOneGenJacobian (D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : Prop :=
  ∀ u : EuclideanSpace ℝ ι,
    (∀ i j : ι, i ≠ j → D u i j = 0) ∧ (∀ i : ι, D u i i = 0 ∨ D u i i = 1)

omit [Fintype ι] [DecidableEq ι] in
/-- Defining formula for `HasDiagZeroOneGenJacobian`. -/
theorem hasDiagZeroOneGenJacobian_def (D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    HasDiagZeroOneGenJacobian D =
      ∀ u : EuclideanSpace ℝ ι,
        (∀ i j : ι, i ≠ j → D u i j = 0) ∧ (∀ i : ι, D u i i = 0 ∨ D u i i = 1) := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Unfolding equivalence for `HasDiagZeroOneGenJacobian`. -/
@[simp, grind =] theorem hasDiagZeroOneGenJacobian_iff {D : EuclideanSpace ℝ ι → Matrix ι ι ℝ} :
    HasDiagZeroOneGenJacobian D ↔
      ∀ u : EuclideanSpace ℝ ι,
        (∀ i j : ι, i ≠ j → D u i j = 0) ∧ (∀ i : ι, D u i i = 0 ∨ D u i i = 1) := Iff.rfl

end DualityAndOptimality

end Papers.arxiv_2409_16971

end
end
