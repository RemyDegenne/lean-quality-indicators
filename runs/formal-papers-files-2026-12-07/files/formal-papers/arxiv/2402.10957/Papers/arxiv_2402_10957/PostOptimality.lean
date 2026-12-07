/-
Copyright (c) 2026 Joseph Hart, Bart van Bloemen Waanders, and the Formal Papers contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Posterior Optimal
   Solution Sampling", arXiv:2402.10957, https://arxiv.org/abs/2402.10957. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10957.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import TauCeti.Analysis.Matrix.PosDef

/-!
# Post-Optimality Sensitivity and Implicit Function Analysis (`arXiv:2402.10957`)

Coordinate gradient/Jacobian calculus on `EuclideanSpace ℝ ι`, smoothness of the affine discrepancy
perturbation, the Implicit Function Theorem characterization of the optimal solution operator
`∇_θ F(0) = -H⁻¹ B`, and the mixed second-derivative identity `B = sensitivityMixedMatrix` for the
perturbed low-fidelity objective `𝓙(θ, z) = J(S̃(z) + δ(z, θ), z)`.

## Main declarations

- `coordGrad`, `coordJacobian`: coordinate gradient and Jacobian matrix with respect to the
  standard basis `EuclideanSpace.single i 1`.
- `perturbedObjective`, `gradZ`, `hessianZ`, `mixedDerivZTheta`: perturbed objective `𝓙(θ, z)`
  and its partial derivatives `∇_z 𝓙`, `∇_{z,z} 𝓙`, and `∇_{z,θ} 𝓙`.
- `post_optimality_implicit_sensitivity`: existence of the local `C^1` solution map `F(θ)` near
  `0`, positive definiteness of `hessianZ` on a ball around `0`, and `∇_θ F(0) = -H⁻¹ B`.
- `mixedDerivZTheta_perturbedObjective_eq_sensitivityMixedMatrix`: chain-rule identification of
  `mixedDerivZTheta` with `sensitivityMixedMatrix` under `∇_{z,u} J = 0`.
- `post_optimality_sensitivity_perturbedObjective`: combined implicit sensitivity formula.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10957`), Section 3:
- Optimality conditions `\eqref{eqn:first_order_opt}`, `\eqref{eqn:dis_sen_op}`
- Discrepancy parameterization `\eqref{eqn:delta_kron}` and mixed derivative `\eqref{eqn:B}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10957

open Matrix Filter
open scoped Topology ContDiff InnerProductSpace

/-! ### 1. Coordinate Calculus on Euclidean Space -/

section CoordinateCalculus

/-- Every vector in `EuclideanSpace ℝ ι` expands in the standard basis `EuclideanSpace.single`. -/
theorem euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) :
    v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Coordinate gradient of a scalar function on `EuclideanSpace ℝ ι`. -/
def coordGrad {ι : Type*} [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ f z (EuclideanSpace.single i 1)

theorem coordGrad_def {ι : Type*} [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι) :
    coordGrad f z = WithLp.toLp 2 fun i ↦ fderiv ℝ f z (EuclideanSpace.single i 1) := by
  rfl

@[simp]
theorem coordGrad_apply {ι : Type*} [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι) (i : ι) :
    coordGrad f z i = fderiv ℝ f z (EuclideanSpace.single i 1) := by
  rfl

theorem inner_coordGrad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (z v : EuclideanSpace ℝ ι) :
    ⟪coordGrad f z, v⟫_ℝ = fderiv ℝ f z v := by
  conv_rhs => rw [euclideanSpace_eq_sum_single v]
  simp only [map_sum, map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, coordGrad_apply]

theorem coordGrad_eq_zero_iff_fderiv_eq_zero {ι : Type*} [Finite ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι) :
    coordGrad f z = 0 ↔ fderiv ℝ f z = 0 := by
  have := Fintype.ofFinite ι
  constructor
  · intro h
    ext v
    rw [← inner_coordGrad, h, inner_zero_left, zero_apply]
  · intro h
    ext i
    simp [coordGrad_apply, h]

theorem DifferentiableAt.hasFDerivAt_zero_iff_coordGrad_eq_zero
    {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {z : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt f (0 : EuclideanSpace ℝ ι →L[ℝ] ℝ) z ↔ coordGrad f z = 0 := by
  have := Fintype.ofFinite ι
  rw [coordGrad_eq_zero_iff_fderiv_eq_zero]
  exact ⟨fun h ↦ h.fderiv, fun h ↦ h ▸ hf.hasFDerivAt⟩

/-- Coordinate Jacobian matrix of a vector-valued map on Euclidean spaces, with `(i, j)` entry
`∂ g_i / ∂ x_j`. -/
def coordJacobian {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    (g : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂)
    (x : EuclideanSpace ℝ ι₁) : Matrix ι₂ ι₁ ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ g y i) x (EuclideanSpace.single j 1)

theorem coordJacobian_def {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    (g : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂) (x : EuclideanSpace ℝ ι₁) :
    coordJacobian g x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ g y i) x (EuclideanSpace.single j 1) := by
  rfl

@[simp]
theorem coordJacobian_apply {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    (g : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂)
    (x : EuclideanSpace ℝ ι₁) (i : ι₂) (j : ι₁) :
    coordJacobian g x i j = fderiv ℝ (fun y ↦ g y i) x (EuclideanSpace.single j 1) := by
  rfl

private theorem fderiv_coord_eq {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {g : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂}
    {x : EuclideanSpace ℝ ι₁} (hg : DifferentiableAt ℝ g x) (i : ι₂) (v : EuclideanSpace ℝ ι₁) :
    fderiv ℝ (fun y ↦ g y i) x v = (fderiv ℝ g x v) i := by
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  have hcomp : HasFDerivAt (fun y ↦ g y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ g x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hg.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

theorem coordJacobian_apply_eq_fderiv_single {ι₁ ι₂ : Type*} [Finite ι₁] [DecidableEq ι₁]
    [Finite ι₂] {g : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂}
    {x : EuclideanSpace ℝ ι₁} (hg : DifferentiableAt ℝ g x) (i : ι₂) (j : ι₁) :
    coordJacobian g x i j = (fderiv ℝ g x (EuclideanSpace.single j 1)) i := by
  rw [coordJacobian_apply, fderiv_coord_eq hg]

theorem coordJacobian_mulVec_eq_fderiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Finite ι₂]
    {g : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂}
    {x : EuclideanSpace ℝ ι₁} (hg : DifferentiableAt ℝ g x) (v : EuclideanSpace ℝ ι₁) :
    WithLp.toLp 2 (coordJacobian g x *ᵥ v.ofLp) = fderiv ℝ g x v := by
  ext i
  calc
    (WithLp.toLp 2 (coordJacobian g x *ᵥ v.ofLp)) i
        = ∑ j : ι₁, coordJacobian g x i j * v j := by
          simp [Matrix.mulVec, dotProduct]
    _ = ∑ j : ι₁, v j • fderiv ℝ (fun y ↦ g y i) x (EuclideanSpace.single j 1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [coordJacobian_apply, smul_eq_mul, mul_comm]
    _ = fderiv ℝ (fun y ↦ g y i) x (∑ j : ι₁, v j • EuclideanSpace.single j (1 : ℝ)) := by
          simp [map_sum, map_smul]
    _ = (fderiv ℝ g x v) i := by
          rw [← euclideanSpace_eq_sum_single v, fderiv_coord_eq hg]

theorem coordJacobian_toEuclideanLin_eq_fderiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Finite ι₂] {g : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂}
    {x : EuclideanSpace ℝ ι₁} (hg : DifferentiableAt ℝ g x) :
    (coordJacobian g x).toEuclideanLin = (fderiv ℝ g x).toLinearMap := by
  ext1 v
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using coordJacobian_mulVec_eq_fderiv hg v

theorem coordJacobian_eq_of_toEuclideanLin_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Finite ι₂] {g : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂}
    {x : EuclideanSpace ℝ ι₁} (hg : DifferentiableAt ℝ g x) {A : Matrix ι₂ ι₁ ℝ}
    (hA : A.toEuclideanLin = (fderiv ℝ g x).toLinearMap) :
    coordJacobian g x = A := by
  have := Fintype.ofFinite ι₂
  exact Matrix.toEuclideanLin.injective ((coordJacobian_toEuclideanLin_eq_fderiv hg).trans hA.symm)

theorem coordJacobian_comp {ι₁ ι₂ ι₃ : Type*} [Finite ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Finite ι₃]
    {h : EuclideanSpace ℝ ι₂ → EuclideanSpace ℝ ι₃}
    {f : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂} {x : EuclideanSpace ℝ ι₁}
    (hh : DifferentiableAt ℝ h (f x)) (hf : DifferentiableAt ℝ f x) :
    coordJacobian (h ∘ f) x = coordJacobian h (f x) * coordJacobian f x := by
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₃
  refine coordJacobian_eq_of_toEuclideanLin_eq (hh.comp x hf) ?_
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2)]
  change (coordJacobian h (f x)).toEuclideanLin ∘ₗ (coordJacobian f x).toEuclideanLin = _
  rw [coordJacobian_toEuclideanLin_eq_fderiv hh, coordJacobian_toEuclideanLin_eq_fderiv hf]
  ext1 v
  simp [fderiv_comp x hh hf]

theorem isSymm_coordJacobian_coordGrad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {z : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f z) :
    (coordJacobian (coordGrad f) z).IsSymm := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) z := hf1.differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ f z := hf.isSymmSndFDerivAt (by simp)
  ext i j
  have hcoord : ∀ k : ι,
      fderiv ℝ (fun y ↦ coordGrad f y k) z =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
          (fderiv ℝ (fderiv ℝ f) z) := fun k ↦ by
    have hL : HasFDerivAt (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ L (EuclideanSpace.single k (1 : ℝ)))
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))) (fderiv ℝ f z) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt
    have hdc : HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single k (1 : ℝ)))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ f) z)) z :=
      hL.comp z hdiff.hasFDerivAt
    exact hdc.fderiv
  change coordJacobian (coordGrad f) z j i = coordJacobian (coordGrad f) z i j
  rw [coordJacobian_apply, coordJacobian_apply, hcoord j, hcoord i]
  simpa using (hsymm (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))).symm

end CoordinateCalculus

/-! ### 2. Perturbed Objective, Discrepancy Smoothness, and Derivatives -/

section PerturbedObjective

variable {m n : ℕ}

/-- Perturbed low-fidelity objective `𝓙(θ, z) = J(S̃(z) + δ(z, θ), z)`. -/
def perturbedObjective
    (J : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (S_tilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (M_z : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ :=
  fun p ↦ J (S_tilde p.2 + WithLp.toLp 2 (discrepancy M_z p.2.ofLp p.1.ofLp), p.2)

theorem perturbedObjective_def
    (J : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (S_tilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (M_z : Matrix (Fin n) (Fin n) ℝ) :
    perturbedObjective J S_tilde M_z =
      fun p ↦ J (S_tilde p.2 + WithLp.toLp 2 (discrepancy M_z p.2.ofLp p.1.ofLp), p.2) := by
  rfl

@[simp]
theorem perturbedObjective_apply
    (J : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (S_tilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (M_z : Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (ThetaIdx m n)) (z : EuclideanSpace ℝ (Fin n)) :
    perturbedObjective J S_tilde M_z (θ, z) =
      J (S_tilde z + WithLp.toLp 2 (discrepancy M_z z.ofLp θ.ofLp), z) := by
  rfl

/-- Smoothness (`C^ω`, hence `C^n` for all `n`) of the affine discrepancy operator
`(θ, z) ↦ δ(z, θ)` on `EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_discrepancy (M_z : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (discrepancy M_z p.2.ofLp p.1.ofLp)) := by
  rw [contDiff_piLp]
  intro i
  have h_eq : (fun p : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) ↦
      (WithLp.toLp 2 (discrepancy M_z p.2.ofLp p.1.ofLp)) i) =
      fun p ↦ p.1 (Sum.inl i) +
        ∑ k : Fin n, (∑ a : Fin n, p.2 a * M_z a k) * p.1 (Sum.inr (i, k)) := by
    ext p
    simp only [discrepancy_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, discrepancyMatrix_apply_inl,
      discrepancyMatrix_apply_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.vecMul]
    rw [Finset.sum_comm]
    refine congrArg (p.1 (Sum.inl i) + ·) ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Finset.sum_ite_eq]
  rw [h_eq]
  let L_inl :
      EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i)).comp (ContinuousLinearMap.fst ℝ _ _)
  refine L_inl.contDiff.add (ContDiff.sum fun k _ ↦ ContDiff.mul ?_ ?_)
  · refine ContDiff.sum fun a _ ↦ ?_
    let L_a :
        EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).comp (ContinuousLinearMap.snd ℝ _ _)
    exact L_a.contDiff.mul contDiff_const
  · let L_inr :
        EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (i, k))).comp (ContinuousLinearMap.fst ℝ _ _)
    exact L_inr.contDiff

theorem contDiffAt_perturbedObjective
    {J : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {S_tilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {M_z : Matrix (Fin n) (Fin n) ℝ} {k : ℕ∞ω}
    {θ : EuclideanSpace ℝ (ThetaIdx m n)} {z : EuclideanSpace ℝ (Fin n)}
    (hJ : ContDiffAt ℝ k J (S_tilde z + WithLp.toLp 2 (discrepancy M_z z.ofLp θ.ofLp), z))
    (hS : ContDiffAt ℝ k S_tilde z) :
    ContDiffAt ℝ k (perturbedObjective J S_tilde M_z) (θ, z) := by
  have hdisc : ContDiffAt ℝ k
      (fun p : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (discrepancy M_z p.2.ofLp p.1.ofLp)) (θ, z) :=
    ((contDiff_discrepancy (m := m) M_z).of_le le_top).contDiffAt
  have hS_pair : ContDiffAt ℝ k
      (fun p : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) ↦ S_tilde p.2) (θ, z) :=
    hS.comp (θ, z) contDiffAt_snd
  have harg : ContDiffAt ℝ k
      (fun p : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) ↦
        (S_tilde p.2 + WithLp.toLp 2 (discrepancy M_z p.2.ofLp p.1.ofLp), p.2)) (θ, z) :=
    (hS_pair.add hdisc).prodMk contDiffAt_snd
  rw [perturbedObjective_def]
  exact hJ.comp (θ, z) harg

/-- Partial gradient `∇_z Φ(θ, z)` of `Φ : ℝ^p × ℝ^n → ℝ`. -/
def gradZ
    (Φ : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  coordGrad (fun z' ↦ Φ (p.1, z')) p.2

theorem gradZ_def
    (Φ : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    gradZ Φ = fun p ↦ coordGrad (fun z' ↦ Φ (p.1, z')) p.2 := by
  rfl

@[simp]
theorem gradZ_apply
    (Φ : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (ThetaIdx m n)) (z : EuclideanSpace ℝ (Fin n)) :
    gradZ Φ (θ, z) = coordGrad (fun z' ↦ Φ (θ, z')) z := by
  rfl

/-- Hessian `∇_{z,z} Φ(θ, z)` of `Φ : ℝ^p × ℝ^n → ℝ`. -/
def hessianZ
    (Φ : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  coordJacobian (fun z' ↦ gradZ Φ (p.1, z')) p.2

theorem hessianZ_def
    (Φ : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    hessianZ Φ = fun p ↦ coordJacobian (fun z' ↦ gradZ Φ (p.1, z')) p.2 := by
  rfl

@[simp]
theorem hessianZ_apply
    (Φ : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (ThetaIdx m n)) (z : EuclideanSpace ℝ (Fin n)) :
    hessianZ Φ (θ, z) = coordJacobian (fun z' ↦ gradZ Φ (θ, z')) z := by
  rfl

/-- Mixed second derivative `∇_{z,θ} Φ(θ, z)` of `Φ : ℝ^p × ℝ^n → ℝ`. -/
def mixedDerivZTheta
    (Φ : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (ThetaIdx m n) ℝ :=
  coordJacobian (fun θ' ↦ gradZ Φ (θ', p.2)) p.1

theorem mixedDerivZTheta_def
    (Φ : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    mixedDerivZTheta Φ = fun p ↦ coordJacobian (fun θ' ↦ gradZ Φ (θ', p.2)) p.1 := by
  rfl

@[simp]
theorem mixedDerivZTheta_apply
    (Φ : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (ThetaIdx m n)) (z : EuclideanSpace ℝ (Fin n)) :
    mixedDerivZTheta Φ (θ, z) = coordJacobian (fun θ' ↦ gradZ Φ (θ', z)) θ := by
  rfl

theorem contDiffAt_gradZ
    {Φ : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n)}
    {k k' : ℕ∞ω} (hk : k' + 1 ≤ k) (hΦ : ContDiffAt ℝ k Φ p) :
    ContDiffAt ℝ k' (gradZ Φ) p := by
  rw [contDiffAt_piLp]
  intro i
  let projL :
      (EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)
  have hΦ' : ContDiffAt ℝ k
      (Function.uncurry fun q : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) ↦
        fun z' : EuclideanSpace ℝ (Fin n) ↦ Φ (q.1, z')) (p, p.2) :=
    hΦ.comp (p, p.2) (projL.contDiff (n := k)).contDiffAt
  have hfderiv : ContDiffAt ℝ k'
      (fun q : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z' ↦ Φ (q.1, z')) q.2) p :=
    ContDiffAt.fderiv hΦ' contDiffAt_snd hk
  have heval : ContDiffAt ℝ k'
      (fun q : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z' ↦ Φ (q.1, z')) q.2 (EuclideanSpace.single i 1)) p :=
    hfderiv.clm_apply contDiffAt_const
  simpa [gradZ_def, coordGrad_apply] using heval

theorem continuousAt_hessianZ
    {Φ : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffAt ℝ 2 Φ p) :
    ContinuousAt (hessianZ Φ) p := by
  have hgrad1 : ContDiffAt ℝ 1 (gradZ Φ) p := contDiffAt_gradZ (by norm_num) hΦ
  change ContinuousAt (fun q i j ↦ hessianZ Φ q i j) p
  rw [continuousAt_pi]
  intro i
  rw [continuousAt_pi]
  intro j
  let projL :
      (EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)
  have hg' : ContDiffAt ℝ 1
      (Function.uncurry fun q : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) ↦
        fun z' : EuclideanSpace ℝ (Fin n) ↦ gradZ Φ (q.1, z') i) (p, p.2) := by
    have hcoord : ContDiffAt ℝ 1 (fun r ↦ gradZ Φ r i) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p hgrad1
    exact hcoord.comp (p, p.2) (projL.contDiff (n := 1)).contDiffAt
  have hfderiv : ContDiffAt ℝ 0
      (fun q : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z' ↦ gradZ Φ (q.1, z') i) q.2) p :=
    ContDiffAt.fderiv hg' contDiffAt_snd (by norm_num)
  have heval : ContDiffAt ℝ 0
      (fun q : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z' ↦ gradZ Φ (q.1, z') i) q.2 (EuclideanSpace.single j 1)) p :=
    hfderiv.clm_apply contDiffAt_const
  simpa [hessianZ_def, coordJacobian_apply] using heval.continuousAt

theorem isSymm_hessianZ_of_contDiffAt
    {Φ : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffAt ℝ 2 Φ p) :
    (hessianZ Φ p).IsSymm := by
  have hslice : ContDiffAt ℝ 2 (fun z' ↦ Φ (p.1, z')) p.2 :=
    hΦ.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  simpa [hessianZ_def, gradZ_def] using isSymm_coordJacobian_coordGrad hslice

end PerturbedObjective

/-! ### 3. Implicit Function Theorem for Post-Optimality Sensitivity -/

section ImplicitSensitivity

variable {m n : ℕ}

private def matrixToEuclideanCLM {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    (A : Matrix ι₂ ι₁ ℝ) : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂ :=
  A.toEuclideanLin.toContinuousLinearMap

private theorem matrixToEuclideanCLM_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] (A : Matrix ι₂ ι₁ ℝ) (v : EuclideanSpace ℝ ι₁) :
    matrixToEuclideanCLM A v = A.toEuclideanLin v := by
  rfl

private theorem matrixToEuclideanCLM_comp {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃]
    (A : Matrix ι₃ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ) :
    matrixToEuclideanCLM A ∘L matrixToEuclideanCLM B = matrixToEuclideanCLM (A * B) := by
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, matrixToEuclideanCLM_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), LinearMap.comp_apply]

private theorem matrixToEuclideanCLM_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matrixToEuclideanCLM (1 : Matrix ι ι ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
  ext1 v
  simp [matrixToEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one]

/-- Post-optimality sensitivity via the Implicit Function Theorem (`\eqref{eqn:first_order_opt}`,
`\eqref{eqn:dis_sen_op}`): if `Φ(θ, z)` is `C^2` at `(0, ztilde)` with `∇_z Φ(0, ztilde) = 0` and
positive definite Hessian `H = ∇_{z,z} Φ(0, ztilde)`, then near `0` there is a `C^1` optimal
solution map `F(θ)` satisfying `F(0) = ztilde`, `∇_z Φ(θ, F(θ)) = 0`, positive definiteness of
`∇_{z,z} Φ(θ, F(θ))`, and `∇_θ F(0) = -H⁻¹ B`. -/
theorem post_optimality_implicit_sensitivity
    (Φ : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (ztilde : EuclideanSpace ℝ (Fin n))
    (hC2 : ContDiffAt ℝ 2 Φ (0, ztilde))
    (hgrad : gradZ Φ (0, ztilde) = 0)
    (hH : (hessianZ Φ (0, ztilde)).PosDef) :
    ∃ ε > 0, ∃ F : EuclideanSpace ℝ (ThetaIdx m n) → EuclideanSpace ℝ (Fin n),
      ContDiffAt ℝ 1 F 0 ∧ F 0 = ztilde ∧
      (∀ θ ∈ Metric.ball 0 ε, gradZ Φ (θ, F θ) = 0) ∧
      (∀ θ ∈ Metric.ball 0 ε, (hessianZ Φ (θ, F θ)).PosDef) ∧
      coordJacobian F 0 = -(hessianZ Φ (0, ztilde))⁻¹ * mixedDerivZTheta Φ (0, ztilde) := by
  have hG1 : ContDiffAt ℝ 1 (gradZ Φ) (0, ztilde) := contDiffAt_gradZ (by norm_num) hC2
  have hGdiff : DifferentiableAt ℝ (gradZ Φ) (0, ztilde) := hG1.differentiableAt one_ne_zero
  set H := hessianZ Φ (0, ztilde)
  set B := mixedDerivZTheta Φ (0, ztilde)
  let inrL := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (ThetaIdx m n))
    (EuclideanSpace ℝ (Fin n))
  let inlL := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (ThetaIdx m n))
    (EuclideanSpace ℝ (Fin n))
  have hslice_z : DifferentiableAt ℝ (fun z' ↦ gradZ Φ (0, z')) ztilde :=
    hGdiff.comp ztilde inrL.differentiableAt
  have hinl_has :
      HasFDerivAt (fun θ' : EuclideanSpace ℝ (ThetaIdx m n) ↦ (θ', ztilde)) inlL 0 := by
    have hfn : (fun θ' : EuclideanSpace ℝ (ThetaIdx m n) ↦ (θ', ztilde)) =
        fun θ' ↦ inlL θ' + (0, ztilde) := by
      ext θ' <;> simp [inlL]
    rw [hfn]
    exact inlL.hasFDerivAt.add_const (0, ztilde)
  have hslice_has :
      HasFDerivAt (fun θ' ↦ gradZ Φ (θ', ztilde)) (fderiv ℝ (gradZ Φ) (0, ztilde) ∘L inlL) 0 := by
    simpa only [Function.comp_def] using hGdiff.hasFDerivAt.comp 0 hinl_has
  have hslice_θ : DifferentiableAt ℝ (fun θ' ↦ gradZ Φ (θ', ztilde)) 0 :=
    hslice_has.differentiableAt
  have hf_inr :
      fderiv ℝ (gradZ Φ) (0, ztilde) ∘L inrL = matrixToEuclideanCLM H := by
    have hcomp := fderiv_comp ztilde hGdiff inrL.differentiableAt
    have hinr_deriv :
        fderiv ℝ (fun z' : EuclideanSpace ℝ (Fin n) ↦
          ((0 : EuclideanSpace ℝ (ThetaIdx m n)), z')) ztilde = inrL :=
      inrL.fderiv
    change fderiv ℝ (gradZ Φ) (0, ztilde) ∘L inrL = _
    rw [← hinr_deriv, ← hcomp]
    ext1 v
    rw [matrixToEuclideanCLM_apply]
    change fderiv ℝ (fun z' ↦ gradZ Φ (0, z')) ztilde v = (hessianZ Φ (0, ztilde)).toEuclideanLin v
    rw [hessianZ_apply, coordJacobian_toEuclideanLin_eq_fderiv hslice_z]
    rfl
  have hf_inl :
      fderiv ℝ (gradZ Φ) (0, ztilde) ∘L inlL = matrixToEuclideanCLM B := by
    have hcomp := hslice_has.fderiv
    change fderiv ℝ (gradZ Φ) (0, ztilde) ∘L inlL = _
    rw [← hcomp]
    ext1 v
    rw [matrixToEuclideanCLM_apply]
    change fderiv ℝ (fun θ' ↦ gradZ Φ (θ', ztilde)) 0 v =
      (mixedDerivZTheta Φ (0, ztilde)).toEuclideanLin v
    rw [mixedDerivZTheta_apply, coordJacobian_toEuclideanLin_eq_fderiv hslice_θ]
    rfl
  have hHunit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hmul_inv : matrixToEuclideanCLM H ∘L matrixToEuclideanCLM H⁻¹ =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [matrixToEuclideanCLM_comp, Matrix.mul_nonsing_inv H hHunit, matrixToEuclideanCLM_one]
  have hinv_mul : matrixToEuclideanCLM H⁻¹ ∘L matrixToEuclideanCLM H =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [matrixToEuclideanCLM_comp, Matrix.nonsing_inv_mul H hHunit, matrixToEuclideanCLM_one]
  have if₂ :
      (fderiv ℝ (gradZ Φ) (0, ztilde) ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible := by
    change (fderiv ℝ (gradZ Φ) (0, ztilde) ∘L inrL).IsInvertible
    rw [hf_inr]
    exact ContinuousLinearMap.IsInvertible.of_inverse hmul_inv hinv_mul
  have hinv_eq :
      (fderiv ℝ (gradZ Φ) (0, ztilde) ∘L ContinuousLinearMap.inr ℝ _ _).inverse =
        matrixToEuclideanCLM H⁻¹ := by
    change (fderiv ℝ (gradZ Φ) (0, ztilde) ∘L inrL).inverse = _
    rw [hf_inr]
    exact ContinuousLinearMap.inverse_eq hmul_inv hinv_mul
  set F := hG1.implicitFunction one_ne_zero if₂
  have hFC1 : ContDiffAt ℝ 1 F 0 := hG1.contDiffAt_implicitFunction one_ne_zero if₂
  have hF0 : F 0 = ztilde := hG1.implicitFunction_apply_self one_ne_zero if₂
  have hev_grad : ∀ᶠ θ in 𝓝 (0 : EuclideanSpace ℝ (ThetaIdx m n)), gradZ Φ (θ, F θ) = 0 := by
    filter_upwards [hG1.eventually_apply_implicitFunction one_ne_zero if₂] with θ hθ
    exact hθ.trans hgrad
  have htend : Tendsto (fun θ ↦ (θ, F θ)) (𝓝 0) (𝓝 (0, ztilde)) := by
    have hcont : ContinuousAt (fun θ ↦ (θ, F θ)) 0 :=
      continuousAt_id.prodMk hFC1.continuousAt
    simpa [hF0] using hcont.tendsto
  have hev_C2 : ∀ᶠ θ in 𝓝 (0 : EuclideanSpace ℝ (ThetaIdx m n)), ContDiffAt ℝ 2 Φ (θ, F θ) :=
    htend.eventually (hC2.eventually (by simp))
  have hev_symm : ∀ᶠ θ in 𝓝 (0 : EuclideanSpace ℝ (ThetaIdx m n)),
      (hessianZ Φ (θ, F θ)).IsSymm := by
    filter_upwards [hev_C2] with θ hθ
    exact isSymm_hessianZ_of_contDiffAt hθ
  have hopen_pos := TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin n) (𝕜 := ℝ)
  have hH_mem : H ∈ {M : Matrix (Fin n) (Fin n) ℝ |
      ∀ x : Fin n → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} := by
    intro x hx
    simpa using hH.re_dotProduct_pos hx
  have htend_H : Tendsto (fun θ ↦ hessianZ Φ (θ, F θ)) (𝓝 0) (𝓝 H) :=
    (continuousAt_hessianZ hC2).tendsto.comp htend
  have hev_pos : ∀ᶠ θ in 𝓝 (0 : EuclideanSpace ℝ (ThetaIdx m n)),
      ∀ x : Fin n → ℝ, x ≠ 0 → 0 < star x ⬝ᵥ (hessianZ Φ (θ, F θ) *ᵥ x) := by
    have hmem := htend_H.eventually (hopen_pos.mem_nhds hH_mem)
    filter_upwards [hmem] with θ hθ x hx
    simpa using hθ x hx
  have hev_posDef : ∀ᶠ θ in 𝓝 (0 : EuclideanSpace ℝ (ThetaIdx m n)),
      (hessianZ Φ (θ, F θ)).PosDef := by
    filter_upwards [hev_symm, hev_pos] with θ hsymm hpos
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, hpos⟩
    simpa [Matrix.IsHermitian] using hsymm.eq
  have hev_both : ∀ᶠ θ in 𝓝 (0 : EuclideanSpace ℝ (ThetaIdx m n)),
      gradZ Φ (θ, F θ) = 0 ∧ (hessianZ Φ (θ, F θ)).PosDef :=
    hev_grad.and hev_posDef
  rcases Metric.mem_nhds_iff.mp hev_both with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, F, hFC1, hF0, fun θ hθ ↦ (hball hθ).1, fun θ hθ ↦ (hball hθ).2, ?_⟩
  have hstrict := hG1.hasStrictFDerivAt_implicitFunction one_ne_zero if₂
  have hFdiff : DifferentiableAt ℝ F 0 := hFC1.differentiableAt one_ne_zero
  refine coordJacobian_eq_of_toEuclideanLin_eq hFdiff ?_
  rw [hstrict.hasFDerivAt.fderiv, hinv_eq]
  change (-H⁻¹ * B).toEuclideanLin =
    (-(matrixToEuclideanCLM H⁻¹ ∘L (fderiv ℝ (gradZ Φ) (0, ztilde) ∘L inlL))).toLinearMap
  rw [hf_inl, matrixToEuclideanCLM_comp]
  ext1 v
  simp [matrixToEuclideanCLM_apply, Matrix.toEuclideanLin]

end ImplicitSensitivity

/-! ### 4. Mixed Second Derivative Formula for the Perturbed Objective -/

section MixedDerivative

variable {m n : ℕ}

private def discrepancyCLM (M_z : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (ThetaIdx m n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (discrepancyMatrix (m := m) M_z z.ofLp).toEuclideanLin.toContinuousLinearMap

private theorem discrepancyCLM_apply (M_z : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (ThetaIdx m n)) :
    discrepancyCLM M_z z θ = WithLp.toLp 2 (discrepancy M_z z.ofLp θ.ofLp) := by
  simp [discrepancyCLM, discrepancy_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private def discrepancyZDerivCLM (M_z : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : EuclideanSpace ℝ (ThetaIdx m n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  let A : Matrix (Fin m) (ThetaIdx m n) ℝ := Matrix.of fun k α ↦
    match α with
    | Sum.inl _ => 0
    | Sum.inr (r, b) => if k = r then M_z i b else 0
  A.toEuclideanLin.toContinuousLinearMap

private theorem discrepancyZDerivCLM_apply_single (M_z : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (α : ThetaIdx m n) :
    discrepancyZDerivCLM M_z i (EuclideanSpace.single α 1) =
      WithLp.toLp 2 fun k : Fin m ↦
        match α with
        | Sum.inl _ => 0
        | Sum.inr (r, b) => if k = r then M_z i b else 0 := by
  ext k
  simp [discrepancyZDerivCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private theorem fderiv_discrepancy_z_apply (M_z : Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (ThetaIdx m n)) (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (fun z' ↦ WithLp.toLp 2 (discrepancy M_z z'.ofLp θ.ofLp)) z
        (EuclideanSpace.single i 1) =
      discrepancyZDerivCLM M_z i θ := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.of fun k a ↦
      ∑ b : Fin n, M_z a b * θ (Sum.inr (k, b))).toEuclideanLin.toContinuousLinearMap
  have h_eq : (fun z' : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (discrepancy M_z z'.ofLp θ.ofLp)) =
      fun z' ↦ WithLp.toLp 2 (fun k ↦ θ (Sum.inl k)) + L z' := by
    ext z' k
    simp only [L, PiLp.add_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      discrepancy_def, Fintype.sum_sum_type, Fintype.sum_prod_type, discrepancyMatrix_apply_inl,
      discrepancyMatrix_apply_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.vecMul]
    refine congrArg (θ (Sum.inl k) + ·) ?_
    conv_lhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hderiv :
      HasFDerivAt (fun z' ↦ WithLp.toLp 2 (discrepancy M_z z'.ofLp θ.ofLp)) L z := by
    rw [h_eq]
    exact L.hasFDerivAt.const_add (WithLp.toLp 2 fun k ↦ θ (Sum.inl k))
  rw [hderiv.fderiv]
  ext k
  simp [L, discrepancyZDerivCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- Mixed second derivative formula (`\eqref{eqn:B}`): when `∇_{z,u} J(S̃(z̃), z̃) = 0`, the mixed
derivative `mixedDerivZTheta (perturbedObjective J S_tilde M_z) (0, ztilde)` equals
`sensitivityMixedMatrix J_u J_uu (coordJacobian S_tilde ztilde) M_z ztilde.ofLp`
(holding for arbitrary `M_z : Matrix (Fin n) (Fin n) ℝ`). -/
theorem mixedDerivZTheta_perturbedObjective_eq_sensitivityMixedMatrix
    (J : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (S_tilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (M_z : Matrix (Fin n) (Fin n) ℝ)
    (ztilde : EuclideanSpace ℝ (Fin n))
    (hJ : ContDiffAt ℝ 2 J (S_tilde ztilde, ztilde))
    (hS : ContDiffAt ℝ 2 S_tilde ztilde)
    (hmix : ∀ i j,
      fderiv ℝ (fun u' ↦ fderiv ℝ (fun z' ↦ J (u', z')) ztilde
        (EuclideanSpace.single i 1)) (S_tilde ztilde) (EuclideanSpace.single j 1) = 0) :
    mixedDerivZTheta (perturbedObjective J S_tilde M_z) (0, ztilde) =
      sensitivityMixedMatrix
        (coordGrad (fun u' ↦ J (u', ztilde)) (S_tilde ztilde)).ofLp
        (coordJacobian (fun u' ↦ coordGrad (fun u'' ↦ J (u'', ztilde)) u') (S_tilde ztilde))
        (coordJacobian S_tilde ztilde) M_z ztilde.ofLp := by
  have hSdiff : DifferentiableAt ℝ S_tilde ztilde := hS.differentiableAt two_ne_zero
  have hevJ : ∀ᶠ q in 𝓝 (S_tilde ztilde, ztilde), ContDiffAt ℝ 2 J q :=
    hJ.eventually (by simp)
  let u0 : EuclideanSpace ℝ (ThetaIdx m n) → EuclideanSpace ℝ (Fin m) :=
    fun θ' ↦ S_tilde ztilde + discrepancyCLM M_z ztilde θ'
  have hu0_has : HasFDerivAt u0 (discrepancyCLM M_z ztilde) 0 :=
    (discrepancyCLM M_z ztilde).hasFDerivAt.const_add (S_tilde ztilde)
  have hu0_diff : DifferentiableAt ℝ u0 0 := hu0_has.differentiableAt
  have hu0_deriv : fderiv ℝ u0 0 = discrepancyCLM M_z ztilde := hu0_has.fderiv
  have hu0_zero : u0 0 = S_tilde ztilde := by
    simp [u0, discrepancyCLM_apply]
  have htend_u0 : Tendsto (fun θ' ↦ (u0 θ', ztilde)) (𝓝 0) (𝓝 (S_tilde ztilde, ztilde)) := by
    have hcont : ContinuousAt (fun θ' ↦ (u0 θ', ztilde)) 0 :=
      hu0_diff.continuousAt.prodMk continuousAt_const
    simpa [hu0_zero] using hcont.tendsto
  have hevJ_u0 : ∀ᶠ θ' in 𝓝 (0 : EuclideanSpace ℝ (ThetaIdx m n)),
      DifferentiableAt ℝ J (u0 θ', ztilde) := by
    filter_upwards [htend_u0.eventually hevJ] with θ' hθ'
    exact hθ'.differentiableAt two_ne_zero
  let J1 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    fun u' ↦ fderiv ℝ (fun u'' ↦ J (u'', ztilde)) u'
  have hJ1_diff : DifferentiableAt ℝ J1 (S_tilde ztilde) := by
    have hJu : ContDiffAt ℝ 2 (fun u'' ↦ J (u'', ztilde)) (S_tilde ztilde) :=
      hJ.comp (S_tilde ztilde) (contDiffAt_id.prodMk contDiffAt_const)
    exact (hJu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  let J2 : Fin n → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun i u' ↦ fderiv ℝ (fun z' ↦ J (u', z')) ztilde (EuclideanSpace.single i 1)
  have hJ2_diff : ∀ i : Fin n, DifferentiableAt ℝ (J2 i) (S_tilde ztilde) := fun i ↦ by
    have hJ_uncurry : ContDiffAt ℝ 2
        (Function.uncurry fun u' : EuclideanSpace ℝ (Fin m) ↦
          fun z' : EuclideanSpace ℝ (Fin n) ↦ J (u', z')) (S_tilde ztilde, ztilde) :=
      hJ
    have hfderiv : ContDiffAt ℝ 1
        (fun u' : EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ (fun z' ↦ J (u', z')) ztilde)
        (S_tilde ztilde) :=
      ContDiffAt.fderiv hJ_uncurry contDiffAt_const (by norm_num)
    exact (hfderiv.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  ext i α
  have hgrad_ev : ∀ᶠ θ' in 𝓝 (0 : EuclideanSpace ℝ (ThetaIdx m n)),
      gradZ (perturbedObjective J S_tilde M_z) (θ', ztilde) i =
        J1 (u0 θ') (fderiv ℝ S_tilde ztilde (EuclideanSpace.single i 1)) +
          J1 (u0 θ') (discrepancyZDerivCLM M_z i θ') + J2 i (u0 θ') := by
    filter_upwards [hevJ_u0] with θ' hJθ'
    have hδ_c1 : ContDiff ℝ 1
        (fun p : EuclideanSpace ℝ (ThetaIdx m n) × EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 (discrepancy M_z p.2.ofLp p.1.ofLp)) :=
      (contDiff_discrepancy (m := m) M_z).of_le (by simp)
    have hδ_diff : DifferentiableAt ℝ
        (fun z' ↦ WithLp.toLp 2 (discrepancy M_z z'.ofLp θ'.ofLp)) ztilde :=
      ((hδ_c1.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp ztilde
        ((hasFDerivAt_const θ' ztilde).prodMk (hasFDerivAt_id ztilde))).differentiableAt
    have harg_diff : DifferentiableAt ℝ
        (fun z' ↦ (S_tilde z' + WithLp.toLp 2 (discrepancy M_z z'.ofLp θ'.ofLp), z')) ztilde :=
      (hSdiff.add hδ_diff).prodMk differentiableAt_id
    have harg_val :
        (S_tilde ztilde + WithLp.toLp 2 (discrepancy M_z ztilde.ofLp θ'.ofLp), ztilde) =
          (u0 θ', ztilde) := by
      simp [u0, discrepancyCLM_apply]
    have hcomp := fderiv_comp ztilde (harg_val ▸ hJθ') harg_diff
    have harg_fderiv :
        fderiv ℝ (fun z' ↦ (S_tilde z' + WithLp.toLp 2 (discrepancy M_z z'.ofLp θ'.ofLp), z'))
          ztilde (EuclideanSpace.single i 1) =
          (fderiv ℝ S_tilde ztilde (EuclideanSpace.single i 1) +
            discrepancyZDerivCLM M_z i θ', EuclideanSpace.single i 1) := by
      have hfderiv_sum :
          fderiv ℝ (fun z' ↦ S_tilde z' + WithLp.toLp 2 (discrepancy M_z z'.ofLp θ'.ofLp)) ztilde =
            fderiv ℝ S_tilde ztilde +
              fderiv ℝ (fun z' ↦ WithLp.toLp 2 (discrepancy M_z z'.ofLp θ'.ofLp)) ztilde :=
        fderiv_add hSdiff hδ_diff
      have hprod :
          fderiv ℝ (fun z' ↦ (S_tilde z' + WithLp.toLp 2 (discrepancy M_z z'.ofLp θ'.ofLp), z'))
            ztilde =
            (fderiv ℝ (fun z' ↦ S_tilde z' + WithLp.toLp 2 (discrepancy M_z z'.ofLp θ'.ofLp))
              ztilde).prod (ContinuousLinearMap.id ℝ _) :=
        ((hSdiff.add hδ_diff).hasFDerivAt.prodMk (hasFDerivAt_id ztilde)).fderiv
      rw [hprod]
      ext1
      · simp [hfderiv_sum, fderiv_discrepancy_z_apply]
      · simp
    have hinl : fderiv ℝ J (u0 θ', ztilde) ∘L ContinuousLinearMap.inl ℝ _ _ = J1 (u0 θ') := by
      let inlU := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))
      have hinl_has : HasFDerivAt (fun u' : EuclideanSpace ℝ (Fin m) ↦ (u', ztilde)) inlU
          (u0 θ') := by
        have hfn : (fun u' : EuclideanSpace ℝ (Fin m) ↦ (u', ztilde)) =
            fun u' ↦ inlU u' + (0, ztilde) := by ext u' <;> simp [inlU]
        rw [hfn]; exact inlU.hasFDerivAt.add_const (0, ztilde)
      change _ = fderiv ℝ (J ∘ fun u' ↦ (u', ztilde)) (u0 θ')
      rw [fderiv_comp (u0 θ') hJθ' hinl_has.differentiableAt, hinl_has.fderiv]
    have hinr : fderiv ℝ J (u0 θ', ztilde) ∘L ContinuousLinearMap.inr ℝ _ _ =
        fderiv ℝ (fun z' ↦ J (u0 θ', z')) ztilde := by
      let inrU := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))
      have hinr_has :
          HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin n) ↦ (u0 θ', z')) inrU ztilde := by
        have hfn : (fun z' : EuclideanSpace ℝ (Fin n) ↦ (u0 θ', z')) =
            fun z' ↦ inrU z' + (u0 θ', 0) := by ext z' <;> simp [inrU]
        rw [hfn]; exact inrU.hasFDerivAt.add_const (u0 θ', 0)
      change _ = fderiv ℝ (J ∘ fun z' ↦ (u0 θ', z')) ztilde
      rw [fderiv_comp ztilde hJθ' hinr_has.differentiableAt, hinr_has.fderiv]
    have hsplit : ∀ (v : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)),
        fderiv ℝ J (u0 θ', ztilde) (v, w) =
          J1 (u0 θ') v + fderiv ℝ (fun z' ↦ J (u0 θ', z')) ztilde w := by
      intro v w
      have hv : (v, w) = ContinuousLinearMap.inl ℝ _ _ v + ContinuousLinearMap.inr ℝ _ _ w := by
        ext <;> simp
      rw [hv, map_add, ← ContinuousLinearMap.comp_apply, hinl,
        ← ContinuousLinearMap.comp_apply, hinr]
    change fderiv ℝ (J ∘ fun z' ↦ (S_tilde z' +
      WithLp.toLp 2 (discrepancy M_z z'.ofLp θ'.ofLp), z')) ztilde (EuclideanSpace.single i 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, harg_val, harg_fderiv, hsplit, map_add]
  rw [mixedDerivZTheta_apply, coordJacobian_apply, Filter.EventuallyEq.fderiv_eq hgrad_ev]
  have hd1 : DifferentiableAt ℝ
      (fun θ' ↦ J1 (u0 θ') (fderiv ℝ S_tilde ztilde (EuclideanSpace.single i 1))) 0 :=
    (((hu0_zero ▸ hJ1_diff).comp 0 hu0_diff).clm_apply (differentiableAt_const _))
  have hd2 : DifferentiableAt ℝ (fun θ' ↦ J1 (u0 θ') (discrepancyZDerivCLM M_z i θ')) 0 :=
    ((hu0_zero ▸ hJ1_diff).comp 0 hu0_diff).clm_apply (discrepancyZDerivCLM M_z i).differentiableAt
  have hd3 : DifferentiableAt ℝ (fun θ' ↦ J2 i (u0 θ')) 0 :=
    (hu0_zero ▸ hJ2_diff i).comp 0 hu0_diff
  have hsum_fderiv :
      fderiv ℝ (fun x ↦ J1 (u0 x) (fderiv ℝ S_tilde ztilde (EuclideanSpace.single i 1)) +
        J1 (u0 x) (discrepancyZDerivCLM M_z i x) + J2 i (u0 x)) 0 =
      fderiv ℝ (fun x ↦ J1 (u0 x) (fderiv ℝ S_tilde ztilde (EuclideanSpace.single i 1))) 0 +
        fderiv ℝ (fun x ↦ J1 (u0 x) (discrepancyZDerivCLM M_z i x)) 0 +
        fderiv ℝ (fun x ↦ J2 i (u0 x)) 0 :=
    ((hd1.hasFDerivAt.add hd2.hasFDerivAt).add hd3.hasFDerivAt).fderiv
  rw [hsum_fderiv]
  simp only [add_apply]
  -- Term 1
  let vS := fderiv ℝ S_tilde ztilde (EuclideanSpace.single i 1)
  have ht1 :
      fderiv ℝ (fun θ' ↦ J1 (u0 θ') vS) 0 (EuclideanSpace.single α 1) =
        ((coordJacobian S_tilde ztilde)ᵀ *
          coordJacobian (fun u' ↦ coordGrad (fun u'' ↦ J (u'', ztilde)) u') (S_tilde ztilde) *
          discrepancyMatrix (m := m) M_z ztilde.ofLp) i α := by
    have hcomp1 :
        fderiv ℝ (fun θ' ↦ J1 (u0 θ') vS) 0 =
          (fderiv ℝ (fun u' ↦ J1 u' vS) (S_tilde ztilde)).comp (discrepancyCLM M_z ztilde) := by
      have hJ1v : DifferentiableAt ℝ (fun u' ↦ J1 u' vS) (S_tilde ztilde) :=
        hJ1_diff.clm_apply (differentiableAt_const vS)
      have hc := ((hu0_zero ▸ hJ1v).hasFDerivAt.comp 0 hu0_has).fderiv
      simpa only [Function.comp_def, hu0_zero] using hc
    rw [hcomp1, ContinuousLinearMap.comp_apply, discrepancyCLM_apply]
    have hvec : WithLp.toLp 2 (discrepancy M_z ztilde.ofLp (EuclideanSpace.single α 1).ofLp) =
        ∑ r : Fin m, discrepancyMatrix (m := m) M_z ztilde.ofLp r α •
          EuclideanSpace.single r (1 : ℝ) := by
      rw [euclideanSpace_eq_sum_single (WithLp.toLp 2 _)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      cases α <;> simp [discrepancy_def, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hvS : vS = ∑ k : Fin m,
        (coordJacobian S_tilde ztilde) k i • EuclideanSpace.single k (1 : ℝ) := by
      rw [euclideanSpace_eq_sum_single vS]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coordJacobian_apply_eq_fderiv_single hSdiff]
    have hderiv_vS :
        fderiv ℝ (fun u' ↦ J1 u' vS) (S_tilde ztilde) =
          ∑ k : Fin m, (coordJacobian S_tilde ztilde) k i •
            fderiv ℝ (fun u' ↦ J1 u' (EuclideanSpace.single k 1)) (S_tilde ztilde) := by
      have hfn : (fun u' ↦ J1 u' vS) =
          ∑ k : Fin m, (coordJacobian S_tilde ztilde) k i •
            (fun u' ↦ J1 u' (EuclideanSpace.single k 1)) := by
        ext u'
        conv_lhs => rw [hvS]
        simp [map_sum, map_smul]
      rw [hfn]
      have hterm : ∀ k : Fin m, DifferentiableAt ℝ
          (fun u' ↦ J1 u' (EuclideanSpace.single k 1)) (S_tilde ztilde) := fun k ↦
        hJ1_diff.clm_apply (differentiableAt_const _)
      have hsum_deriv :
          HasFDerivAt
            (∑ k : Fin m, (coordJacobian S_tilde ztilde) k i •
              fun u' ↦ J1 u' (EuclideanSpace.single k 1))
            (∑ k : Fin m, (coordJacobian S_tilde ztilde) k i •
              fderiv ℝ (fun u' ↦ J1 u' (EuclideanSpace.single k 1)) (S_tilde ztilde))
            (S_tilde ztilde) := by
        simpa using HasFDerivAt.sum fun k _ ↦ (hterm k).hasFDerivAt.const_smul _
      exact hsum_deriv.fderiv
    rw [hderiv_vS, hvec, sum_apply]
    simp only [smul_apply, map_sum, map_smul, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [coordJacobian_apply, coordGrad_apply, J1]
    ring
  -- Term 2
  have ht2 :
      fderiv ℝ (fun θ' ↦ J1 (u0 θ') (discrepancyZDerivCLM M_z i θ')) 0
          (EuclideanSpace.single α 1) =
        Matrix.fromCols (0 : Matrix (Fin n) (Fin m) ℝ)
          (rowKronMat (coordGrad (fun u' ↦ J (u', ztilde)) (S_tilde ztilde)).ofLp M_z) i α := by
    have hclm := fderiv_clm_apply ((hu0_zero ▸ hJ1_diff).comp 0 hu0_diff)
      (discrepancyZDerivCLM (m := m) M_z i).differentiableAt
    have hzero : discrepancyZDerivCLM (m := m) M_z i 0 = 0 := map_zero _
    change fderiv ℝ (fun y ↦ ((J1 ∘ u0) y) (discrepancyZDerivCLM (m := m) M_z i y)) 0
      (EuclideanSpace.single α 1) = _
    rw [hclm, add_apply, ContinuousLinearMap.flip_apply, hzero,
      map_zero, add_zero, Function.comp_apply, ContinuousLinearMap.comp_apply, hu0_zero,
      (discrepancyZDerivCLM (m := m) M_z i).fderiv, discrepancyZDerivCLM_apply_single]
    cases α with
    | inl r =>
      have h0 : (WithLp.toLp 2 fun _ : Fin m ↦ (0 : ℝ)) = 0 := rfl
      rw [h0, map_zero]
      simp [Matrix.fromCols_apply_inl]
    | inr rb =>
      rcases rb with ⟨r, b⟩
      have hvec : (WithLp.toLp 2 fun k : Fin m ↦ if k = r then M_z i b else 0) =
          M_z i b • EuclideanSpace.single r (1 : ℝ) := by
        ext k
        simp [PiLp.single_apply]
      rw [hvec, map_smul, smul_eq_mul]
      simp [J1, coordGrad_apply, Matrix.fromCols_apply_inr, rowKronMat_apply, mul_comm]
  -- Term 3
  have ht3 :
      fderiv ℝ (fun θ' ↦ J2 i (u0 θ')) 0 (EuclideanSpace.single α 1) = 0 := by
    have hcomp3 :
        fderiv ℝ (fun θ' ↦ J2 i (u0 θ')) 0 =
          (fderiv ℝ (J2 i) (S_tilde ztilde)).comp (discrepancyCLM M_z ztilde) := by
      have hc := (((hu0_zero ▸ hJ2_diff i).hasFDerivAt.comp 0 hu0_has).fderiv)
      simpa only [Function.comp_def, hu0_zero] using hc
    rw [hcomp3, ContinuousLinearMap.comp_apply, discrepancyCLM_apply]
    have hvec : WithLp.toLp 2 (discrepancy M_z ztilde.ofLp (EuclideanSpace.single α 1).ofLp) =
        ∑ r : Fin m, discrepancyMatrix (m := m) M_z ztilde.ofLp r α •
          EuclideanSpace.single r (1 : ℝ) := by
      rw [euclideanSpace_eq_sum_single (WithLp.toLp 2 _)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      cases α <;> simp [discrepancy_def, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hvec, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [map_smul, smul_eq_mul, hmix i r, mul_zero]
  rw [ht1, ht2, ht3, add_zero, sensitivityMixedMatrix_def]
  simp only [Matrix.add_apply]

/-- Combined post-optimality sensitivity operator for the perturbed low-fidelity objective
`𝓙(θ, z) = J(S̃(z) + δ(z, θ), z)`, combining `post_optimality_implicit_sensitivity` and
`mixedDerivZTheta_perturbedObjective_eq_sensitivityMixedMatrix`. -/
theorem post_optimality_sensitivity_perturbedObjective
    (J : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (S_tilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (M_z : Matrix (Fin n) (Fin n) ℝ)
    (ztilde : EuclideanSpace ℝ (Fin n))
    (hJ : ContDiffAt ℝ 2 J (S_tilde ztilde, ztilde))
    (hS : ContDiffAt ℝ 2 S_tilde ztilde)
    (hgrad : gradZ (perturbedObjective J S_tilde M_z) (0, ztilde) = 0)
    (hH : (hessianZ (perturbedObjective J S_tilde M_z) (0, ztilde)).PosDef)
    (hmix : ∀ i j,
      fderiv ℝ (fun u' ↦ fderiv ℝ (fun z' ↦ J (u', z')) ztilde
        (EuclideanSpace.single i 1)) (S_tilde ztilde) (EuclideanSpace.single j 1) = 0) :
    ∃ ε > 0, ∃ F : EuclideanSpace ℝ (ThetaIdx m n) → EuclideanSpace ℝ (Fin n),
      ContDiffAt ℝ 1 F 0 ∧ F 0 = ztilde ∧
      (∀ θ ∈ Metric.ball 0 ε, gradZ (perturbedObjective J S_tilde M_z) (θ, F θ) = 0) ∧
      (∀ θ ∈ Metric.ball 0 ε, (hessianZ (perturbedObjective J S_tilde M_z) (θ, F θ)).PosDef) ∧
      coordJacobian F 0 =
        -(hessianZ (perturbedObjective J S_tilde M_z) (0, ztilde))⁻¹ *
          sensitivityMixedMatrix
            (coordGrad (fun u' ↦ J (u', ztilde)) (S_tilde ztilde)).ofLp
            (coordJacobian (fun u' ↦ coordGrad (fun u'' ↦ J (u'', ztilde)) u')
              (S_tilde ztilde))
            (coordJacobian S_tilde ztilde) M_z ztilde.ofLp := by
  have hC2 : ContDiffAt ℝ 2 (perturbedObjective J S_tilde M_z) (0, ztilde) := by
    refine contDiffAt_perturbedObjective ?_ hS
    simpa [discrepancy_zero_right] using hJ
  obtain ⟨ε, hε, F, hFC1, hF0, hFgrad, hFpos, hFjac⟩ :=
    post_optimality_implicit_sensitivity (perturbedObjective J S_tilde M_z) ztilde hC2 hgrad hH
  refine ⟨ε, hε, F, hFC1, hF0, hFgrad, hFpos, ?_⟩
  rw [hFjac, mixedDerivZTheta_perturbedObjective_eq_sensitivityMixedMatrix J S_tilde M_z ztilde
    hJ hS hmix]

end MixedDerivative

end Papers.arxiv_2402_10957
