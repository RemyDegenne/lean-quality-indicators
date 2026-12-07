module

public import PaperLib.Dynamics.NonautonomousDichotomy.HomologicalMultilinear

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Homological Multilinear Operators, Diagonal Polynomial Bounds, and Mild Flows

This module develops three analytic ingredients for nonautonomous normal forms and smooth
linearization of Carathéodory systems with invertible whole-line evolution families:

1. Smoothness, Fréchet derivative, and uniform iterated derivative bounds for homogeneous
   diagonal continuous multilinear polynomials `y ↦ M (fun _ ↦ y)`.
2. Pullback homological multilinear kernels `normFormHomKernel`, reference-frame primitives
   `normFormHomPrimitive`, and improper Bochner integral operators `normFormHomOp`, together with
   their analytic regularity and uniform norm bounds under exponential block nonresonance.
3. Radial cutoffs preserving exponential Carathéodory regularity, Carathéodory composition
   measurability, Gronwall uniqueness, and global existence of Lipschitz mild Carathéodory flows.

## Main declarations

- `Dynamics.contDiff_multilinear_diag`, `Dynamics.fderiv_multilinear_diag`,
  `Dynamics.norm_iteratedFDeriv_multilinear_diag_le`: smoothness, Fréchet derivative, and uniform
  iterated derivative bounds for diagonal continuous multilinear polynomials `y ↦ M (fun _ ↦ y)`.
- `Dynamics.normFormHomKernel`, `Dynamics.normFormHomPrimitive`, `Dynamics.normFormHomOp`:
  pullback multilinear kernel, reference-frame primitive, and homological operator `H_{i, α}(t)`.
- `Dynamics.sum_normFormHomKernel_apply`: resolution-of-identity summation identity.
- `Dynamics.aestronglyMeasurable_normFormHomKernel`,
  `Dynamics.locallyIntegrable_normFormHomKernel`, `Dynamics.normFormHomOp_analytic_properties`:
  measurability, local integrability, exponential improper Bochner integrability, continuity,
  uniform norm bound, absolute continuity, and a.e. differentiability of the homological operator
  and its primitive under Sacker–Sell block nonresonance.
- `Dynamics.norm_evol_bounded_on_Icc`,
  `Dynamics.aestronglyMeasurable_comp_continuous_of_lipschitz`,
  `Dynamics.memExpCaratheodoryClass_radialCutoff`,
  `Dynamics.intervalIntegrable_evol_comp_of_lipschitz`,
  `Dynamics.mild_eqOn_uIcc_of_eq_of_lipschitz`,
  `Dynamics.exists_isMildCaratheodoryFlow_of_lipschitz`: radial cutoffs, Carathéodory
  measurability, mild-solution uniqueness, and global mild flows for uniformly Lipschitz
  perturbations.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Pointwise Topology

namespace Dynamics

/-! ### 1. Diagonal polynomial derivative bounds -/

section MultilinearDiagPoly

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness of the homogeneous diagonal polynomial `y ↦ M (fun _ ↦ y)`. -/
lemma contDiff_multilinear_diag {m : ℕ} (M : E [×m]→L[ℝ] F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ M (fun _ : Fin m ↦ y)) := by
  let Δ : E →L[ℝ] (Fin m → E) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ E
  change ContDiff ℝ (⊤ : ℕ∞) (M ∘ Δ)
  exact M.contDiff.comp Δ.contDiff

/-- Fréchet derivative of `y ↦ M (fun _ ↦ y)` at `y`. -/
private lemma hasFDerivAt_multilinear_diag {m : ℕ} (M : E [×m]→L[ℝ] F) (y : E) :
    HasFDerivAt (fun x : E ↦ M (fun _ : Fin m ↦ x))
      (∑ p : Fin m, M.toContinuousLinearMap (fun _ ↦ y) p) y := by
  simpa using HasFDerivAt.multilinear_comp M (fun _ : Fin m ↦ hasFDerivAt_id y)

/-- Explicit `fderiv` of `y ↦ M (fun _ ↦ y)`. -/
lemma fderiv_multilinear_diag {m : ℕ} (M : E [×m]→L[ℝ] F) (y : E) :
    fderiv ℝ (fun x : E ↦ M (fun _ : Fin m ↦ x)) y =
      ∑ p : Fin m, M.toContinuousLinearMap (fun _ ↦ y) p :=
  (hasFDerivAt_multilinear_diag M y).fderiv

/-- Uniform derivative bound `‖iteratedFDeriv ℝ j (fun y ↦ M (fun _ ↦ y)) y‖` via
`m.descFactorial j`. -/
lemma norm_iteratedFDeriv_multilinear_diag_le {m : ℕ} (M : E [×m]→L[ℝ] F) (j : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ j (fun x : E ↦ M (fun _ : Fin m ↦ x)) y‖ ≤
      (m.descFactorial j : ℝ) * ‖M‖ * ‖y‖ ^ (m - j) := by
  let Δ : E →L[ℝ] (Fin m → E) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ E
  have hΔ_norm : ‖Δ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro _; simp [Δ]
  have hΔy_norm : ‖Δ y‖ ≤ ‖y‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    intro _; simp [Δ]
  have hfun : (fun x : E ↦ M (fun _ : Fin m ↦ x)) = M ∘ Δ := rfl
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ M.contDiff y le_top]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_fin]
  have hpow1 : ‖Δ‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hΔ_norm
  have hM := M.norm_iteratedFDeriv_le j (Δ y)
  have hpow2 : ‖Δ y‖ ^ (m - j) ≤ ‖y‖ ^ (m - j) := pow_le_pow_left₀ (norm_nonneg _) hΔy_norm _
  calc ‖iteratedFDeriv ℝ j M (Δ y)‖ * ‖Δ‖ ^ j
    _ ≤ ‖iteratedFDeriv ℝ j M (Δ y)‖ * 1 := mul_le_mul_of_nonneg_left hpow1 (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j M (Δ y)‖ := mul_one _
    _ ≤ (m.descFactorial j : ℝ) * ‖M‖ * ‖Δ y‖ ^ (m - j) := by
        simpa [Fintype.card_fin] using hM
    _ ≤ (m.descFactorial j : ℝ) * ‖M‖ * ‖y‖ ^ (m - j) := by gcongr

end MultilinearDiagPoly

/-! ### 2. Homological multilinear operators -/

section HomologicalDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pullback multilinear kernel at reference time `0`:
`K_{i, α}(τ)(w) = T(0, τ) Q_i(τ) R(τ)(Q_{α_1}(τ) T(τ, 0) w_1, ..., Q_{α_m}(τ) T(τ, 0) w_m)`. -/
noncomputable def normFormHomKernel {m n : ℕ} (T : ℝ → ℝ → E →L[ℝ] E)
    (Q : Fin n → ℝ → E →L[ℝ] E) (R : ℝ → E [×m]→L[ℝ] E)
    (i : Fin n) (α : Fin m → Fin n) (τ : ℝ) : E [×m]→L[ℝ] E :=
  ((T 0 τ).comp (Q i τ)).compContinuousMultilinearMap
    ((R τ).compContinuousLinearMap fun r ↦ (Q (α r) τ).comp (T τ 0))

lemma normFormHomKernel_def {m n : ℕ} (T : ℝ → ℝ → E →L[ℝ] E)
    (Q : Fin n → ℝ → E →L[ℝ] E) (R : ℝ → E [×m]→L[ℝ] E)
    (i : Fin n) (α : Fin m → Fin n) (τ : ℝ) :
    normFormHomKernel T Q R i α τ =
      ((T 0 τ).comp (Q i τ)).compContinuousMultilinearMap
        ((R τ).compContinuousLinearMap fun r ↦ (Q (α r) τ).comp (T τ 0)) := rfl

@[simp] lemma normFormHomKernel_apply {m n : ℕ} (T : ℝ → ℝ → E →L[ℝ] E)
    (Q : Fin n → ℝ → E →L[ℝ] E) (R : ℝ → E [×m]→L[ℝ] E)
    (i : Fin n) (α : Fin m → Fin n) (τ : ℝ) (w : Fin m → E) :
    normFormHomKernel T Q R i α τ w =
      T 0 τ (Q i τ (R τ fun r ↦ Q (α r) τ (T τ 0 (w r)))) := rfl

/-- Reference-frame homological primitive `J_{i, α}(t) : E [×m]→L[ℝ] E`:
`-∫_{Iic t} K_{i, α}` when `b_i < ∑ r, a_{α_r}`, and `+∫_{Ioi t} K_{i, α}` otherwise. -/
noncomputable def normFormHomPrimitive {m n : ℕ} (T : ℝ → ℝ → E →L[ℝ] E)
    (Q : Fin n → ℝ → E →L[ℝ] E) (R : ℝ → E [×m]→L[ℝ] E)
    (a_end b_end : Fin n → ℝ) (i : Fin n) (α : Fin m → Fin n) (t : ℝ) : E [×m]→L[ℝ] E :=
  if b_end i < ∑ r : Fin m, a_end (α r) then
    -(∫ τ in Iic t, normFormHomKernel T Q R i α τ)
  else
    ∫ τ in Ioi t, normFormHomKernel T Q R i α τ

lemma normFormHomPrimitive_def {m n : ℕ} (T : ℝ → ℝ → E →L[ℝ] E)
    (Q : Fin n → ℝ → E →L[ℝ] E) (R : ℝ → E [×m]→L[ℝ] E)
    (a_end b_end : Fin n → ℝ) (i : Fin n) (α : Fin m → Fin n) (t : ℝ) :
    normFormHomPrimitive T Q R a_end b_end i α t =
      if b_end i < ∑ r : Fin m, a_end (α r) then
        -(∫ τ in Iic t, normFormHomKernel T Q R i α τ)
      else
        ∫ τ in Ioi t, normFormHomKernel T Q R i α τ := rfl

/-- Homological multilinear operator `H_{i, α}(t)` solving the formal block homological equation:
`H_{i, α}(t)(v_1, ..., v_m) = T(t, 0) (J_{i, α}(t)(T(0, t) v_1, ..., T(0, t) v_m))`. -/
noncomputable def normFormHomOp {m n : ℕ} (T : ℝ → ℝ → E →L[ℝ] E)
    (Q : Fin n → ℝ → E →L[ℝ] E) (R : ℝ → E [×m]→L[ℝ] E)
    (a_end b_end : Fin n → ℝ) (i : Fin n) (α : Fin m → Fin n) (t : ℝ) : E [×m]→L[ℝ] E :=
  (T t 0).compContinuousMultilinearMap
    ((normFormHomPrimitive T Q R a_end b_end i α t).compContinuousLinearMap fun _ ↦ T 0 t)

lemma normFormHomOp_def {m n : ℕ} (T : ℝ → ℝ → E →L[ℝ] E)
    (Q : Fin n → ℝ → E →L[ℝ] E) (R : ℝ → E [×m]→L[ℝ] E)
    (a_end b_end : Fin n → ℝ) (i : Fin n) (α : Fin m → Fin n) (t : ℝ) :
    normFormHomOp T Q R a_end b_end i α t =
      (T t 0).compContinuousMultilinearMap
        ((normFormHomPrimitive T Q R a_end b_end i α t).compContinuousLinearMap fun _ ↦ T 0 t) :=
  rfl

@[simp] lemma normFormHomOp_apply {m n : ℕ} (T : ℝ → ℝ → E →L[ℝ] E)
    (Q : Fin n → ℝ → E →L[ℝ] E) (R : ℝ → E [×m]→L[ℝ] E)
    (a_end b_end : Fin n → ℝ) (i : Fin n) (α : Fin m → Fin n) (t : ℝ) (v : Fin m → E) :
    normFormHomOp T Q R a_end b_end i α t v =
      T t 0 (normFormHomPrimitive T Q R a_end b_end i α t fun r ↦ T 0 t (v r)) := rfl

/-- Algebraic resolution-of-identity summation for `normFormHomKernel`: summing over all
`(i, α)` recovers `T(0, τ) R(τ)(T(τ, 0) w_1, ..., T(τ, 0) w_m)`. -/
lemma sum_normFormHomKernel_apply {m n : ℕ} {T : ℝ → ℝ → E →L[ℝ] E}
    {Q : Fin n → ℝ → E →L[ℝ] E} (hQ_sum : ∀ τ, ∑ j : Fin n, Q j τ = ContinuousLinearMap.id ℝ E)
    (R : ℝ → E [×m]→L[ℝ] E) (τ : ℝ) (w : Fin m → E) :
    (∑ i : Fin n, ∑ α : Fin m → Fin n, normFormHomKernel T Q R i α τ w) =
      T 0 τ (R τ fun r ↦ T τ 0 (w r)) := by
  have h_in : ∀ r : Fin m, T τ 0 (w r) = ∑ j : Fin n, Q j τ (T τ 0 (w r)) := fun r ↦ by
    have := DFunLike.congr_fun (hQ_sum τ) (T τ 0 (w r))
    simpa [sum_apply] using this.symm
  have h_mult : R τ (fun r ↦ T τ 0 (w r)) =
      ∑ α : Fin m → Fin n, R τ (fun r ↦ Q (α r) τ (T τ 0 (w r))) := by
    conv_lhs => rw [show (fun r ↦ T τ 0 (w r)) = fun r ↦ ∑ j ∈ Finset.univ, Q j τ (T τ 0 (w r))
      from funext h_in]
    rw [ContinuousMultilinearMap.map_sum_finset]
    simp
  have h_out : ∀ y : E, ∑ i : Fin n, T 0 τ (Q i τ y) = T 0 τ y := fun y ↦ by
    rw [← map_sum]
    congr 1
    have := DFunLike.congr_fun (hQ_sum τ) y
    simpa [sum_apply] using this
  simp_rw [normFormHomKernel_apply]
  rw [Finset.sum_comm]
  simp_rw [h_out]
  rw [← map_sum, h_mult]

end HomologicalDefs

section HomologicalOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Strong measurability of `normFormHomKernel T Q R i α` when `R` is a.e. strongly measurable. -/
lemma aestronglyMeasurable_normFormHomKernel {m n : ℕ} {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {Q : Fin n → ℝ → E →L[ℝ] E}
    (hQ_comm : ∀ j t s, (T t s).comp (Q j s) = (Q j t).comp (T t s))
    {R : ℝ → E [×m]→L[ℝ] E} (hR_meas : AEStronglyMeasurable R volume)
    (i : Fin n) (α : Fin m → Fin n) :
    AEStronglyMeasurable (normFormHomKernel T Q R i α) volume := by
  have hL_cont : Continuous (fun τ ↦ (T 0 τ).comp (Q i τ)) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
      ((flatConj_continuous_evol_snd hT 0).prodMk (flatConj_continuous_proj hT (hQ_comm i)))
  have hR_in_cont : Continuous (fun τ : ℝ ↦ fun r : Fin m ↦ (Q (α r) τ).comp (T τ 0)) :=
    continuous_pi fun r ↦ (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
      ((flatConj_continuous_proj hT (hQ_comm (α r))).prodMk (flatConj_continuous_evol_fst hT 0))
  have hpre_meas : AEStronglyMeasurable
      (fun τ ↦ (R τ).compContinuousLinearMap fun r ↦ (Q (α r) τ).comp (T τ 0)) volume :=
    (ContinuousLinearMap.id ℝ ((E [×m]→L[ℝ] E) →L[ℝ] (E [×m]→L[ℝ] E))).aestronglyMeasurable_comp₂
      ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin m ↦ E) (fun _ : Fin m ↦ E) E).coe_continuous.comp
        hR_in_cont).aestronglyMeasurable hR_meas
  exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m ↦ E) E E)
    |>.aestronglyMeasurable_comp₂ hL_cont.aestronglyMeasurable hpre_meas

/-- Local Bochner integrability of `normFormHomKernel T Q R i α` when `R` is a.e. strongly
measurable and essentially bounded. -/
lemma locallyIntegrable_normFormHomKernel {m n : ℕ} {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {Q : Fin n → ℝ → E →L[ℝ] E}
    (hQ_comm : ∀ j t s, (T t s).comp (Q j s) = (Q j t).comp (T t s))
    {R : ℝ → E [×m]→L[ℝ] E} (hR_meas : AEStronglyMeasurable R volume)
    {M_R : ℝ} (hMR_pos : 0 ≤ M_R) (hR_bound : ∀ᵐ τ ∂volume, ‖R τ‖ ≤ M_R)
    (i : Fin n) (α : Fin m → Fin n) :
    LocallyIntegrable (normFormHomKernel T Q R i α) volume := by
  have hK_meas : AEStronglyMeasurable (normFormHomKernel T Q R i α) volume :=
    aestronglyMeasurable_normFormHomKernel hT hQ_comm hR_meas i α
  rw [← locallyIntegrableOn_univ, locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro S _ hS
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  obtain ⟨a, b, _, hSab⟩ : ∃ a b : ℝ, a ≤ b ∧ S ⊆ Icc a b :=
    ⟨sInf S, sSup S, Real.sInf_le_sSup S hS.bddBelow hS.bddAbove,
      fun z hz ↦ ⟨csInf_le hS.bddBelow hz, le_csSup hS.bddAbove hz⟩⟩
  refine IntegrableOn.mono_set ?_ hSab
  have hL_c : Continuous (fun τ ↦ ‖(T 0 τ).comp (Q i τ)‖) :=
    ((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
      ((flatConj_continuous_evol_snd hT 0).prodMk (flatConj_continuous_proj hT (hQ_comm i)))).norm
  have hRin_c : ∀ r : Fin m, Continuous (fun τ ↦ ‖(Q (α r) τ).comp (T τ 0)‖) := fun r ↦
    ((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
      ((flatConj_continuous_proj hT (hQ_comm (α r))).prodMk
        (flatConj_continuous_evol_fst hT 0))).norm
  have hprod_c : Continuous (fun τ ↦ ‖(T 0 τ).comp (Q i τ)‖ * M_R *
      ∏ r : Fin m, ‖(Q (α r) τ).comp (T τ 0)‖) := by fun_prop
  obtain ⟨B_loc, hB_loc⟩ := isCompact_Icc.exists_bound_of_continuousOn hprod_c.continuousOn
  refine (integrable_const (max B_loc 0)).mono' hK_meas.restrict ?_
  filter_upwards [ae_restrict_of_ae hR_bound, ae_restrict_mem measurableSet_Icc] with τ hRτ hτI
  have hnorm_K : ‖normFormHomKernel T Q R i α τ‖ ≤ ‖(T 0 τ).comp (Q i τ)‖ * M_R *
      ∏ r : Fin m, ‖(Q (α r) τ).comp (T τ 0)‖ := by
    dsimp only [normFormHomKernel]
    calc ‖((T 0 τ).comp (Q i τ)).compContinuousMultilinearMap
          ((R τ).compContinuousLinearMap fun r ↦ (Q (α r) τ).comp (T τ 0))‖
      _ ≤ ‖(T 0 τ).comp (Q i τ)‖ *
            (‖R τ‖ * ∏ r : Fin m, ‖(Q (α r) τ).comp (T τ 0)‖) :=
          (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
            (mul_le_mul_of_nonneg_left
              (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _))
      _ ≤ ‖(T 0 τ).comp (Q i τ)‖ * (M_R * ∏ r : Fin m, ‖(Q (α r) τ).comp (T τ 0)‖) := by gcongr
      _ = _ := by ring
  have hB' := hB_loc τ hτI
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hMR_pos)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))] at hB'
  exact (hnorm_K.trans hB').trans (le_max_left _ _)

private lemma exp_integral_bound_Iic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {A γ t : ℝ} (hγ : 0 < γ)
    (hf : ∀ᵐ τ ∂volume, τ ≤ t → ‖f τ‖ ≤ A * Real.exp (-γ * (t - τ))) :
    ‖∫ τ in Iic t, f τ‖ ≤ A / γ := by
  have hdom : IntegrableOn (fun τ : ℝ ↦ (A * Real.exp (-γ * t)) * Real.exp (γ * τ))
      (Iic t) volume := (integrableOn_exp_mul_Iic hγ t).const_mul _
  have hnorm_int : ‖∫ τ in Iic t, f τ‖ ≤
      ∫ τ in Iic t, (A * Real.exp (-γ * t)) * Real.exp (γ * τ) := by
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_of_ae hf, ae_restrict_mem measurableSet_Iic] with τ hτ hτI
    calc ‖f τ‖ ≤ A * Real.exp (-γ * (t - τ)) := hτ hτI
      _ = (A * Real.exp (-γ * t)) * Real.exp (γ * τ) := by
          rw [show -γ * (t - τ) = -γ * t + γ * τ by ring, Real.exp_add]; ring
  have heval : (∫ τ in Iic t, (A * Real.exp (-γ * t)) * Real.exp (γ * τ)) = A / γ := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic hγ t]
    have hexp1 : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    calc A * Real.exp (-γ * t) * (Real.exp (γ * t) / γ)
      _ = A * (Real.exp (-γ * t) * Real.exp (γ * t)) / γ := by ring
      _ = A / γ := by rw [hexp1, mul_one]
  exact hnorm_int.trans heval.le

private lemma exp_integral_bound_Ioi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {A γ t : ℝ} (hγ : 0 < γ)
    (hf : ∀ᵐ τ ∂volume, t ≤ τ → ‖f τ‖ ≤ A * Real.exp (-γ * (τ - t))) :
    ‖∫ τ in Ioi t, f τ‖ ≤ A / γ := by
  have hdom : IntegrableOn (fun τ : ℝ ↦ (A * Real.exp (γ * t)) * Real.exp (-γ * τ))
      (Ioi t) volume := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) t).const_mul _
  have hnorm_int : ‖∫ τ in Ioi t, f τ‖ ≤
      ∫ τ in Ioi t, (A * Real.exp (γ * t)) * Real.exp (-γ * τ) := by
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_of_ae hf, ae_restrict_mem measurableSet_Ioi] with τ hτ hτI
    calc ‖f τ‖ ≤ A * Real.exp (-γ * (τ - t)) := hτ hτI.le
      _ = (A * Real.exp (γ * t)) * Real.exp (-γ * τ) := by
          rw [show -γ * (τ - t) = γ * t + -γ * τ by ring, Real.exp_add]; ring
  have heval : (∫ τ in Ioi t, (A * Real.exp (γ * t)) * Real.exp (-γ * τ)) = A / γ := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hγ) t]
    have hexp1 : Real.exp (γ * t) * Real.exp (-γ * t) = 1 := by
      rw [← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero]
    have hγne : γ ≠ 0 := hγ.ne'
    calc A * Real.exp (γ * t) * (-Real.exp (-γ * t) / -γ)
      _ = A * (Real.exp (γ * t) * Real.exp (-γ * t)) / γ := by field_simp
      _ = A / γ := by rw [hexp1, mul_one]
  exact hnorm_int.trans heval.le

/-- Main analytic theorem for a nonresonant homological block `(i, α)`:
under the Sacker–Sell exponential block bounds on `Q` and an essential bound `‖R τ‖ ≤ M_R` a.e.,
if either `b_i < ∑ r, a_{α_r}` or `∑ r, b_{α_r} < a_i`, then:
1. `normFormHomKernel T Q R i α` is locally integrable;
2. `normFormHomPrimitive T Q R a_end b_end i α` satisfies
   `J(t) = J(0) - ∫ τ in 0..t, K τ` for all `t`, is absolutely continuous on compact intervals,
   and has a.e. derivative `-K(t)`;
3. `normFormHomOp T Q R a_end b_end i α` is continuous in `t` and uniformly bounded in norm. -/
theorem normFormHomOp_analytic_properties {m n : ℕ} {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {Q : Fin n → ℝ → E →L[ℝ] E}
    (hQ_comm : ∀ j t s, (T t s).comp (Q j s) = (Q j t).comp (T t s))
    {a_end b_end : Fin n → ℝ}
    (hQ_exp : ∀ η : ℝ, 0 < η → ∃ C > 0, ∀ j t s,
      (s ≤ t → ‖(T t s).comp (Q j s)‖ ≤ C * Real.exp ((b_end j + η) * (t - s))) ∧
      (t ≤ s → ‖(T t s).comp (Q j s)‖ ≤ C * Real.exp ((a_end j - η) * (t - s))))
    {R : ℝ → E [×m]→L[ℝ] E} (hR_meas : AEStronglyMeasurable R volume)
    {M_R : ℝ} (hMR_pos : 0 ≤ M_R) (hR_bound : ∀ᵐ τ ∂volume, ‖R τ‖ ≤ M_R)
    (i : Fin n) (α : Fin m → Fin n)
    (hgap : b_end i < (∑ r : Fin m, a_end (α r)) ∨ (∑ r : Fin m, b_end (α r)) < a_end i) :
    LocallyIntegrable (normFormHomKernel T Q R i α) volume ∧
    (∀ t : ℝ, normFormHomPrimitive T Q R a_end b_end i α t =
      normFormHomPrimitive T Q R a_end b_end i α 0 -
        ∫ τ in (0 : ℝ)..t, normFormHomKernel T Q R i α τ) ∧
    (∀ a b : ℝ, AbsolutelyContinuousOnInterval
      (normFormHomPrimitive T Q R a_end b_end i α) a b) ∧
    (∀ᵐ t ∂volume, HasDerivAt (normFormHomPrimitive T Q R a_end b_end i α)
      (-normFormHomKernel T Q R i α t) t) ∧
    Continuous (normFormHomOp T Q R a_end b_end i α) ∧
    (∃ C_H > 0, ∀ t : ℝ, ‖normFormHomOp T Q R a_end b_end i α t‖ ≤ C_H) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set K := normFormHomKernel T Q R i α
  set J := normFormHomPrimitive T Q R a_end b_end i α
  set H := normFormHomOp T Q R a_end b_end i α
  have hK_meas : AEStronglyMeasurable K volume :=
    aestronglyMeasurable_normFormHomKernel hT hQ_comm hR_meas i α
  have hK_loc : LocallyIntegrable K volume := by
    rw [← locallyIntegrableOn_univ, locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
    intro S _ hS
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    obtain ⟨a, b, _, hSab⟩ : ∃ a b : ℝ, a ≤ b ∧ S ⊆ Icc a b :=
      ⟨sInf S, sSup S, Real.sInf_le_sSup S hS.bddBelow hS.bddAbove,
        fun z hz ↦ ⟨csInf_le hS.bddBelow hz, le_csSup hS.bddAbove hz⟩⟩
    refine IntegrableOn.mono_set ?_ hSab
    have hL_c : Continuous (fun τ ↦ ‖(T 0 τ).comp (Q i τ)‖) :=
      ((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
        ((flatConj_continuous_evol_snd hT 0).prodMk (flatConj_continuous_proj hT (hQ_comm i)))).norm
    have hRin_c : ∀ r : Fin m, Continuous (fun τ ↦ ‖(Q (α r) τ).comp (T τ 0)‖) := fun r ↦
      ((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
        ((flatConj_continuous_proj hT (hQ_comm (α r))).prodMk
          (flatConj_continuous_evol_fst hT 0))).norm
    have hprod_c : Continuous (fun τ ↦ ‖(T 0 τ).comp (Q i τ)‖ * M_R *
        ∏ r : Fin m, ‖(Q (α r) τ).comp (T τ 0)‖) := by fun_prop
    obtain ⟨B_loc, hB_loc⟩ := isCompact_Icc.exists_bound_of_continuousOn hprod_c.continuousOn
    refine (integrable_const (max B_loc 0)).mono' hK_meas.restrict ?_
    filter_upwards [ae_restrict_of_ae hR_bound, ae_restrict_mem measurableSet_Icc] with τ hRτ hτI
    have hnorm_K : ‖K τ‖ ≤ ‖(T 0 τ).comp (Q i τ)‖ * M_R *
        ∏ r : Fin m, ‖(Q (α r) τ).comp (T τ 0)‖ := by
      dsimp only [K, normFormHomKernel]
      calc ‖((T 0 τ).comp (Q i τ)).compContinuousMultilinearMap
            ((R τ).compContinuousLinearMap fun r ↦ (Q (α r) τ).comp (T τ 0))‖
        _ ≤ ‖(T 0 τ).comp (Q i τ)‖ *
              (‖R τ‖ * ∏ r : Fin m, ‖(Q (α r) τ).comp (T τ 0)‖) :=
            (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
              (mul_le_mul_of_nonneg_left
                (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _))
        _ ≤ ‖(T 0 τ).comp (Q i τ)‖ * (M_R * ∏ r : Fin m, ‖(Q (α r) τ).comp (T τ 0)‖) := by gcongr
        _ = _ := by ring
    have hB' := hB_loc τ hτI
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hMR_pos)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))] at hB'
    exact (hnorm_K.trans hB').trans (le_max_left _ _)
  let Kt : ℝ → ℝ → E [×m]→L[ℝ] E := fun t τ ↦
    ((T t τ).comp (Q i τ)).compContinuousMultilinearMap
      ((R τ).compContinuousLinearMap fun r ↦ (Q (α r) τ).comp (T τ t))
  have hKt_eq_conj : ∀ t τ : ℝ,
      (T t 0).compContinuousMultilinearMap ((K τ).compContinuousLinearMap fun _ ↦ T 0 t) =
        Kt t τ := fun t τ ↦ by
    ext v
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, K, normFormHomKernel_apply,
      Kt, ContinuousLinearMap.comp_apply, hT.comp_apply t 0 τ]
    congr 1; congr 1; congr 1; ext r; rw [hT.comp_apply τ 0 t]
  have hK_eq_Kt0 : K = Kt 0 := by
    ext τ v; simpa [hT.diag] using DFunLike.congr_fun (hKt_eq_conj 0 τ) v
  let conjL (t : ℝ) : (E [×m]→L[ℝ] E) →L[ℝ] (E [×m]→L[ℝ] E) :=
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m ↦ E) E E (T t 0)).comp
      (ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ T 0 t)
  have hKt_step : ∀ (μ_in : Fin n → ℝ) {C μ_out t τ : ℝ}, 0 ≤ C → ‖R τ‖ ≤ M_R →
      ‖(T t τ).comp (Q i τ)‖ ≤ C * Real.exp (μ_out * (t - τ)) →
      (∀ r : Fin m, ‖(T τ t).comp (Q (α r) t)‖ ≤ C * Real.exp (μ_in (α r) * (τ - t))) →
      ‖Kt t τ‖ ≤ C ^ (m + 1) * M_R *
        Real.exp (μ_out * (t - τ) + ∑ r : Fin m, μ_in (α r) * (τ - t)) := by
    intro μ_in C μ_out t τ hC hRτ hout hin
    have hprod_in : (∏ r : Fin m, ‖(Q (α r) τ).comp (T τ t)‖) ≤
        C ^ m * Real.exp (∑ r : Fin m, μ_in (α r) * (τ - t)) := by
      calc ∏ r : Fin m, ‖(Q (α r) τ).comp (T τ t)‖
        _ ≤ ∏ r : Fin m, (C * Real.exp (μ_in (α r) * (τ - t))) := by
            gcongr with r
            rw [← hQ_comm (α r) τ t]; exact hin r
        _ = C ^ m * Real.exp (∑ r : Fin m, μ_in (α r) * (τ - t)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Real.exp_sum]
    calc ‖Kt t τ‖
      _ ≤ ‖(T t τ).comp (Q i τ)‖ * (‖R τ‖ * ∏ r : Fin m, ‖(Q (α r) τ).comp (T τ t)‖) := by
          dsimp only [Kt]
          exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
            (mul_le_mul_of_nonneg_left
              (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _))
      _ ≤ (C * Real.exp (μ_out * (t - τ))) *
            (M_R * (C ^ m * Real.exp (∑ r : Fin m, μ_in (α r) * (τ - t)))) := by gcongr
      _ = C ^ (m + 1) * M_R *
            Real.exp (μ_out * (t - τ) + ∑ r : Fin m, μ_in (α r) * (τ - t)) := by
          rw [pow_succ, Real.exp_add]; ring
  have hJ_and_H :
      (∀ t : ℝ, J t = J 0 - ∫ τ in (0 : ℝ)..t, K τ) ∧
      (∃ C_H > 0, ∀ t : ℝ, ‖H t‖ ≤ C_H) := by
    by_cases hcase : b_end i < ∑ r : Fin m, a_end (α r)
    · set δ := (∑ r : Fin m, a_end (α r)) - b_end i
      set η := δ / (2 * (m + 1 : ℝ))
      set γ := δ / 2
      have hδ_pos : 0 < δ := sub_pos.mpr hcase
      have hη_pos : 0 < η := div_pos hδ_pos (by positivity)
      have hγ_pos : 0 < γ := half_pos hδ_pos
      obtain ⟨C, hC_pos, hC_exp⟩ := hQ_exp η hη_pos
      have hKt_bound : ∀ t : ℝ, ∀ᵐ τ ∂volume, τ ≤ t →
          ‖Kt t τ‖ ≤ C ^ (m + 1) * M_R * Real.exp (-γ * (t - τ)) := fun t ↦ by
        filter_upwards [hR_bound] with τ hRτ hτt
        have hsum : (∑ r : Fin m, (a_end (α r) - η) * (τ - t)) =
            ((∑ r : Fin m, a_end (α r)) - (m : ℝ) * η) * (τ - t) := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
        have hexp_alg : (b_end i + η) * (t - τ) +
            ∑ r : Fin m, (a_end (α r) - η) * (τ - t) ≤ -γ * (t - τ) := by
          rw [hsum]; dsimp only [η, γ, δ]
          have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
          exact le_of_eq (by field_simp; ring)
        exact (hKt_step (fun j ↦ a_end j - η) hC_pos.le hRτ ((hC_exp i t τ).1 hτt)
          fun r ↦ (hC_exp (α r) τ t).2 hτt).trans (by gcongr)
      have hK_int_Iic : ∀ t : ℝ, IntegrableOn K (Iic t) volume := fun t ↦ by
        have hIic0 : IntegrableOn K (Iic 0) volume := by
          refine ((integrableOn_exp_mul_Iic hγ_pos 0).const_mul (C ^ (m + 1) * M_R)).mono'
            hK_meas.restrict ?_
          filter_upwards [ae_restrict_of_ae (hKt_bound 0), ae_restrict_mem measurableSet_Iic]
            with τ hτ hτ0
          rw [hK_eq_Kt0]; simpa [zero_sub, mul_neg, neg_mul] using hτ hτ0
        rcases le_total t 0 with ht0 | h0t
        · exact hIic0.mono_set (Iic_subset_Iic.mpr ht0)
        · have hunion : Iic t = Iic 0 ∪ Icc 0 t := by
            ext τ; simp only [mem_Iic, mem_union, mem_Icc]
            exact ⟨fun h ↦ (le_total τ 0).imp id fun h0 ↦ ⟨h0, h⟩,
              fun h ↦ h.elim (fun h1 ↦ h1.trans h0t) And.right⟩
          rw [hunion]; exact hIic0.union (hK_loc.integrableOn_isCompact isCompact_Icc)
      refine ⟨fun t ↦ ?_, ⟨C ^ (m + 1) * M_R / γ + 1, by positivity, fun t ↦ ?_⟩⟩
      · simp only [J, normFormHomPrimitive, hcase, ↓reduceIte]
        rw [← intervalIntegral.integral_Iic_sub_Iic (hK_int_Iic 0) (hK_int_Iic t)]; abel
      · have hH_eq : H t = -(∫ τ in Iic t, Kt t τ) := by
          have hJ_eq : J t = -(∫ τ in Iic t, K τ) := by
            dsimp only [J, normFormHomPrimitive]; split_ifs; rfl
          change conjL t (J t) = _
          rw [hJ_eq, map_neg, ← ContinuousLinearMap.integral_comp_comm (conjL t) (hK_int_Iic t)]
          congr 1; exact integral_congr_ae (Eventually.of_forall fun τ ↦ hKt_eq_conj t τ)
        rw [hH_eq, norm_neg]
        exact (exp_integral_bound_Iic hγ_pos (hKt_bound t)).trans (by linarith)
    · have hcase2 : (∑ r : Fin m, b_end (α r)) < a_end i := hgap.resolve_left hcase
      set δ := a_end i - ∑ r : Fin m, b_end (α r)
      set η := δ / (2 * (m + 1 : ℝ))
      set γ := δ / 2
      have hδ_pos : 0 < δ := sub_pos.mpr hcase2
      have hη_pos : 0 < η := div_pos hδ_pos (by positivity)
      have hγ_pos : 0 < γ := half_pos hδ_pos
      obtain ⟨C, hC_pos, hC_exp⟩ := hQ_exp η hη_pos
      have hKt_bound : ∀ t : ℝ, ∀ᵐ τ ∂volume, t ≤ τ →
          ‖Kt t τ‖ ≤ C ^ (m + 1) * M_R * Real.exp (-γ * (τ - t)) := fun t ↦ by
        filter_upwards [hR_bound] with τ hRτ htτ
        have hsum : (∑ r : Fin m, (b_end (α r) + η) * (τ - t)) =
            ((∑ r : Fin m, b_end (α r)) + (m : ℝ) * η) * (τ - t) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
        have hexp_alg : (a_end i - η) * (t - τ) +
            ∑ r : Fin m, (b_end (α r) + η) * (τ - t) ≤ -γ * (τ - t) := by
          rw [hsum]; dsimp only [η, γ, δ]
          have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
          exact le_of_eq (by field_simp; ring)
        exact (hKt_step (fun j ↦ b_end j + η) hC_pos.le hRτ ((hC_exp i t τ).2 htτ)
          fun r ↦ (hC_exp (α r) τ t).1 htτ).trans (by gcongr)
      have hK_int_Ioi : ∀ t : ℝ, IntegrableOn K (Ioi t) volume := fun t ↦ by
        have hIoi0 : IntegrableOn K (Ioi 0) volume := by
          refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ_pos) 0).const_mul
            (C ^ (m + 1) * M_R)).mono' hK_meas.restrict ?_
          filter_upwards [ae_restrict_of_ae (hKt_bound 0), ae_restrict_mem measurableSet_Ioi]
            with τ hτ hτ0
          rw [hK_eq_Kt0]; simpa [sub_zero] using hτ hτ0.le
        rcases le_total 0 t with h0t | ht0
        · exact hIoi0.mono_set (Ioi_subset_Ioi h0t)
        · have hsub : Ioi t ⊆ Icc t 0 ∪ Ioi 0 := fun τ hτ ↦
            (le_or_gt τ 0).imp (fun hle ↦ ⟨hτ.le, hle⟩) id
          exact ((hK_loc.integrableOn_isCompact isCompact_Icc).union hIoi0).mono_set hsub
      refine ⟨fun t ↦ ?_, ⟨C ^ (m + 1) * M_R / γ + 1, by positivity, fun t ↦ ?_⟩⟩
      · simp only [J, normFormHomPrimitive, hcase, ↓reduceIte]
        rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hK_int_Ioi 0) (hK_int_Ioi t)]; abel
      · have hH_eq : H t = ∫ τ in Ioi t, Kt t τ := by
          have hJ_eq : J t = ∫ τ in Ioi t, K τ := by
            dsimp only [J, normFormHomPrimitive]; split_ifs; rfl
          change conjL t (J t) = _
          rw [hJ_eq, ← ContinuousLinearMap.integral_comp_comm (conjL t) (hK_int_Ioi t)]
          exact integral_congr_ae (Eventually.of_forall fun τ ↦ hKt_eq_conj t τ)
        rw [hH_eq]
        exact (exp_integral_bound_Ioi hγ_pos (hKt_bound t)).trans (by linarith)
  obtain ⟨hJ_sub, hH_bound⟩ := hJ_and_H
  have hJ_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval J a b := fun a b ↦ by
    set lo := min (min a b) 0
    set hi := max (max a b) 0
    have h0_mem : (0 : ℝ) ∈ uIcc lo hi := by
      rw [uIcc_of_le (min_le_right _ _ |>.trans (le_max_right _ _))]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
    have hint_box : IntervalIntegrable K volume lo hi :=
      intervalIntegrable_iff.mpr
        ((hK_loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
    have hac_int := hint_box.absolutelyContinuousOnInterval_intervalIntegral' h0_mem
    have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ J 0) lo hi :=
      (LipschitzWith.const (J 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hac_J_box : AbsolutelyContinuousOnInterval J lo hi :=
      (hac_const.sub hac_int).congr fun t _ ↦ (hJ_sub t).symm
    have hsub_ab : uIcc a b ⊆ uIcc lo hi := by
      have hlo_hi : lo ≤ hi := (min_le_right _ _).trans (le_max_right _ _)
      rw [uIcc_of_le hlo_hi]
      intro τ hτ
      exact ⟨(min_le_left _ _).trans hτ.1, hτ.2.trans (le_max_left _ _)⟩
    exact hac_J_box.mono hsub_ab
  have hJ_deriv : ∀ᵐ t ∂volume, HasDerivAt J (-K t) t := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hK_loc] with t ht
    have hd : HasDerivAt (fun x ↦ J 0 - ∫ τ in (0 : ℝ)..x, K τ) (0 - K t) t :=
      (hasDerivAt_const t (J 0)).sub (ht 0)
    rw [zero_sub] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall hJ_sub)
  have hJ_cont : Continuous J := by
    rw [continuous_iff_continuousAt]
    intro t₀
    exact (hJ_ac (t₀ - 1) (t₀ + 1)).continuousOn'.continuousAt
      (uIcc_of_le (by linarith : t₀ - 1 ≤ t₀ + 1) ▸ Icc_mem_nhds (by linarith) (by linarith))
  have hH_cont : Continuous H := by
    have hR_in_cont : Continuous (fun t : ℝ ↦ fun _ : Fin m ↦ T 0 t) :=
      continuous_pi fun _ ↦ flatConj_continuous_evol_snd hT 0
    have hpre_cont : Continuous (fun t : ℝ ↦ (J t).compContinuousLinearMap fun _ ↦ T 0 t) :=
      (((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin m ↦ E) (fun _ : Fin m ↦ E) E).coe_continuous.comp hR_in_cont)).clm_apply
        hJ_cont
    exact (((map_continuous (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin m ↦ E) E E)).comp (flatConj_continuous_evol_fst hT 0))).clm_apply hpre_cont
  exact ⟨hK_loc, hJ_sub, hJ_ac, hJ_deriv, hH_cont, hH_bound⟩

end HomologicalOperators

/-! ### 3. Radial cutoffs, Carathéodory measurability, and global Lipschitz mild flows -/

section RadialCutoffAndMildFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Operator-norm boundedness of `T` on any compact time box `Icc a b ×ˢ Icc a b`. -/
lemma norm_evol_bounded_on_Icc {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) (a b : ℝ) :
    ∃ M > 0, ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖T t s‖ ≤ M := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨1, one_pos, fun t ht ↦ absurd (ht.1.trans ht.2) (not_le.mpr hba)⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (flatConj_continuous_evol_uncurry hT).continuousOn
  refine ⟨max M 1, by positivity, fun t ht s hs ↦ ?_⟩
  have h : ‖T t s‖ ≤ M := hM (t, s) ⟨ht, hs⟩
  exact h.trans (le_max_left M 1)

/-- Carathéodory composition measurability: if `t ↦ F t x` is a.e. strongly measurable for every
`x`, `F t` is uniformly Lipschitz on `E` for a.e. `t`, and `γ : ℝ → E` is continuous, then
`t ↦ F t (γ t)` is a.e. strongly measurable. -/
lemma aestronglyMeasurable_comp_continuous_of_lipschitz {F : ℝ → E → E}
    (hF_meas : ∀ x : E, AEStronglyMeasurable (fun t ↦ F t x) volume)
    {L : ℝ≥0} (hF_lip : ∀ᵐ t ∂volume, LipschitzWith L (F t)) {γ : ℝ → E}
    (hγ : Continuous γ) :
    AEStronglyMeasurable (fun t ↦ F t (γ t)) volume := by
  let approx : ℕ → ℝ → E := fun n t ↦
    F t (γ ((Int.floor (((n : ℝ) + 1) * t) : ℝ) / ((n : ℝ) + 1)))
  have happrox_meas : ∀ n : ℕ, AEStronglyMeasurable (approx n) volume := fun n ↦ by
    let idx : ℝ → ℤ := fun t ↦ Int.floor (((n : ℝ) + 1) * t)
    let piece : ℤ → Set ℝ := fun k ↦ idx ⁻¹' {k}
    have hpiece_meas : ∀ k : ℤ, MeasurableSet (piece k) := fun k ↦
      measurableSet_preimage
        (Int.measurable_floor.comp (measurable_const.mul measurable_id))
        (measurableSet_singleton k)
    have hsum : approx n = fun t ↦ ∑' k : ℤ, (piece k).indicator
        (fun t ↦ F t (γ ((k : ℝ) / ((n : ℝ) + 1)))) t := by
      ext t
      rw [tsum_eq_single (idx t)]
      · simp [approx, idx, piece]
      · intro k hk
        rw [Set.indicator_of_notMem]
        simpa [piece] using hk.symm
    rw [hsum]
    refine AEStronglyMeasurable.tsum (fun k ↦ (hF_meas _).indicator (hpiece_meas k))
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox_meas ?_
  filter_upwards [hF_lip] with t ht_lip
  have hstep : Tendsto
      (fun n : ℕ ↦ (Int.floor (((n : ℝ) + 1) * t) : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hf1 : (Int.floor (((n : ℝ) + 1) * t) : ℝ) ≤ ((n : ℝ) + 1) * t := Int.floor_le _
    have hf2 : ((n : ℝ) + 1) * t - 1 < (Int.floor (((n : ℝ) + 1) * t) : ℝ) :=
      Int.sub_one_lt_floor _
    rw [Real.norm_eq_abs, abs_le]
    have hdiv1 : t - ((n : ℝ) + 1)⁻¹ <
        (Int.floor (((n : ℝ) + 1) * t) : ℝ) / ((n : ℝ) + 1) := by
      rw [lt_div_iff₀ hn1]
      calc (t - ((n : ℝ) + 1)⁻¹) * ((n : ℝ) + 1)
        _ = ((n : ℝ) + 1) * t - 1 := by field_simp
        _ < (Int.floor (((n : ℝ) + 1) * t) : ℝ) := hf2
    have hdiv2 : (Int.floor (((n : ℝ) + 1) * t) : ℝ) / ((n : ℝ) + 1) ≤ t := by
      rw [div_le_iff₀ hn1]; linarith
    constructor <;> linarith
  have hγ_tend : Tendsto
      (fun n : ℕ ↦ γ ((Int.floor (((n : ℝ) + 1) * t) : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (γ t)) := hγ.continuousAt.tendsto.comp hstep
  rw [tendsto_iff_norm_sub_tendsto_zero] at hγ_tend ⊢
  have hlim0 : Tendsto
      (fun n : ℕ ↦ (L : ℝ) * ‖γ ((Int.floor (((n : ℝ) + 1) * t) : ℝ) / ((n : ℝ) + 1)) - γ t‖)
      atTop (𝓝 0) := by
    simpa using hγ_tend.const_mul (L : ℝ)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim0
  simpa [dist_eq_norm, approx] using ht_lip.dist_le_mul _ (γ t)

/-- If `f ∈ MemExpCaratheodoryClass r f` (`1 ≤ r`), then the radially cut-off nonlinearity
`f_cut t x := normFormRadialBump ρ hρ x • f t x` belongs to `MemExpCaratheodoryClass r f_cut`,
agrees with `f` on `closedBall 0 (ρ / 2)`, vanishes for `ρ ≤ ‖x‖`, is globally Lipschitz a.e.
in `x`, and preserves vanishing of Taylor jets at `0` up to any order `m ≤ r`. -/
lemma memExpCaratheodoryClass_radialCutoff {r : ℕ} (hr : 1 ≤ r) {f : ℝ → E → E}
    (hf : MemExpCaratheodoryClass r f) {ρ : ℝ} (hρ : 0 < ρ) :
    let f_cut : ℝ → E → E := fun t x ↦ normFormRadialBump ρ hρ x • f t x
    MemExpCaratheodoryClass r f_cut ∧
    (∀ t, ∀ x ∈ Metric.closedBall (0 : E) (ρ / 2), f_cut t x = f t x) ∧
    (∀ t, ∀ x : E, ρ ≤ ‖x‖ → f_cut t x = 0) ∧
    (∃ L : ℝ≥0, ∀ᵐ t ∂volume, LipschitzWith L (f_cut t)) ∧
    (∀ m ≤ r, (∀ᵐ t ∂volume, ∀ j ≤ m, iteratedFDeriv ℝ j (f t) 0 = 0) →
      ∀ᵐ t ∂volume, ∀ j ≤ m, iteratedFDeriv ℝ j (f_cut t) 0 = 0) := by
  dsimp only
  set χ : E → ℝ := normFormRadialBump ρ hρ
  set f_cut : ℝ → E → E := fun t x ↦ χ x • f t x
  have hχ_cd : ContDiff ℝ (r : ℕ∞) χ := normFormRadialBump_contDiff hρ
  obtain ⟨M, hM, hM_bound⟩ := (memExpCaratheodoryClass_iff.mp hf).2.2.2
  have hχ_bounds : ∃ Bχ > 0, ∀ j ≤ r, ∀ x : E, ‖iteratedFDeriv ℝ j χ x‖ ≤ Bχ := by
    choose C hC_pos hC_le using fun j : Fin (r + 1) ↦
      normFormRadialBump_exists_iteratedFDeriv_bound (E := E) j.1
    refine ⟨1 + ∑ j : Fin (r + 1), C j * (ρ⁻¹) ^ j.1, by
      have : 0 ≤ ∑ j : Fin (r + 1), C j * (ρ⁻¹) ^ j.1 :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hC_pos j).le (pow_nonneg (inv_nonneg.mpr hρ.le) _)
      linarith, fun j hj x ↦ ?_⟩
    have hle := hC_le ⟨j, Nat.lt_succ_of_le hj⟩ ρ hρ x
    have hsum := Finset.single_le_sum
      (f := fun k : Fin (r + 1) ↦ C k * (ρ⁻¹) ^ k.1)
      (fun k _ ↦ mul_nonneg (hC_pos k).le (pow_nonneg (inv_nonneg.mpr hρ.le) k.1))
      (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (r + 1)))
    linarith
  obtain ⟨Bχ, hBχ_pos, hBχ_le⟩ := hχ_bounds
  set M_cut : ℝ := (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ)) * Bχ * M + 1
  have hM_cut_pos : 0 < M_cut := by positivity
  have hcut_meas : ∀ x : E, AEStronglyMeasurable (fun t ↦ f_cut t x) volume := fun x ↦
    (hf.isCaratheodoryContDiff.aestronglyMeasurable x).const_smul (χ x)
  have hcut_cd : ∀ᵐ t ∂volume, ContDiff ℝ (r : ℕ∞) (f_cut t) := by
    filter_upwards [hf.isCaratheodoryContDiff.ae_contDiff] with t ht
    exact hχ_cd.smul ht
  have hcut_bound : ∀ᵐ t ∂volume, ∀ x : E, ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j (f_cut t) x‖ ≤ M_cut := by
    filter_upwards [hf.isCaratheodoryContDiff.ae_contDiff, hM_bound] with t ht hbt x j hj
    have hsmul := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := (r : ℕ∞ω)) (n := j)
      hχ_cd ht x (mod_cast hj)
    refine hsmul.trans ?_
    have hchoose_le :
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) ≤
          ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) := by
      have h1 : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      have h2 : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
        exact_mod_cast Nat.sum_range_choose r
      rw [h1, h2]
      exact pow_le_pow_right₀ (by norm_num) hj
    have hsum_le : (∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (j - i) (f t) x‖) ≤
        (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) * Bχ * M := by
      calc ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (j - i) (f t) x‖
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Bχ * M := by
            gcongr with i hi
            · exact hBχ_le i (Nat.le_of_lt_succ (Finset.mem_range.mp hi) |>.trans hj) x
            · exact hbt x (j - i) (Nat.sub_le _ _ |>.trans hj)
        _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * Bχ * M := by
            simp only [Finset.sum_mul]
        _ ≤ (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) * Bχ * M := by gcongr
    dsimp only [M_cut]; linarith
  have hcut_car : IsCaratheodoryContDiff r f_cut :=
    isCaratheodoryContDiff_of_locallyIntegrable_bound hcut_meas hcut_cd
      (locallyIntegrable_const M_cut) hcut_bound
  have hcut_zero : ∀ t, f_cut t 0 = 0 := fun t ↦ by simp [f_cut, hf.apply_zero t]
  have hcut_fd0 : ∀ t, fderiv ℝ (f_cut t) 0 = 0 := fun t ↦ by
    have hev : f_cut t =ᶠ[𝓝 (0 : E)] f t := by
      filter_upwards [normFormRadialBump_eventuallyEq_one hρ] with x hx
      simp [f_cut, χ, hx]
    rw [hev.fderiv_eq, hf.fderiv_zero t]
  have hcut_mem : MemExpCaratheodoryClass r f_cut := by
    rw [memExpCaratheodoryClass_iff]
    exact ⟨hcut_car, hcut_zero, hcut_fd0, M_cut, hM_cut_pos, hcut_bound⟩
  have hcut_lip : ∃ L : ℝ≥0, ∀ᵐ t ∂volume, LipschitzWith L (f_cut t) := by
    refine ⟨⟨M_cut, hM_cut_pos.le⟩, ?_⟩
    filter_upwards [hcut_cd, hcut_bound] with t ht hbt
    refine lipschitzWith_of_nnNorm_fderiv_le (ht.differentiable (by norm_cast; omega)) fun x ↦ ?_
    change (‖fderiv ℝ (f_cut t) x‖₊ : ℝ) ≤ M_cut
    rw [coe_nnNorm, ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact hbt x 1 hr
  have hcut_jet : ∀ m ≤ r, (∀ᵐ t ∂volume, ∀ j ≤ m, iteratedFDeriv ℝ j (f t) 0 = 0) →
      ∀ᵐ t ∂volume, ∀ j ≤ m, iteratedFDeriv ℝ j (f_cut t) 0 = 0 := fun m _ hjet ↦ by
    filter_upwards [hjet] with t ht j hj
    have hev : f_cut t =ᶠ[𝓝 (0 : E)] f t := by
      filter_upwards [normFormRadialBump_eventuallyEq_one hρ] with x hx
      simp [f_cut, χ, hx]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    exact ht j hj
  exact ⟨hcut_mem,
    fun t x hx ↦ by simp [χ, normFormRadialBump_one_of_mem_closedBall hρ hx],
    fun t x hx ↦ by simp [χ, normFormRadialBump_zero_of_le_norm hρ hx],
    hcut_lip, hcut_jet⟩

/-- For a continuous curve `γ : ℝ → E`, if `t ↦ f t x` is a.e. strongly measurable,
`f t` is uniformly `L`-Lipschitz a.e., and `f · 0` is locally integrable, then
`r ↦ T t r (f r (γ r))` is interval integrable on any `[a, b]`. -/
lemma intervalIntegrable_evol_comp_of_lipschitz {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {f : ℝ → E → E}
    (hf_meas : ∀ x : E, AEStronglyMeasurable (fun t ↦ f t x) volume)
    {L : ℝ≥0} (hf_lip : ∀ᵐ t ∂volume, LipschitzWith L (f t))
    (hf_0_int : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ f t 0) volume a b)
    {γ : ℝ → E} (hγ : Continuous γ) (t a b : ℝ) :
    IntervalIntegrable (fun r ↦ T t r (f r (γ r))) volume a b := by
  set lo := min a b
  set hi := max a b
  obtain ⟨M_T, hMT_pos, hMT⟩ := norm_evol_bounded_on_Icc hT (min t lo) (max t hi)
  obtain ⟨Bγ, hBγ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hγ.continuousOn (s := Icc lo hi))
  have hfγ_meas : AEStronglyMeasurable (fun r ↦ f r (γ r)) volume :=
    aestronglyMeasurable_comp_continuous_of_lipschitz hf_meas hf_lip hγ
  have hT_cont : Continuous (fun r ↦ T t r) := flatConj_continuous_evol_snd hT t
  have hmeas : AEStronglyMeasurable (fun r ↦ T t r (f r (γ r))) volume :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂ hT_cont.aestronglyMeasurable
      hfγ_meas
  have hdom : IntervalIntegrable (fun r ↦ M_T * (‖f r 0‖ + (L : ℝ) * max Bγ 0)) volume a b :=
    ((hf_0_int a b).norm.add (intervalIntegrable_const (μ := volume) (a := a) (b := b))).const_mul
      M_T
  refine hdom.mono_fun' hmeas.restrict ?_
  have ht_mem : t ∈ Icc (min t lo) (max t hi) := ⟨min_le_left _ _, le_max_left _ _⟩
  filter_upwards [ae_restrict_of_ae hf_lip, ae_restrict_mem measurableSet_uIoc] with r hr_lip hr_mem
  have hr_icc : r ∈ Icc lo hi := uIoc_subset_uIcc hr_mem
  have hr_box : r ∈ Icc (min t lo) (max t hi) :=
    ⟨(min_le_right _ _).trans hr_icc.1, hr_icc.2.trans (le_max_right _ _)⟩
  have hT_le : ‖T t r‖ ≤ M_T := hMT t ht_mem r hr_box
  have hγ_le : ‖γ r‖ ≤ max Bγ 0 := (hBγ r hr_icc).trans (le_max_left _ _)
  have hf_le : ‖f r (γ r)‖ ≤ ‖f r 0‖ + (L : ℝ) * max Bγ 0 := by
    have hdiff : ‖f r (γ r) - f r 0‖ ≤ (L : ℝ) * ‖γ r‖ := by
      simpa [dist_eq_norm, sub_zero] using hr_lip.dist_le_mul (γ r) 0
    calc ‖f r (γ r)‖ = ‖f r 0 + (f r (γ r) - f r 0)‖ := by congr 1; abel
      _ ≤ ‖f r 0‖ + ‖f r (γ r) - f r 0‖ := norm_add_le _ _
      _ ≤ ‖f r 0‖ + (L : ℝ) * ‖γ r‖ := by linarith
      _ ≤ ‖f r 0‖ + (L : ℝ) * max Bγ 0 := by gcongr
  calc ‖T t r (f r (γ r))‖ ≤ ‖T t r‖ * ‖f r (γ r)‖ := (T t r).le_opNorm _
    _ ≤ M_T * (‖f r 0‖ + (L : ℝ) * max Bγ 0) :=
        mul_le_mul hT_le hf_le (norm_nonneg _) hMT_pos.le

/-- Uniqueness on `uIcc s t` for two continuous curves satisfying the same mild Carathéodory
variation-of-constants equation on a ball/domain where `f₁` and `f₂` agree and `f₁` is a.e.
Lipschitz. -/
lemma mild_eqOn_uIcc_of_eq_of_lipschitz {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {f₁ f₂ : ℝ → E → E} {L : ℝ≥0}
    (hf₁_lip : ∀ᵐ r ∂volume, LipschitzWith L (f₁ r)) {u₁ u₂ : ℝ → E} {s t : ℝ}
    (hu₁_cont : ContinuousOn u₁ (uIcc s t)) (hu₂_cont : ContinuousOn u₂ (uIcc s t))
    (hu₁_eq : ∀ τ ∈ uIcc s t, IntervalIntegrable (fun r ↦ T τ r (f₁ r (u₁ r))) volume s τ ∧
      u₁ τ = T τ s (u₁ s) + ∫ r in s..τ, T τ r (f₁ r (u₁ r)))
    (hu₂_eq : ∀ τ ∈ uIcc s t, IntervalIntegrable (fun r ↦ T τ r (f₂ r (u₂ r))) volume s τ ∧
      u₂ τ = T τ s (u₂ s) + ∫ r in s..τ, T τ r (f₂ r (u₂ r)))
    (hinit : u₁ s = u₂ s)
    (hagree : ∀ r ∈ uIcc s t, f₁ r (u₂ r) = f₂ r (u₂ r)) :
    EqOn u₁ u₂ (uIcc s t) := by
  set lo := min s t
  set hi := max s t
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := norm_evol_bounded_on_Icc hT (min 0 lo) (max 0 hi)
  have h0_box : (0 : ℝ) ∈ Icc (min 0 lo) (max 0 hi) := ⟨min_le_left _ _, le_max_left _ _⟩
  set K : ℝ := M₀ ^ 2 * (L : ℝ)
  have hK_nn : 0 ≤ K := by positivity
  set w₁ : ℝ → E := fun τ ↦ T 0 τ (u₁ τ)
  set w₂ : ℝ → E := fun τ ↦ T 0 τ (u₂ τ)
  have hw_eq : ∀ {u : ℝ → E} {f : ℝ → E → E},
      (∀ τ ∈ uIcc s t, IntervalIntegrable (fun r ↦ T τ r (f r (u r))) volume s τ ∧
        u τ = T τ s (u s) + ∫ r in s..τ, T τ r (f r (u r))) →
      ∀ τ ∈ uIcc s t, IntervalIntegrable (fun r ↦ T 0 r (f r (u r))) volume s τ ∧
        T 0 τ (u τ) = T 0 s (u s) + ∫ r in s..τ, T 0 r (f r (u r)) := fun {u f} hu τ hτ ↦ by
    have hint_t : IntervalIntegrable (fun r ↦ T τ r (f r (u r))) volume s τ := (hu τ hτ).1
    have hint : IntervalIntegrable (fun r ↦ T 0 τ (T τ r (f r (u r)))) volume s τ :=
      ⟨(T 0 τ).integrable_comp hint_t.1, (T 0 τ).integrable_comp hint_t.2⟩
    have hint' : IntervalIntegrable (fun r ↦ T 0 r (f r (u r))) volume s τ :=
      hint.congr (fun r _ ↦ hT.comp_apply 0 τ r (f r (u r)))
    refine ⟨hint', ?_⟩
    rw [(hu τ hτ).2, map_add, hT.comp_apply 0 τ s (u s),
      ← ContinuousLinearMap.intervalIntegral_comp_comm (T 0 τ) hint_t]
    congr 1
    exact intervalIntegral.integral_congr fun r _ ↦ hT.comp_apply 0 τ r (f r (u r))
  have hw₁_eq := hw_eq hu₁_eq
  have hw₂_eq := hw_eq hu₂_eq
  have hw₁_cont : ContinuousOn w₁ (uIcc s t) :=
    (flatConj_continuous_evol_snd hT 0).continuousOn.clm_apply hu₁_cont
  have hw₂_cont : ContinuousOn w₂ (uIcc s t) :=
    (flatConj_continuous_evol_snd hT 0).continuousOn.clm_apply hu₂_cont
  have hdiff_bound : ∀ τ ∈ uIcc s t, ‖w₁ τ - w₂ τ‖ ≤
      |∫ r in s..τ, K * ‖w₁ r - w₂ r‖| := fun τ hτ ↦ by
    have hsub_eq : w₁ τ - w₂ τ = ∫ r in s..τ, (T 0 r (f₁ r (u₁ r)) - T 0 r (f₂ r (u₂ r))) := by
      dsimp only [w₁, w₂]
      rw [(hw₁_eq τ hτ).2, (hw₂_eq τ hτ).2, hinit, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hw₁_eq τ hτ).1 (hw₂_eq τ hτ).1]
    rw [hsub_eq]
    have hK_int : IntervalIntegrable (fun r ↦ K * ‖w₁ r - w₂ r‖) volume s τ :=
      (ContinuousOn.const_mul (hw₁_cont.sub hw₂_cont).norm K).mono
        (uIcc_subset_uIcc left_mem_uIcc hτ) |>.intervalIntegrable
    have hsub_icc : uIcc s τ ⊆ Icc lo hi := uIcc_subset_uIcc left_mem_uIcc hτ
    have hnorm_ae : ∀ᵐ r ∂volume, r ∈ uIoc s τ →
        ‖T 0 r (f₁ r (u₁ r)) - T 0 r (f₂ r (u₂ r))‖ ≤ K * ‖w₁ r - w₂ r‖ := by
      filter_upwards [hf₁_lip] with r hr_lip hr_mem
      have hr_icc : r ∈ Icc lo hi := hsub_icc (uIoc_subset_uIcc hr_mem)
      have hr_st : r ∈ uIcc s t := hr_icc
      have hr_box : r ∈ Icc (min 0 lo) (max 0 hi) :=
        ⟨(min_le_right _ _).trans hr_icc.1, hr_icc.2.trans (le_max_right _ _)⟩
      have hT0r : ‖T 0 r‖ ≤ M₀ := hM₀ 0 h0_box r hr_box
      have hTr0 : ‖T r 0‖ ≤ M₀ := hM₀ r hr_box 0 h0_box
      have hu_diff : ‖u₁ r - u₂ r‖ ≤ M₀ * ‖w₁ r - w₂ r‖ := by
        have heq : u₁ r - u₂ r = T r 0 (w₁ r - w₂ r) := by
          dsimp only [w₁, w₂]
          rw [map_sub, hT.comp_symm_apply r 0, hT.comp_symm_apply r 0]
        rw [heq]
        exact ((T r 0).le_opNorm _).trans (mul_le_mul_of_nonneg_right hTr0 (norm_nonneg _))
      rw [← hagree r hr_st, ← map_sub]
      calc ‖T 0 r (f₁ r (u₁ r) - f₁ r (u₂ r))‖
        _ ≤ ‖T 0 r‖ * ‖f₁ r (u₁ r) - f₁ r (u₂ r)‖ := (T 0 r).le_opNorm _
        _ ≤ M₀ * ((L : ℝ) * ‖u₁ r - u₂ r‖) := by
            refine mul_le_mul hT0r ?_ (norm_nonneg _) hM₀_pos.le
            simpa [dist_eq_norm] using hr_lip.dist_le_mul (u₁ r) (u₂ r)
        _ ≤ M₀ * ((L : ℝ) * (M₀ * ‖w₁ r - w₂ r‖)) := by gcongr
        _ = K * ‖w₁ r - w₂ r‖ := by dsimp only [K]; ring
    rcases le_total s τ with hsτ | hτs
    · rw [uIoc_of_le hsτ] at hnorm_ae
      have h1 := intervalIntegral.norm_integral_le_of_norm_le hsτ hnorm_ae hK_int
      exact h1.trans (le_abs_self _)
    · rw [intervalIntegral.integral_symm τ s, norm_neg,
        intervalIntegral.integral_symm τ s, abs_neg]
      rw [uIoc_of_ge hτs] at hnorm_ae
      have h1 := intervalIntegral.norm_integral_le_of_norm_le hτs hnorm_ae hK_int.symm
      exact h1.trans (le_abs_self _)
  have hgronwall_fwd : ∀ a b : ℝ, a ≤ b →
      ∀ (φ : ℝ → ℝ), ContinuousOn φ (Icc a b) → (∀ r ∈ Icc a b, 0 ≤ φ r) →
      (∀ r ∈ Icc a b, φ r ≤ ∫ σ in a..r, K * φ σ) → ∀ r ∈ Icc a b, φ r = 0 := by
    intro a b hab φ hφ_cont hφ_nn hφ_int r hr
    set F : ℝ → ℝ := fun x ↦ ∫ σ in a..x, K * φ σ
    have hKφ_cont : ContinuousOn (fun σ ↦ K * φ σ) (Icc a b) := continuousOn_const.mul hφ_cont
    have hF_diff : ∀ x ∈ Ico a b, HasDerivWithinAt F (K * φ x) (Ici x) x := fun x hx ↦ by
      have h_int : IntervalIntegrable (fun σ ↦ K * φ σ) volume a x := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
        exact (hKφ_cont.mono (Icc_subset_Icc_right hx.2.le)).integrableOn_Icc
      have hcont_within : ContinuousWithinAt (fun σ ↦ K * φ σ) (Ioi x) x :=
        (hKφ_cont x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem hx)
      have hmeas_at : StronglyMeasurableAtFilter (fun σ ↦ K * φ σ) (𝓝[>] x) volume :=
        ⟨Icc x b, Icc_mem_nhdsGT hx.2,
          (hKφ_cont.mono (Icc_subset_Icc_left hx.1)).aestronglyMeasurable measurableSet_Icc⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right h_int hmeas_at hcont_within
    have hF_bound : ∀ x ∈ Ico a b, ‖K * φ x‖ ≤ K * ‖F x‖ + 0 := fun x hx ↦ by
      have hFx_nn : 0 ≤ F x :=
        intervalIntegral.integral_nonneg hx.1 fun σ hσ ↦
          mul_nonneg hK_nn (hφ_nn σ ⟨hσ.1, hσ.2.trans hx.2.le⟩)
      have hφx_le : φ x ≤ F x := hφ_int x ⟨hx.1, hx.2.le⟩
      rw [Real.norm_of_nonneg (mul_nonneg hK_nn (hφ_nn x ⟨hx.1, hx.2.le⟩)),
        Real.norm_of_nonneg hFx_nn, add_zero]
      exact mul_le_mul_of_nonneg_left hφx_le hK_nn
    have hF_cont : ContinuousOn F (Icc a b) := by
      have hI : IntegrableOn (fun σ ↦ K * φ σ) (uIcc a b) volume := by
        rw [uIcc_of_le hab]; exact hKφ_cont.integrableOn_Icc
      have hprim := intervalIntegral.continuousOn_primitive_interval hI
      rw [uIcc_of_le hab] at hprim
      exact hprim
    have hF_init : ‖F a‖ ≤ 0 := by simp [F]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hF_cont hF_diff hF_init hF_bound r hr
    rw [gronwallBound_ε0_δ0] at hgr
    have hFr0 : F r = 0 := norm_eq_zero.mp (le_antisymm hgr (norm_nonneg _))
    exact le_antisymm ((hφ_int r hr).trans_eq hFr0) (hφ_nn r hr)
  intro τ hτ
  have hw_eq_st : w₁ τ = w₂ τ := by
    rcases le_total s t with hst | hts
    · rw [uIcc_of_le hst] at hτ
      have hsub : Icc s t ⊆ uIcc s t := by rw [uIcc_of_le hst]
      have h0 := hgronwall_fwd s t hst (fun r ↦ ‖w₁ r - w₂ r‖)
        ((hw₁_cont.mono hsub).sub (hw₂_cont.mono hsub)).norm (fun _ _ ↦ norm_nonneg _)
        (fun r hr ↦ by
          have h1 := hdiff_bound r (hsub hr)
          have hnn : 0 ≤ ∫ σ in s..r, K * ‖w₁ σ - w₂ σ‖ :=
            intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ mul_nonneg hK_nn (norm_nonneg _)
          rwa [abs_of_nonneg hnn] at h1) τ hτ
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    · rw [uIcc_of_ge hts] at hτ
      have hsub : Icc (-s) (-t) ⊆ (fun r ↦ -r) ⁻¹' uIcc s t := by
        intro r hr
        rw [mem_preimage, uIcc_of_ge hts]
        exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hφ_eq : ∀ r ∈ Icc (-s) (-t),
          ‖w₁ (-r) - w₂ (-r)‖ ≤ ∫ σ in (-s)..r, K * ‖w₁ (-σ) - w₂ (-σ)‖ := fun r hr ↦ by
        have hr_st : -r ∈ uIcc s t := hsub hr
        have h1 := hdiff_bound (-r) hr_st
        have hcomp : ∫ σ in (-s)..r, K * ‖w₁ (-σ) - w₂ (-σ)‖ =
            -(∫ σ in s..(-r), K * ‖w₁ σ - w₂ σ‖) := by
          rw [intervalIntegral.integral_comp_neg (fun σ ↦ K * ‖w₁ σ - w₂ σ‖)]
          simp [intervalIntegral.integral_symm (-r) s]
        have hnn : 0 ≤ ∫ σ in (-s)..r, K * ‖w₁ (-σ) - w₂ (-σ)‖ :=
          intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ mul_nonneg hK_nn (norm_nonneg _)
        have hpos : ∫ σ in (-s)..r, K * ‖w₁ (-σ) - w₂ (-σ)‖ =
            |∫ σ in s..(-r), K * ‖w₁ σ - w₂ σ‖| := by
          rw [← abs_of_nonneg hnn, hcomp, abs_neg]
        exact h1.trans_eq hpos.symm
      have hcont_neg : ContinuousOn (fun r ↦ ‖w₁ (-r) - w₂ (-r)‖) (Icc (-s) (-t)) :=
        ((hw₁_cont.sub hw₂_cont).norm.comp continuous_neg.continuousOn fun r hr ↦ hsub hr)
      have h0 := hgronwall_fwd (-s) (-t) (neg_le_neg hts) (fun r ↦ ‖w₁ (-r) - w₂ (-r)‖)
        hcont_neg (fun _ _ ↦ norm_nonneg _) hφ_eq (-τ) ⟨neg_le_neg hτ.2, neg_le_neg hτ.1⟩
      simpa using sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hu := congrArg (T τ 0) hw_eq_st
  dsimp only [w₁, w₂] at hu
  rwa [hT.comp_symm_apply τ 0, hT.comp_symm_apply τ 0] at hu

/-- Global existence and uniqueness of a mild Carathéodory flow for an invertible whole-line
evolution family `T` and any perturbation `f` that is measurable in `t`, uniformly Lipschitz a.e.
in `x`, and locally integrable at `x = 0`. -/
theorem exists_isMildCaratheodoryFlow_of_lipschitz {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {f : ℝ → E → E}
    (hf_meas : ∀ x : E, AEStronglyMeasurable (fun t ↦ f t x) volume)
    {L : ℝ≥0} (hf_lip : ∀ᵐ t ∂volume, LipschitzWith L (f t))
    (hf_0_int : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ f t 0) volume a b) :
    ∃ U : ℝ → ℝ → E → E, IsMildCaratheodoryFlow T f U := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hsolve_ref : ∀ (N : ℕ) (s : ℝ), s ∈ Icc (-(N : ℝ)) N → ∀ (w₀ : E), ∃ w : ℝ → E,
      ContinuousOn w (Icc (-(N : ℝ)) N) ∧ w s = w₀ ∧
      ∀ τ ∈ Icc (-(N : ℝ)) N,
        IntervalIntegrable (fun r ↦ T 0 r (f r (T r 0 (w r)))) volume s τ ∧
        w τ = w₀ + ∫ r in s..τ, T 0 r (f r (T r 0 (w r))) := by
    intro N s hs_mem w₀
    set a : ℝ := -(N : ℝ)
    set b : ℝ := (N : ℝ)
    have hab : a ≤ b := by dsimp only [a, b]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have h0_mem : (0 : ℝ) ∈ Icc a b := ⟨by dsimp only [a]; linarith, by dsimp only [b]; positivity⟩
    obtain ⟨M₀, hM₀_pos, hM₀⟩ := norm_evol_bounded_on_Icc hT a b
    have hint_curve : ∀ γ : C(Icc a b, E),
        IntervalIntegrable (fun r ↦ T 0 r (f r (T r 0 (IccExtend hab γ r)))) volume a b := by
      intro γ
      have hcurve : Continuous (fun r ↦ T r 0 (IccExtend hab γ r)) :=
        (flatConj_continuous_evol_fst hT 0).clm_apply γ.continuous.Icc_extend'
      exact intervalIntegrable_evol_comp_of_lipschitz hT hf_meas hf_lip hf_0_int hcurve 0 a b
    let next : C(Icc a b, E) → C(Icc a b, E) := fun γ ↦
      { toFun := fun τ ↦ w₀ + ∫ r in s..τ.1, T 0 r (f r (T r 0 (IccExtend hab γ r)))
        continuous_toFun := by
          have hprim : ContinuousOn (fun t ↦ ∫ r in s..t,
              T 0 r (f r (T r 0 (IccExtend hab γ r)))) (uIcc a b) :=
            intervalIntegral.continuousOn_primitive_interval' (hint_curve γ)
              (by rwa [uIcc_of_le hab])
          rw [uIcc_of_le hab] at hprim
          exact (continuousOn_const.add hprim).comp_continuous continuous_subtype_val Subtype.prop }
    set K : ℝ := M₀ ^ 2 * (L : ℝ)
    have hK_nn : 0 ≤ K := by positivity
    have hiter_dist : ∀ (n : ℕ) (γ₁ γ₂ : C(Icc a b, E)) (τ : Icc a b),
        dist ((next^[n] γ₁) τ) ((next^[n] γ₂) τ) ≤
          (K * |τ.1 - s|) ^ n / (Nat.factorial n : ℝ) * dist γ₁ γ₂ := by
      intro n
      induction n with
      | zero => intro γ₁ γ₂ τ; simpa using ContinuousMap.dist_apply_le_dist (f := γ₁) (g := γ₂) τ
      | succ n ih =>
        intro γ₁ γ₂ τ
        set Y := next^[n] γ₁
        set Z := next^[n] γ₂
        have hintY : IntervalIntegrable
            (fun r ↦ T 0 r (f r (T r 0 (IccExtend hab Y r)))) volume s τ.1 :=
          (hint_curve Y).mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hs_mem) (Icc_subset_uIcc τ.2))
        have hintZ : IntervalIntegrable
            (fun r ↦ T 0 r (f r (T r 0 (IccExtend hab Z r)))) volume s τ.1 :=
          (hint_curve Z).mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hs_mem) (Icc_subset_uIcc τ.2))
        rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
        dsimp only [next, ContinuousMap.coe_mk]
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hintY hintZ]
        have hstep_integrand : ∀ᵐ r ∂volume, r ∈ uIoc s τ.1 →
            ‖T 0 r (f r (T r 0 (IccExtend hab Y r))) -
              T 0 r (f r (T r 0 (IccExtend hab Z r)))‖ ≤
              K * ((K * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist γ₁ γ₂) := by
          filter_upwards [hf_lip] with r hr_lip hr_mem
          have hr_icc : r ∈ Icc a b := by
            have h1 := uIcc_subset_uIcc (Icc_subset_uIcc hs_mem) (Icc_subset_uIcc τ.2)
              (uIoc_subset_uIcc hr_mem)
            rwa [uIcc_of_le hab] at h1
          have hT0r : ‖T 0 r‖ ≤ M₀ := hM₀ 0 h0_mem r hr_icc
          have hTr0 : ‖T r 0‖ ≤ M₀ := hM₀ r hr_icc 0 h0_mem
          rw [← map_sub, IccExtend_of_mem hab _ hr_icc, IccExtend_of_mem hab _ hr_icc]
          calc ‖T 0 r (f r (T r 0 (Y ⟨r, hr_icc⟩)) - f r (T r 0 (Z ⟨r, hr_icc⟩)))‖
            _ ≤ ‖T 0 r‖ * ‖f r (T r 0 (Y ⟨r, hr_icc⟩)) - f r (T r 0 (Z ⟨r, hr_icc⟩))‖ :=
                (T 0 r).le_opNorm _
            _ ≤ M₀ * ((L : ℝ) * ‖T r 0 (Y ⟨r, hr_icc⟩) - T r 0 (Z ⟨r, hr_icc⟩)‖) := by
                refine mul_le_mul hT0r ?_ (norm_nonneg _) hM₀_pos.le
                simpa [dist_eq_norm] using hr_lip.dist_le_mul _ _
            _ ≤ M₀ * ((L : ℝ) * (M₀ * ‖Y ⟨r, hr_icc⟩ - Z ⟨r, hr_icc⟩‖)) := by
                gcongr; rw [← map_sub]
                exact ((T r 0).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right hTr0 (norm_nonneg _))
            _ ≤ K * ((K * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist γ₁ γ₂) := by
                have hih := ih γ₁ γ₂ ⟨r, hr_icc⟩
                rw [dist_eq_norm] at hih
                calc M₀ * ((L : ℝ) * (M₀ * ‖Y ⟨r, hr_icc⟩ - Z ⟨r, hr_icc⟩‖))
                  _ = K * ‖Y ⟨r, hr_icc⟩ - Z ⟨r, hr_icc⟩‖ := by dsimp only [K]; ring
                  _ ≤ K * ((K * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist γ₁ γ₂) :=
                      mul_le_mul_of_nonneg_left hih hK_nn
        have hdom_int : IntervalIntegrable
            (fun r ↦ K * ((K * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist γ₁ γ₂)) volume s τ.1 :=
          (Continuous.intervalIntegrable (by fun_prop) s τ.1)
        have hnorm_le : ‖∫ r in s..τ.1,
            (T 0 r (f r (T r 0 (IccExtend hab Y r))) -
              T 0 r (f r (T r 0 (IccExtend hab Z r))))‖ ≤
            |∫ r in s..τ.1, K * ((K * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist γ₁ γ₂)| := by
          rcases le_total s τ.1 with hsτ | hτs
          · rw [uIoc_of_le hsτ] at hstep_integrand
            exact (intervalIntegral.norm_integral_le_of_norm_le hsτ hstep_integrand
              hdom_int).trans (le_abs_self _)
          · rw [intervalIntegral.integral_symm τ.1 s, norm_neg,
              intervalIntegral.integral_symm τ.1 s, abs_neg]
            rw [uIoc_of_ge hτs] at hstep_integrand
            exact (intervalIntegral.norm_integral_le_of_norm_le hτs hstep_integrand
              hdom_int.symm).trans (le_abs_self _)
        refine hnorm_le.trans ?_
        have hint_shift : |∫ r in s..τ.1, |r - s| ^ n| = |τ.1 - s| ^ (n + 1) / (n + 1 : ℝ) := by
          have hsub_var : ∫ r in s..τ.1, |r - s| ^ n = ∫ u in (0 : ℝ)..(τ.1 - s), |u| ^ n := by
            simpa [sub_self] using intervalIntegral.integral_comp_sub_right (fun u ↦ |u| ^ n) s
              (a := s) (b := τ.1)
          rw [hsub_var]
          rcases le_total 0 (τ.1 - s) with hd0 | hd0
          · have hpos : ∫ u in (0 : ℝ)..(τ.1 - s), |u| ^ n = ∫ u in (0 : ℝ)..(τ.1 - s), u ^ n :=
              intervalIntegral.integral_congr fun u hu ↦ by
                rw [uIcc_of_le hd0] at hu; rw [abs_of_nonneg hu.1]
            rw [hpos, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, abs_of_nonneg hd0,
              abs_of_nonneg (by positivity)]
          · have hneg : ∫ u in (0 : ℝ)..(τ.1 - s), |u| ^ n =
                -(∫ u in (0 : ℝ)..-(τ.1 - s), u ^ n) := by
              have hc : ∫ u in (0 : ℝ)..-(τ.1 - s), u ^ n =
                  ∫ u in (0 : ℝ)..-(τ.1 - s), |u| ^ n :=
                intervalIntegral.integral_congr fun u hu ↦ by
                  rw [uIcc_of_le (neg_nonneg.mpr hd0)] at hu; rw [abs_of_nonneg hu.1]
              have hneg_comp := intervalIntegral.integral_comp_neg (fun u ↦ |u| ^ n)
                (a := -(τ.1 - s)) (b := (0 : ℝ))
              simp only [abs_neg, neg_neg, neg_zero] at hneg_comp
              rw [hc, ← hneg_comp, intervalIntegral.integral_symm (-(τ.1 - s)) 0, neg_neg]
            rw [hneg, abs_neg, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
              abs_of_nonpos hd0, abs_of_nonneg (div_nonneg (pow_nonneg (neg_nonneg.mpr hd0) _)
                (by positivity))]
        have hpull : (∫ r in s..τ.1, K * ((K * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist γ₁ γ₂)) =
            (K ^ (n + 1) * dist γ₁ γ₂ / (Nat.factorial n : ℝ)) * ∫ r in s..τ.1, |r - s| ^ n := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext r; rw [mul_pow, pow_succ]; ring
        have hdist_nn : 0 ≤ dist γ₁ γ₂ := dist_nonneg
        have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        rw [hpull, abs_mul, abs_of_nonneg (by positivity), hint_shift, Nat.factorial_succ, mul_pow]
        push_cast; field_simp
        rw [mul_pow]
        have hK_eq : (M₀ ^ 2) ^ (n + 1) * (L : ℝ) ^ (n + 1) = K ^ (n + 1) := by
          dsimp only [K]; rw [mul_pow]
        rw [hK_eq]; exact le_of_eq (by ring)
    obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * K * N)
      |>.eventually (gt_mem_nhds zero_lt_one)).exists
    have hn_nn : 0 ≤ (2 * K * N) ^ n / (Nat.factorial n : ℝ) := by positivity
    have hcontract : ContractingWith ((2 * K * N) ^ n / (Nat.factorial n : ℝ)).toNNReal
        (next^[n]) := by
      refine ⟨Real.toNNReal_lt_one.2 hn, LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ ?_⟩
      rw [Real.coe_toNNReal _ hn_nn, ContinuousMap.dist_le (by positivity)]
      intro τ
      refine (hiter_dist n γ₁ γ₂ τ).trans ?_
      have hτ_le : |τ.1 - s| ≤ 2 * (N : ℝ) := by
        have h1 : |τ.1| ≤ (N : ℝ) := abs_le.mpr ⟨τ.2.1, τ.2.2⟩
        have h2 : |s| ≤ (N : ℝ) := abs_le.mpr ⟨hs_mem.1, hs_mem.2⟩
        calc |τ.1 - s| ≤ |τ.1| + |s| := abs_sub _ _
          _ ≤ (N : ℝ) + (N : ℝ) := add_le_add h1 h2
          _ = 2 * (N : ℝ) := by ring
      have hmul : K * |τ.1 - s| ≤ 2 * K * N := by
        calc K * |τ.1 - s| ≤ K * (2 * N) := mul_le_mul_of_nonneg_left hτ_le hK_nn
          _ = 2 * K * N := by ring
      gcongr
    have : Nonempty C(Icc a b, E) := ⟨ContinuousMap.const _ 0⟩
    have hγ : Function.IsFixedPt next (hcontract.fixedPoint (next^[n])) :=
      hcontract.isFixedPt_fixedPoint_iterate
    set γ : C(Icc a b, E) := hcontract.fixedPoint (next^[n])
    refine ⟨IccExtend hab γ, γ.continuous.Icc_extend'.continuousOn, ?_, fun τ hτ ↦ ?_⟩
    · have hs_fix := DFunLike.congr_fun hγ.symm ⟨s, hs_mem⟩
      simpa [next, IccExtend_of_mem hab _ hs_mem] using hs_fix
    · have hτ_fix := DFunLike.congr_fun hγ.symm ⟨τ, hτ⟩
      have hint_τ : IntervalIntegrable
          (fun r ↦ T 0 r (f r (T r 0 (IccExtend hab γ r)))) volume s τ :=
        (hint_curve γ).mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hs_mem) (Icc_subset_uIcc hτ))
      refine ⟨hint_τ, ?_⟩
      rw [IccExtend_of_mem hab _ hτ]
      exact hτ_fix
  choose w_box hw_cont hw_s hw_eq using hsolve_ref
  have hw_agree : ∀ (N₁ N₂ : ℕ) (s : ℝ) (hs₁ : s ∈ Icc (-(N₁ : ℝ)) N₁)
      (hs₂ : s ∈ Icc (-(N₂ : ℝ)) N₂) (w₀ : E), N₁ ≤ N₂ →
      EqOn (w_box N₁ s hs₁ w₀) (w_box N₂ s hs₂ w₀) (Icc (-(N₁ : ℝ)) N₁) := by
    intro N₁ N₂ s hs₁ hs₂ w₀ hN₁₂ τ hτ
    have hsub : Icc (-(N₁ : ℝ)) N₁ ⊆ Icc (-(N₂ : ℝ)) N₂ :=
      Icc_subset_Icc (by linarith [show (N₁ : ℝ) ≤ N₂ from Nat.cast_le.mpr hN₁₂])
        (Nat.cast_le.mpr hN₁₂)
    set u₁ : ℝ → E := fun r ↦ T r 0 (w_box N₁ s hs₁ w₀ r)
    set u₂ : ℝ → E := fun r ↦ T r 0 (w_box N₂ s hs₂ w₀ r)
    have hu₁_cont : ContinuousOn u₁ (uIcc s τ) :=
      (flatConj_continuous_evol_fst hT 0).continuousOn.clm_apply
        ((hw_cont N₁ s hs₁ w₀).mono (by
          rw [← uIcc_of_le (show (-(N₁ : ℝ)) ≤ N₁ by linarith)]
          exact uIcc_subset_uIcc (Icc_subset_uIcc hs₁) (Icc_subset_uIcc hτ)))
    have hu₂_cont : ContinuousOn u₂ (uIcc s τ) :=
      (flatConj_continuous_evol_fst hT 0).continuousOn.clm_apply
        ((hw_cont N₂ s hs₂ w₀).mono (by
          rw [← uIcc_of_le (show (-(N₂ : ℝ)) ≤ N₂ by linarith)]
          exact uIcc_subset_uIcc (Icc_subset_uIcc hs₂) (Icc_subset_uIcc (hsub hτ))))
    have hu_eq : ∀ {N : ℕ} (hsN : s ∈ Icc (-(N : ℝ)) N) (hτN : τ ∈ Icc (-(N : ℝ)) N)
        (r : ℝ), r ∈ uIcc s τ →
        IntervalIntegrable (fun σ ↦ T r σ (f σ (T σ 0 (w_box N s hsN w₀ σ)))) volume s r ∧
        T r 0 (w_box N s hsN w₀ r) = T r s (T s 0 (w_box N s hsN w₀ s)) +
          ∫ σ in s..r, T r σ (f σ (T σ 0 (w_box N s hsN w₀ σ))) := by
      intro N hsN hτN r hr
      have hrN : r ∈ Icc (-(N : ℝ)) N := by
        have h1 := uIcc_subset_uIcc (Icc_subset_uIcc hsN) (Icc_subset_uIcc hτN) hr
        rwa [uIcc_of_le (by linarith : (-(N : ℝ)) ≤ N)] at h1
      obtain ⟨hint, heq⟩ := hw_eq N s hsN w₀ r hrN
      have hint0 : IntervalIntegrable
          (fun σ ↦ T r 0 (T 0 σ (f σ (T σ 0 (w_box N s hsN w₀ σ))))) volume s r :=
        ⟨(T r 0).integrable_comp hint.1, (T r 0).integrable_comp hint.2⟩
      have hint' : IntervalIntegrable
          (fun σ ↦ T r σ (f σ (T σ 0 (w_box N s hsN w₀ σ)))) volume s r :=
        hint0.congr (fun σ _ ↦ hT.comp_apply r 0 σ _)
      refine ⟨hint', ?_⟩
      rw [heq, hw_s N s hsN w₀, map_add, hT.comp_apply r s 0 w₀,
        ← ContinuousLinearMap.intervalIntegral_comp_comm (T r 0) hint]
      congr 1
      exact intervalIntegral.integral_congr fun σ _ ↦ hT.comp_apply r 0 σ _
    have hinit : u₁ s = u₂ s := by simp [u₁, u₂, hw_s]
    have hu_eqOn := mild_eqOn_uIcc_of_eq_of_lipschitz hT hf_lip hu₁_cont hu₂_cont
      (fun r hr ↦ hu_eq hs₁ hτ r hr) (fun r hr ↦ hu_eq hs₂ (hsub hτ) r hr) hinit (fun _ _ ↦ rfl)
    have huτ := hu_eqOn right_mem_uIcc
    have := congrArg (T 0 τ) huτ
    simpa [u₁, u₂, hT.comp_symm_apply 0 τ] using this
  let w_glob : ℝ → ℝ → E → E := fun t s x ↦
    let N : ℕ := Nat.ceil (max |t| |s|) + 1
    have hsN : s ∈ Icc (-(N : ℝ)) N := abs_le.mp <|
      (le_max_right _ _).trans ((Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith))
    w_box N s hsN (T 0 s x) t
  have hw_glob_eq : ∀ (N : ℕ) (s : ℝ) (hsN : s ∈ Icc (-(N : ℝ)) N) (x : E) (τ : ℝ),
      τ ∈ Icc (-(N : ℝ)) N → w_glob τ s x = w_box N s hsN (T 0 s x) τ := by
    intro N s hsN x τ hτ
    set M := Nat.ceil (max |τ| |s|) + 1
    have hτM : τ ∈ Icc (-(M : ℝ)) M := abs_le.mp <|
      (le_max_left _ _).trans ((Nat.le_ceil _).trans (by dsimp only [M]; push_cast; linarith))
    have hsM : s ∈ Icc (-(M : ℝ)) M := abs_le.mp <|
      (le_max_right _ _).trans ((Nat.le_ceil _).trans (by dsimp only [M]; push_cast; linarith))
    change w_box M s hsM (T 0 s x) τ = w_box N s hsN (T 0 s x) τ
    rcases le_total M N with hMN | hNM
    · exact hw_agree M N s hsM hsN (T 0 s x) hMN hτM
    · exact (hw_agree N M s hsN hsM (T 0 s x) hNM hτ).symm
  let U : ℝ → ℝ → E → E := fun t s x ↦ T t 0 (w_glob t s x)
  have hU_sol : ∀ s : ℝ, ∀ x : E, Continuous (fun t ↦ U t s x) ∧
      ∀ t : ℝ, IntervalIntegrable (fun r ↦ T t r (f r (U r s x))) volume s t ∧
        U t s x = T t s x + ∫ r in s..t, T t r (f r (U r s x)) := by
    intro s x
    have hcont : Continuous (fun t ↦ U t s x) := by
      rw [continuous_iff_continuousAt]
      intro t₀
      set N : ℕ := Nat.ceil (max (|t₀| + 1) |s|) + 1
      have hsN : s ∈ Icc (-(N : ℝ)) N := abs_le.mp <|
        (le_max_right _ _).trans ((Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith))
      have hsub : Ioo (t₀ - 1) (t₀ + 1) ⊆ Icc (-(N : ℝ)) N := fun t ht ↦ by
        have htabs : |t| ≤ |t₀| + 1 := abs_le.mpr
          ⟨by linarith [ht.1, neg_le_abs t₀], by linarith [ht.2, le_abs_self t₀]⟩
        exact abs_le.mp <| htabs.trans ((le_max_left _ _).trans
          ((Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith)))
      have hev : (fun t ↦ U t s x) =ᶠ[𝓝 t₀] (fun t ↦ T t 0 (w_box N s hsN (T 0 s x) t)) := by
        filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
          with t ht
        dsimp only [U]
        rw [hw_glob_eq N s hsN x t (hsub ht)]
      have hca : ContinuousAt (fun t ↦ T t 0 (w_box N s hsN (T 0 s x) t)) t₀ := by
        have ht₀N : t₀ ∈ Ioo (t₀ - 1) (t₀ + 1) := ⟨by linarith, by linarith⟩
        have hcon : ContinuousOn (fun t ↦ T t 0 (w_box N s hsN (T 0 s x) t))
            (Ioo (t₀ - 1) (t₀ + 1)) :=
          (flatConj_continuous_evol_fst hT 0).continuousOn.clm_apply
            ((hw_cont N s hsN (T 0 s x)).mono hsub)
        exact hcon.continuousAt (isOpen_Ioo.mem_nhds ht₀N)
      exact hca.congr hev.symm
    refine ⟨hcont, fun t ↦ ?_⟩
    set N : ℕ := Nat.ceil (max |t| |s|) + 1
    have htN : t ∈ Icc (-(N : ℝ)) N := abs_le.mp <|
      (le_max_left _ _).trans ((Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith))
    have hsN : s ∈ Icc (-(N : ℝ)) N := abs_le.mp <|
      (le_max_right _ _).trans ((Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith))
    obtain ⟨hint, heq⟩ := hw_eq N s hsN (T 0 s x) t htN
    have hint_eq : IntervalIntegrable (fun r ↦ T t r (f r (U r s x))) volume s t := by
      have h0 : IntervalIntegrable
          (fun r ↦ T t 0 (T 0 r (f r (T r 0 (w_box N s hsN (T 0 s x) r))))) volume s t :=
        ⟨(T t 0).integrable_comp hint.1, (T t 0).integrable_comp hint.2⟩
      have h1 : IntervalIntegrable
          (fun r ↦ T t r (f r (T r 0 (w_box N s hsN (T 0 s x) r)))) volume s t :=
        h0.congr (fun r _ ↦ hT.comp_apply t 0 r _)
      refine h1.congr (fun r hr ↦ ?_)
      have hrN : r ∈ Icc (-(N : ℝ)) N := by
        have h2 := uIcc_subset_uIcc (Icc_subset_uIcc hsN) (Icc_subset_uIcc htN)
          (uIoc_subset_uIcc hr)
        rwa [uIcc_of_le (by linarith : (-(N : ℝ)) ≤ N)] at h2
      dsimp only [U]
      rw [hw_glob_eq N s hsN x r hrN]
    refine ⟨hint_eq, ?_⟩
    dsimp only [U]
    rw [hw_glob_eq N s hsN x t htN, heq, map_add, hT.comp_apply t 0 s x,
      ← ContinuousLinearMap.intervalIntegral_comp_comm (T t 0) hint]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hrN : r ∈ Icc (-(N : ℝ)) N := by
      have h1 := uIcc_subset_uIcc (Icc_subset_uIcc hsN) (Icc_subset_uIcc htN) hr
      rwa [uIcc_of_le (by linarith : (-(N : ℝ)) ≤ N)] at h1
    rw [hT.comp_apply t 0 r, hw_glob_eq N s hsN x r hrN]
  have hU_comp : ∀ t s r : ℝ, ∀ x : E, U t s (U s r x) = U t r x := by
    intro t s r x
    have h1 : EqOn (fun τ ↦ U τ s (U s r x)) (fun τ ↦ U τ r x) (uIcc s t) := by
      have hUs : U s s (U s r x) = U s r x := by
        simpa [hT.diag] using ((hU_sol s (U s r x)).2 s).2
      refine mild_eqOn_uIcc_of_eq_of_lipschitz hT hf_lip (hU_sol s (U s r x)).1.continuousOn
        (hU_sol r x).1.continuousOn ?_ ?_ hUs (fun _ _ ↦ rfl)
      · intro τ _
        exact ⟨((hU_sol s (U s r x)).2 τ).1, by rw [hUs]; exact ((hU_sol s (U s r x)).2 τ).2⟩
      · intro τ _
        have hint_sτ := intervalIntegrable_evol_comp_of_lipschitz hT hf_meas hf_lip hf_0_int
          (hU_sol r x).1 τ s τ
        have hint_rs := intervalIntegrable_evol_comp_of_lipschitz hT hf_meas hf_lip hf_0_int
          (hU_sol r x).1 τ r s
        refine ⟨hint_sτ, ?_⟩
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_rs hint_sτ
        have hs_eq := congrArg (T τ s) ((hU_sol r x).2 s).2
        rw [map_add, hT.comp_apply τ s r x,
          ← ContinuousLinearMap.intervalIntegral_comp_comm (T τ s) ((hU_sol r x).2 s).1] at hs_eq
        have hs_int_eq : ∫ σ in r..s, T τ s (T s σ (f σ (U σ r x))) =
            ∫ σ in r..s, T τ σ (f σ (U σ r x)) :=
          intervalIntegral.integral_congr fun σ _ ↦ hT.comp_apply τ s σ _
        rw [hs_int_eq] at hs_eq
        rw [((hU_sol r x).2 τ).2, ← hsplit, hs_eq]
        abel
    exact h1 right_mem_uIcc
  refine ⟨U, ⟨fun t x ↦ ?_, hU_comp, fun s x ↦ (hU_sol s x).1⟩, fun t s x ↦ (hU_sol s x).2 t⟩
  simpa [hT.diag] using ((hU_sol t x).2 t).2

/-- **Local Tube Agreement**: if `U₁` and `U₂` are mild Carathéodory flows for `(T, f₁)` and
`(T, f₂)`, `f₁` is globally Lipschitz a.e., and `f₁ r x = f₂ r x` for all `x ∈ ball 0 ρ`,
then whenever a trajectory `U₂ τ s x` stays in `ball 0 ρ` for all `τ ∈ uIcc s t`, we have
`U₁ τ s x = U₂ τ s x` for all `τ ∈ uIcc s t`. -/
lemma isMildCaratheodoryFlow_eqOn_uIcc_of_ball {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {f₁ f₂ : ℝ → E → E} {L : ℝ≥0}
    (hf₁_lip : ∀ᵐ r ∂volume, LipschitzWith L (f₁ r))
    {U₁ U₂ : ℝ → ℝ → E → E} (hU₁ : IsMildCaratheodoryFlow T f₁ U₁)
    (hU₂ : IsMildCaratheodoryFlow T f₂ U₂) {ρ : ℝ}
    (hagree : ∀ r : ℝ, ∀ y ∈ Metric.ball (0 : E) ρ, f₁ r y = f₂ r y)
    {s t : ℝ} {x : E} (htube : ∀ τ ∈ uIcc s t, U₂ τ s x ∈ Metric.ball (0 : E) ρ) :
    EqOn (fun τ ↦ U₁ τ s x) (fun τ ↦ U₂ τ s x) (uIcc s t) :=
  mild_eqOn_uIcc_of_eq_of_lipschitz hT hf₁_lip
    (hU₁.isNonlinearWholeLineEvol.continuous s x).continuousOn
    (hU₂.isNonlinearWholeLineEvol.continuous s x).continuousOn
    (fun τ _ ↦ ⟨hU₁.intervalIntegrable τ s x,
      by rw [hU₁.isNonlinearWholeLineEvol.diag]; exact hU₁.eq_add_intervalIntegral τ s x⟩)
    (fun τ _ ↦ ⟨hU₂.intervalIntegrable τ s x,
      by rw [hU₂.isNonlinearWholeLineEvol.diag]; exact hU₂.eq_add_intervalIntegral τ s x⟩)
    (by rw [hU₁.isNonlinearWholeLineEvol.diag, hU₂.isNonlinearWholeLineEvol.diag])
    fun r hr ↦ hagree r (U₂ r s x) (htube r hr)

/-- **Local Agreement Equivalence Bridge**: if `U₁` and `U₂` are mild flows for `(T, f₁)` and
`(T, f₂)` with `f₁` globally Lipschitz a.e. and `f₁ r y = f₂ r y` on `ball 0 ρ` (`0 < ρ`), then
`AreLocallyContDiffEquivFlows ℓ U₁ U₂` holds for every `ℓ : ℕ` (witnessed by the identity maps
on `ball 0 (ρ / 2)`). -/
lemma areLocallyContDiffEquivFlows_of_eq_on_ball (ℓ : ℕ) {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {f₁ f₂ : ℝ → E → E} {L : ℝ≥0}
    (hf₁_lip : ∀ᵐ r ∂volume, LipschitzWith L (f₁ r))
    {U₁ U₂ : ℝ → ℝ → E → E} (hU₁ : IsMildCaratheodoryFlow T f₁ U₁)
    (hU₂ : IsMildCaratheodoryFlow T f₂ U₂) {ρ : ℝ} (hρ : 0 < ρ)
    (hagree : ∀ r : ℝ, ∀ y ∈ Metric.ball (0 : E) ρ, f₁ r y = f₂ r y) :
    AreLocallyContDiffEquivFlows ℓ U₁ U₂ := by
  refine ⟨ρ, ρ, ρ / 2, ρ / 2, fun _ x ↦ x, fun _ x ↦ x, hρ, hρ, half_pos hρ, half_lt_self hρ,
    half_pos hρ, half_lt_self hρ, continuous_snd.continuousOn, continuous_snd.continuousOn,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ hx ↦ Metric.ball_subset_ball (half_le_self hρ.le) hx,
    fun _ _ hx ↦ Metric.ball_subset_ball (half_le_self hρ.le) hx, fun _ ↦ contDiffOn_id,
    fun _ ↦ contDiffOn_id, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, ?_, ?_,
    fun ε hε ↦ ⟨ε, hε, fun _ _ _ hx ↦ hx⟩, fun ε hε ↦ ⟨ε, hε, fun _ _ _ hx ↦ hx⟩⟩
  · intro t s x _ htube
    have htube2 : ∀ τ ∈ uIcc s t, U₂ τ s x ∈ Metric.ball (0 : E) ρ := by
      have hU1_ball : ∀ τ ∈ uIcc s t, ‖U₁ τ s x‖ < ρ / 2 := fun τ hτ ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using htube τ hτ
      have hU2_cball : ∀ τ ∈ uIcc s t, ‖U₂ τ s x‖ ≤ 3 * ρ / 4 := by
        by_contra hnot
        push Not at hnot
        let A : Set ℝ := {τ ∈ uIcc s t | 3 * ρ / 4 ≤ ‖U₂ τ s x‖}
        obtain ⟨τ₀, hτ₀_mem, hτ₀_gt⟩ := hnot
        have hA_ne : A.Nonempty := ⟨τ₀, hτ₀_mem, hτ₀_gt.le⟩
        have hA_closed : IsClosed A :=
          isClosed_Icc.inter
            (isClosed_Ici.preimage (hU₂.isNonlinearWholeLineEvol.continuous s x).norm)
        have hA_bdd_below : BddBelow A := ⟨min s t, fun _ h ↦ h.1.1⟩
        have hA_bdd_above : BddAbove A := ⟨max s t, fun _ h ↦ h.1.2⟩
        rcases le_total s t with hst | hts
        · set τ₁ := sInf A
          have hτ₁_mem : τ₁ ∈ A := hA_closed.csInf_mem hA_ne hA_bdd_below
          have hτ₁_icc : τ₁ ∈ Icc s t := by simpa [uIcc_of_le hst] using hτ₁_mem.1
          have hs_lt : s < τ₁ := by
            refine lt_of_le_of_ne hτ₁_icc.1 ?_
            intro heq
            have h0 := hτ₁_mem.2
            rw [← heq, hU₂.isNonlinearWholeLineEvol.diag] at h0
            have hx0 := hU1_ball s left_mem_uIcc
            rw [hU₁.isNonlinearWholeLineEvol.diag] at hx0
            linarith
          have hsub_tube : ∀ r ∈ uIcc s τ₁, U₂ r s x ∈ Metric.ball (0 : E) ρ := fun r hr ↦ by
            rw [uIcc_of_le hs_lt.le] at hr
            have hr_le : ‖U₂ r s x‖ ≤ 3 * ρ / 4 := by
              rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
              · have hlim : ContinuousWithinAt (fun z ↦ ‖U₂ z s x‖) (Ico s τ₁) τ₁ :=
                  (hU₂.isNonlinearWholeLineEvol.continuous s x).norm.continuousWithinAt
                have hle_ev : ∀ᶠ z in 𝓝[Ico s τ₁] τ₁, ‖U₂ z s x‖ ≤ 3 * ρ / 4 := by
                  filter_upwards [self_mem_nhdsWithin] with z hz
                  by_contra hlt
                  have hzA : z ∈ A :=
                    ⟨uIcc_of_le hst ▸ ⟨hz.1, hz.2.le.trans hτ₁_icc.2⟩, (not_le.mp hlt).le⟩
                  exact (csInf_le hA_bdd_below hzA).not_gt hz.2
                have hcls : τ₁ ∈ closure (Ico s τ₁) := by
                  rw [closure_Ico hs_lt.ne]; exact ⟨hs_lt.le, le_rfl⟩
                have : (𝓝[Ico s τ₁] τ₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcls
                exact le_of_tendsto hlim hle_ev
              · by_contra hlt
                have hrA : r ∈ A :=
                  ⟨uIcc_of_le hst ▸ ⟨hr.1, hr_lt.le.trans hτ₁_icc.2⟩, (not_le.mp hlt).le⟩
                exact (csInf_le hA_bdd_below hrA).not_gt hr_lt
            rw [Metric.mem_ball, dist_zero_right]
            linarith
          have heq₁ : U₁ τ₁ s x = U₂ τ₁ s x :=
            isMildCaratheodoryFlow_eqOn_uIcc_of_ball hT hf₁_lip hU₁ hU₂ hagree hsub_tube
              right_mem_uIcc
          have hcontra := hU1_ball τ₁ (uIcc_of_le hst ▸ hτ₁_icc)
          rw [heq₁] at hcontra
          linarith [hτ₁_mem.2]
        · set τ₁ := sSup A
          have hτ₁_mem : τ₁ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd_above
          have hτ₁_icc : τ₁ ∈ Icc t s := by simpa [uIcc_of_ge hts] using hτ₁_mem.1
          have hτ₁_lt : τ₁ < s := by
            refine lt_of_le_of_ne hτ₁_icc.2 ?_
            intro heq
            have h0 := hτ₁_mem.2
            rw [heq, hU₂.isNonlinearWholeLineEvol.diag] at h0
            have hx0 := hU1_ball s left_mem_uIcc
            rw [hU₁.isNonlinearWholeLineEvol.diag] at hx0
            linarith
          have hsub_tube : ∀ r ∈ uIcc s τ₁, U₂ r s x ∈ Metric.ball (0 : E) ρ := fun r hr ↦ by
            rw [uIcc_of_ge hτ₁_lt.le] at hr
            have hr_le : ‖U₂ r s x‖ ≤ 3 * ρ / 4 := by
              rcases eq_or_lt_of_le hr.1 with rfl | hr_gt
              · have hlim : ContinuousWithinAt (fun z ↦ ‖U₂ z s x‖) (Ioc τ₁ s) τ₁ :=
                  (hU₂.isNonlinearWholeLineEvol.continuous s x).norm.continuousWithinAt
                have hle_ev : ∀ᶠ z in 𝓝[Ioc τ₁ s] τ₁, ‖U₂ z s x‖ ≤ 3 * ρ / 4 := by
                  filter_upwards [self_mem_nhdsWithin] with z hz
                  by_contra hlt
                  have hzA : z ∈ A :=
                    ⟨uIcc_of_ge hts ▸ ⟨hτ₁_icc.1.trans hz.1.le, hz.2⟩, (not_le.mp hlt).le⟩
                  exact (le_csSup hA_bdd_above hzA).not_gt hz.1
                have hcls : τ₁ ∈ closure (Ioc τ₁ s) := by
                  rw [closure_Ioc hτ₁_lt.ne]; exact ⟨le_rfl, hτ₁_lt.le⟩
                have : (𝓝[Ioc τ₁ s] τ₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcls
                exact le_of_tendsto hlim hle_ev
              · by_contra hlt
                have hrA : r ∈ A :=
                  ⟨uIcc_of_ge hts ▸ ⟨hτ₁_icc.1.trans hr_gt.le, hr.2⟩, (not_le.mp hlt).le⟩
                exact (le_csSup hA_bdd_above hrA).not_gt hr_gt
            rw [Metric.mem_ball, dist_zero_right]
            linarith
          have heq₁ : U₁ τ₁ s x = U₂ τ₁ s x :=
            isMildCaratheodoryFlow_eqOn_uIcc_of_ball hT hf₁_lip hU₁ hU₂ hagree hsub_tube
              right_mem_uIcc
          have hcontra := hU1_ball τ₁ (uIcc_of_ge hts ▸ hτ₁_icc)
          rw [heq₁] at hcontra
          linarith [hτ₁_mem.2]
      exact fun τ hτ ↦ by rw [Metric.mem_ball, dist_zero_right]; linarith [hU2_cball τ hτ]
    exact isMildCaratheodoryFlow_eqOn_uIcc_of_ball hT hf₁_lip hU₁ hU₂ hagree htube2
      right_mem_uIcc
  · intro t s x _ htube
    have htube' : ∀ τ ∈ uIcc s t, U₂ τ s x ∈ Metric.ball (0 : E) ρ := fun τ hτ ↦
      Metric.ball_subset_ball (half_le_self hρ.le) (htube τ hτ)
    exact isMildCaratheodoryFlow_eqOn_uIcc_of_ball hT hf₁_lip hU₁ hU₂ hagree htube'
      right_mem_uIcc

end RadialCutoffAndMildFlow

/-! ### 4. Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive `[Nontrivial]` witness: `normFormHomKernel` of the zero multilinear map vanishes. -/
theorem normFormHomKernel_zero {m n : ℕ} (T : ℝ → ℝ → E →L[ℝ] E)
    (Q : Fin n → ℝ → E →L[ℝ] E) (i : Fin n) (α : Fin m → Fin n) (τ : ℝ) :
    normFormHomKernel T Q (fun _ ↦ (0 : E [×m]→L[ℝ] E)) i α τ = 0 := by
  ext w; simp

/-- Negative `[Nontrivial]` witness: on a nontrivial space `E`, for `T = id` and `Q 0 = id` with
a nonzero constant multilinear map `R`, `normFormHomKernel` does not vanish identically. -/
theorem exists_normFormHomKernel_ne_zero [Nontrivial E] :
    ∃ (R : ℝ → E [×1]→L[ℝ] E) (w : Fin 1 → E),
      normFormHomKernel (fun _ _ ↦ ContinuousLinearMap.id ℝ E)
        (fun _ _ ↦ ContinuousLinearMap.id ℝ E) R (0 : Fin 1) (fun _ ↦ (0 : Fin 1)) 0 w ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let R₀ : E [×1]→L[ℝ] E := MultilinearMap.mkContinuous
    (MultilinearMap.ofSubsingleton (RingHom.id ℝ) E E (0 : Fin 1)
      (LinearMap.id (R := ℝ) (M := E))) 1
    fun w ↦ by simp
  refine ⟨fun _ ↦ R₀, fun _ ↦ v, ?_⟩
  simpa [R₀] using hv

end Witnesses

end Dynamics

end
