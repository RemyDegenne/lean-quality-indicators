module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v1),
   https://arxiv.org/abs/2203.09871v1, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.DiagonalSemigroup

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scalar Boundary Input Maps and $L^2$-Regularity Estimates on $\ell^2(\mathbb{N}; \mathbb{C})$

General operator-theoretic Sobolev embedding, weighted observation and adjoint boundary control
operators, scalar boundary input-to-state map `lpInputMap`, and Tonelli heat-kernel $\ell^1$ /
$L^2(0, T)$ estimates on `HeatState1D = lp (fun _ : ℕ ↦ ℂ) 2` for diagonal contraction semigroups
`lpDiagSemigroup m` whose multipliers grow quadratically ($m_k \ge c_0 k^2$ for $k \ge 1$,
$c_0 > 0$), used in Section 5 of Paunonen and Humaloja (2022) (`arXiv:2203.09871v1`) for both the
open-loop 1D Neumann heat equation (`HeatEquation1D`) and the output-injection stabilized heat
semigroup (`HeatStabilization1D`).

## Main declarations

- `summable_of_mem_lpDiagGenerator_domain`, `lpWeightObsLambda`, `lpWeightControlAdj`.
- `integral_mul_sq_le`, `pSeries_two_summable`, `MemL2Ioc`, `lpInputMap`, `lpInputMap_l1_l2_bound`.

## Source correspondence

Compiled source `PauHumCDC22-arXiv-ver2.tex` (`arXiv:2203.09871v1`):
- Section 5 (`lines 763–771, 799–800`): admissibility and $L^2$-regularity of 1D Neumann boundary
  control/disturbance and Dirichlet boundary observation channels.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2203_09871

/-! ### 1. General Quadratic-Multiplier Sobolev Embedding and Weighted Observation -/

/-- General 1D Sobolev embedding $D(A_{\mathrm{diag}}) \hookrightarrow \ell^1(\mathbb{N};
\mathbb{C})$ whenever $m_k \ge c_0 k^2$ for $k \ge 1$ ($c_0 > 0$). -/
theorem summable_of_mem_lpDiagGenerator_domain {m : ℕ → ℝ≥0} {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    {x : HeatState1D} (hx : x ∈ (lpDiagGenerator m).domain) :
    Summable fun k : ℕ ↦ x k := by
  rw [← summable_norm_iff]
  have hmem : Memℓp (fun k ↦ -(m k : ℂ) * x k) 2 :=
    (mem_lpDiagGenerator_domain_iff m x).mp hx
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hmem
  have hsq : Summable fun k : ℕ ↦ ((m k : ℝ) * ‖x k‖) ^ (2 : ℕ) := by
    convert hmem using 1; ext k
    simp only [ENNReal.toReal_ofNat, norm_mul, norm_neg]
    rw [Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
    exact (Real.rpow_two _).symm
  have hp4 : Summable fun k : ℕ ↦ ((k : ℝ) ^ (4 : ℝ))⁻¹ :=
    (Real.summable_nat_rpow_inv (p := 4)).mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_single_zero ‖x 0‖).add ((hsq.add hp4).mul_left ((1 / c0) / 2)))
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, Nat.cast_zero, le_add_iff_nonneg_right]
    positivity
  · simp only [hk, ↓reduceIte, zero_add]
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hmk : c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ) := hm k hk
    have hprod_le : ‖x k‖ ≤
        (1 / c0) * (((m k : ℝ) * ‖x k‖) * ((k : ℝ) ^ 2)⁻¹) := by
      have h1 : (c0 * ((k : ℝ) ^ 2)) * ‖x k‖ ≤ (m k : ℝ) * ‖x k‖ :=
        mul_le_mul_of_nonneg_right hmk (norm_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1
        (show 0 ≤ (1 / c0) * ((k : ℝ) ^ 2)⁻¹ by positivity)
      have hlhs : ((1 / c0) * ((k : ℝ) ^ 2)⁻¹) * ((c0 * ((k : ℝ) ^ 2)) * ‖x k‖) = ‖x k‖ := by
        field_simp [hc0.ne', hkpos.ne']
      rw [hlhs] at h2
      exact h2.trans_eq (by ring)
    have hpow4 : (((k : ℝ) ^ 2)⁻¹) ^ 2 = ((k : ℝ) ^ (4 : ℝ))⁻¹ := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring
    have hamgm : ((m k : ℝ) * ‖x k‖) * ((k : ℝ) ^ 2)⁻¹ ≤
        (1 / 2) * (((m k : ℝ) * ‖x k‖) ^ 2 + ((k : ℝ) ^ (4 : ℝ))⁻¹) := by
      nlinarith [sq_nonneg ((m k : ℝ) * ‖x k‖ - ((k : ℝ) ^ 2)⁻¹)]
    have hc0_inv : 0 ≤ 1 / c0 := by positivity
    nlinarith

theorem summable_bounded_real_mul {w : ℕ → ℝ} {W : ℝ} (hw : ∀ k : ℕ, |w k| ≤ W)
    {x : ℕ → ℂ} (hx : Summable x) : Summable fun k : ℕ ↦ (w k : ℂ) * x k := by
  rw [← summable_norm_iff] at hx ⊢
  have hW0 : 0 ≤ W := (abs_nonneg (w 0)).trans (hw 0)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hx.mul_left W)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hw k) (norm_nonneg _)

/-- Weighted $\ell^1(\mathbb{N}; \mathbb{C})$ observation $\Lambda$-extension
$x \mapsto (\sum_{k=0}^\infty \gamma_k x_k) \cdot 1$ on
$\{x \in \ell^2 \mid \mathrm{Summable}\ x\}$. -/
def lpWeightObsLambda (γ : ℕ → ℝ) {Γ : ℝ} (hγ : ∀ k : ℕ, |γ k| ≤ Γ) :
    HeatState1D →ₗ.[ℂ] EuclideanSpace ℂ (Fin 1) where
  domain :=
    { carrier := {x : HeatState1D | Summable fun k ↦ x k}
      zero_mem' := summable_zero
      add_mem' := fun hx hy ↦ hx.add hy
      smul_mem' := fun c {_} hx ↦ hx.mul_left c }
  toFun :=
    { toFun := fun x ↦ (∑' k : ℕ, (γ k : ℂ) * (x : HeatState1D) k) • scalarOne
      map_add' := fun x y ↦ by
        rw [← add_smul]; congr 1
        rw [← (summable_bounded_real_mul hγ x.property).tsum_add
          (summable_bounded_real_mul hγ y.property)]
        exact tsum_congr fun k ↦ by simp [mul_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, smul_smul]; congr 1; rw [← tsum_mul_left]
        exact tsum_congr fun k ↦ by
          simp only [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }

@[simp]
theorem lpWeightObsLambda_apply_zero (γ : ℕ → ℝ) {Γ : ℝ} (hγ : ∀ k : ℕ, |γ k| ≤ Γ)
    (x : (lpWeightObsLambda γ hγ).domain) :
    lpWeightObsLambda γ hγ x 0 = ∑' k : ℕ, (γ k : ℂ) * (x : HeatState1D) k :=
  mul_one _

theorem norm_lpWeightObsLambda_le {γ : ℕ → ℝ} {Γ : ℝ} (hγ : ∀ k : ℕ, |γ k| ≤ Γ)
    (x : (lpWeightObsLambda γ hγ).domain) :
    ‖lpWeightObsLambda γ hγ x‖ ≤ Γ * ∑' k : ℕ, ‖(x : HeatState1D) k‖ := by
  have h1 : ‖lpWeightObsLambda γ hγ x‖ = ‖lpWeightObsLambda γ hγ x 0‖ := by
    rw [PiLp.norm_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.sqrt_sq (norm_nonneg _)]
  rw [h1, lpWeightObsLambda_apply_zero]
  have hs_norm : Summable fun k : ℕ ↦ ‖(x : HeatState1D) k‖ := summable_norm_iff.mpr x.2
  have hs_prod : Summable fun k : ℕ ↦ ‖(γ k : ℂ) * (x : HeatState1D) k‖ :=
    summable_norm_iff.mpr (summable_bounded_real_mul hγ x.2)
  refine (norm_tsum_le_tsum_norm hs_prod).trans ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hs_prod (hs_norm.mul_left Γ)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hγ k) (norm_nonneg _)

/-- Adjoint boundary control functional $\phi \mapsto (\sum_{k=0}^\infty \beta_k \phi_k) \cdot 1$
on `((lpDiagSemigroup m).complexGenerator (lpDiagSemigroup_isComplexLinear m)).adjoint.domain`. -/
def lpWeightControlAdj (m : ℕ → ℝ≥0) {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    (β : ℕ → ℝ) {B_w : ℝ} (hβ : ∀ k : ℕ, |β k| ≤ B_w) :
    ((lpDiagSemigroup m).complexGenerator (lpDiagSemigroup_isComplexLinear m)).adjoint.domain →ₗ[ℂ]
      EuclideanSpace ℂ (Fin 1) where
  toFun phi :=
    (∑' k : ℕ, (β k : ℂ) * (phi : HeatState1D) k) • scalarOne
  map_add' phi psi := by
    rw [← add_smul]; congr 1
    have hadj : ((lpDiagSemigroup m).complexGenerator
        (lpDiagSemigroup_isComplexLinear m)).adjoint = lpDiagGenerator m := by
      rw [lpDiagSemigroup_complexGenerator_eq, lpDiagGenerator_adjoint_eq]
    have hmem : ∀ u : ((lpDiagSemigroup m).complexGenerator
        (lpDiagSemigroup_isComplexLinear m)).adjoint.domain,
        (u : HeatState1D) ∈ (lpDiagGenerator m).domain := fun u ↦
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ (u : HeatState1D) ∈ T.domain) hadj).mp
        u.property
    have hphi := summable_bounded_real_mul hβ (summable_of_mem_lpDiagGenerator_domain hc0 hm
      (hmem phi))
    have hpsi := summable_bounded_real_mul hβ (summable_of_mem_lpDiagGenerator_domain hc0 hm
      (hmem psi))
    rw [← hphi.tsum_add hpsi]
    exact tsum_congr fun k ↦ by simp [mul_add]
  map_smul' c phi := by
    simp only [RingHom.id_apply, smul_smul]; congr 1; rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by
      simp only [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem lpWeightControlAdj_apply_zero (m : ℕ → ℝ≥0) {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    (β : ℕ → ℝ) {B_w : ℝ} (hβ : ∀ k : ℕ, |β k| ≤ B_w)
    (phi : ((lpDiagSemigroup m).complexGenerator
      (lpDiagSemigroup_isComplexLinear m)).adjoint.domain) :
    lpWeightControlAdj m hc0 hm β hβ phi 0 = ∑' k : ℕ, (β k : ℂ) * (phi : HeatState1D) k :=
  mul_one _

/-! ### 2. Integral Cauchy–Schwarz and Diagonal Exponential Integral Bounds -/

/-- Elementary Cauchy–Schwarz inequality on `Ioc 0 t`: for nonnegative integrable `a, b` with
`a^2, b^2` integrable on `Ioc 0 t`, `(∫ a b)^2 ≤ (∫ a^2) (∫ b^2)`. -/
theorem integral_mul_sq_le {t : ℝ} {a b : ℝ → ℝ}
    (ha_nn : ∀ s ∈ Ioc 0 t, 0 ≤ a s) (hb_nn : ∀ s ∈ Ioc 0 t, 0 ≤ b s)
    (hab : IntegrableOn (fun s ↦ a s * b s) (Ioc 0 t) volume)
    (ha2 : IntegrableOn (fun s ↦ a s ^ 2) (Ioc 0 t) volume)
    (hb2 : IntegrableOn (fun s ↦ b s ^ 2) (Ioc 0 t) volume) :
    (∫ s in Ioc 0 t, a s * b s) ^ 2 ≤
      (∫ s in Ioc 0 t, a s ^ 2) * (∫ s in Ioc 0 t, b s ^ 2) := by
  let IA : ℝ := ∫ s in Ioc 0 t, a s ^ 2
  let IB : ℝ := ∫ s in Ioc 0 t, b s ^ 2
  let IAB : ℝ := ∫ s in Ioc 0 t, a s * b s
  have hIA_nn : 0 ≤ IA := integral_nonneg fun s ↦ sq_nonneg (a s)
  have hIB_nn : 0 ≤ IB := integral_nonneg fun s ↦ sq_nonneg (b s)
  have hIAB_nn : 0 ≤ IAB := setIntegral_nonneg measurableSet_Ioc fun s hs ↦
    mul_nonneg (ha_nn s hs) (hb_nn s hs)
  have hamgm : ∀ {η : ℝ}, 0 < η → 2 * IAB ≤ η * IA + η⁻¹ * IB := fun {η} hη ↦ by
    have h1 : (∫ s in Ioc 0 t, 2 * (a s * b s)) ≤
        ∫ s in Ioc 0 t, (η * a s ^ 2 + η⁻¹ * b s ^ 2) := by
      refine integral_mono_ae (hab.const_mul 2) ((ha2.const_mul η).add (hb2.const_mul η⁻¹)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      have hsq : 0 ≤ (Real.sqrt η * a s - (Real.sqrt η)⁻¹ * b s) ^ 2 := sq_nonneg _
      have hrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
      have hexp : (Real.sqrt η * a s - (Real.sqrt η)⁻¹ * b s) ^ 2 =
          η * a s ^ 2 + η⁻¹ * b s ^ 2 - 2 * (a s * b s) := by
        have hsq_η : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
        have hinv_sq : ((Real.sqrt η)⁻¹) ^ 2 = η⁻¹ := by rw [inv_pow, hsq_η]
        have hmul_inv : Real.sqrt η * (Real.sqrt η)⁻¹ = 1 := mul_inv_cancel₀ hrt_pos.ne'
        calc (Real.sqrt η * a s - (Real.sqrt η)⁻¹ * b s) ^ 2
            = Real.sqrt η ^ 2 * a s ^ 2 + ((Real.sqrt η)⁻¹) ^ 2 * b s ^ 2 -
                2 * (Real.sqrt η * (Real.sqrt η)⁻¹) * (a s * b s) := by ring
          _ = η * a s ^ 2 + η⁻¹ * b s ^ 2 - 2 * (a s * b s) := by
                rw [hsq_η, hinv_sq, hmul_inv, mul_one]
      linarith
    rw [integral_const_mul, integral_add (ha2.const_mul η) (hb2.const_mul η⁻¹),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  rcases hIA_nn.eq_or_lt with hIA0 | hIA_pos
  · have hIAB0 : IAB = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hIAB_nn
      rw [zero_add]
      by_cases hIB0 : IB = 0
      · have h := hamgm zero_lt_one
        rw [← hIA0, hIB0] at h; linarith
      · have hIB_pos : 0 < IB := lt_of_le_of_ne hIB_nn (Ne.symm hIB0)
        have h := hamgm (show 0 < IB / (2 * ε) by positivity)
        rw [← hIA0, mul_zero, zero_add, inv_div] at h
        have hc : (2 * ε / IB) * IB = 2 * ε := div_mul_cancel₀ _ hIB_pos.ne'
        rw [hc] at h; linarith
    change IAB ^ 2 ≤ IA * IB
    rw [hIAB0, ← hIA0]; simp
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let B' : ℝ := IB + ε / (IA + 1)
    have hB'_pos : 0 < B' := by dsimp [B']; positivity
    let η0 : ℝ := Real.sqrt (B' / IA)
    have hη0_pos : 0 < η0 := Real.sqrt_pos.mpr (div_pos hB'_pos hIA_pos)
    have h := hamgm hη0_pos
    have hrhs : η0 * IA + η0⁻¹ * B' = 2 * Real.sqrt (IA * B') := by
      have hsq_η : η0 ^ 2 = B' / IA := Real.sq_sqrt (div_nonneg hB'_pos.le hIA_pos.le)
      have h2 : η0⁻¹ * B' = η0 * IA := by
        apply mul_left_cancel₀ hη0_pos.ne'
        calc η0 * (η0⁻¹ * B') = (η0 * η0⁻¹) * B' := by ring
          _ = B' := by rw [mul_inv_cancel₀ hη0_pos.ne', one_mul]
          _ = (B' / IA) * IA := (div_mul_cancel₀ B' hIA_pos.ne').symm
          _ = (η0 ^ 2) * IA := by rw [hsq_η]
          _ = η0 * (η0 * IA) := by ring
      have h3 : (η0 * IA) ^ 2 = IA * B' := by
        calc (η0 * IA) ^ 2 = η0 ^ 2 * IA ^ 2 := by ring
          _ = (B' / IA) * IA ^ 2 := by rw [hsq_η]
          _ = IA * B' := by field_simp [hIA_pos.ne']
      have h4 : Real.sqrt (IA * B') = η0 * IA := by
        rw [← h3, Real.sqrt_sq (by positivity)]
      rw [h2, h4]; ring
    have hle_B' : η0 * IA + η0⁻¹ * IB ≤ η0 * IA + η0⁻¹ * B' := by
      gcongr; dsimp [B']; linarith [show 0 ≤ ε / (IA + 1) by positivity]
    have hIAB_le : IAB ≤ Real.sqrt (IA * B') := by linarith
    have hsq_le : IAB ^ 2 ≤ IA * B' := by
      have hp := pow_le_pow_left₀ hIAB_nn hIAB_le 2
      rwa [Real.sq_sqrt (by positivity)] at hp
    have hIA_div : IA * (ε / (IA + 1)) ≤ ε := by
      have h1 : IA ≤ IA + 1 := by linarith
      calc IA * (ε / (IA + 1)) = ε * (IA / (IA + 1)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).mpr h1) hε.le
        _ = ε := mul_one ε
    change IAB ^ 2 ≤ IA * IB + ε
    dsimp only [B'] at hsq_le
    linarith

/-- Integral bound $\int_{Ioc\ 0\ t} e^{-a (t - s)}\,ds \le a^{-1}$ for $t \ge 0$ and $a > 0$. -/
theorem integral_exp_neg_sub_le_inv {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ∫ s in Ioc 0 t, Real.exp (-(a * (t - s))) ≤ a⁻¹ := by
  have hderiv : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun r : ℝ ↦ a⁻¹ * Real.exp (-(a * (t - r))))
        (Real.exp (-(a * (t - s)))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(a * (t - r))) a s :=
      ((((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul a).neg).congr_deriv (by ring)
    exact ((h1.exp).const_mul a⁻¹).congr_deriv (by field_simp [ha.ne'])
  have hint : IntervalIntegrable (fun r : ℝ ↦ Real.exp (-(a * (t - r)))) volume 0 t :=
    (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_const.sub continuous_id)).neg)).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le ht, sub_self, mul_zero, neg_zero, Real.exp_zero,
    mul_one] at hftc
  rw [hftc]
  have hnn : 0 ≤ a⁻¹ * Real.exp (-(a * (t - 0))) := by positivity
  linarith

theorem integral_exp_neg_mul_le_inv {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    ∫ τ in Ioc 0 T, Real.exp (-(τ * a)) ≤ a⁻¹ := by
  have hderiv : ∀ τ ∈ uIcc 0 T,
      HasDerivAt (fun r : ℝ ↦ -(a⁻¹ * Real.exp (-(r * a))))
        (Real.exp (-(τ * a))) τ := fun τ _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(r * a)) (-a) τ :=
      (((hasDerivAt_id τ).mul_const a).neg).congr_deriv (by ring)
    exact (((h1.exp).const_mul a⁻¹).neg).congr_deriv (by field_simp [ha.ne'])
  have hint : IntervalIntegrable (fun r : ℝ ↦ Real.exp (-(r * a))) volume 0 T :=
    (Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)).intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le hT, zero_mul, neg_zero, Real.exp_zero, mul_one] at hftc
  rw [hftc]
  have hnn : 0 ≤ a⁻¹ * Real.exp (-(T * a)) := by positivity
  linarith

theorem integral_exp_neg_sub_le_self {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ∫ s in Ioc 0 t, Real.exp (-(a * (t - s))) ≤ t := by
  calc ∫ s in Ioc 0 t, Real.exp (-(a * (t - s)))
      ≤ ∫ _ in Ioc 0 t, (1 : ℝ) := by
        refine integral_mono_ae
          (((Real.continuous_exp.comp
            ((continuous_const.mul (continuous_const.sub continuous_id)).neg)
            ).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (sub_nonneg.mpr hs.2)))
    _ = t := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal ht, smul_eq_mul, mul_one]

theorem pSeries_two_summable : Summable fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹ := by
  simpa only [Real.rpow_two] using (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)

/-! ### 3. Local $L^2(0, t)$ Predicate and Scalar Diagonal Input Map -/

/-- Local square-integrability on `Ioc 0 t`, invariant under a.e. equality on `Ioc 0 t`. -/
def MemL2Ioc {E : Type*} [NormedAddCommGroup E] (t : ℝ) (u : ℝ → E) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Ioc 0 t)) ∧
    IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Ioc 0 t) volume

theorem MemL2Ioc.of_memL2Loc {E : Type*} [NormedAddCommGroup E] {u : ℝ → E}
    (hu : MemL2Loc u) {t : ℝ} (ht : 0 ≤ t) : MemL2Ioc t u :=
  ⟨hu.1.mono_set Ioc_subset_Ioi_self, hu.integrableOn_norm_sq ht⟩

theorem MemL2Ioc.congr_ae {E : Type*} [NormedAddCommGroup E] {t : ℝ} {u1 u2 : ℝ → E}
    (h : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), u1 s = u2 s) :
    MemL2Ioc t u1 ↔ MemL2Ioc t u2 := by
  have h' : u1 =ᵐ[volume.restrict (Ioc 0 t)] u2 := h
  have hn : (fun s ↦ ‖u1 s‖ ^ 2) =ᵐ[volume.restrict (Ioc 0 t)] fun s ↦ ‖u2 s‖ ^ 2 := by
    filter_upwards [h] with s hs; rw [hs]
  exact ⟨fun ⟨hm, hi⟩ ↦ ⟨hm.congr h', hi.congr_fun_ae hn⟩,
    fun ⟨hm, hi⟩ ↦ ⟨hm.congr h'.symm, hi.congr_fun_ae hn.symm⟩⟩

theorem MemL2Ioc.integrableOn {E : Type*} [NormedAddCommGroup E] {t : ℝ} {u : ℝ → E}
    (_ : 0 ≤ t) (hu : MemL2Ioc t u) : IntegrableOn u (Ioc 0 t) volume := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 t) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := by simp)
  refine (hconst.add hu.2).mono' hu.1 ?_
  filter_upwards with s
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖u s‖ - 1)]

/-- $k$-th coordinate of the scalar boundary input-to-state map at time $t$. -/
def lpInputMapCoord (m : ℕ → ℝ≥0) (β : ℕ → ℝ) (t : ℝ)
    (u : ℝ → EuclideanSpace ℂ (Fin 1)) (k : ℕ) : ℂ := by
  classical
  exact if 0 < t ∧ MemL2Ioc t u then
    (β k : ℂ) * ∫ s in Ioc 0 t, (Real.exp (-((t - s) * (m k : ℝ))) : ℂ) * u s 0
  else 0

theorem lpInputMapCoord_of_nonpos (m : ℕ → ℝ≥0) (β : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0)
    (u : ℝ → EuclideanSpace ℂ (Fin 1)) (k : ℕ) :
    lpInputMapCoord m β t u k = 0 := by
  classical
  dsimp only [lpInputMapCoord]
  rw [ite_eq_right_iff.mpr]; rintro ⟨hp, _⟩; linarith

theorem lpInputMapCoord_def (m : ℕ → ℝ≥0) (β : ℕ → ℝ) (t : ℝ)
    (u : ℝ → EuclideanSpace ℂ (Fin 1)) (k : ℕ) [Decidable (0 < t ∧ MemL2Ioc t u)] :
    lpInputMapCoord m β t u k =
      if 0 < t ∧ MemL2Ioc t u then
        (β k : ℂ) * ∫ s in Ioc 0 t, (Real.exp (-((t - s) * (m k : ℝ))) : ℂ) * u s 0
      else 0 := by
  classical
  dsimp only [lpInputMapCoord]
  convert rfl

theorem norm_sq_lpInputMapCoord_le {m : ℕ → ℝ≥0} {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    {β : ℕ → ℝ} {B_w : ℝ} (_ : 0 ≤ B_w) (hβ : ∀ k : ℕ, |β k| ≤ B_w)
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ → EuclideanSpace ℂ (Fin 1)) (k : ℕ) :
    ‖lpInputMapCoord m β t u k‖ ^ 2 ≤
      (if k = 0 then B_w ^ 2 * t else B_w ^ 2 * (1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹) *
        ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
  classical
  dsimp only [lpInputMapCoord]
  by_cases hcond : 0 < t ∧ MemL2Ioc t u
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    have hu_int : IntegrableOn u (Ioc 0 t) volume := hcond.2.integrableOn ht
    have hnorm_u : IntegrableOn (fun s ↦ ‖u s‖) (Ioc 0 t) volume := hu_int.norm
    have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (-((t - s) * (m k : ℝ)))) :=
      Real.continuous_exp.comp (((continuous_const.sub continuous_id).mul continuous_const).neg)
    have hexp_int : IntegrableOn
        (fun s ↦ Real.exp (-((t - s) * (m k : ℝ))) ^ 2) (Ioc 0 t) volume :=
      (((hexp_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self)
    have hprod_int : IntegrableOn
        (fun s ↦ Real.exp (-((t - s) * (m k : ℝ))) * ‖u s‖) (Ioc 0 t) volume := by
      refine hnorm_u.mono'
        (((hexp_cont.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc).mul hnorm_u.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      have hexp1 : Real.exp (-((t - s) * (m k : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hs.2) (m k).2))
      nlinarith [norm_nonneg (u s)]
    have hint_norm : ‖∫ s in Ioc 0 t, (Real.exp (-((t - s) * (m k : ℝ))) : ℂ) * u s 0‖ ≤
        ∫ s in Ioc 0 t, Real.exp (-((t - s) * (m k : ℝ))) * ‖u s‖ := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hprod_int ?_)
      · refine (hprod_int.mono' ?_ ?_).norm
        · have hcC : Continuous (fun s : ℝ ↦ (Real.exp (-((t - s) * (m k : ℝ))) : ℂ)) :=
            Complex.continuous_ofReal.comp hexp_cont
          exact ((hcC.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioc).mul
            ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp_aestronglyMeasurable hcond.2.1)
        · filter_upwards with s
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u s) 0) (Real.exp_pos _).le
      · filter_upwards with s
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u s) 0) (Real.exp_pos _).le
    have hcs := integral_mul_sq_le
      (fun s _ ↦ (Real.exp_pos _).le) (fun s _ ↦ norm_nonneg _)
      hprod_int hexp_int hcond.2.2
    have hsq_int : ‖∫ s in Ioc 0 t, (Real.exp (-((t - s) * (m k : ℝ))) : ℂ) * u s 0‖ ^ 2 ≤
        (∫ s in Ioc 0 t, Real.exp (-(2 * (m k : ℝ) * (t - s)))) *
          ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
      have h1 := (pow_le_pow_left₀ (norm_nonneg _) hint_norm 2).trans hcs
      have heq_e : (fun s : ℝ ↦ Real.exp (-((t - s) * (m k : ℝ))) ^ 2) =
          fun s : ℝ ↦ Real.exp (-(2 * (m k : ℝ) * (t - s))) := funext fun s ↦ by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rwa [heq_e] at h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hβ_sq : |β k| ^ 2 ≤ B_w ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hβ k) 2
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte]
      have he0 := integral_exp_neg_sub_le_self (a := 2 * (m 0 : ℝ)) (by positivity) ht
      calc |β 0| ^ 2 * ‖∫ s in Ioc 0 t, _‖ ^ 2
          ≤ B_w ^ 2 * ((∫ s in Ioc 0 t, Real.exp (-(2 * (m 0 : ℝ) * (t - s)))) *
              ∫ s in Ioc 0 t, ‖u s‖ ^ 2) :=
            mul_le_mul hβ_sq hsq_int (sq_nonneg _) (sq_nonneg B_w)
        _ ≤ B_w ^ 2 * (t * ∫ s in Ioc 0 t, ‖u s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right he0 (integral_nonneg fun _ ↦ sq_nonneg _)) (sq_nonneg _)
        _ = (B_w ^ 2 * t) * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by ring
    · simp only [hk0, ↓reduceIte]
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hmk_pos : 0 < 2 * (m k : ℝ) := by
        have hmk := hm k hk0; nlinarith [sq_pos_of_pos hkpos]
      have hek : (∫ s in Ioc 0 t, Real.exp (-(2 * (m k : ℝ) * (t - s)))) ≤
          (1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹ := by
        refine (integral_exp_neg_sub_le_inv hmk_pos ht).trans ?_
        have h2 : 2 * c0 * ((k : ℝ) ^ 2) ≤ 2 * (m k : ℝ) := by linarith [hm k hk0]
        convert inv_anti₀ (by positivity : 0 < 2 * c0 * ((k : ℝ) ^ 2)) h2 using 1
        field_simp [hc0.ne', hkpos.ne']
      calc |β k| ^ 2 * ‖∫ s in Ioc 0 t, _‖ ^ 2
          ≤ B_w ^ 2 * ((∫ s in Ioc 0 t, Real.exp (-(2 * (m k : ℝ) * (t - s)))) *
              ∫ s in Ioc 0 t, ‖u s‖ ^ 2) :=
            mul_le_mul hβ_sq hsq_int (sq_nonneg _) (sq_nonneg B_w)
        _ ≤ B_w ^ 2 * (((1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹) * ∫ s in Ioc 0 t, ‖u s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hek (integral_nonneg fun _ ↦ sq_nonneg _)) (sq_nonneg _)
        _ = (B_w ^ 2 * (1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹) * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, norm_zero, sq, mul_zero]
    refine mul_nonneg ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    split_ifs <;> positivity

theorem memℓp_lpInputMapCoord {m : ℕ → ℝ≥0} {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    {β : ℕ → ℝ} {B_w : ℝ} (hB : 0 ≤ B_w) (hβ : ∀ k : ℕ, |β k| ≤ B_w)
    (t : ℝ) (u : ℝ → EuclideanSpace ℂ (Fin 1)) :
    Memℓp (lpInputMapCoord m β t u) 2 := by
  by_cases ht : 0 ≤ t
  · rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    have hsum_dom : Summable fun k : ℕ ↦
        (if k = 0 then B_w ^ 2 * t else B_w ^ 2 * (1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹) *
          ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
      refine Summable.mul_right _ ?_
      refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_)
        ((summable_single_zero (B_w ^ 2 * t)).add
          (pSeries_two_summable.mul_left (B_w ^ 2 * (1 / (2 * c0)))))
      by_cases hk : k = 0 <;> simp [hk]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_dom
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact norm_sq_lpInputMapCoord_le hc0 hm hB hβ ht u k
  · have hzero : lpInputMapCoord m β t u = 0 := funext fun k ↦ by
      classical
      dsimp [lpInputMapCoord]; rw [ite_eq_right_iff.mpr]; rintro ⟨htpos, _⟩; linarith
    rw [hzero]; exact zero_memℓp

/-- Scalar boundary input-to-state map $\Phi_t u \in \ell^2(\mathbb{N}; \mathbb{C})$. -/
def lpInputMap (m : ℕ → ℝ≥0) {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    (β : ℕ → ℝ) {B_w : ℝ} (hB : 0 ≤ B_w) (hβ : ∀ k : ℕ, |β k| ≤ B_w)
    (t : ℝ) (u : ℝ → EuclideanSpace ℂ (Fin 1)) : HeatState1D :=
  ⟨lpInputMapCoord m β t u, memℓp_lpInputMapCoord hc0 hm hB hβ t u⟩

theorem lpInputMap_apply_of_pos_memL2Ioc {m : ℕ → ℝ≥0} {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    {β : ℕ → ℝ} {B_w : ℝ} (hB : 0 ≤ B_w) (hβ : ∀ k : ℕ, |β k| ≤ B_w)
    {t : ℝ} (ht : 0 < t) {u : ℝ → EuclideanSpace ℂ (Fin 1)} (hu : MemL2Ioc t u) (k : ℕ) :
    lpInputMap m hc0 hm β hB hβ t u k =
      (β k : ℂ) * ∫ s in Ioc 0 t, (Real.exp (-((t - s) * (m k : ℝ))) : ℂ) * u s 0 := by
  classical
  change lpInputMapCoord m β t u k = _
  dsimp only [lpInputMapCoord]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hu⟩ h

theorem lpInputMap_apply_of_memL2Loc {m : ℕ → ℝ≥0} {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    {β : ℕ → ℝ} {B_w : ℝ} (hB : 0 ≤ B_w) (hβ : ∀ k : ℕ, |β k| ≤ B_w)
    {t : ℝ} (ht : 0 ≤ t) {u : ℝ → EuclideanSpace ℂ (Fin 1)} (hu : MemL2Loc u) (k : ℕ) :
    lpInputMap m hc0 hm β hB hβ t u k =
      (β k : ℂ) * ∫ s in Ioc 0 t, (Real.exp (-((t - s) * (m k : ℝ))) : ℂ) * u s 0 := by
  rcases ht.eq_or_lt with h0 | htpos
  · subst h0
    classical
    change lpInputMapCoord m β 0 u k = _
    dsimp [lpInputMapCoord]; simp
  · exact lpInputMap_apply_of_pos_memL2Ioc hc0 hm hB hβ htpos (MemL2Ioc.of_memL2Loc hu ht) k

theorem integrableOn_exp_mul_coord {t : ℝ} (ht : 0 ≤ t) (a : ℝ)
    {u : ℝ → EuclideanSpace ℂ (Fin 1)} (hu : MemL2Ioc t u) :
    IntegrableOn (fun s ↦ (Real.exp (-((t - s) * a)) : ℂ) * u s 0) (Ioc 0 t) volume := by
  have hu_int := hu.integrableOn ht
  have hexp_cont : Continuous (fun s : ℝ ↦ (Real.exp (-((t - s) * a)) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (((continuous_const.sub continuous_id).mul continuous_const).neg))
  let M_b : ℝ := Real.exp (|a| * t)
  refine (hu_int.norm.const_mul M_b).mono'
    (((hexp_cont.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp_aestronglyMeasurable hu.1)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hts : |t - s| ≤ t := by rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1]
  have hexp_le : Real.exp (-((t - s) * a)) ≤ M_b := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := neg_le_abs ((t - s) * a)
    rw [abs_mul, mul_comm] at h1
    have h2 : |a| * |t - s| ≤ |a| * t := mul_le_mul_of_nonneg_left hts (abs_nonneg a)
    linarith
  exact mul_le_mul hexp_le (PiLp.norm_apply_le (u s) 0) (norm_nonneg _) (by positivity)

/-! ### 4. Input-Output $L^2$-Regularity of `lpInputMap` via Tonelli's Theorem -/

theorem lintegral_heatKernel_le {m : ℕ → ℝ≥0} {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ τ in Ioc 0 T, ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(τ * (m k : ℝ))))) ≤
      ENNReal.ofReal (T + (1 / c0) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹) := by
  have hm_meas : ∀ k : ℕ, Measurable (fun τ : ℝ ↦ ENNReal.ofReal (Real.exp (-(τ * (m k : ℝ))))) :=
    fun k ↦ ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)).measurable
  rw [lintegral_tsum fun k ↦ (hm_meas k).aemeasurable]
  have hterm_le : ∀ k : ℕ,
      (∫⁻ τ in Ioc 0 T, ENNReal.ofReal (Real.exp (-(τ * (m k : ℝ))))) ≤
        ENNReal.ofReal (if k = 0 then T else (1 / c0) * ((k : ℝ) ^ 2)⁻¹) := fun k ↦ by
    have hc_int : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(τ * (m k : ℝ)))) (Ioc 0 T) volume :=
      (((Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)
        ).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    rw [← ofReal_integral_eq_lintegral_ofReal hc_int
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte]
      calc ∫ τ in Ioc 0 T, Real.exp (-(τ * (m 0 : ℝ)))
          ≤ ∫ _ in Ioc 0 T, (1 : ℝ) := by
            refine integral_mono_ae hc_int (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hτ.1.le (m 0).2))
        _ = T := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hT, smul_eq_mul, mul_one]
    · simp only [hk, ↓reduceIte]
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hmk_pos : 0 < (m k : ℝ) := lt_of_lt_of_le (by positivity) (hm k hk)
      refine (integral_exp_neg_mul_le_inv hmk_pos hT).trans ?_
      convert inv_anti₀ (by positivity : 0 < c0 * ((k : ℝ) ^ 2)) (hm k hk) using 1
      field_simp [hc0.ne', hkpos.ne']
  have hsum_real : Summable fun k : ℕ ↦
      if k = 0 then T else (1 / c0) * ((k : ℝ) ^ 2)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_)
      ((summable_single_zero T).add (pSeries_two_summable.mul_left (1 / c0)))
    by_cases hk : k = 0 <;> simp [hk]
  calc (∑' k : ℕ, ∫⁻ τ in Ioc 0 T, ENNReal.ofReal (Real.exp (-(τ * (m k : ℝ)))))
      ≤ ∑' k : ℕ, ENNReal.ofReal (if k = 0 then T else (1 / c0) * ((k : ℝ) ^ 2)⁻¹) :=
        tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (∑' k : ℕ, if k = 0 then T else (1 / c0) * ((k : ℝ) ^ 2)⁻¹) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> positivity) hsum_real).symm
    _ ≤ ENNReal.ofReal (T + (1 / c0) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hle_sum := Summable.tsum_le_tsum
          (g := fun k : ℕ ↦ (if k = 0 then T else 0) + (1 / c0) * ((k : ℝ) ^ 2)⁻¹)
          (fun k ↦ by by_cases hk : k = 0 <;> simp [hk]) hsum_real
          ((summable_single_zero T).add (pSeries_two_summable.mul_left (1 / c0)))
        refine hle_sum.trans ?_
        rw [(summable_single_zero T).tsum_add (pSeries_two_summable.mul_left (1 / c0)),
          tsum_mul_left, tsum_ite_eq]

/-- Continuity of each individual coordinate $t \mapsto (\Phi_t u)_k$ on $[0, \infty)$ for
$u \in L^2_{\mathrm{loc}}$. -/
theorem continuousOn_lpInputMap_coord {m : ℕ → ℝ≥0} {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    {β : ℕ → ℝ} {B_w : ℝ} (hB : 0 ≤ B_w) (hβ : ∀ k : ℕ, |β k| ≤ B_w)
    {u : ℝ → EuclideanSpace ℂ (Fin 1)} (hu : MemL2Loc u) (k : ℕ) :
    ContinuousOn (fun t ↦ lpInputMap m hc0 hm β hB hβ t u k) (Ici 0) := by
  have heq : EqOn (fun t ↦ lpInputMap m hc0 hm β hB hβ t u k)
      (fun t ↦ (β k : ℂ) * (Real.exp (-(t * (m k : ℝ))) : ℂ) *
        ∫ s in (0 : ℝ)..t, (Real.exp (s * (m k : ℝ)) : ℂ) * u s 0) (Ici 0) := by
    intro t ht
    have ht' : 0 ≤ t := ht
    change lpInputMap m hc0 hm β hB hβ t u k =
      (β k : ℂ) * (Real.exp (-(t * (m k : ℝ))) : ℂ) *
        ∫ s in (0 : ℝ)..t, (Real.exp (s * (m k : ℝ)) : ℂ) * u s 0
    rw [lpInputMap_apply_of_memL2Loc hc0 hm hB hβ ht' hu k, intervalIntegral.integral_of_le ht',
      mul_assoc]
    refine congrArg ((β k : ℂ) * ·) ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) t)) fun s _ ↦ ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    exact congrArg (· * u s 0) (congrArg Complex.ofReal (congrArg Real.exp (by ring)))
  refine ContinuousOn.congr ?_ heq
  intro t0 ht0_mem
  have ht0 : 0 ≤ t0 := ht0_mem
  have hint_big : IntervalIntegrable (fun s ↦ (Real.exp (s * (m k : ℝ)) : ℂ) * u s 0)
      volume 0 (t0 + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hu_int := hu.integrableOn (by linarith : 0 ≤ t0 + 1)
    let M_e : ℝ := Real.exp ((t0 + 1) * (m k : ℝ))
    have hexp_c : Continuous (fun s : ℝ ↦ (Real.exp (s * (m k : ℝ)) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    refine (hu_int.norm.const_mul M_e).mono'
      (((hexp_c.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp_aestronglyMeasurable
          (hu.1.mono_set Ioc_subset_Ioi_self))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_le : Real.exp (s * (m k : ℝ)) ≤ M_e :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 (m k).2)
    exact mul_le_mul hexp_le (PiLp.norm_apply_le (u s) 0) (norm_nonneg _) (by positivity)
  have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, (Real.exp (s * (m k : ℝ)) : ℂ) * u s 0)
      (Icc 0 (t0 + 1)) := by
    simpa only [uIcc_of_le (by linarith : (0 : ℝ) ≤ t0 + 1)] using
      intervalIntegral.continuousOn_primitive_interval' hint_big
        (left_mem_uIcc (a := (0 : ℝ)) (b := t0 + 1))
  have hcont_prod : ContinuousOn
      (fun t ↦ (β k : ℂ) * (Real.exp (-(t * (m k : ℝ))) : ℂ) *
        ∫ s in (0 : ℝ)..t, (Real.exp (s * (m k : ℝ)) : ℂ) * u s 0) (Icc 0 (t0 + 1)) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)))).continuousOn).mul
      hprim
  have hmem : Icc 0 (t0 + 1) ∈ nhdsWithin t0 (Ici 0) :=
    mem_nhdsWithin.mpr ⟨Iio (t0 + 1), isOpen_Iio, Set.mem_Iio.mpr (by linarith),
      fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hcont_prod t0 ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Key $\ell^1$-summability and $L^2(0, T)$ bound for `lpInputMap`: for every $T > 0$ and
$u \in L^2_{\mathrm{loc}}$, $\Phi_t u \in \ell^1$ for a.e. $t \in (0, T]$ and
$\int_{Ioc\ 0\ T} (\sum_k \|(\Phi_t u)_k\|)^2\,dt \le B_w^2 M_K(T)^2 \int_{Ioc\ 0\ T} \|u\|^2$. -/
theorem lpInputMap_l1_l2_bound {m : ℕ → ℝ≥0} {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    {β : ℕ → ℝ} {B_w : ℝ} (hB : 0 ≤ B_w) (hβ : ∀ k : ℕ, |β k| ≤ B_w)
    {u : ℝ → EuclideanSpace ℂ (Fin 1)} (hu : MemL2Loc u) {T : ℝ} (hT : 0 < T) :
    let M_KT : ℝ := T + (1 / c0) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹
    (∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      Summable fun k : ℕ ↦ lpInputMap m hc0 hm β hB hβ t u k) ∧
      (∫⁻ t in Ioc 0 T, (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖) ^ 2) ≤
        ENNReal.ofReal (B_w ^ 2 * M_KT ^ 2 * ∫ s in Ioc 0 T, ‖u s‖ ^ 2) := by
  intro M_KT
  have hMKT_pos : 0 < M_KT := by
    have hnn : 0 ≤ (1 / c0) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹ :=
      mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
    dsimp [M_KT]; linarith
  let H_ker : ℝ → ℝ≥0∞ := fun τ ↦ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(τ * (m k : ℝ))))
  have hH_meas : Measurable H_ker :=
    Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)).measurable
  have hu_ioc : MemL2Ioc T u := MemL2Ioc.of_memL2Loc hu hT.le
  let v_m : ℝ → ℝ := fun s ↦ max 0 ((hu_ioc.1.norm.aemeasurable).mk (fun r ↦ ‖u r‖) s)
  have hvm_meas : Measurable v_m :=
    measurable_const.max (hu_ioc.1.norm.aemeasurable).measurable_mk
  have hvm_nn : ∀ s, 0 ≤ v_m s := fun _ ↦ le_max_left 0 _
  have hvm_ae : v_m =ᵐ[volume.restrict (Ioc 0 T)] fun s ↦ ‖u s‖ := by
    filter_upwards [(hu_ioc.1.norm.aemeasurable).ae_eq_mk] with s hs
    dsimp [v_m]; rw [← hs, max_eq_right (norm_nonneg (u s))]
  have hH_left : ∀ {t : ℝ}, t ∈ Ioc 0 T →
      (∫⁻ s in Ioc 0 t, H_ker (t - s)) ≤ ENNReal.ofReal M_KT := fun {t} ht ↦ by
    have hsub_m : ∀ k : ℕ,
        Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-((t - s) * (m k : ℝ))))) := fun k ↦
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp
          (((continuous_const.sub continuous_id).mul continuous_const).neg)).measurable
    rw [show (∫⁻ s in Ioc 0 t, H_ker (t - s)) =
        ∑' k : ℕ, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (-((t - s) * (m k : ℝ)))) from
      lintegral_tsum fun k ↦ (hsub_m k).aemeasurable]
    have hterm : ∀ k : ℕ,
        (∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (-((t - s) * (m k : ℝ))))) ≤
          ENNReal.ofReal (if k = 0 then T else (1 / c0) * ((k : ℝ) ^ 2)⁻¹) := fun k ↦ by
      have hc_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-((t - s) * (m k : ℝ)))) (Ioc 0 t) volume :=
        (((Real.continuous_exp.comp
          (((continuous_const.sub continuous_id).mul continuous_const).neg)
          ).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      rw [← ofReal_integral_eq_lintegral_ofReal hc_int
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : (fun s : ℝ ↦ Real.exp (-((t - s) * (m k : ℝ)))) =
          fun s : ℝ ↦ Real.exp (-((m k : ℝ) * (t - s))) := funext fun s ↦ by ring_nf
      rw [heq]
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte]
        exact (integral_exp_neg_sub_le_self (m 0).2 ht.1.le).trans ht.2
      · simp only [hk, ↓reduceIte]
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        have hmk_pos : 0 < (m k : ℝ) := lt_of_lt_of_le (by positivity) (hm k hk)
        refine (integral_exp_neg_sub_le_inv hmk_pos ht.1.le).trans ?_
        convert inv_anti₀ (by positivity : 0 < c0 * ((k : ℝ) ^ 2)) (hm k hk) using 1
        field_simp [hc0.ne', hkpos.ne']
    have hsum_r : Summable fun k : ℕ ↦
        if k = 0 then T else (1 / c0) * ((k : ℝ) ^ 2)⁻¹ := by
      refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_)
        ((summable_single_zero T).add (pSeries_two_summable.mul_left (1 / c0)))
      by_cases hk : k = 0 <;> simp [hk]
    calc (∑' k : ℕ, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (-((t - s) * (m k : ℝ)))))
        ≤ ∑' k : ℕ, ENNReal.ofReal (if k = 0 then T else (1 / c0) * ((k : ℝ) ^ 2)⁻¹) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' k : ℕ, if k = 0 then T else (1 / c0) * ((k : ℝ) ^ 2)⁻¹) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> positivity) hsum_r).symm
      _ ≤ ENNReal.ofReal M_KT := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hle_s := Summable.tsum_le_tsum
            (g := fun k : ℕ ↦ (if k = 0 then T else 0) + (1 / c0) * ((k : ℝ) ^ 2)⁻¹)
            (fun k ↦ by by_cases hk : k = 0 <;> simp [hk]) hsum_r
            ((summable_single_zero T).add (pSeries_two_summable.mul_left (1 / c0)))
          refine hle_s.trans ?_
          rw [(summable_single_zero T).tsum_add (pSeries_two_summable.mul_left (1 / c0)),
            tsum_mul_left, tsum_ite_eq]
  have hH_right : ∀ {s : ℝ}, s ∈ Ioc 0 T →
      (∫⁻ t in Ioc s T, H_ker (t - s)) ≤ ENNReal.ofReal M_KT := fun {s} hs ↦ by
    have hcomp : (∫⁻ t in Ioc s T, H_ker (t - s)) = ∫⁻ τ in Ioc 0 (T - s), H_ker τ := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      have hsh := lintegral_add_right_eq_self (μ := volume)
        (fun τ ↦ Set.indicator (Ioc 0 (T - s)) H_ker τ) (-s)
      refine (lintegral_congr fun t ↦ ?_).trans hsh
      by_cases h1 : t ∈ Ioc s T
      · have h2 : t + -s ∈ Ioc 0 (T - s) := ⟨by linarith [h1.1], by linarith [h1.2]⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        exact congrArg H_ker (sub_eq_add_neg t s)
      · have h2 : t + -s ∉ Ioc 0 (T - s) := fun h ↦ h1 ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hcomp]
    refine (lintegral_mono_set
      (Ioc_subset_Ioc le_rfl (by linarith [hs.1]) : Ioc 0 (T - s) ⊆ Ioc 0 T)).trans ?_
    exact lintegral_heatKernel_le hc0 hm hT.le
  let K_prod : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    if s ≤ t then H_ker (t - s) * ENNReal.ofReal (v_m s ^ 2) else 0
  have hK_meas : Measurable (Function.uncurry K_prod) := by
    have hm_cond : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hm_val : Measurable (fun p : ℝ × ℝ ↦
        H_ker (p.1 - p.2) * ENNReal.ofReal (v_m p.2 ^ 2)) :=
      (hH_meas.comp (measurable_fst.sub measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp ((hvm_meas.comp measurable_snd).pow_const 2))
    exact Measurable.ite hm_cond hm_val measurable_const
  let μT := volume.restrict (Ioc 0 T)
  have hJ_int : (∫⁻ t, (∫⁻ s, K_prod t s ∂μT) ∂μT) ≤
      ENNReal.ofReal (M_KT * ∫ s in Ioc 0 T, ‖u s‖ ^ 2) := by
    rw [lintegral_lintegral_swap hK_meas.aemeasurable]
    have hinner : ∀ s ∈ Ioc 0 T,
        (∫⁻ t, K_prod t s ∂μT) ≤ ENNReal.ofReal (v_m s ^ 2) * ENNReal.ofReal M_KT := by
      intro s hs
      have h1 : (∫⁻ t, K_prod t s ∂μT) =
          ∫⁻ t in Icc s T, H_ker (t - s) * ENNReal.ofReal (v_m s ^ 2) := by
        rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun t ↦ ?_
        by_cases hst : s ≤ t <;> by_cases htT : t ≤ T
        · have h0t : 0 < t := lt_of_lt_of_le hs.1 hst
          simp [K_prod, hst, htT, h0t]
        · simp [K_prod, hst, htT]
        · simp [K_prod, Set.indicator_apply, hst]
        · simp [K_prod, hst, htT]
      have h_no_atom : volume.restrict (Icc s T) = volume.restrict (Ioc s T) :=
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
      rw [h1, h_no_atom, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
      gcongr
      exact hH_right hs
    have hmono : (∫⁻ s, (∫⁻ t, K_prod t s ∂μT) ∂μT) ≤
        ∫⁻ s, ENNReal.ofReal (v_m s ^ 2) * ENNReal.ofReal M_KT ∂μT :=
      setLIntegral_mono' measurableSet_Ioc hinner
    have hint_vm2 : (∫⁻ s, ENNReal.ofReal (v_m s ^ 2) ∂μT) =
        ENNReal.ofReal (∫ s in Ioc 0 T, ‖u s‖ ^ 2) := by
      have hcongr_e : (fun s ↦ ENNReal.ofReal (v_m s ^ 2)) =ᵐ[μT]
          fun s ↦ ENNReal.ofReal (‖u s‖ ^ 2) := by
        filter_upwards [hvm_ae] with s hs; rw [hs]
      rw [lintegral_congr_ae hcongr_e]
      exact (ofReal_integral_eq_lintegral_ofReal hu_ioc.2
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    calc (∫⁻ s, (∫⁻ t, K_prod t s ∂μT) ∂μT)
        ≤ ∫⁻ s, ENNReal.ofReal (v_m s ^ 2) * ENNReal.ofReal M_KT ∂μT := hmono
      _ = (∫⁻ s, ENNReal.ofReal (v_m s ^ 2) ∂μT) * ENNReal.ofReal M_KT :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (hvm_meas.pow_const 2))
      _ = ENNReal.ofReal (∫ s in Ioc 0 T, ‖u s‖ ^ 2) * ENNReal.ofReal M_KT := by rw [hint_vm2]
      _ = ENNReal.ofReal (M_KT * ∫ s in Ioc 0 T, ‖u s‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ sq_nonneg _), mul_comm]
  have hpt_sq : ∀ t ∈ Ioc 0 T,
      (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖) ^ 2 ≤
        ENNReal.ofReal (B_w ^ 2 * M_KT) * (∫⁻ s, K_prod t s ∂μT) := by
    intro t ht
    have hKt_eq : (∫⁻ s, K_prod t s ∂μT) =
        ∫⁻ s in Ioc 0 t, H_ker (t - s) * ENNReal.ofReal (v_m s ^ 2) := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs0 : 0 < s <;> by_cases hst : s ≤ t
      · have hsT : s ≤ T := hst.trans ht.2
        simp [K_prod, hs0, hst, hsT]
      · simp [K_prod, Set.indicator_apply, hs0, hst]
      · simp [K_prod, hs0]
      · simp [K_prod, hs0]
    have hvm_t : v_m =ᵐ[volume.restrict (Ioc 0 t)] fun s ↦ ‖u s‖ :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hvm_ae
    have hsum_le_I1 : (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖) ≤
        ENNReal.ofReal B_w * ∫⁻ s in Ioc 0 t, H_ker (t - s) * ENNReal.ofReal (v_m s) := by
      have hcoord_le : ∀ k : ℕ,
          ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖ ≤
            ENNReal.ofReal B_w *
              ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (-((t - s) * (m k : ℝ)))) *
                ENNReal.ofReal (v_m s) := fun k ↦ by
        rw [lpInputMap_apply_of_memL2Loc hc0 hm hB hβ ht.1.le hu k, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hβ k)) ?_
        have hint_u : IntegrableOn (fun s ↦ Real.exp (-((t - s) * (m k : ℝ))) * ‖u s‖)
            (Ioc 0 t) volume := by
          refine ((MemL2Ioc.of_memL2Loc hu ht.1.le).integrableOn ht.1.le).norm.mono' ?_ ?_
          · exact (((Real.continuous_exp.comp
              (((continuous_const.sub continuous_id).mul continuous_const).neg)
              ).continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable
              measurableSet_Ioc).mul
              ((hu.1.mono_set Ioc_subset_Ioi_self).norm)
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
            have he1 : Real.exp (-((t - s) * (m k : ℝ))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hs.2) (m k).2))
            nlinarith [norm_nonneg (u s)]
        have hnorm_le : ‖∫ s in Ioc 0 t, (Real.exp (-((t - s) * (m k : ℝ))) : ℂ) * u s 0‖ ≤
            ∫ s in Ioc 0 t, Real.exp (-((t - s) * (m k : ℝ))) * ‖u s‖ := by
          refine (norm_integral_le_integral_norm _).trans
            (integral_mono_ae (integrableOn_exp_mul_coord ht.1.le (m k)
              (MemL2Ioc.of_memL2Loc hu ht.1.le)).norm hint_u ?_)
          filter_upwards with s
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u s) 0) (Real.exp_pos _).le
        refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
        rw [ofReal_integral_eq_lintegral_ofReal hint_u
          (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
        refine le_of_eq (lintegral_congr_ae ?_)
        filter_upwards [hvm_t] with s hs
        rw [← hs, ENNReal.ofReal_mul (Real.exp_pos _).le]
      calc (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖)
          ≤ ∑' k : ℕ, ENNReal.ofReal B_w *
              ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (-((t - s) * (m k : ℝ)))) *
                ENNReal.ofReal (v_m s) := tsum_le_tsum hcoord_le
        _ = ENNReal.ofReal B_w *
              ∑' k : ℕ, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (-((t - s) * (m k : ℝ)))) *
                ENNReal.ofReal (v_m s) := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal B_w *
              ∫⁻ s in Ioc 0 t, H_ker (t - s) * ENNReal.ofReal (v_m s) := by
            congr 1
            rw [← lintegral_tsum]
            · refine lintegral_congr fun s ↦ ?_
              rw [ENNReal.tsum_mul_right]
            · intro k
              exact ((ENNReal.measurable_ofReal.comp
                (Real.continuous_exp.comp
                  (((continuous_const.sub continuous_id).mul continuous_const).neg)).measurable
                ).mul (ENNReal.measurable_ofReal.comp hvm_meas)).aemeasurable
    by_cases hJ_top : (∫⁻ s, K_prod t s ∂μT) = ⊤
    · rw [hJ_top]
      by_cases hB0 : B_w = 0
      · subst hB0; simp only [ENNReal.ofReal_zero, zero_mul] at hsum_le_I1
        rw [nonpos_iff_eq_zero.mp hsum_le_I1]; simp
      · have hpos_c : 0 < B_w ^ 2 * M_KT := by positivity
        rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos_c).ne']; exact le_top
    · let jt : ℝ := (∫⁻ s, K_prod t s ∂μT).toReal
      have hjt_nn : 0 ≤ jt := ENNReal.toReal_nonneg
      have hJ_val : (∫⁻ s, K_prod t s ∂μT) = ENNReal.ofReal jt :=
        (ENNReal.ofReal_toReal hJ_top).symm
      let I1 : ℝ≥0∞ := ∫⁻ s in Ioc 0 t, H_ker (t - s) * ENNReal.ofReal (v_m s)
      have hI1_amgm : ∀ {δ : ℝ}, 0 < δ →
          I1 ≤ ENNReal.ofReal (Real.sqrt (M_KT * (jt + δ))) := fun {δ} hδ ↦ by
        let η : ℝ := Real.sqrt ((jt + δ) / M_KT)
        have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos (by positivity) hMKT_pos)
        have hpt_amgm : ∀ s : ℝ,
            H_ker (t - s) * ENNReal.ofReal (v_m s) ≤
              ENNReal.ofReal ((1 / 2) * η) * H_ker (t - s) +
                ENNReal.ofReal ((1 / 2) * η⁻¹) * (H_ker (t - s) * ENNReal.ofReal (v_m s ^ 2)) :=
          fun s ↦ by
            have hreal : v_m s ≤ (1 / 2) * η + (1 / 2) * η⁻¹ * v_m s ^ 2 := by
              have hrt : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
              have hsq : 0 ≤ (Real.sqrt η - (Real.sqrt η)⁻¹ * v_m s) ^ 2 := sq_nonneg _
              have hexp : (Real.sqrt η - (Real.sqrt η)⁻¹ * v_m s) ^ 2 =
                  η + η⁻¹ * v_m s ^ 2 - 2 * v_m s := by
                have hs1 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη_pos.le
                have hs2 : ((Real.sqrt η)⁻¹) ^ 2 = η⁻¹ := by rw [inv_pow, hs1]
                have hs3 : Real.sqrt η * (Real.sqrt η)⁻¹ = 1 := mul_inv_cancel₀ hrt.ne'
                calc (Real.sqrt η - (Real.sqrt η)⁻¹ * v_m s) ^ 2
                    = Real.sqrt η ^ 2 + ((Real.sqrt η)⁻¹) ^ 2 * v_m s ^ 2 -
                        2 * (Real.sqrt η * (Real.sqrt η)⁻¹) * v_m s := by ring
                  _ = η + η⁻¹ * v_m s ^ 2 - 2 * v_m s := by rw [hs1, hs2, hs3, mul_one]
              linarith
            calc H_ker (t - s) * ENNReal.ofReal (v_m s)
                ≤ H_ker (t - s) * ENNReal.ofReal ((1 / 2) * η + (1 / 2) * η⁻¹ * v_m s ^ 2) := by
                    gcongr
              _ = ENNReal.ofReal ((1 / 2) * η) * H_ker (t - s) +
                    ENNReal.ofReal ((1 / 2) * η⁻¹) *
                      (H_ker (t - s) * ENNReal.ofReal (v_m s ^ 2)) := by
                    rw [ENNReal.ofReal_add (by positivity) (by positivity),
                      ENNReal.ofReal_mul (p := (1 / 2) * η⁻¹) (by positivity), mul_add]
                    ring
        have hint_amgm := lintegral_mono (μ := volume.restrict (Ioc 0 t)) hpt_amgm
        have hm_Hsub : Measurable (fun s : ℝ ↦ H_ker (t - s)) :=
          hH_meas.comp (measurable_const.sub measurable_id)
        rw [lintegral_add_left (hm_Hsub.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hKt_eq, hJ_val]
          at hint_amgm
        refine hint_amgm.trans ?_
        have hstep1 : ENNReal.ofReal ((1 / 2) * η) * (∫⁻ s in Ioc 0 t, H_ker (t - s)) +
            ENNReal.ofReal ((1 / 2) * η⁻¹) * ENNReal.ofReal jt ≤
            ENNReal.ofReal ((1 / 2) * η) * ENNReal.ofReal M_KT +
              ENNReal.ofReal ((1 / 2) * η⁻¹) * ENNReal.ofReal (jt + δ) :=
          add_le_add (mul_le_mul_right (hH_left ht) _)
            (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hδ.le)) _)
        refine hstep1.trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hsq_η : η ^ 2 = (jt + δ) / M_KT := Real.sq_sqrt (by positivity)
        have hjd_ne : jt + δ ≠ 0 := (by positivity : 0 < jt + δ).ne'
        have h_id1 : η * M_KT = Real.sqrt (M_KT * (jt + δ)) := by
          have hsq1 : (η * M_KT) ^ 2 = M_KT * (jt + δ) := by
            rw [mul_pow, hsq_η]; field_simp [hMKT_pos.ne']
          rw [← hsq1, Real.sqrt_sq (by positivity)]
        have h_id2 : η⁻¹ * (jt + δ) = Real.sqrt (M_KT * (jt + δ)) := by
          have hsq2 : (η⁻¹ * (jt + δ)) ^ 2 = M_KT * (jt + δ) := by
            rw [mul_pow, inv_pow, hsq_η]; field_simp [hMKT_pos.ne', hjd_ne]
          rw [← hsq2, Real.sqrt_sq (by positivity)]
        calc (1 / 2) * η * M_KT + (1 / 2) * η⁻¹ * (jt + δ)
            = (1 / 2) * (η * M_KT) + (1 / 2) * (η⁻¹ * (jt + δ)) := by ring
          _ = Real.sqrt (M_KT * (jt + δ)) := by rw [h_id1, h_id2]; ring
      have hI1_ne_top : I1 ≠ ⊤ :=
        ((hI1_amgm zero_lt_one).trans_lt ENNReal.ofReal_lt_top).ne
      have hI1_real : I1.toReal ^ 2 ≤ M_KT * jt := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let δ0 : ℝ := ε / M_KT
        have hδ0_pos : 0 < δ0 := div_pos hε hMKT_pos
        have hle1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hI1_amgm hδ0_pos)
        rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hle1
        have hsq1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hle1 2
        rw [Real.sq_sqrt (by positivity)] at hsq1
        have hd_mul : M_KT * (jt + δ0) = M_KT * jt + ε := by
          dsimp [δ0]; rw [mul_add, mul_div_cancel₀ _ hMKT_pos.ne']
        linarith
      have hI1_sq : I1 ^ 2 ≤ ENNReal.ofReal (M_KT * jt) := by
        rw [← ENNReal.ofReal_toReal hI1_ne_top, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal hI1_real
      calc (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖) ^ 2
          ≤ (ENNReal.ofReal B_w * I1) ^ 2 := pow_le_pow_left' hsum_le_I1 2
        _ = ENNReal.ofReal (B_w ^ 2) * I1 ^ 2 := by
            rw [mul_pow, ← ENNReal.ofReal_pow hB]
        _ ≤ ENNReal.ofReal (B_w ^ 2) * ENNReal.ofReal (M_KT * jt) :=
            mul_le_mul_right hI1_sq _
        _ = ENNReal.ofReal (B_w ^ 2 * M_KT) * (∫⁻ s, K_prod t s ∂μT) := by
            rw [hJ_val, ← ENNReal.ofReal_mul (sq_nonneg B_w),
              ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hS_meas : Measurable
      (fun t : ℝ ↦ (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖) ^ 2) := by
    refine (Measurable.tsum fun k ↦ ?_).pow_const 2
    have heq_k : (fun t : ℝ ↦ ‖lpInputMap m hc0 hm β hB hβ t u k‖) =
        Set.piecewise (Ici 0)
          (fun t : ℝ ↦ ‖lpInputMap m hc0 hm β hB hβ (max 0 t) u k‖) (fun _ ↦ 0) := by
      ext t; dsimp [Set.piecewise]
      by_cases ht0 : 0 ≤ t
      · simp [Set.mem_Ici.mpr ht0, max_eq_right ht0]
      · have hz : lpInputMap m hc0 hm β hB hβ t u k = 0 := by
          classical
          change lpInputMapCoord m β t u k = 0
          dsimp [lpInputMapCoord]; rw [ite_eq_right_iff.mpr]; rintro ⟨hp, _⟩; linarith
        have hnm : t ∉ Ici (0 : ℝ) := ht0
        simp [hnm, hz]
    rw [show (fun t : ℝ ↦ ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖) =
        ENNReal.ofReal ∘ Set.piecewise (Ici 0)
          (fun t : ℝ ↦ ‖lpInputMap m hc0 hm β hB hβ (max 0 t) u k‖) (fun _ ↦ 0) from
      congrArg (ENNReal.ofReal ∘ ·) heq_k]
    refine ENNReal.measurable_ofReal.comp
      (Measurable.piecewise measurableSet_Ici ?_ measurable_const)
    exact ((continuousOn_lpInputMap_coord hc0 hm hB hβ hu k).norm.comp_continuous
      (continuous_const.max continuous_id) fun t ↦ le_max_left 0 t).measurable
  have htot_le : (∫⁻ t in Ioc 0 T,
      (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖) ^ 2) ≤
      ENNReal.ofReal (B_w ^ 2 * M_KT ^ 2 * ∫ s in Ioc 0 T, ‖u s‖ ^ 2) := by
    calc (∫⁻ t, (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖) ^ 2 ∂μT)
        ≤ ∫⁻ t, ENNReal.ofReal (B_w ^ 2 * M_KT) * (∫⁻ s, K_prod t s ∂μT) ∂μT :=
          setLIntegral_mono' measurableSet_Ioc hpt_sq
      _ = ENNReal.ofReal (B_w ^ 2 * M_KT) * ∫⁻ t, (∫⁻ s, K_prod t s ∂μT) ∂μT :=
          lintegral_const_mul _ hK_meas.lintegral_prod_right'
      _ ≤ ENNReal.ofReal (B_w ^ 2 * M_KT) *
            ENNReal.ofReal (M_KT * ∫ s in Ioc 0 T, ‖u s‖ ^ 2) :=
          mul_le_mul_right hJ_int _
      _ = ENNReal.ofReal (B_w ^ 2 * M_KT ^ 2 * ∫ s in Ioc 0 T, ‖u s‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  refine ⟨?_, htot_le⟩
  have hae_lt : ∀ᵐ t ∂μT,
      (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖) ^ 2 < ⊤ :=
    ae_lt_top hS_meas (htot_le.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hae_lt] with t ht_lt
  have ht_ne : (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖) ≠ ⊤ := by
    intro htop; rw [htop, ENNReal.top_pow two_ne_zero] at ht_lt; exact lt_irrefl ⊤ ht_lt
  rw [← summable_norm_iff]
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (c := (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖).toReal) fun F ↦ ?_
  have hF_le : ENNReal.ofReal (∑ k ∈ F, ‖lpInputMap m hc0 hm β hB hβ t u k‖) ≤
      ∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖ := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    exact sum_le_tsum F
  have hm_tr := ENNReal.toReal_mono ht_ne hF_le
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hm_tr


/-! ### 5. Real-Ray $\Lambda$-Extension and Weiss Regularity Limits -/

/-- Scalar $\Lambda$-extension limit $\lim_{r \to +\infty} \sum_{k=0}^\infty \gamma_k
\frac{r}{r + m_k} x_k = \sum_{k=0}^\infty \gamma_k x_k$ for $\ell^1$-summable $x$. -/
theorem lpDiag_obsLambda_tendsto_scalar (m : ℕ → ℝ≥0)
    (γ : ℕ → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ) (hγ : ∀ k : ℕ, |γ k| ≤ Γ)
    {x : ℕ → ℂ} (hx : Summable x) :
    Tendsto (fun r : ℝ ↦ ∑' k : ℕ, (γ k : ℂ) * (((r : ℂ) + (m k : ℂ))⁻¹ * ((r : ℂ) * x k)))
      atTop (nhds (∑' k : ℕ, (γ k : ℂ) * x k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hx_n : Summable fun k : ℕ ↦ ‖x k‖ := summable_norm_iff.mpr hx
  have htail_lim : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, ‖x k‖) - ∑ k ∈ Finset.range N, ‖x k‖)
      atTop (nhds 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, ‖x k‖)).sub hx_n.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / (4 * (Γ + 1))) (by positivity)
  have htail_le : ∑' k : ℕ, ‖x (k + N)‖ < ε / (4 * (Γ + 1)) := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, ← hx_n.sum_add_tsum_nat_add N, add_sub_cancel_left,
      abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at h1
    exact h1
  have hhead_tendsto : Tendsto
      (fun r : ℝ ↦ ∑ k ∈ Finset.range N,
        ((γ k : ℂ) * (((r : ℂ) + (m k : ℂ))⁻¹ * ((r : ℂ) * x k)) - (γ k : ℂ) * x k))
      atTop (nhds 0) := by
    have hterm_k : ∀ k : ℕ, Tendsto
        (fun r : ℝ ↦ (γ k : ℂ) * (((r : ℂ) + (m k : ℂ))⁻¹ * ((r : ℂ) * x k)) - (γ k : ℂ) * x k)
        atTop (nhds 0) := fun k ↦ by
      have hfrac : Tendsto (fun r : ℝ ↦ ((r : ℂ) + (m k : ℂ))⁻¹ * (r : ℂ)) atTop (nhds 1) := by
        have hreal : Tendsto (fun r : ℝ ↦ (1 + (m k : ℝ) * r⁻¹)⁻¹) atTop (nhds 1) := by
          have h0 : Tendsto (fun r : ℝ ↦ 1 + (m k : ℝ) * r⁻¹) atTop (nhds (1 + (m k : ℝ) * 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
          rw [mul_zero, add_zero] at h0
          simpa only [inv_one] using h0.inv₀ one_ne_zero
        refine (Complex.continuous_ofReal.tendsto 1).comp hreal |>.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have hd_ne : (r : ℂ) + (m k : ℂ) ≠ 0 := by
          exact_mod_cast (show r + (m k : ℝ) ≠ 0 by linarith [NNReal.coe_nonneg (m k)])
        have hd1_ne : (1 : ℂ) + (m k : ℂ) * (r : ℂ)⁻¹ ≠ 0 := by
          exact_mod_cast (show 1 + (m k : ℝ) * r⁻¹ ≠ 0 by positivity)
        dsimp only [Function.comp_def]
        push_cast
        field_simp [hr_ne, hd_ne, hd1_ne]
      have hterm := ((tendsto_const_nhds (x := (γ k : ℂ))).mul
        (hfrac.mul (tendsto_const_nhds (x := x k)))).sub
        (tendsto_const_nhds (x := (γ k : ℂ) * x k))
      simpa only [one_mul, sub_self, mul_assoc] using hterm
    have hind : ∀ S : Finset ℕ, Tendsto
        (fun r : ℝ ↦ ∑ k ∈ S,
          ((γ k : ℂ) * (((r : ℂ) + (m k : ℂ))⁻¹ * ((r : ℂ) * x k)) - (γ k : ℂ) * x k))
        atTop (nhds 0) := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S has ih =>
        simpa only [Finset.sum_insert has, add_zero] using (hterm_k a).add ih
    exact hind (Finset.range N)
  obtain ⟨R0, hR0⟩ := (Metric.tendsto_atTop.mp hhead_tendsto) (ε / 2) (by positivity)
  refine ⟨max 1 R0, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left 1 R0).trans hr
  have hrR0 : R0 ≤ r := (le_max_right 1 R0).trans hr
  have hfrac_le1 : ∀ k : ℕ, ‖((r : ℂ) + (m k : ℂ))⁻¹ * (r : ℂ)‖ ≤ 1 := fun k ↦ by
    have hrm : (r : ℂ) + (m k : ℂ) = ((r + (m k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hrm, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [NNReal.coe_nonneg (m k)] : 0 ≤ r + (m k : ℝ)),
      Real.norm_of_nonneg (by linarith : 0 ≤ r)]
    exact inv_mul_le_one_of_le₀ (by linarith [NNReal.coe_nonneg (m k)])
      (by linarith [NNReal.coe_nonneg (m k)])
  have hs_r : Summable fun k : ℕ ↦ (γ k : ℂ) * (((r : ℂ) + (m k : ℂ))⁻¹ * ((r : ℂ) * x k)) := by
    rw [← summable_norm_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hx_n.mul_left Γ)
    rw [← mul_assoc ((r : ℂ) + (m k : ℂ))⁻¹, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    calc |γ k| * (‖((r : ℂ) + (m k : ℂ))⁻¹ * (r : ℂ)‖ * ‖x k‖)
        ≤ Γ * (1 * ‖x k‖) := mul_le_mul (hγ k)
            (mul_le_mul_of_nonneg_right (hfrac_le1 k) (norm_nonneg _)) (by positivity) hΓ
      _ = Γ * ‖x k‖ := by ring
  have hs_lim := summable_bounded_real_mul hγ hx
  rw [dist_eq_norm, ← hs_r.tsum_sub hs_lim, ← (hs_r.sub hs_lim).sum_add_tsum_nat_add N]
  have hhead_lt : ‖∑ k ∈ Finset.range N,
      ((γ k : ℂ) * (((r : ℂ) + (m k : ℂ))⁻¹ * ((r : ℂ) * x k)) - (γ k : ℂ) * x k)‖ < ε / 2 := by
    simpa only [dist_zero_right] using hR0 r hrR0
  have htail_bound : ‖∑' k : ℕ,
      ((γ (k + N) : ℂ) * (((r : ℂ) + (m (k + N) : ℂ))⁻¹ * ((r : ℂ) * x (k + N))) -
        (γ (k + N) : ℂ) * x (k + N))‖ < ε / 2 := by
    have hdom : Summable fun k : ℕ ↦ (2 * Γ) * ‖x (k + N)‖ :=
      ((summable_nat_add_iff N).mpr hx_n).mul_left (2 * Γ)
    have hpt : ∀ k : ℕ, ‖(γ (k + N) : ℂ) *
        (((r : ℂ) + (m (k + N) : ℂ))⁻¹ * ((r : ℂ) * x (k + N))) -
          (γ (k + N) : ℂ) * x (k + N)‖ ≤ (2 * Γ) * ‖x (k + N)‖ := fun k ↦ by
      rw [← mul_sub, ← mul_assoc ((r : ℂ) + _)⁻¹, ← sub_one_mul _ (x (k + N)),
        norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsub2 : ‖((r : ℂ) + (m (k + N) : ℂ))⁻¹ * (r : ℂ) - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hfrac_le1 (k + N)])
      calc |γ (k + N)| * (‖((r : ℂ) + (m (k + N) : ℂ))⁻¹ * (r : ℂ) - 1‖ * ‖x (k + N)‖)
          ≤ Γ * (2 * ‖x (k + N)‖) := mul_le_mul (hγ _)
              (mul_le_mul_of_nonneg_right hsub2 (norm_nonneg _)) (by positivity) hΓ
        _ = (2 * Γ) * ‖x (k + N)‖ := by ring
    have hs_n : Summable fun k : ℕ ↦
        ‖(γ (k + N) : ℂ) * (((r : ℂ) + (m (k + N) : ℂ))⁻¹ * ((r : ℂ) * x (k + N))) -
          (γ (k + N) : ℂ) * x (k + N)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom
    have hle1 := (norm_tsum_le_tsum_norm hs_n).trans (Summable.tsum_le_tsum hpt hs_n hdom)
    rw [tsum_mul_left] at hle1
    have hlt2 : (2 * Γ) * ∑' k : ℕ, ‖x (k + N)‖ < ε / 2 := by
      have hpos : 0 < 4 * (Γ + 1) := by positivity
      have hm := mul_lt_mul_of_pos_left htail_le (show 0 < 2 * (Γ + 1) by positivity)
      have hrw : (2 * (Γ + 1)) * (ε / (4 * (Γ + 1))) = ε / 2 := by field_simp [hpos.ne']; ring
      rw [hrw] at hm
      have hle_g : (2 * Γ) * ∑' k : ℕ, ‖x (k + N)‖ ≤ (2 * (Γ + 1)) * ∑' k : ℕ, ‖x (k + N)‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (tsum_nonneg fun _ ↦ norm_nonneg _)
      exact lt_of_le_of_lt hle_g hm
    exact lt_of_le_of_lt hle1 hlt2
  calc ‖(∑ k ∈ Finset.range N, _) + ∑' k : ℕ, _‖
      ≤ ‖∑ k ∈ Finset.range N, _‖ + ‖∑' k : ℕ, _‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hhead_lt htail_bound
    _ = ε := add_halves ε

/-- Scalar Weiss regularity limit $\lim_{r \to +\infty} \sum_{k=0}^\infty \gamma_k \beta_k
(r + m_k)^{-1} = 0$ when $m_k \ge c_0 k^2$ ($k \ge 1$). -/
theorem lpDiag_transferOp_tendsto_scalar (m : ℕ → ℝ≥0) {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    (γ : ℕ → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ) (hγ : ∀ k : ℕ, |γ k| ≤ Γ)
    (β : ℕ → ℝ) {B_w : ℝ} (hB : 0 ≤ B_w) (hβ : ∀ k : ℕ, |β k| ≤ B_w) :
    Tendsto (fun r : ℝ ↦ ∑' k : ℕ, (γ k : ℂ) * ((β k : ℂ) * ((r : ℂ) + (m k : ℂ))⁻¹))
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K_c : ℝ := (Γ * B_w + 1) / c0
  have hKc_pos : 0 < K_c := by dsimp [K_c]; positivity
  have htail_lim : Tendsto
      (fun N : ℕ ↦ (∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹) - ∑ k ∈ Finset.range N, ((k : ℝ) ^ 2)⁻¹)
      atTop (nhds 0) := by
    have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹)).sub
      pSeries_two_summable.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / (2 * K_c)) (by positivity)
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left 1 N0
  have htail_lt : K_c * ∑' k : ℕ, (((k + N : ℕ) : ℝ) ^ 2)⁻¹ < ε / 2 := by
    have h1 := hN0 N (le_max_right 1 N0)
    rw [Real.dist_eq, sub_zero, ← pSeries_two_summable.sum_add_tsum_nat_add N, add_sub_cancel_left,
      abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at h1
    calc K_c * ∑' k : ℕ, (((k + N : ℕ) : ℝ) ^ 2)⁻¹
        < K_c * (ε / (2 * K_c)) := mul_lt_mul_of_pos_left h1 hKc_pos
      _ = ε / 2 := by field_simp [hKc_pos.ne']
  let R0 : ℝ := max 1 ((2 * (N : ℝ) * (Γ * B_w + 1)) / ε)
  refine ⟨R0, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hterm_norm : ∀ k : ℕ,
      ‖(γ k : ℂ) * ((β k : ℂ) * ((r : ℂ) + (m k : ℂ))⁻¹)‖ =
        |γ k| * (|β k| * (r + (m k : ℝ))⁻¹) := fun k ↦ by
    have hrm : (r : ℂ) + (m k : ℂ) = ((r + (m k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hrm, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg (by linarith [NNReal.coe_nonneg (m k)] : 0 ≤ r + (m k : ℝ))]
  have hs_r : Summable fun k : ℕ ↦ (γ k : ℂ) * ((β k : ℂ) * ((r : ℂ) + (m k : ℂ))⁻¹) := by
    rw [← summable_norm_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_single_zero (Γ * B_w)).add (pSeries_two_summable.mul_left K_c))
    rw [hterm_norm k]
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), inv_zero,
        mul_zero, add_zero]
      have hi1 : (r + (m 0 : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [NNReal.coe_nonneg (m 0)])
      calc |γ 0| * (|β 0| * (r + (m 0 : ℝ))⁻¹)
          ≤ Γ * (B_w * 1) := mul_le_mul (hγ 0) (mul_le_mul (hβ 0) hi1 (by positivity) hB)
              (by positivity) hΓ
        _ = Γ * B_w := by ring
    · simp only [hk, ↓reduceIte, zero_add]
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hinv : (r + (m k : ℝ))⁻¹ ≤ (1 / c0) * ((k : ℝ) ^ 2)⁻¹ := by
        have hlb : c0 * ((k : ℝ) ^ 2) ≤ r + (m k : ℝ) := by linarith [hm k hk]
        convert inv_anti₀ (by positivity : 0 < c0 * ((k : ℝ) ^ 2)) hlb using 1
        field_simp [hc0.ne', hkpos.ne']
      calc |γ k| * (|β k| * (r + (m k : ℝ))⁻¹)
          ≤ Γ * (B_w * ((1 / c0) * ((k : ℝ) ^ 2)⁻¹)) :=
            mul_le_mul (hγ k) (mul_le_mul (hβ k) hinv (by positivity) hB) (by positivity) hΓ
        _ ≤ K_c * ((k : ℝ) ^ 2)⁻¹ := by
            dsimp [K_c]
            have hle : Γ * B_w / c0 ≤ (Γ * B_w + 1) / c0 :=
              div_le_div_of_nonneg_right (by linarith) hc0.le
            calc Γ * (B_w * ((1 / c0) * ((k : ℝ) ^ 2)⁻¹))
                = (Γ * B_w / c0) * ((k : ℝ) ^ 2)⁻¹ := by ring
              _ ≤ ((Γ * B_w + 1) / c0) * ((k : ℝ) ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_right hle (by positivity)
  rw [dist_zero_right, ← hs_r.sum_add_tsum_nat_add N]
  have hhead_lt : ‖∑ k ∈ Finset.range N,
      (γ k : ℂ) * ((β k : ℂ) * ((r : ℂ) + (m k : ℂ))⁻¹)‖ < ε / 2 := by
    have hle1 : ‖∑ k ∈ Finset.range N, (γ k : ℂ) * ((β k : ℂ) * ((r : ℂ) + (m k : ℂ))⁻¹)‖ ≤
        (N : ℝ) * (Γ * B_w * r⁻¹) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range N, ‖(γ k : ℂ) * ((β k : ℂ) * ((r : ℂ) + (m k : ℂ))⁻¹)‖
          ≤ ∑ _ ∈ Finset.range N, (Γ * B_w * r⁻¹) := Finset.sum_le_sum fun k _ ↦ by
            rw [hterm_norm k]
            have hir : (r + (m k : ℝ))⁻¹ ≤ r⁻¹ :=
              inv_anti₀ hr_pos (by linarith [NNReal.coe_nonneg (m k)])
            calc |γ k| * (|β k| * (r + (m k : ℝ))⁻¹)
                ≤ Γ * (B_w * r⁻¹) :=
                  mul_le_mul (hγ k) (mul_le_mul (hβ k) hir (by positivity) hB) (by positivity) hΓ
              _ = Γ * B_w * r⁻¹ := by ring
        _ = (N : ℝ) * (Γ * B_w * r⁻¹) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hr_ge : (2 * (N : ℝ) * (Γ * B_w + 1)) / ε ≤ r := (le_max_right _ _).trans hr
    have hlt2 : (N : ℝ) * (Γ * B_w * r⁻¹) < ε / 2 := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN1)
      have h1 : 2 * (N : ℝ) * (Γ * B_w + 1) ≤ ε * r := by
        have hm := mul_le_mul_of_nonneg_left hr_ge hε.le
        rwa [mul_div_cancel₀ _ hε.ne'] at hm
      have h2 : 2 * (N : ℝ) * (Γ * B_w) < 2 * (N : ℝ) * (Γ * B_w + 1) := by nlinarith
      have h3 : (N : ℝ) * (Γ * B_w) < (ε / 2) * r := by linarith
      calc (N : ℝ) * (Γ * B_w * r⁻¹)
          = ((N : ℝ) * (Γ * B_w)) * r⁻¹ := by ring
        _ < ((ε / 2) * r) * r⁻¹ := mul_lt_mul_of_pos_right h3 (inv_pos.mpr hr_pos)
        _ = ε / 2 := by field_simp [hr_pos.ne']
    exact lt_of_le_of_lt hle1 hlt2
  have htail_b : ‖∑' k : ℕ,
      (γ (k + N) : ℂ) * ((β (k + N) : ℂ) * ((r : ℂ) + (m (k + N) : ℂ))⁻¹)‖ < ε / 2 := by
    have hdom : Summable fun k : ℕ ↦ K_c * (((k + N : ℕ) : ℝ) ^ 2)⁻¹ :=
      ((summable_nat_add_iff N).mpr pSeries_two_summable).mul_left K_c
    have hpt : ∀ k : ℕ,
        ‖(γ (k + N) : ℂ) * ((β (k + N) : ℂ) * ((r : ℂ) + (m (k + N) : ℂ))⁻¹)‖ ≤
          K_c * (((k + N : ℕ) : ℝ) ^ 2)⁻¹ := fun k ↦ by
      rw [hterm_norm (k + N)]
      have hk0 : k + N ≠ 0 := by omega
      have hkpos : (0 : ℝ) < (k + N : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hinv : (r + (m (k + N) : ℝ))⁻¹ ≤ (1 / c0) * (((k + N : ℕ) : ℝ) ^ 2)⁻¹ := by
        have hlb : c0 * (((k + N : ℕ) : ℝ) ^ 2) ≤ r + (m (k + N) : ℝ) := by linarith [hm _ hk0]
        convert inv_anti₀ (by positivity : 0 < c0 * (((k + N : ℕ) : ℝ) ^ 2)) hlb using 1
        field_simp [hc0.ne', hkpos.ne']
      have hle : Γ * B_w / c0 ≤ K_c := div_le_div_of_nonneg_right (by linarith) hc0.le
      calc |γ (k + N)| * (|β (k + N)| * (r + (m (k + N) : ℝ))⁻¹)
          ≤ Γ * (B_w * ((1 / c0) * (((k + N : ℕ) : ℝ) ^ 2)⁻¹)) :=
            mul_le_mul (hγ _) (mul_le_mul (hβ _) hinv (by positivity) hB) (by positivity) hΓ
        _ = (Γ * B_w / c0) * (((k + N : ℕ) : ℝ) ^ 2)⁻¹ := by ring
        _ ≤ K_c * (((k + N : ℕ) : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
    have hs_n : Summable fun k : ℕ ↦
        ‖(γ (k + N) : ℂ) * ((β (k + N) : ℂ) * ((r : ℂ) + (m (k + N) : ℂ))⁻¹)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom
    have hle1 := (norm_tsum_le_tsum_norm hs_n).trans (Summable.tsum_le_tsum hpt hs_n hdom)
    rw [tsum_mul_left] at hle1
    exact lt_of_le_of_lt hle1 htail_lt
  calc ‖(∑ k ∈ Finset.range N, _) + ∑' k : ℕ, _‖
      ≤ ‖∑ k ∈ Finset.range N, _‖ + ‖∑' k : ℕ, _‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hhead_lt htail_b
    _ = ε := add_halves ε

end Papers.arxiv_2203_09871
