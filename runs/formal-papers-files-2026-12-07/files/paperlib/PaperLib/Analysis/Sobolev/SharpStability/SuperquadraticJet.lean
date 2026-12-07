module

public import PaperLib.Analysis.Sobolev.SharpStability.WeightedCoercivity

import PaperLib.Analysis.Sobolev.SharpStability.D1p0Compactness
import PaperLib.Analysis.Sobolev.SharpStability.RadialHardyWeights
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Superquadratic Weighted Jet Space and Radial Hardy Tails (`2 ≤ p < n`)

This module supplies the weighted `L²` mass-and-stiffness Hilbert jet space
`TauCeti.TalentiWeightedJet`, the continuous linear embedding of `D^{1,p}_0(ℝⁿ)` into it, and the
exterior and interior weighted radial Hardy mass-tail bounds required for the superquadratic
(`2 ≤ p < n`) local orthogonality coercivity theorem in `SuperquadraticGap`.

## Main declarations

* `TauCeti.superquadratic_exp_props`: exponent inequalities `p < p*`, `2 < p*`, and `3 ≤ n` for
  `2 ≤ p < n`.
* `TauCeti.talentiMassWeight`, `TauCeti.talentiStiffWeight`, `TauCeti.talentiMassMeasure`,
  `TauCeti.talentiStiffMeasure`, `TauCeti.TalentiWeightedJet`, `TauCeti.talentiJetFst`,
  `TauCeti.talentiJetSnd`: weighted `L²` mass-and-stiffness Hilbert jet space.
* `TauCeti.exists_d1p0ToWeightedJetCLM`: continuous linear embedding of `D^{1,p}_0(ℝⁿ)` into
  `TalentiWeightedJet n p`.
* `TauCeti.talenti_weighted_mass_tails_d1p0`: exterior (`2 ≤ R`) and interior (`0 < r ≤ 1`)
  weighted `L²` mass tail bounds on `D^{1,p}_0(ℝⁿ)`.
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Module Real Set
  TopologicalSpace Topology
open scoped BigOperators ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

/-! ### 1. Weighted radial Hardy tails (`2 ≤ p < n`) -/

section WeightedTails

/-- For `2 ≤ p < n`, `p < sobolevConjugate n p`, `2 < sobolevConjugate n p`, and `3 ≤ n`. -/
theorem superquadratic_exp_props {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n) :
    p < sobolevConjugate n p ∧ 2 < sobolevConjugate n p ∧ 3 ≤ n := by
  have hp0 : 0 < p := by linarith
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hp_lt : p < sobolevConjugate n p := by
    rw [sobolevConjugate_def, lt_div_iff₀ hnp]
    have : 0 < p ^ 2 := sq_pos_of_pos hp0
    nlinarith
  have hn2 : (2 : ℝ) < n := hp2.trans_lt hpn
  have hn_gt2 : 2 < n := by exact_mod_cast hn2
  exact ⟨hp_lt, hp2.trans_lt hp_lt, by omega⟩

/-- Exterior and interior weighted mass tail bounds for smooth compactly supported test functions
`ψ ∈ 𝓓(⊤, ℝ)` (`2 ≤ p < n`). -/
private lemma talenti_weighted_mass_tails_of_testFunction {n : ℕ} {p : ℝ}
    (hp2 : 2 ≤ p) (hpn : p < n) :
    let E := EuclideanSpace ℝ (Fin n)
    ∃ C_H > 0,
      (∀ (R : ℝ), 2 ≤ R → ∀ (ψ : 𝓓((⊤ : Opens E), ℝ)),
        ∫ y in (closedBall (0 : E) R)ᶜ,
          talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2 ≤
          C_H * R ^ (-p / (p - 1)) *
            ∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2) ∧
      (∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ (ψ : 𝓓((⊤ : Opens E), ℝ)),
        ∫ y in ball (0 : E) r,
          talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2 ≤
          C_H * r ^ (p / (p - 1)) *
            ((∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2) +
              ∫ y in closedBall (0 : E) 2 \ ball (0 : E) 1, (ψ y) ^ 2)) := by
  intro E
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp_sub1 : 0 < p - 1 := sub_pos.mpr hp1
  obtain ⟨hp_lt_q, hq2, hn3⟩ := superquadratic_exp_props hp2 hpn
  have hn1 : 1 ≤ n := by omega
  have hq0 : 0 < sobolevConjugate n p := by linarith
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨C₁, hC₁_pos, hwb_ext, hwb_int, hwb_V⟩ := exists_talenti_weight_bounds hp1 hpn hq2
  obtain ⟨c_cut, hc_cut_nn, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  set β_ext : ℝ := -((n : ℝ) - 1) * (p - 2) / (p - 1)
  set β_int : ℝ := (p - 2) / (p - 1)
  have hγ_ext : 0 < (n : ℝ) + β_ext - 2 := by
    dsimp [β_ext]; field_simp [hp_sub1.ne']
    have hq_def : sobolevConjugate n p = (n : ℝ) * p / ((n : ℝ) - p) := sobolevConjugate_def n p
    have h1 : 2 < (n : ℝ) * p / ((n : ℝ) - p) := hq_def ▸ hq2
    have h2 := (lt_div_iff₀ (sub_pos.mpr hpn)).mp h1
    linarith
  have hγ_int : 0 < (n : ℝ) + β_int - 2 := by
    dsimp [β_int]; field_simp [hp_sub1.ne']
    have : 2 < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    nlinarith
  set K_ext : ℝ := C₁ ^ 2 * (2 / ((n : ℝ) + β_ext - 2)) ^ 2
  set K_int : ℝ := talentiNormConst n p ^ (sobolevConjugate n p - 2) *
    (2 / ((n : ℝ) + β_int - 2)) ^ 2 * (2 * C₁ + 2 * c_cut ^ 2 * 2 ^ β_int)
  set C_H : ℝ := max K_ext K_int + 1
  have hC_H_pos : 0 < C_H := by
    dsimp [C_H, K_ext, K_int]
    have := (talentiNormConst_pos hp1 hpn).le
    positivity
  have hV_grad_cont : Continuous (gradient (talentiProfile p) : E → E) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_talentiProfile hp1).continuous_fderiv one_ne_zero)
  have hV_cont : Continuous (fun y : E ↦ talentiProfile p y ^ (sobolevConjugate n p - 2)) :=
    (contDiff_talentiProfile hp1).continuous.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hq2).le
  have hint_grad (ψ : 𝓓((⊤ : Opens E), ℝ)) : Integrable (fun y : E ↦
      ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2) volume := by
    have hψ_c1 : ContDiff ℝ 1 (ψ : E → ℝ) := ψ.contDiff.of_le (by simp)
    have hψ_grad_cont : Continuous (gradient (ψ : E → ℝ)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hψ_c1.continuous_fderiv one_ne_zero)
    have hψ_grad_supp : HasCompactSupport (gradient (ψ : E → ℝ)) :=
      HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun y hy ↦ by
        by_contra hnot
        have heq : (ψ : E → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem ((isClosed_tsupport (ψ : E → ℝ)).isOpen_compl.mem_nhds hnot)
            fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
        exact hy (by simp [_root_.gradient, heq.fderiv_eq])
    have hsupp_sq : HasCompactSupport (fun y : E ↦
        ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact hψ_grad_supp fun y hy ↦ by
        by_contra hnot
        have h0 : gradient (ψ : E → ℝ) y = 0 := image_eq_zero_of_notMem_tsupport hnot
        exact hy (by simp [h0])
    exact Continuous.integrable_of_hasCompactSupport
      ((hV_grad_cont.norm.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp2)).mul
        (hψ_grad_cont.norm.pow 2))
      hsupp_sq
  refine ⟨C_H, hC_H_pos, fun R hR ψ ↦ ?_, fun r hr0 hr1 ψ ↦ ?_⟩
  · -- Exterior tail (`2 ≤ R`).
    have hR1 : 1 ≤ R := by linarith
    have hR0 : 0 < R := by linarith
    have hψ_c1 : ContDiff ℝ 1 (ψ : E → ℝ) := ψ.contDiff.of_le (by simp)
    have hψ_mem : MemLp (ψ : E → ℝ) (ENNReal.ofReal p) volume :=
      hψ_c1.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
    have hhardy := setLIntegral_compl_closedBall_rpow_sq_le hn1 hγ_ext hR0 hp0 hψ_c1 hψ_mem
    set S : Set E := (closedBall (0 : E) R)ᶜ
    have hS_meas : MeasurableSet S := isClosed_closedBall.measurableSet.compl
    have hint_mass : IntegrableOn (fun y : E ↦
        talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2) S volume :=
      (Continuous.integrable_of_hasCompactSupport
        (hV_cont.mul (ψ.contDiff.continuous.pow 2))
        (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun y hy ↦ by
          by_contra hnot
          exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))).integrableOn
    have hexp_diff : -((n : ℝ) - p) * (sobolevConjugate n p - 2) / (p - 1) =
        (β_ext - 2) + (-p / (p - 1)) := by
      dsimp [β_ext]
      have hq_eq : (n : ℝ) * p = sobolevConjugate n p * ((n : ℝ) - p) := by
        rw [sobolevConjugate_def, div_mul_cancel₀ _ (sub_pos.mpr hpn).ne']
      field_simp [hp_sub1.ne']
      linarith
    have hlhs_lint : ∫⁻ y in S, ENNReal.ofReal
        (talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2) ≤
        ENNReal.ofReal (C₁ * R ^ (-p / (p - 1))) *
          ∫⁻ y in S, ENNReal.ofReal (‖y‖ ^ (β_ext - 2) * (ψ y) ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y hy ↦ ?_)
      have hyR : R < ‖y‖ := by simpa [S, mem_closedBall_zero_iff] using hy
      have hy1 : 1 ≤ ‖y‖ := hR1.trans hyR.le
      have hy0 : 0 < ‖y‖ := zero_lt_one.trans_le hy1
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hV_le := hwb_V y hy1
      rw [hexp_diff, Real.rpow_add hy0] at hV_le
      have hrpow_R : ‖y‖ ^ (-p / (p - 1)) ≤ R ^ (-p / (p - 1)) :=
        Real.rpow_le_rpow_of_nonpos hR0 hyR.le
          (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      calc talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2
          ≤ (C₁ * (‖y‖ ^ (β_ext - 2) * ‖y‖ ^ (-p / (p - 1)))) * (ψ y) ^ 2 :=
            mul_le_mul_of_nonneg_right hV_le (sq_nonneg _)
        _ ≤ (C₁ * (‖y‖ ^ (β_ext - 2) * R ^ (-p / (p - 1)))) * (ψ y) ^ 2 := by gcongr
        _ = (C₁ * R ^ (-p / (p - 1))) * (‖y‖ ^ (β_ext - 2) * (ψ y) ^ 2) := by ring
    have hrhs_lint : ∫⁻ y in S, ENNReal.ofReal (‖y‖ ^ β_ext * ‖gradient (ψ : E → ℝ) y‖ ^ 2) ≤
        ENNReal.ofReal C₁ *
          ∫⁻ y : E, ENNReal.ofReal
            (‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2) := by
      calc ∫⁻ y in S, ENNReal.ofReal (‖y‖ ^ β_ext * ‖gradient (ψ : E → ℝ) y‖ ^ 2)
          ≤ ∫⁻ y in S, ENNReal.ofReal (C₁ *
              (‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2)) := by
            refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y hy ↦
              ENNReal.ofReal_le_ofReal ?_)
            have hyR : R < ‖y‖ := by simpa [S, mem_closedBall_zero_iff] using hy
            have hy1 : 1 ≤ ‖y‖ := hR1.trans hyR.le
            have h1 := (hwb_ext ‖y‖ hy1).1
            rw [← norm_gradient_talentiProfile hp1 hpn y] at h1
            calc ‖y‖ ^ β_ext * ‖gradient (ψ : E → ℝ) y‖ ^ 2
                ≤ (C₁ * ‖gradient (talentiProfile p) y‖ ^ (p - 2)) *
                    ‖gradient (ψ : E → ℝ) y‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
              _ = C₁ * (‖gradient (talentiProfile p) y‖ ^ (p - 2) *
                    ‖gradient (ψ : E → ℝ) y‖ ^ 2) := by ring
        _ = ENNReal.ofReal C₁ * ∫⁻ y in S,
              ENNReal.ofReal (‖gradient (talentiProfile p) y‖ ^ (p - 2) *
                ‖gradient (ψ : E → ℝ) y‖ ^ 2) := by
            simp_rw [ENNReal.ofReal_mul hC₁_pos.le]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal C₁ * ∫⁻ y : E,
              ENNReal.ofReal (‖gradient (talentiProfile p) y‖ ^ (p - 2) *
                ‖gradient (ψ : E → ℝ) y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
    have hcomb : ENNReal.ofReal (∫ y in S,
        talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2) ≤
        ENNReal.ofReal (K_ext * R ^ (-p / (p - 1)) *
          ∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_mass
        (ae_restrict_of_forall_mem hS_meas fun y _ ↦
          mul_nonneg (Real.rpow_nonneg (talentiProfile_nonneg hp1 hpn y) _) (sq_nonneg _))]
      have hrhs_eq : ENNReal.ofReal (K_ext * R ^ (-p / (p - 1)) *
          ∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2) =
          ENNReal.ofReal (C₁ * R ^ (-p / (p - 1))) *
            (ENNReal.ofReal (2 / ((n : ℝ) + β_ext - 2)) ^ (2 : ℝ) *
              (ENNReal.ofReal C₁ * ∫⁻ y : E, ENNReal.ofReal
                (‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_grad ψ) (ae_of_all _ fun y ↦ by positivity),
          ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity) 2,
          ← ENNReal.ofReal_mul hC₁_pos.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [K_ext]; ring
      rw [hrhs_eq]
      exact hlhs_lint.trans (mul_le_mul_of_nonneg_left
        (hhardy.trans (mul_le_mul_of_nonneg_left hrhs_lint zero_le)) zero_le)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg hS_meas fun y _ ↦
      mul_nonneg (Real.rpow_nonneg (talentiProfile_nonneg hp1 hpn y) _) (sq_nonneg _)),
      ENNReal.toReal_ofReal (by
        have : 0 ≤ ∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) *
          ‖gradient (ψ : E → ℝ) y‖ ^ 2 := integral_nonneg fun y ↦ by positivity
        positivity)] at hreal
    refine hreal.trans ?_
    have hK_le : K_ext ≤ C_H := le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
    have hint_nn : 0 ≤ ∫ y : E,
        ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2 :=
      integral_nonneg fun y ↦ by positivity
    gcongr
  · -- Interior tail (`0 < r ≤ 1`), using a fixed cutoff `χ = 1` on `B̄(0,1)` with `supp ⊆ B(0,2)`.
    obtain ⟨χ, hχ_smooth, hχ_range, hχ_one, hχ_supp, hχ_grad, -⟩ :=
      hcut (0 : E) zero_le_one one_lt_two
    let u_cut : E → ℝ := fun y ↦ χ y * ψ y
    have hu_c1 : ContDiff ℝ 1 u_cut := (hχ_smooth.of_le (by simp)).mul (ψ.contDiff.of_le (by simp))
    have hu_supp : HasCompactSupport u_cut := ψ.hasCompactSupport.mul_left
    have hhardy := lintegral_rpow_sq_le_of_compactSupport hn1 hγ_int hu_c1 hu_supp
    have hV_le_max : ∀ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) ≤
        talentiNormConst n p ^ (sobolevConjugate n p - 2) := fun y ↦ by
      rw [talentiProfile_def, Real.mul_rpow (talentiNormConst_pos hp1 hpn).le
        (talentiRaw_pos n p (norm_nonneg y)).le]
      calc talentiNormConst n p ^ (sobolevConjugate n p - 2) *
              talentiRaw n p ‖y‖ ^ (sobolevConjugate n p - 2)
          ≤ talentiNormConst n p ^ (sobolevConjugate n p - 2) * 1 :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_one (talentiRaw_pos n p (norm_nonneg y)).le
              (talentiRaw_le_one hp0 hpn.le (norm_nonneg y)) (sub_pos.mpr hq2).le)
              (Real.rpow_nonneg (talentiNormConst_pos hp1 hpn).le _)
        _ = _ := mul_one _
    have hexp_int : β_int - 2 = -(p / (p - 1)) := by
      dsimp [β_int]; field_simp [hp_sub1.ne']; ring
    have hint_ball : IntegrableOn (fun y : E ↦
        talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2) (ball (0 : E) r) volume :=
      (Continuous.integrable_of_hasCompactSupport
        (hV_cont.mul (ψ.contDiff.continuous.pow 2))
        (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun y hy ↦ by
          by_contra hnot
          exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))).integrableOn
    have hlhs_lint : ∫⁻ y in ball (0 : E) r, ENNReal.ofReal
        (talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2) ≤
        ENNReal.ofReal (talentiNormConst n p ^ (sobolevConjugate n p - 2) * r ^ (p / (p - 1))) *
          ∫⁻ y : E, ENNReal.ofReal (‖y‖ ^ (β_int - 2) * (u_cut y) ^ 2) := by
      calc ∫⁻ y in ball (0 : E) r, ENNReal.ofReal
              (talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2)
          ≤ ∫⁻ y in ball (0 : E) r, ENNReal.ofReal
              ((talentiNormConst n p ^ (sobolevConjugate n p - 2) * r ^ (p / (p - 1))) *
                 (‖y‖ ^ (β_int - 2) * (u_cut y) ^ 2)) := by
            refine setLIntegral_mono_ae ?_ ?_
            · exact ((measurable_const.mul ((continuous_norm.measurable.pow_const _).mul
                (hu_c1.continuous.pow 2).measurable)).ennreal_ofReal).aemeasurable
            · have hae0 : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
              filter_upwards [hae0] with y hy_ne hy
              refine ENNReal.ofReal_le_ofReal ?_
              have hyr : ‖y‖ ≤ r := (mem_ball_zero_iff.mp hy).le
              have hy_mem : y ∈ closedBall (0 : E) 1 :=
                mem_closedBall_zero_iff.mpr (hyr.trans hr1)
              have hu_eq : u_cut y = ψ y := by
                dsimp [u_cut]; rw [hχ_one hy_mem, Pi.one_apply, one_mul]
              rw [hu_eq]
              have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
              have h1_le : 1 ≤ r ^ (p / (p - 1)) * ‖y‖ ^ (β_int - 2) := by
                have hpow_le : ‖y‖ ^ (p / (p - 1)) ≤ r ^ (p / (p - 1)) :=
                  Real.rpow_le_rpow hy_pos.le hyr (div_pos hp0 hp_sub1).le
                have hinv : ‖y‖ ^ (p / (p - 1)) * ‖y‖ ^ (β_int - 2) = 1 := by
                  rw [← Real.rpow_add hy_pos, hexp_int, add_neg_cancel, Real.rpow_zero]
                calc (1 : ℝ) = ‖y‖ ^ (p / (p - 1)) * ‖y‖ ^ (β_int - 2) := hinv.symm
                  _ ≤ r ^ (p / (p - 1)) * ‖y‖ ^ (β_int - 2) :=
                      mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hy_pos.le _)
              calc talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2
                  ≤ talentiNormConst n p ^ (sobolevConjugate n p - 2) *
                      ((r ^ (p / (p - 1)) * ‖y‖ ^ (β_int - 2)) * (ψ y) ^ 2) := by
                    refine mul_le_mul (hV_le_max y) ?_ (sq_nonneg _)
                      (Real.rpow_nonneg (talentiNormConst_pos hp1 hpn).le _)
                    exact le_mul_of_one_le_left (sq_nonneg _) h1_le
                _ = (talentiNormConst n p ^ (sobolevConjugate n p - 2) * r ^ (p / (p - 1))) *
                      (‖y‖ ^ (β_int - 2) * (ψ y) ^ 2) := by ring
        _ = ENNReal.ofReal (talentiNormConst n p ^ (sobolevConjugate n p - 2) * r ^ (p / (p - 1))) *
              ∫⁻ y in ball (0 : E) r, ENNReal.ofReal (‖y‖ ^ (β_int - 2) * (u_cut y) ^ 2) := by
            have hnn : 0 ≤ talentiNormConst n p ^ (sobolevConjugate n p - 2) * r ^ (p / (p - 1)) :=
              mul_nonneg (Real.rpow_nonneg (talentiNormConst_pos hp1 hpn).le _)
                (Real.rpow_nonneg hr0.le _)
            simp_rw [ENNReal.ofReal_mul hnn]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (talentiNormConst n p ^ (sobolevConjugate n p - 2) * r ^ (p / (p - 1))) *
              ∫⁻ y : E, ENNReal.ofReal (‖y‖ ^ (β_int - 2) * (u_cut y) ^ 2) :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
    have hgrad_ucut (y : E) :
        gradient u_cut y = χ y • gradient (ψ : E → ℝ) y + (ψ : E → ℝ) y • gradient χ y := by
      have hd1 : DifferentiableAt ℝ χ y := (hχ_smooth.differentiable (by simp)) y
      have hd2 : DifferentiableAt ℝ (ψ : E → ℝ) y := ψ.contDiff.differentiable (by simp) y
      apply (InnerProductSpace.toDual ℝ E).injective
      rw [toDual_gradient, fderiv_fun_mul hd1 hd2, map_add, map_smul, map_smul, toDual_gradient,
        toDual_gradient]
    have hgrad_χ_zero_ball : ∀ y ∈ ball (0 : E) 1, gradient χ y = 0 := fun y hy ↦ by
      have h1 : χ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦
          by simpa using hχ_one (ball_subset_closedBall hz)
      simp [_root_.gradient, h1.fderiv_eq]
    have hgrad_χ_zero_out : ∀ y ∉ closedBall (0 : E) 2, gradient χ y = 0 := fun y hy ↦ by
      have h0 : χ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy) fun z hz ↦
          image_eq_zero_of_notMem_tsupport fun hts ↦ hz (hχ_supp hts)
      simp [_root_.gradient, h0.fderiv_eq]
    set A : Set E := closedBall (0 : E) 2 \ ball (0 : E) 1
    have hA_meas : MeasurableSet A := isClosed_closedBall.measurableSet.diff measurableSet_ball
    have hC1_ge1 : 1 ≤ C₁ := by
      have h1 := (hwb_ext 1 le_rfl).1
      have h2 := (hwb_ext 1 le_rfl).2
      rw [Real.one_rpow] at h1 h2
      nlinarith [Real.rpow_nonneg (abs_nonneg (talentiRadialDeriv n p 1)) (p - 2)]
    have hpt_grad (y : E) :
        ENNReal.ofReal (‖y‖ ^ β_int * ‖gradient u_cut y‖ ^ 2) ≤
          ENNReal.ofReal (2 * C₁ * (‖gradient (talentiProfile p) y‖ ^ (p - 2) *
            ‖gradient (ψ : E → ℝ) y‖ ^ 2)) +
          A.indicator (fun y ↦ ENNReal.ofReal (2 * c_cut ^ 2 * 2 ^ β_int * (ψ y) ^ 2)) y := by
      have hχ_mem := hχ_range (mem_range_self y)
      by_cases hy2 : ‖y‖ ≤ 2
      · have hsq_le : ‖gradient u_cut y‖ ^ 2 ≤
            2 * ‖gradient (ψ : E → ℝ) y‖ ^ 2 + 2 * ‖(ψ : E → ℝ) y • gradient χ y‖ ^ 2 := by
          rw [hgrad_ucut y]
          have htri : ‖χ y • gradient (ψ : E → ℝ) y + (ψ : E → ℝ) y • gradient χ y‖ ≤
              ‖gradient (ψ : E → ℝ) y‖ + ‖(ψ : E → ℝ) y • gradient χ y‖ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
            rw [norm_smul, Real.norm_of_nonneg hχ_mem.1]
            exact mul_le_of_le_one_left (norm_nonneg _) hχ_mem.2
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖gradient (ψ : E → ℝ) y‖ - ‖(ψ : E → ℝ) y • gradient χ y‖)]
        have hterm1 : ‖y‖ ^ β_int * (2 * ‖gradient (ψ : E → ℝ) y‖ ^ 2) ≤
            2 * C₁ * (‖gradient (talentiProfile p) y‖ ^ (p - 2) *
              ‖gradient (ψ : E → ℝ) y‖ ^ 2) := by
          rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
          · have hβ_nn : 0 ≤ β_int := div_nonneg (sub_nonneg.mpr hp2) hp_sub1.le
            rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ_pos
            · have hp_eq2 : p = 2 := by
                dsimp [β_int] at hβ0
                have := (div_eq_zero_iff.mp hβ0.symm).resolve_right hp_sub1.ne'
                linarith
              subst hp_eq2
              have hβz : β_int = 0 := by dsimp [β_int]; ring
              rw [hβz, sub_self, Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]
              linarith [mul_le_mul_of_nonneg_right hC1_ge1 (sq_nonneg ‖gradient (ψ : E → ℝ) y‖)]
            · rw [← hy0, Real.zero_rpow hβ_pos.ne', zero_mul]
              positivity
          · have hb := (hwb_int ‖y‖ hy_pos hy2).1
            rw [← norm_gradient_talentiProfile hp1 hpn y] at hb
            calc ‖y‖ ^ β_int * (2 * ‖gradient (ψ : E → ℝ) y‖ ^ 2)
                ≤ (C₁ * ‖gradient (talentiProfile p) y‖ ^ (p - 2)) *
                    (2 * ‖gradient (ψ : E → ℝ) y‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right hb (by positivity)
              _ = 2 * C₁ * (‖gradient (talentiProfile p) y‖ ^ (p - 2) *
                    ‖gradient (ψ : E → ℝ) y‖ ^ 2) := by ring
        have hterm2 : ENNReal.ofReal (‖y‖ ^ β_int * (2 * ‖(ψ : E → ℝ) y • gradient χ y‖ ^ 2)) ≤
            A.indicator (fun y ↦ ENNReal.ofReal (2 * c_cut ^ 2 * 2 ^ β_int * (ψ y) ^ 2)) y := by
          by_cases hy_ball : y ∈ ball (0 : E) 1
          · rw [hgrad_χ_zero_ball y hy_ball, smul_zero, norm_zero, sq, mul_zero, mul_zero,
              mul_zero, ENNReal.ofReal_zero]
            exact zero_le
          · have hyA : y ∈ A := ⟨mem_closedBall_zero_iff.mpr hy2, hy_ball⟩
            rw [indicator_of_mem hyA]
            refine ENNReal.ofReal_le_ofReal ?_
            have hβ_nn : 0 ≤ β_int := div_nonneg (sub_nonneg.mpr hp2) hp_sub1.le
            have hy_rpow : ‖y‖ ^ β_int ≤ 2 ^ β_int :=
              Real.rpow_le_rpow (norm_nonneg y) hy2 hβ_nn
            have hgrad_le : ‖gradient χ y‖ ≤ c_cut := by
              have h1 := hχ_grad y
              rwa [show (2 : ℝ) - 1 = 1 by ring, div_one] at h1
            have hnorm_sm : ‖(ψ : E → ℝ) y • gradient χ y‖ ^ 2 ≤ c_cut ^ 2 * (ψ y) ^ 2 := by
              rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2)
                (sq_nonneg _)
            calc ‖y‖ ^ β_int * (2 * ‖(ψ : E → ℝ) y • gradient χ y‖ ^ 2)
                ≤ 2 ^ β_int * (2 * (c_cut ^ 2 * (ψ y) ^ 2)) :=
                  mul_le_mul hy_rpow (mul_le_mul_of_nonneg_left hnorm_sm zero_le_two)
                    (by positivity) (by positivity)
              _ = 2 * c_cut ^ 2 * 2 ^ β_int * (ψ y) ^ 2 := by ring
        calc ENNReal.ofReal (‖y‖ ^ β_int * ‖gradient u_cut y‖ ^ 2)
            ≤ ENNReal.ofReal (‖y‖ ^ β_int * (2 * ‖gradient (ψ : E → ℝ) y‖ ^ 2) +
                ‖y‖ ^ β_int * (2 * ‖(ψ : E → ℝ) y • gradient χ y‖ ^ 2)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg (norm_nonneg y) _)
          _ ≤ ENNReal.ofReal (‖y‖ ^ β_int * (2 * ‖gradient (ψ : E → ℝ) y‖ ^ 2)) +
                ENNReal.ofReal (‖y‖ ^ β_int * (2 * ‖(ψ : E → ℝ) y • gradient χ y‖ ^ 2)) :=
              ENNReal.ofReal_add_le
          _ ≤ _ := add_le_add (ENNReal.ofReal_le_ofReal hterm1) hterm2
      · have hy_out : y ∉ closedBall (0 : E) 2 := by
          simpa [mem_closedBall_zero_iff] using hy2
        have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hy_out (hχ_supp hts)
        have hg0 : gradient χ y = 0 := hgrad_χ_zero_out y hy_out
        have hgu0 : gradient u_cut y = 0 := by
          rw [hgrad_ucut y, hχ0, hg0, zero_smul, smul_zero, add_zero]
        rw [hgu0, norm_zero, sq, mul_zero, mul_zero, ENNReal.ofReal_zero]
        exact zero_le
    have hint_A : IntegrableOn (fun y : E ↦
        2 * c_cut ^ 2 * 2 ^ β_int * (ψ y) ^ 2) A volume :=
      (Continuous.integrable_of_hasCompactSupport
        (continuous_const.mul (ψ.contDiff.continuous.pow 2))
        (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun y hy ↦ by
          by_contra hnot
          exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))).integrableOn
    have hi1 : 0 ≤ ∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) *
        ‖gradient (ψ : E → ℝ) y‖ ^ 2 := integral_nonneg fun y ↦ by positivity
    have hi2 : 0 ≤ ∫ y in A, (ψ y) ^ 2 := setIntegral_nonneg hA_meas fun _ _ ↦ sq_nonneg _
    have hgrad_lint : ∫⁻ y : E, ENNReal.ofReal (‖y‖ ^ β_int * ‖gradient u_cut y‖ ^ 2) ≤
        ENNReal.ofReal ((2 * C₁ + 2 * c_cut ^ 2 * 2 ^ β_int) *
          ((∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) *
            ‖gradient (ψ : E → ℝ) y‖ ^ 2) + ∫ y in A, (ψ y) ^ 2)) := by
      have hsum_lint : ∫⁻ y : E, ENNReal.ofReal (‖y‖ ^ β_int * ‖gradient u_cut y‖ ^ 2) ≤
          (∫⁻ y : E, ENNReal.ofReal (2 * C₁ * (‖gradient (talentiProfile p) y‖ ^ (p - 2) *
            ‖gradient (ψ : E → ℝ) y‖ ^ 2))) +
          ∫⁻ y in A, ENNReal.ofReal (2 * c_cut ^ 2 * 2 ^ β_int * (ψ y) ^ 2) := by
        rw [← lintegral_indicator hA_meas]
        refine (lintegral_mono hpt_grad).trans_eq ?_
        exact lintegral_add_right _ (Measurable.indicator (by fun_prop) hA_meas)
      have h1_eq : ∫⁻ y : E, ENNReal.ofReal (2 * C₁ * (‖gradient (talentiProfile p) y‖ ^ (p - 2) *
            ‖gradient (ψ : E → ℝ) y‖ ^ 2)) =
          ENNReal.ofReal (2 * C₁ * ∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) *
            ‖gradient (ψ : E → ℝ) y‖ ^ 2) := by
        rw [← integral_const_mul]
        exact (ofReal_integral_eq_lintegral_ofReal ((hint_grad ψ).const_mul _)
          (ae_of_all _ fun y ↦ by positivity)).symm
      have h2_eq : ∫⁻ y in A, ENNReal.ofReal (2 * c_cut ^ 2 * 2 ^ β_int * (ψ y) ^ 2) =
          ENNReal.ofReal (2 * c_cut ^ 2 * 2 ^ β_int * ∫ y in A, (ψ y) ^ 2) := by
        rw [← integral_const_mul]
        rw [← ofReal_integral_eq_lintegral_ofReal hint_A
          (ae_restrict_of_forall_mem hA_meas fun y _ ↦ by positivity)]
      rw [h1_eq, h2_eq, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum_lint
      refine hsum_lint.trans (ENNReal.ofReal_le_ofReal ?_)
      have hK1 : 2 * C₁ ≤ 2 * C₁ + 2 * c_cut ^ 2 * 2 ^ β_int :=
        le_add_of_nonneg_right (by positivity)
      have hK2 : 2 * c_cut ^ 2 * 2 ^ β_int ≤ 2 * C₁ + 2 * c_cut ^ 2 * 2 ^ β_int :=
        le_add_of_nonneg_left (by positivity)
      nlinarith
    have hV_nn : 0 ≤ talentiNormConst n p ^ (sobolevConjugate n p - 2) :=
      Real.rpow_nonneg (talentiNormConst_pos hp1 hpn).le _
    have hK_int_nn : 0 ≤ K_int := by dsimp [K_int]; positivity
    have hcomb : ENNReal.ofReal (∫ y in ball (0 : E) r,
        talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2) ≤
        ENNReal.ofReal (K_int * r ^ (p / (p - 1)) *
          ((∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2) +
            ∫ y in A, (ψ y) ^ 2)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_ball
        (ae_restrict_of_forall_mem measurableSet_ball fun y _ ↦
          mul_nonneg (Real.rpow_nonneg (talentiProfile_nonneg hp1 hpn y) _) (sq_nonneg _))]
      have hrhs_eq : ENNReal.ofReal (K_int * r ^ (p / (p - 1)) *
          ((∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2) +
            ∫ y in A, (ψ y) ^ 2)) =
          ENNReal.ofReal (talentiNormConst n p ^ (sobolevConjugate n p - 2) * r ^ (p / (p - 1))) *
            (ENNReal.ofReal (2 / ((n : ℝ) + β_int - 2)) ^ (2 : ℝ) *
              ENNReal.ofReal ((2 * C₁ + 2 * c_cut ^ 2 * 2 ^ β_int) *
                ((∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) *
                  ‖gradient (ψ : E → ℝ) y‖ ^ 2) + ∫ y in A, (ψ y) ^ 2))) := by
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity) 2,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [K_int]; ring
      rw [hrhs_eq]
      exact hlhs_lint.trans (mul_le_mul_of_nonneg_left
        (hhardy.trans (mul_le_mul_of_nonneg_left hgrad_lint zero_le)) zero_le)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_ball fun y _ ↦
      mul_nonneg (Real.rpow_nonneg (talentiProfile_nonneg hp1 hpn y) _) (sq_nonneg _)),
      ENNReal.toReal_ofReal (by positivity)] at hreal
    refine hreal.trans ?_
    have hK_le : K_int ≤ C_H := le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)
    gcongr

end WeightedTails

/-! ### 2. Weighted Hilbert jet space, embedding, and tail bounds (`2 ≤ p < n`) -/

section WeightedJetSpace

/-- Weighted `L²` mass density `S_{n,p}^{-p} V^{p*-2}`. -/
def talentiMassWeight (n : ℕ) (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sharpSobolevConst n p ^ (-p) * talentiProfile p y ^ (sobolevConjugate n p - 2)

/-- Weighted `L²` stiffness density `‖∇V‖^{p-2}`. -/
def talentiStiffWeight {n : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖gradient (talentiProfile p) y‖ ^ (p - 2)

/-- Weighted mass measure `S_{n,p}^{-p} V^{p*-2} dx`. -/
@[expose] def talentiMassMeasure (n : ℕ) (p : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity fun y ↦
    ENNReal.ofReal (talentiMassWeight n p y)

/-- Weighted stiffness measure `‖∇V‖^{p-2} dx`. -/
@[expose] def talentiStiffMeasure (n : ℕ) (p : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity fun y ↦
    ENNReal.ofReal (talentiStiffWeight p y)

/-- Weighted `L²` Hilbert jet space `L²(talentiMassMeasure n p) ×₂ L²(talentiStiffMeasure n p)`. -/
abbrev TalentiWeightedJet (n : ℕ) (p : ℝ) :=
  WithLp 2 (Lp ℝ 2 (talentiMassMeasure n p) ×
    Lp (EuclideanSpace ℝ (Fin n)) 2 (talentiStiffMeasure n p))

/-- First projection from `TalentiWeightedJet n p` to `L²(talentiMassMeasure n p)`. -/
@[expose] def talentiJetFst (n : ℕ) (p : ℝ) :
    TalentiWeightedJet n p →L[ℝ] Lp ℝ 2 (talentiMassMeasure n p) :=
  WithLp.fstL 2 ℝ (Lp ℝ 2 (talentiMassMeasure n p))
    (Lp (EuclideanSpace ℝ (Fin n)) 2 (talentiStiffMeasure n p))

/-- Second projection from `TalentiWeightedJet n p` to `L²(talentiStiffMeasure n p)`. -/
@[expose] def talentiJetSnd (n : ℕ) (p : ℝ) :
    TalentiWeightedJet n p →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 2 (talentiStiffMeasure n p) :=
  WithLp.sndL 2 ℝ (Lp ℝ 2 (talentiMassMeasure n p))
    (Lp (EuclideanSpace ℝ (Fin n)) 2 (talentiStiffMeasure n p))

@[simp]
theorem talentiMassWeight_apply (n : ℕ) (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    talentiMassWeight n p y =
      sharpSobolevConst n p ^ (-p) * talentiProfile p y ^ (sobolevConjugate n p - 2) := by rfl

@[simp]
theorem talentiStiffWeight_apply {n : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    talentiStiffWeight p y = ‖gradient (talentiProfile p) y‖ ^ (p - 2) := by rfl

theorem talentiMassMeasure_def (n : ℕ) (p : ℝ) :
    talentiMassMeasure n p =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity fun y ↦
        ENNReal.ofReal (talentiMassWeight n p y) := by rfl

theorem talentiStiffMeasure_def (n : ℕ) (p : ℝ) :
    talentiStiffMeasure n p =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity fun y ↦
        ENNReal.ofReal (talentiStiffWeight p y) := by rfl

@[simp]
theorem talentiJetFst_apply {n : ℕ} {p : ℝ} (J : TalentiWeightedJet n p) :
    talentiJetFst n p J = WithLp.fst J := rfl

@[simp]
theorem talentiJetSnd_apply {n : ℕ} {p : ℝ} (J : TalentiWeightedJet n p) :
    talentiJetSnd n p J = WithLp.snd J := rfl

theorem continuous_talentiMassWeight {n : ℕ} {p : ℝ} (hp : 1 < p)
    (hps2 : 2 < sobolevConjugate n p) :
    Continuous (talentiMassWeight n p) :=
  continuous_const.mul ((contDiff_talentiProfile hp).continuous.rpow_const
    fun _ ↦ Or.inr (sub_pos.mpr hps2).le)

theorem talentiMassWeight_pos {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (y : EuclideanSpace ℝ (Fin n)) : 0 < talentiMassWeight n p y :=
  mul_pos (Real.rpow_pos_of_pos (sharpSobolevConst_pos hp hpn) _)
    (Real.rpow_pos_of_pos (talentiProfile_pos hp hpn y) _)

theorem talentiMassWeight_le_zero {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (hps2 : 2 < sobolevConjugate n p) (y : EuclideanSpace ℝ (Fin n)) :
    talentiMassWeight n p y ≤ talentiMassWeight n p 0 := by
  dsimp only [talentiMassWeight]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (talentiProfile_nonneg hp hpn y) ?_
    (sub_pos.mpr hps2).le) (Real.rpow_nonneg (sharpSobolevConst_pos hp hpn).le _)
  rw [talentiProfile_def, talentiProfile_zero hp, mul_comm]
  exact mul_le_of_le_one_left (talentiNormConst_pos hp hpn).le
    (talentiRaw_le_one (zero_lt_one.trans hp) hpn.le (norm_nonneg y))

theorem continuous_talentiStiffWeight {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) :
    Continuous (talentiStiffWeight (n := n) p) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    ((contDiff_talentiProfile (by linarith)).continuous_fderiv one_ne_zero)).norm.rpow_const
    fun _ ↦ Or.inr (sub_nonneg.mpr hp2)

theorem talentiStiffWeight_ae_pos {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, 0 < talentiStiffWeight p y := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := by linarith
  obtain ⟨-, -, hn3⟩ := superquadratic_exp_props hp2 hpn
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hae0 : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  refine hae0.mono fun y hy ↦ ?_
  dsimp [talentiStiffWeight]
  rw [norm_gradient_talentiProfile hp1 hpn y]
  exact Real.rpow_pos_of_pos
    (abs_pos.mpr (talentiRadialDeriv_neg hp1 hpn (norm_pos_iff.mpr hy)).ne) _

theorem exists_talentiStiffWeight_min_annulus {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n)
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ s_min > 0, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 r,
      s_min ≤ talentiStiffWeight p y := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := by linarith
  let K : Set E := closedBall (0 : E) R \ ball 0 r
  have hK_cpt : IsCompact K := (isCompact_closedBall (0 : E) R).diff isOpen_ball
  by_cases hK_ne : K.Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := hK_cpt.exists_isMinOn hK_ne
      (continuous_talentiStiffWeight hp2).continuousOn
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by
      have hnot := hy₀.2; rw [h0, mem_ball_zero_iff, norm_zero] at hnot; exact hnot hr
    have hs_pos : 0 < talentiStiffWeight p y₀ := by
      dsimp [talentiStiffWeight]; rw [norm_gradient_talentiProfile hp1 hpn y₀]
      exact Real.rpow_pos_of_pos
        (abs_pos.mpr (talentiRadialDeriv_neg hp1 hpn (norm_pos_iff.mpr hy₀_ne)).ne) _
    exact ⟨talentiStiffWeight p y₀, hs_pos, fun y hy ↦ hmin hy⟩
  · exact ⟨1, one_pos, fun y hy ↦ absurd ⟨y, hy⟩ hK_ne⟩

theorem volume_ac_talentiMassMeasure {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (hps2 : 2 < sobolevConjugate n p) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪ talentiMassMeasure n p :=
  absolutelyContinuous_withDensity_ofReal
    (continuous_talentiMassWeight hp hps2).measurable.aemeasurable
    (ae_of_all _ (talentiMassWeight_pos hp hpn))

theorem volume_ac_talentiStiffMeasure {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪ talentiStiffMeasure n p :=
  absolutelyContinuous_withDensity_ofReal
    (continuous_talentiStiffWeight hp2).measurable.aemeasurable
    (talentiStiffWeight_ae_pos hp2 hpn)

theorem setIntegral_withDensity_le_inv_mul_norm_sq {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] {w : E → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ y, 0 ≤ w y)
    (hvol_ac :
      (volume : Measure E) ≪ (volume : Measure E).withDensity fun y ↦ ENNReal.ofReal (w y))
    {S : Set E} (hS : MeasurableSet S) {w_min : ℝ} (hw_pos : 0 < w_min)
    (hw_le : ∀ y ∈ S, w_min ≤ w y)
    (h : Lp F 2 ((volume : Measure E).withDensity fun y ↦ ENNReal.ofReal (w y))) :
    ∫ y in S, ‖h y‖ ^ 2 ∂volume ≤ w_min⁻¹ * ‖h‖ ^ 2 := by
  let μ := (volume : Measure E).withDensity fun y ↦ ENNReal.ofReal (w y)
  have hsq_m : Integrable (fun y : E ↦ ‖h y‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)
  have hsq_v : Integrable (fun y : E ↦ w y * ‖h y‖ ^ 2) volume := by
    rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq_m
    exact hsq_m.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul])
  have hnorm_v : ‖h‖ ^ 2 = ∫ y : E, w y * ‖h y‖ ^ 2 ∂volume := by
    rw [← Lp.integral_norm_sq_eq_norm_sq h, integral_withDensity_eq_integral_toReal_smul₀
      hw_meas.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul])
  have hsub_v : IntegrableOn (fun y : E ↦ ‖h y‖ ^ 2) S volume :=
    ((hsq_v.const_mul w_min⁻¹).integrableOn).mono'
      (((Lp.aestronglyMeasurable h).mono_ac hvol_ac).norm.pow 2).restrict
      (ae_restrict_of_forall_mem hS fun y hy ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc ‖h y‖ ^ 2 = (w_min⁻¹ * w_min) * ‖h y‖ ^ 2 := by
              rw [inv_mul_cancel₀ hw_pos.ne', one_mul]
          _ ≤ (w_min⁻¹ * w y) * ‖h y‖ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hw_le y hy) (inv_nonneg.mpr hw_pos.le)) (sq_nonneg _)
          _ = w_min⁻¹ * (w y * ‖h y‖ ^ 2) := by ring)
  have h1 : w_min * ∫ y in S, ‖h y‖ ^ 2 ∂volume ≤ ∫ y in S, w y * ‖h y‖ ^ 2 ∂volume := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hsub_v.const_mul w_min) hsq_v.integrableOn hS
      fun y hy ↦ mul_le_mul_of_nonneg_right (hw_le y hy) (sq_nonneg _)
  have h2 : ∫ y in S, w y * ‖h y‖ ^ 2 ∂volume ≤ ‖h‖ ^ 2 := by
    rw [hnorm_v]
    exact setIntegral_le_integral hsq_v (ae_of_all _ fun y ↦ mul_nonneg (hw_nn y) (sq_nonneg _))
  exact (le_inv_mul_iff₀ hw_pos).mpr (h1.trans h2)

/-- Weighted `L²` membership and norm identity from weighted Lebesgue square-integrability. -/
private lemma memLp_two_withDensity_ofReal {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} {w : E → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ y, 0 ≤ w y)
    {f : E → F} (hf_meas : AEStronglyMeasurable f μ)
    (hint : Integrable (fun y ↦ w y * ‖f y‖ ^ 2) μ) :
    MemLp f 2 (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) ∧
      (∀ hm : MemLp f 2 (μ.withDensity fun y ↦ ENNReal.ofReal (w y)),
        ‖hm.toLp f‖ ^ 2 = ∫ y, w y * ‖f y‖ ^ 2 ∂μ) := by
  have hν_ac : (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) ≪ μ :=
    withDensity_absolutelyContinuous μ _
  have hm : MemLp f 2 (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) := by
    refine (memLp_two_iff_integrable_sq_norm (hf_meas.mono_ac hν_ac)).mpr ?_
    rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint.congr (ae_of_all _ fun y ↦ ?_)
    simp [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul]
  refine ⟨hm, fun hm' ↦ ?_⟩
  rw [← Lp.integral_norm_sq_eq_norm_sq (hm'.toLp f)]
  have hcongr1 : ∫ y, ‖(hm'.toLp f) y‖ ^ 2 ∂(μ.withDensity fun y ↦ ENNReal.ofReal (w y)) =
      ∫ y, ‖f y‖ ^ 2 ∂(μ.withDensity fun y ↦ ENNReal.ofReal (w y)) :=
    integral_congr_ae (hm'.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [hcongr1, integral_withDensity_eq_integral_toReal_smul₀
    hw_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ (ENNReal.ofReal_lt_top : ENNReal.ofReal _ < ⊤))]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    simp [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul])

/-- Continuous linear embedding of `L^{p*}(ℝⁿ)` into `Lp ℝ 2 (talentiMassMeasure n p)`
(`2 ≤ p < n`), with `‖emb f‖ ^ 2 = talentiLinMass n p f`. -/
private lemma exists_lpToMassCLM {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p))] :
    let E := EuclideanSpace ℝ (Fin n)
    let q := sobolevConjugate n p
    ∃ (M_emb : Lp ℝ (ENNReal.ofReal q) (volume : Measure E) →L[ℝ]
        Lp ℝ 2 (talentiMassMeasure n p)),
      (∀ f, (M_emb f : E → ℝ) =ᵐ[volume] (f : E → ℝ)) ∧
      (∀ f, ‖M_emb f‖ ^ 2 = talentiLinMass n p f) := by
  intro E q
  have hp1 : 1 < p := by linarith
  obtain ⟨-, hq2, -⟩ := superquadratic_exp_props hp2 hpn
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq2_sub : 0 < q - 2 := sub_pos.mpr hq2
  have hr_pos : 0 < q / (q - 2) := div_pos hq0 hq2_sub
  have hs_pos : 0 < q / 2 := div_pos hq0 two_pos
  have hr_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / (q - 2))) :=
    ⟨ENNReal.one_le_ofReal.mpr ((le_div_iff₀ hq2_sub).mpr (by linarith))⟩
  have hs_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / 2)) :=
    ⟨ENNReal.one_le_ofReal.mpr ((le_div_iff₀ two_pos).mpr (by linarith))⟩
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal q)
      (ENNReal.ofReal (q / 2)) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hs_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp [hq0.ne']; ring⟩
  have hV_mem : MemLp (talentiMassWeight n p) (ENNReal.ofReal (q / (q - 2))) volume := by
    have hV0 : MemLp (fun y : E ↦ talentiProfile p y ^ (q - 2))
        (ENNReal.ofReal (q / (q - 2))) volume := by
      have hm0 : AEStronglyMeasurable (fun y : E ↦ talentiProfile p y ^ (q - 2)) volume :=
        ((contDiff_talentiProfile hp1).continuous.rpow_const
          fun _ ↦ Or.inr hq2_sub.le).aestronglyMeasurable
      rw [← integrable_norm_rpow_iff hm0
        (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hr_pos.le]
      refine (integrable_talentiProfile_rpow_sobolevConjugate hp1 hpn).congr
        (ae_of_all _ fun y ↦ ?_)
      have hV_nn := talentiProfile_nonneg hp1 hpn y
      dsimp only [q]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hV_nn _), ← Real.rpow_mul hV_nn,
        mul_div_cancel₀ _ hq2_sub.ne']
    exact hV0.const_mul (sharpSobolevConst n p ^ (-p))
  have hint_bound (f : Lp ℝ (ENNReal.ofReal q) volume) :
      Integrable (fun y : E ↦ talentiMassWeight n p y * ‖f y‖ ^ 2) volume ∧
        ∫ y : E, talentiMassWeight n p y * ‖f y‖ ^ 2 ≤
          (eLpNorm (talentiMassWeight n p) (ENNReal.ofReal (q / (q - 2))) volume).toReal *
            ‖f‖ ^ 2 := by
    let B := ContinuousLinearMap.mul ℝ ℝ
    let H : Lp ℝ (ENNReal.ofReal (q / 2)) volume := B.holder (ENNReal.ofReal (q / 2)) f f
    have hH_ae : (H : E → ℝ) =ᵐ[volume] fun y ↦ f y ^ 2 := by
      filter_upwards [B.coeFn_holder (r := ENNReal.ofReal (q / 2)) f f] with y hy
      rw [hy, ContinuousLinearMap.mul_apply', sq]
    have hH_norm : ‖H‖ ≤ ‖f‖ ^ 2 := by
      have h1 := B.norm_holder_apply_apply_le (r := ENNReal.ofReal (q / 2)) f f
      have hB1 : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
      calc ‖H‖ ≤ ‖B‖ * ‖f‖ * ‖f‖ := h1
        _ ≤ 1 * ‖f‖ * ‖f‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hB1 (norm_nonneg f)) (norm_nonneg f)
        _ = ‖f‖ ^ 2 := by ring
    have hconj_e : (ENNReal.ofReal (q / (q - 2))).HolderConjugate (ENNReal.ofReal (q / 2)) := by
      refine ENNReal.holderConjugate_iff.mpr ?_
      rw [← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_inv_of_pos hs_pos,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hsum : (q / (q - 2))⁻¹ + (q / 2)⁻¹ = 1 := by field_simp [hq0.ne', hq2_sub.ne']; ring
      rw [hsum, ENNReal.ofReal_one]
    have hh := L1.integrable_coeFn (B.holderL volume (ENNReal.ofReal (q / (q - 2)))
      (ENNReal.ofReal (q / 2)) 1 (hV_mem.toLp _) H)
      |>.congr (B.coeFn_holder (hV_mem.toLp _) H)
    have hint : Integrable (fun y : E ↦ talentiMassWeight n p y * ‖f y‖ ^ 2) volume := by
      refine hh.congr ?_
      filter_upwards [hV_mem.coeFn_toLp, hH_ae] with y hy1 hy2
      rw [ContinuousLinearMap.mul_apply', hy1, hy2, Real.norm_eq_abs, sq_abs]
    refine ⟨hint, ?_⟩
    have heq : ∫ y : E, talentiMassWeight n p y * ‖f y‖ ^ 2 =
        ∫ y : E, talentiMassWeight n p y • (H : E → ℝ) y := by
      refine integral_congr_ae (hH_ae.mono fun y hy ↦ ?_)
      dsimp only at hy ⊢
      rw [hy, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    rw [heq]
    have hen := enorm_integral_smul_le (𝕜 := ℝ) (F := ℝ) (μ := volume)
      (p := ENNReal.ofReal (q / (q - 2))) (q := ENNReal.ofReal (q / 2))
      (a := talentiMassWeight n p) (f := H)
    have hle_top : ‖∫ y : E, talentiMassWeight n p y • (H : E → ℝ) y‖ₑ ≤
        eLpNorm (talentiMassWeight n p) (ENNReal.ofReal (q / (q - 2))) volume *
          ENNReal.ofReal (‖f‖ ^ 2) :=
      hen.trans (mul_le_mul_of_nonneg_left
        ((Lp.eNorm_def H).symm.trans_le ((ofReal_norm H).symm.trans_le
          (ENNReal.ofReal_le_ofReal hH_norm))) zero_le)
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hV_mem.eLpNorm_ne_top ENNReal.ofReal_ne_top) hle_top
    rw [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg _)] at hto
    exact (le_abs_self _).trans hto
  have hmem (f : Lp ℝ (ENNReal.ofReal q) volume) :
      MemLp (f : E → ℝ) 2 (talentiMassMeasure n p) ∧
        (∀ hm : MemLp (f : E → ℝ) 2 (talentiMassMeasure n p),
          ‖hm.toLp f‖ ^ 2 = ∫ y, talentiMassWeight n p y * ‖f y‖ ^ 2 ∂volume) :=
    memLp_two_withDensity_ofReal (continuous_talentiMassWeight hp1 hq2).measurable
      (fun y ↦ (talentiMassWeight_pos hp1 hpn y).le) (Lp.aestronglyMeasurable f)
      (hint_bound f).1
  have hμ_ac : talentiMassMeasure n p ≪ volume := withDensity_absolutelyContinuous volume _
  let L_lin : Lp ℝ (ENNReal.ofReal q) volume →ₗ[ℝ] Lp ℝ 2 (talentiMassMeasure n p) :=
    { toFun := fun f ↦ (hmem f).1.toLp f
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(hmem (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((hmem f).1.toLp f) ((hmem g).1.toLp g),
          (hmem f).1.coeFn_toLp, (hmem g).1.coeFn_toLp,
          hμ_ac (Lp.coeFn_add f g)] with y hfg hadd hf hg hfg0
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg0, Pi.add_apply]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(hmem (c • f)).1.coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).1.toLp f), (hmem f).1.coeFn_toLp,
          hμ_ac (Lp.coeFn_smul c f)] with y hcf hsm hf hcf0
        simp only [RingHom.id_apply] at hcf hsm ⊢
        rw [hcf, hsm, Pi.smul_apply, hf, hcf0, Pi.smul_apply] }
  set C_M : ℝ := Real.sqrt
    (eLpNorm (talentiMassWeight n p) (ENNReal.ofReal (q / (q - 2))) volume).toReal
  let M_emb := L_lin.mkContinuous C_M fun f ↦ by
    have hsq : ‖L_lin f‖ ^ 2 ≤ (C_M * ‖f‖) ^ 2 := by
      change ‖(hmem f).1.toLp f‖ ^ 2 ≤ _
      rw [(hmem f).2 _, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      exact (hint_bound f).2
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))
  refine ⟨M_emb, fun f ↦ (volume_ac_talentiMassMeasure hp1 hpn hq2) ((hmem f).1.coeFn_toLp),
    fun f ↦ ?_⟩
  change ‖(hmem f).1.toLp f‖ ^ 2 = _
  rw [(hmem f).2 _, talentiLinMass_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [talentiMassWeight]
  rw [Real.norm_eq_abs, sq_abs]; ring

/-- Continuous linear embedding of `D^{1,p}_0(ℝⁿ)` (`2 ≤ p < n`) into
`Lp E 2 (talentiStiffMeasure n p)`. -/
private lemma exists_d1p0ToStiffCLM {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    let E := EuclideanSpace ℝ (Fin n)
    ∃ (ι_stiff : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p) →L[ℝ]
        Lp E 2 (talentiStiffMeasure n p)),
      (∀ u, (ι_stiff u : E → E) =ᵐ[volume]
        ((u : Lp E (ENNReal.ofReal p) ((volume : Measure E).restrict (⊤ : Opens E))) : E → E)) ∧
      (∀ u, ‖ι_stiff u‖ ^ 2 =
        ∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖u.1 y‖ ^ 2) := by
  intro E
  have hp1 : 1 < p := by linarith
  have hvol_le : (volume : Measure E) ≤ (volume : Measure E).restrict ((⊤ : Opens E) : Set E) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hmem_s (u : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p)) :
      MemLp (u.1 : E → E) 2 (talentiStiffMeasure n p) ∧
        (∀ hm : MemLp (u.1 : E → E) 2 (talentiStiffMeasure n p),
          ‖hm.toLp u.1‖ ^ 2 = ∫ y, talentiStiffWeight p y * ‖u.1 y‖ ^ 2 ∂volume) :=
    memLp_two_withDensity_ofReal (continuous_talentiStiffWeight hp2).measurable
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ((Lp.aestronglyMeasurable u.1).mono_measure hvol_le)
      (integrable_and_integral_weighted_grad_sq_d1p0_of_two_le hp2 hpn u).1
  have hν_ac : talentiStiffMeasure n p ≪ volume := withDensity_absolutelyContinuous volume _
  let L_stiff : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p) →ₗ[ℝ]
      Lp E 2 (talentiStiffMeasure n p) :=
    { toFun := fun u ↦ (hmem_s u).1.toLp u.1
      map_add' := fun u v ↦ by
        apply Lp.ext
        have hadd0 : ((u + v).1 : E → E) =ᵐ[volume] fun y ↦ u.1 y + v.1 y := by
          have h := Lp.coeFn_add u.1 v.1
          exact (ae_restrict_iff' MeasurableSet.univ).mp h |>.mono fun _ hx ↦ hx trivial
        filter_upwards [(hmem_s (u + v)).1.coeFn_toLp,
          Lp.coeFn_add ((hmem_s u).1.toLp u.1) ((hmem_s v).1.toLp v.1),
          (hmem_s u).1.coeFn_toLp, (hmem_s v).1.coeFn_toLp,
          hν_ac hadd0] with y huv hadd hu hv huv0
        rw [huv, hadd, Pi.add_apply, hu, hv, huv0]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        have hsm0 : ((c • u).1 : E → E) =ᵐ[volume] fun y ↦ c • u.1 y := by
          have h := Lp.coeFn_smul c u.1
          exact (ae_restrict_iff' MeasurableSet.univ).mp h |>.mono fun _ hx ↦ hx trivial
        filter_upwards [(hmem_s (c • u)).1.coeFn_toLp,
          Lp.coeFn_smul c ((hmem_s u).1.toLp u.1), (hmem_s u).1.coeFn_toLp,
          hν_ac hsm0] with y hcu hsm hu hcu0
        simp only [RingHom.id_apply] at hcu hsm ⊢
        rw [hcu, hsm, Pi.smul_apply, hu, hcu0] }
  set C_S : ℝ := Real.sqrt ((sharpSobolevConst n p ^ (-p)) ^ ((p - 2) / p))
  refine ⟨L_stiff.mkContinuous C_S fun u ↦ ?_,
    fun u ↦ (volume_ac_talentiStiffMeasure hp2 hpn) ((hmem_s u).1.coeFn_toLp),
    fun u ↦ (hmem_s u).2 (hmem_s u).1⟩
  have hsq : ‖L_stiff u‖ ^ 2 ≤ (C_S * ‖u‖) ^ 2 := by
    change ‖(hmem_s u).1.toLp u.1‖ ^ 2 ≤ _
    rw [(hmem_s u).2 (hmem_s u).1, mul_pow, Real.sq_sqrt (by
      have := (sharpSobolevConst_pos hp1 hpn).le; positivity)]
    exact (integrable_and_integral_weighted_grad_sq_d1p0_of_two_le hp2 hpn u).2
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))

/-- Continuous linear map embedding `D^{1,p}_0(ℝⁿ)` (`2 ≤ p < n`) into the weighted Hilbert
value-gradient jet space `TalentiWeightedJet n p`. -/
theorem exists_d1p0ToWeightedJetCLM {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ (ιX : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
        TalentiWeightedJet n p),
      (∀ u, (talentiJetFst n p (ιX u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        (D1p0.sobolevEmbeddingL
          (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) u :
          EuclideanSpace ℝ (Fin n) → ℝ)) ∧
      (∀ u, (talentiJetSnd n p (ιX u) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
        ((u : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ∧
      (∀ u, ‖talentiJetFst n p (ιX u)‖ ^ 2 =
        talentiLinMass n p (D1p0.sobolevEmbeddingL
          (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) u)) ∧
      (∀ u, ‖talentiJetSnd n p (ιX u)‖ ^ 2 =
        ∫ y : EuclideanSpace ℝ (Fin n),
          ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖u.1 y‖ ^ 2) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_two.trans_le hp2
  have hq_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp1 hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  have hnu_one : (volume : Measure (EuclideanSpace ℝ (Fin n))) ≤
      (1 : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [one_smul, Opens.coe_top, Measure.restrict_univ]
  let isoLp : Lp ℝ (ENNReal.ofReal (sobolevConjugate n p))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ (ENNReal.ofReal (sobolevConjugate n p)) (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hnu_one
  obtain ⟨M_emb, hM_ae, hM_sq⟩ := exists_lpToMassCLM hp2 hpn
  let ι_mass : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      Lp ℝ 2 (talentiMassMeasure n p) :=
    M_emb.comp (isoLp.comp (D1p0.sobolevEmbeddingL hexp))
  obtain ⟨ι_stiff, hs_ae, hs_sq⟩ := exists_d1p0ToStiffCLM hp2 hpn
  let ιX : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      TalentiWeightedJet n p :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 (talentiMassMeasure n p))
      (Lp (EuclideanSpace ℝ (Fin n)) 2 (talentiStiffMeasure n p))).symm.toContinuousLinearMap.comp
      (ι_mass.prod ι_stiff)
  have hfst (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
      talentiJetFst n p (ιX u) = ι_mass u := rfl
  have hsnd (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
      talentiJetSnd n p (ιX u) = ι_stiff u := rfl
  have hiso_ae (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
      (isoLp (D1p0.sobolevEmbeddingL hexp u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        (D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hnu_one (D1p0.sobolevEmbeddingL hexp u)
  refine ⟨ιX, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [hfst u]; exact (hM_ae _).trans (hiso_ae u)
  · rw [hsnd u]; exact hs_ae u
  · rw [hfst u]
    refine (hM_sq (isoLp (D1p0.sobolevEmbeddingL hexp u))).trans ?_
    rw [talentiLinMass_def, talentiLinMass_def]
    refine congrArg (sharpSobolevConst n p ^ (-p) * ·)
      (integral_congr_ae ((hiso_ae u).mono fun y hy ↦
        congrArg (fun t : ℝ ↦ talentiProfile p y ^ (sobolevConjugate n p - 2) * t ^ 2) hy))
  · rw [hsnd u]; exact hs_sq u

private lemma talenti_weighted_mass_set_continuity {n : ℕ} {p : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (F : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      Lp ℝ 2 (talentiMassMeasure n p))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    Continuous (fun u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) ↦
      ∫ y in S, ‖(F u) y‖ ^ 2 ∂(talentiMassMeasure n p)) := by
  have hle : (talentiMassMeasure n p).restrict S ≤ (1 : ℝ≥0∞) • talentiMassMeasure n p := by
    rw [one_smul]; exact Measure.restrict_le_self
  let resS : Lp ℝ 2 (talentiMassMeasure n p) →L[ℝ]
      Lp ℝ 2 ((talentiMassMeasure n p).restrict S) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
  have heq : (fun u ↦ ∫ y in S, ‖(F u) y‖ ^ 2 ∂(talentiMassMeasure n p)) =
      fun u ↦ ‖resS (F u)‖ ^ 2 := by
    ext u
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle (F u)] with y hy
    rw [hy]
  rw [heq]
  exact ((resS.comp F).continuous.norm).pow 2

private lemma talenti_weighted_mass_set_testFunction {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (F : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      Lp ℝ 2 (talentiMassMeasure n p))
    (hF_ae : ∀ u, (F u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ))
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : MeasurableSet S)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∫ y in S, ‖(F (D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) ψ)) y‖ ^ 2
      ∂(talentiMassMeasure n p) =
    sharpSobolevConst n p ^ (-p) *
      ∫ y in S, talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_two.trans_le hp2
  obtain ⟨-, hq2, -⟩ := superquadratic_exp_props hp2 hpn
  have hq_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp1 hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  have hψ_val : (F (D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) ψ) :
      E → ℝ) =ᵐ[volume] (ψ : E → ℝ) := by
    have h1 := hF_ae (D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) ψ)
    have h2 : (D1p0.sobolevEmbeddingL hexp
        (D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) ψ) : E → ℝ) =ᵐ[volume] (ψ : E → ℝ) := by
      rw [D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofReal_ne_top hexp]
      have h := testFunctionLp_apply_ae (mu := volume) (Omega := ⊤)
        (ENNReal.ofReal (sobolevConjugate n p)) ψ
      exact (ae_restrict_iff' MeasurableSet.univ).mp h |>.mono fun _ hx ↦ hx trivial
    exact h1.trans h2
  have hset_eq : ∫ y in S, ‖(F (D1p0.ofTestFunctionₗ volume ⊤
        (ENNReal.ofReal p) ψ)) y‖ ^ 2 ∂(talentiMassMeasure n p) =
      ∫ y in S, talentiMassWeight n p y *
        ‖(F (D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) ψ)) y‖ ^ 2 ∂volume := by
    let g : E → ℝ := fun y ↦ ‖(F (D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) ψ)) y‖ ^ 2
    change ∫ y in S, g y ∂(talentiMassMeasure n p) =
      ∫ y in S, talentiMassWeight n p y * g y ∂volume
    rw [talentiMassMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (continuous_talentiMassWeight hp1 hq2).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g hS]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (talentiMassWeight_pos hp1 hpn y).le, smul_eq_mul]
  rw [hset_eq, ← integral_const_mul]
  refine integral_congr_ae ((hψ_val.filter_mono (ae_mono Measure.restrict_le_self)).mono
    fun y hy ↦ ?_)
  dsimp only
  rw [hy, Real.norm_eq_abs, sq_abs]
  dsimp only [talentiMassWeight]; ring

private lemma talenti_weighted_mass_testFunction_snd_sq {n : ℕ} {p : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (G : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (talentiStiffMeasure n p))
    (hG_sq : ∀ u, ‖G u‖ ^ 2 =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖u.1 y‖ ^ 2)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ‖G (D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) ψ)‖ ^ 2 =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : _ → ℝ) y‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [hG_sq]
  have hg : ((D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) ψ).1 : E → E) =ᵐ[volume]
      gradient (ψ : E → ℝ) := by
    rw [D1p0.coe_ofTestFunctionₗ]
    have h := gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ⊤) (ENNReal.ofReal p) ψ
    exact (ae_restrict_iff' MeasurableSet.univ).mp h |>.mono fun _ hx ↦ hx trivial
  exact integral_congr_ae (hg.mono fun y hy ↦ by dsimp only; rw [hy])

private lemma talenti_weighted_mass_testFunction_fst_sq {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (F : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      Lp ℝ 2 (talentiMassMeasure n p))
    (hF_sq : ∀ u, ‖F u‖ ^ 2 =
      talentiLinMass n p (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) u))
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ‖F (D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) ψ)‖ ^ 2 =
      ∫ y : EuclideanSpace ℝ (Fin n), talentiMassWeight n p y * (ψ y) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_two.trans_le hp2
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  have hq_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp1 hpn⟩
  rw [hF_sq, talentiLinMass_def, ← integral_const_mul]
  have h2 : (D1p0.sobolevEmbeddingL hexp
      (D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) ψ) : E → ℝ) =ᵐ[volume] (ψ : E → ℝ) := by
    rw [D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofReal_ne_top hexp]
    have h := testFunctionLp_apply_ae (mu := volume) (Omega := ⊤)
      (ENNReal.ofReal (sobolevConjugate n p)) ψ
    exact (ae_restrict_iff' MeasurableSet.univ).mp h |>.mono fun _ hx ↦ hx trivial
  exact integral_congr_ae (h2.mono fun y hy ↦ by
    dsimp only [talentiMassWeight]; rw [hy]; ring)

private lemma talenti_weighted_mass_ext_tail_d1p0 {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (F : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      Lp ℝ 2 (talentiMassMeasure n p))
    (G : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (talentiStiffMeasure n p))
    (hF_ae : ∀ u, (F u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ))
    (hG_sq : ∀ u, ‖G u‖ ^ 2 =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖u.1 y‖ ^ 2)
    {C_H C_T : ℝ}
    (hext_ψ : ∀ (R : ℝ), 2 ≤ R → ∀ (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)),
      ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
        talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2 ≤
        C_H * R ^ (-p / (p - 1)) *
          ∫ y : EuclideanSpace ℝ (Fin n),
            ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : _ → ℝ) y‖ ^ 2)
    (h1 : sharpSobolevConst n p ^ (-p) * C_H ≤ C_T)
    {R : ℝ} (hR : 2 ≤ R)
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
      ‖(F u) y‖ ^ 2 ∂(talentiMassMeasure n p) ≤
      C_T * R ^ (-p / (p - 1)) * ‖G u‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := by linarith
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp1 hpn
  have hSp_inv_pos : 0 < sharpSobolevConst n p ^ (-p) := Real.rpow_pos_of_pos hS_pos _
  refine (D1p0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := ⊤)
    (p := ENNReal.ofReal p)).induction_on u
    (isClosed_le (talenti_weighted_mass_set_continuity F _)
      (continuous_const.mul (G.continuous.norm.pow 2))) fun ψ ↦ ?_
  rw [talenti_weighted_mass_set_testFunction hp2 hpn F hF_ae _
    isClosed_closedBall.measurableSet.compl ψ,
    talenti_weighted_mass_testFunction_snd_sq G hG_sq ψ]
  set I_g : ℝ := ∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2
  have hi_nn : 0 ≤ I_g := integral_nonneg fun y ↦ by positivity
  have hb := mul_le_mul_of_nonneg_left (hext_ψ R hR ψ) hSp_inv_pos.le
  have hR_nn : 0 ≤ R ^ (-p / (p - 1)) := Real.rpow_nonneg (by linarith) _
  calc sharpSobolevConst n p ^ (-p) *
          ∫ y in (closedBall (0 : E) R)ᶜ,
            talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2
      ≤ sharpSobolevConst n p ^ (-p) * (C_H * R ^ (-p / (p - 1)) * I_g) := hb
    _ = (sharpSobolevConst n p ^ (-p) * C_H) * R ^ (-p / (p - 1)) * I_g := by ring
    _ ≤ C_T * R ^ (-p / (p - 1)) * I_g :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hR_nn) hi_nn

private lemma exists_talentiMassWeight_min_closedBall_two {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p) :
    ∃ w_min > 0, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
      w_min ≤ talentiMassWeight n p y := by
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp hpn
  have hSp_inv_pos : 0 < sharpSobolevConst n p ^ (-p) := Real.rpow_pos_of_pos hS_pos _
  have hbase_pos : 0 < talentiNormConst n p * talentiRaw n p 2 :=
    mul_pos (talentiNormConst_pos hp hpn) (talentiRaw_pos n p zero_le_two)
  refine ⟨sharpSobolevConst n p ^ (-p) *
    (talentiNormConst n p * talentiRaw n p 2) ^ (sobolevConjugate n p - 2),
    mul_pos hSp_inv_pos (Real.rpow_pos_of_pos hbase_pos _), fun y hy ↦ ?_⟩
  dsimp [talentiMassWeight]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbase_pos.le ?_ (sub_pos.mpr hps2).le)
    hSp_inv_pos.le
  rw [talentiProfile_def, talentiRaw_def, talentiRaw_def]
  refine mul_le_mul_of_nonneg_left ?_ (talentiNormConst_pos hp hpn).le
  exact Real.rpow_le_rpow_of_nonpos
    (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _))
    (add_le_add le_rfl (Real.rpow_le_rpow (norm_nonneg y) (mem_closedBall_zero_iff.mp hy)
      (div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)).le))
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_pos.mpr hpn).le)
      (zero_lt_one.trans hp).le)

private lemma weighted_int_tail_mul_bound {lhs I_g I_m I_A c_s r_pow w_min C_T : ℝ}
    (hc_s : 0 ≤ c_s) (hr_pow : 0 ≤ r_pow) (hI_g : 0 ≤ I_g) (hI_m : 0 ≤ I_m)
    (hA : I_A ≤ w_min⁻¹ * I_m) (hlhs : lhs ≤ c_s * r_pow * (I_g + I_A))
    (h1 : c_s ≤ C_T) (h2 : c_s * w_min⁻¹ ≤ C_T) :
    lhs ≤ C_T * r_pow * (I_g + I_m) := by
  have h1' : lhs ≤ c_s * r_pow * (I_g + w_min⁻¹ * I_m) :=
    hlhs.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hA) (mul_nonneg hc_s hr_pow))
  have h2' : c_s * r_pow * (I_g + w_min⁻¹ * I_m) =
      r_pow * (c_s * I_g + (c_s * w_min⁻¹) * I_m) := by ring
  have h3' : r_pow * (c_s * I_g + (c_s * w_min⁻¹) * I_m) ≤ r_pow * (C_T * I_g + C_T * I_m) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right h1 hI_g) (mul_le_mul_of_nonneg_right h2 hI_m))
      hr_pow
  have h4' : r_pow * (C_T * I_g + C_T * I_m) = C_T * r_pow * (I_g + I_m) := by ring
  exact h1'.trans ((h2'.symm ▸ h3').trans_eq h4')

private lemma talenti_weighted_mass_int_tail_d1p0 {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (F : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      Lp ℝ 2 (talentiMassMeasure n p))
    (G : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (talentiStiffMeasure n p))
    (hF_ae : ∀ u, (F u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ))
    (hF_sq : ∀ u, ‖F u‖ ^ 2 =
      talentiLinMass n p (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) u))
    (hG_sq : ∀ u, ‖G u‖ ^ 2 =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖u.1 y‖ ^ 2)
    {C_H w_min C_T : ℝ} (hC_H : 0 < C_H) (hw_min_pos : 0 < w_min)
    (hw_min_le : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 2, w_min ≤ talentiMassWeight n p y)
    (hint_ψ : ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)),
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) r,
        talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2 ≤
        C_H * r ^ (p / (p - 1)) *
          ((∫ y : EuclideanSpace ℝ (Fin n),
              ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : _ → ℝ) y‖ ^ 2) +
            ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 \ ball 0 1, (ψ y) ^ 2))
    (h1_le : sharpSobolevConst n p ^ (-p) * C_H ≤ C_T)
    (h2_le : sharpSobolevConst n p ^ (-p) * C_H * w_min⁻¹ ≤ C_T)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖(F u) y‖ ^ 2 ∂(talentiMassMeasure n p) ≤
      C_T * r ^ (p / (p - 1)) * (‖G u‖ ^ 2 + ‖F u‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := by linarith
  obtain ⟨-, hq2, -⟩ := superquadratic_exp_props hp2 hpn
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp1 hpn
  have hSp_inv_pos : 0 < sharpSobolevConst n p ^ (-p) := Real.rpow_pos_of_pos hS_pos _
  refine (D1p0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := ⊤)
    (p := ENNReal.ofReal p)).induction_on u
    (isClosed_le (talenti_weighted_mass_set_continuity F _)
      (continuous_const.mul ((G.continuous.norm.pow 2).add (F.continuous.norm.pow 2))))
    fun ψ ↦ ?_
  have hlhs := talenti_weighted_mass_set_testFunction hp2 hpn F hF_ae
    (ball (0 : E) r) measurableSet_ball ψ
  have hsnd := talenti_weighted_mass_testFunction_snd_sq G hG_sq ψ
  have hfst := talenti_weighted_mass_testFunction_fst_sq hp2 hpn F hF_sq ψ
  rw [hlhs, hsnd, hfst]
  have hint_mass_ψ : Integrable (fun y : E ↦ talentiMassWeight n p y * (ψ y) ^ 2) volume :=
    Continuous.integrable_of_hasCompactSupport
      ((continuous_talentiMassWeight hp1 hq2).mul (ψ.contDiff.continuous.pow 2))
      (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun y hy ↦ by
        by_contra hnot; exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))
  have hA_le : ∫ y in closedBall (0 : E) 2 \ ball 0 1, (ψ y) ^ 2 ≤
      w_min⁻¹ * ∫ y : E, talentiMassWeight n p y * (ψ y) ^ 2 := by
    have hA_meas : MeasurableSet (closedBall (0 : E) 2 \ ball 0 1) :=
      isClosed_closedBall.measurableSet.diff measurableSet_ball
    have hintA : IntegrableOn (fun y : E ↦ (ψ y) ^ 2)
        (closedBall (0 : E) 2 \ ball 0 1) volume :=
      (Continuous.integrable_of_hasCompactSupport (ψ.contDiff.continuous.pow 2)
        (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun y hy ↦ by
          by_contra hnot; exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))).integrableOn
    have h1 : w_min * ∫ y in closedBall (0 : E) 2 \ ball 0 1, (ψ y) ^ 2 ≤
        ∫ y in closedBall (0 : E) 2 \ ball 0 1, talentiMassWeight n p y * (ψ y) ^ 2 := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hintA.const_mul w_min) hint_mass_ψ.integrableOn hA_meas
        fun y hy ↦ mul_le_mul_of_nonneg_right (hw_min_le y hy.1) (sq_nonneg _)
    have h2 : ∫ y in closedBall (0 : E) 2 \ ball 0 1, talentiMassWeight n p y * (ψ y) ^ 2 ≤
        ∫ y : E, talentiMassWeight n p y * (ψ y) ^ 2 :=
      setIntegral_le_integral hint_mass_ψ
        (ae_of_all _ fun y ↦ mul_nonneg (talentiMassWeight_pos hp1 hpn y).le (sq_nonneg _))
    exact (le_inv_mul_iff₀ hw_min_pos).mpr (h1.trans h2)
  have hi1 : 0 ≤ ∫ y : E,
      ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2 :=
    integral_nonneg fun y ↦ by positivity
  have hi2 : 0 ≤ ∫ y : E, talentiMassWeight n p y * (ψ y) ^ 2 :=
    integral_nonneg fun y ↦ mul_nonneg (talentiMassWeight_pos hp1 hpn y).le (sq_nonneg _)
  have hb : sharpSobolevConst n p ^ (-p) *
        ∫ y in ball (0 : E) r, talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2 ≤
      sharpSobolevConst n p ^ (-p) * C_H * r ^ (p / (p - 1)) *
        ((∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gradient (ψ : E → ℝ) y‖ ^ 2) +
          ∫ y in closedBall (0 : E) 2 \ ball 0 1, (ψ y) ^ 2) := by
    calc sharpSobolevConst n p ^ (-p) *
            ∫ y in ball (0 : E) r, talentiProfile p y ^ (sobolevConjugate n p - 2) * (ψ y) ^ 2
        ≤ sharpSobolevConst n p ^ (-p) * (C_H * r ^ (p / (p - 1)) *
            ((∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) *
              ‖gradient (ψ : E → ℝ) y‖ ^ 2) +
              ∫ y in closedBall (0 : E) 2 \ ball 0 1, (ψ y) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hint_ψ r hr0 hr1 ψ) hSp_inv_pos.le
      _ = sharpSobolevConst n p ^ (-p) * C_H * r ^ (p / (p - 1)) *
            ((∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) *
              ‖gradient (ψ : E → ℝ) y‖ ^ 2) +
              ∫ y in closedBall (0 : E) 2 \ ball 0 1, (ψ y) ^ 2) := by ring
  exact weighted_int_tail_mul_bound
    (mul_nonneg hSp_inv_pos.le hC_H.le) (Real.rpow_nonneg hr0.le _)
    hi1 hi2 hA_le hb h1_le h2_le

/-- Extension of the exterior (`2 ≤ R`) and interior (`0 < r ≤ 1`) weighted mass tail bounds from
`𝓓(⊤, ℝ)` to `D^{1,p}_0(ℝⁿ)` (`2 ≤ p < n`) in `Lp ℝ 2 (talentiMassMeasure n p)`. -/
theorem talenti_weighted_mass_tails_d1p0 {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (ιX : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      TalentiWeightedJet n p)
    (hι_fst_ae : ∀ u, (talentiJetFst n p (ιX u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ))
    (hι_fst_sq : ∀ u, ‖talentiJetFst n p (ιX u)‖ ^ 2 =
      talentiLinMass n p (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) u))
    (hι_snd_sq : ∀ u, ‖talentiJetSnd n p (ιX u)‖ ^ 2 =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖u.1 y‖ ^ 2) :
    ∃ C_T > 0,
      (∀ (R : ℝ), 2 ≤ R →
        ∀ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
        ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
          ‖(talentiJetFst n p (ιX u)) y‖ ^ 2 ∂(talentiMassMeasure n p) ≤
          C_T * R ^ (-p / (p - 1)) * ‖talentiJetSnd n p (ιX u)‖ ^ 2) ∧
      (∀ (r : ℝ), 0 < r → r ≤ 1 →
        ∀ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) r,
          ‖(talentiJetFst n p (ιX u)) y‖ ^ 2 ∂(talentiMassMeasure n p) ≤
          C_T * r ^ (p / (p - 1)) *
            (‖talentiJetSnd n p (ιX u)‖ ^ 2 + ‖talentiJetFst n p (ιX u)‖ ^ 2)) := by
  have hp1 : 1 < p := by linarith
  obtain ⟨-, hq2, -⟩ := superquadratic_exp_props hp2 hpn
  obtain ⟨C_H, hC_H, hext_ψ, hint_ψ⟩ := talenti_weighted_mass_tails_of_testFunction hp2 hpn
  obtain ⟨w_min, hw_min_pos, hw_min_le⟩ :=
    exists_talentiMassWeight_min_closedBall_two hp1 hpn hq2
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp1 hpn
  have hSp_inv_pos : 0 < sharpSobolevConst n p ^ (-p) := Real.rpow_pos_of_pos hS_pos _
  let C_T : ℝ := C_H * max (sharpSobolevConst n p ^ (-p)) (sharpSobolevConst n p ^ (-p) * w_min⁻¹)
  have hCT_pos : 0 < C_T := mul_pos hC_H
    (lt_of_lt_of_le hSp_inv_pos (le_max_left _ _))
  have h1_le : sharpSobolevConst n p ^ (-p) * C_H ≤ C_T := by
    dsimp only [C_T]
    rw [mul_comm (sharpSobolevConst n p ^ (-p)) C_H]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hC_H.le
  have h2_le : sharpSobolevConst n p ^ (-p) * C_H * w_min⁻¹ ≤ C_T := by
    dsimp only [C_T]
    have heq : sharpSobolevConst n p ^ (-p) * C_H * w_min⁻¹ =
        C_H * (sharpSobolevConst n p ^ (-p) * w_min⁻¹) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hC_H.le
  refine ⟨C_T, hCT_pos, fun R hR u ↦ ?_, fun r hr0 hr1 u ↦ ?_⟩
  · exact talenti_weighted_mass_ext_tail_d1p0 hp2 hpn
      ((talentiJetFst n p).comp ιX) ((talentiJetSnd n p).comp ιX)
      hι_fst_ae hι_snd_sq (fun R hR ψ ↦ hext_ψ R hR ψ) h1_le hR u
  · exact talenti_weighted_mass_int_tail_d1p0 hp2 hpn
      ((talentiJetFst n p).comp ιX) ((talentiJetSnd n p).comp ιX)
      hι_fst_ae hι_fst_sq hι_snd_sq hC_H hw_min_pos hw_min_le
      (fun r hr0 hr1 ψ ↦ hint_ψ r hr0 hr1 ψ) h1_le h2_le hr0 hr1 u

/-- Continuous linear map on `Lp ℝ 2 (talentiMassMeasure n p)` packaging the `(n + 2)` weighted
`L²(V^{p*-2})` Talenti orthogonality pairings (`2 ≤ p < n`). -/
theorem exists_massOrthogonalityCLM {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n) :
    let E := EuclideanSpace ℝ (Fin n)
    ∃ (L_mass : Lp ℝ 2 (talentiMassMeasure n p) →L[ℝ] ℝ × ℝ × (Fin n → ℝ)),
      ∀ h : Lp ℝ 2 (talentiMassMeasure n p),
        L_mass h = 0 ↔
          (∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y *
            h y = 0) ∧
          (∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y *
            h y = 0) ∧
          (∀ i : Fin n, ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) *
            talentiTransMode p i y * h y = 0) := by
  intro E
  have hp1 : 1 < p := by linarith
  obtain ⟨-, hq2, -⟩ := superquadratic_exp_props hp2 hpn
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp1 hpn
  have hSp_pos : 0 < sharpSobolevConst n p ^ p := Real.rpow_pos_of_pos hS_pos p
  have hmode_mem : ∀ (M : E → ℝ), Continuous M →
      (∃ K_M, ∀ y, |M y| ≤ K_M * talentiProfile p y) →
      MemLp (fun y ↦ sharpSobolevConst n p ^ p * M y) 2 (talentiMassMeasure n p) := by
    intro M hMc ⟨K_M, hKM⟩
    refine (memLp_two_withDensity_ofReal (continuous_talentiMassWeight hp1 hq2).measurable
      (fun y ↦ (talentiMassWeight_pos hp1 hpn y).le)
      (continuous_const.mul hMc).aestronglyMeasurable ?_).1
    refine ((integrable_talentiProfile_rpow_sobolevConjugate hp1 hpn).const_mul
      (sharpSobolevConst n p ^ p * K_M ^ 2)).mono'
      ((continuous_talentiMassWeight hp1 hq2).mul
        ((continuous_const.mul hMc).norm.pow 2)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hV_pos := talentiProfile_pos hp1 hpn y
    change ‖talentiMassWeight n p y * ‖sharpSobolevConst n p ^ p * M y‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (talentiMassWeight_pos hp1 hpn y).le (sq_nonneg _)),
      Real.norm_eq_abs, abs_mul, abs_of_pos hSp_pos, mul_pow]
    dsimp only [talentiMassWeight]
    have hM_sq : |M y| ^ 2 ≤ K_M ^ 2 * talentiProfile p y ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hKM y) 2
    have hS_inv : sharpSobolevConst n p ^ (-p) * (sharpSobolevConst n p ^ p) ^ 2 =
        sharpSobolevConst n p ^ p := by
      rw [sq, ← mul_assoc, ← Real.rpow_add hS_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hV_pow : talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiProfile p y ^ 2 =
        talentiProfile p y ^ sobolevConjugate n p := by
      rw [← Real.rpow_natCast (talentiProfile p y) 2, ← Real.rpow_add hV_pos]
      congr 1; push_cast; ring
    calc sharpSobolevConst n p ^ (-p) * talentiProfile p y ^ (sobolevConjugate n p - 2) *
            ((sharpSobolevConst n p ^ p) ^ 2 * |M y| ^ 2)
        ≤ sharpSobolevConst n p ^ (-p) * talentiProfile p y ^ (sobolevConjugate n p - 2) *
            ((sharpSobolevConst n p ^ p) ^ 2 * (K_M ^ 2 * talentiProfile p y ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_sq (sq_nonneg _)) (by positivity)
      _ = (sharpSobolevConst n p ^ (-p) * (sharpSobolevConst n p ^ p) ^ 2) *
            (talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiProfile p y ^ 2) *
            K_M ^ 2 := by ring
      _ = (sharpSobolevConst n p ^ p * K_M ^ 2) * talentiProfile p y ^ sobolevConjugate n p := by
          rw [hS_inv, hV_pow]; ring
  have hgrad_c : Continuous (gradient (talentiProfile p) : E → E) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_talentiProfile hp1).continuous_fderiv one_ne_zero)
  have hamp_c : Continuous (talentiAmpMode (n := n) p) := (contDiff_talentiProfile hp1).continuous
  have hdil_c : Continuous (talentiDilMode (n := n) p) := by
    have hV' (y : E) : talentiRadialDeriv n p ‖y‖ = -‖gradient (talentiProfile p) y‖ := by
      rw [norm_gradient_talentiProfile hp1 hpn y]
      by_cases hy : y = 0
      · simp [hy, talentiRadialDeriv_zero n hp1]
      · rw [abs_of_neg (talentiRadialDeriv_neg hp1 hpn (norm_pos_iff.mpr hy)), neg_neg]
    rw [show (talentiDilMode (n := n) p) = fun y ↦
      (((n : ℝ) - p) / p) * talentiProfile p y + ‖y‖ * (-‖gradient (talentiProfile p) y‖) from
      funext fun y ↦ by rw [talentiDilMode_def, hV']]
    exact (continuous_const.mul hamp_c).add (continuous_norm.mul hgrad_c.norm.neg)
  have htr_c (i : Fin n) : Continuous (talentiTransMode (n := n) p i) := by
    rw [show (talentiTransMode (n := n) p i) = fun y : E ↦
        -⟪gradient (talentiProfile p) y, EuclideanSpace.single i 1⟫ from
      funext (talentiTransMode_eq_neg_inner_gradient hp1 i)]
    exact (hgrad_c.inner continuous_const).neg
  have hpair_eq (M : E → ℝ)
      (hm : MemLp (fun y ↦ sharpSobolevConst n p ^ p * M y) 2 (talentiMassMeasure n p))
      (h : Lp ℝ 2 (talentiMassMeasure n p)) :
      innerSL ℝ (hm.toLp _) h =
        ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * M y * h y := by
    change ⟪hm.toLp _, h⟫_ℝ = _
    rw [L2.inner_def]
    let g : E → ℝ := fun y ↦ sharpSobolevConst n p ^ p * M y * h y
    have hcongr : ∫ y, ⟪(hm.toLp _) y, h y⟫_ℝ ∂(talentiMassMeasure n p) =
        ∫ y, g y ∂(talentiMassMeasure n p) := by
      refine integral_congr_ae (hm.coeFn_toLp.mono fun y hy ↦ ?_)
      dsimp only [g] at hy ⊢
      rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, hy]; ring
    rw [hcongr]
    have hwd : ∫ y, g y ∂(talentiMassMeasure n p) =
        ∫ y, (ENNReal.ofReal (talentiMassWeight n p y)).toReal • g y ∂volume := by
      have hm_eq : talentiMassMeasure n p =
          (volume : Measure E).withDensity fun y ↦ ENNReal.ofReal (talentiMassWeight n p y) := rfl
      rw [hm_eq]
      exact integral_withDensity_eq_integral_toReal_smul₀
        (continuous_talentiMassWeight hp1 hq2).measurable.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g
    rw [hwd]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (talentiMassWeight_pos hp1 hpn y).le, smul_eq_mul]
    dsimp only [talentiMassWeight]
    have hS_cancel : sharpSobolevConst n p ^ (-p) * sharpSobolevConst n p ^ p = 1 := by
      rw [← Real.rpow_add hS_pos, neg_add_cancel, Real.rpow_zero]
    linear_combination talentiProfile p y ^ (sobolevConjugate n p - 2) * M y * h y * hS_cancel
  let lamp := innerSL ℝ ((hmode_mem (talentiAmpMode p) hamp_c
    ⟨1, fun y ↦ by
      rw [talentiAmpMode_def, abs_of_nonneg (talentiProfile_nonneg hp1 hpn y), one_mul]⟩).toLp _)
  let ldil := innerSL ℝ ((hmode_mem (talentiDilMode p) hdil_c
    ⟨_, abs_talentiDilMode_le_mul_talentiProfile hp1 hpn⟩).toLp _)
  let ltrans (i : Fin n) := innerSL ℝ ((hmode_mem (talentiTransMode p i) (htr_c i)
    ⟨_, abs_talentiTransMode_le_mul_talentiProfile hp1 hpn i⟩).toLp _)
  refine ⟨lamp.prod (ldil.prod (ContinuousLinearMap.pi ltrans)), fun h ↦ ?_⟩
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, Prod.mk_eq_zero,
    funext_iff, Pi.zero_apply]
  exact and_congr (by rw [hpair_eq]) (and_congr (by rw [hpair_eq])
    (forall_congr' fun i ↦ by rw [hpair_eq]))

end WeightedJetSpace

end TauCeti
