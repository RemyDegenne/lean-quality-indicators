module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08642.HilbertProjection

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Signal and Noise Component Projection and Theorem 3.1 Exponent Discrepancy

Formalizes Corollary 3.1 (`\label{nas_h1_h2_e_n_c}`, `main.tex` L830–853) separating the optimal
infinite-horizon predictor into observed-increment (`optimalSpectralCharB`) and noise
(`optimalSpectralCharA`) components, together with the `HVec (Fin 2)` counterexample
`cex_theorem_3_1_printed_4n_ne_4d` demonstrating that the printed `4n` exponent in the second MSE
integral of Theorem 3.1 (`\label{thm1_e_n_c}`, L799) strictly disagrees with the true `4d`
exponent derived in Appendix L2405 when `n = 2` and `d = 1`.

## Main declarations

- **Signal and noise component separation**: `optimalSpectralCharB`, `optimalSpectralCharA`,
  `optimalSpectralChar_eq_sub`, `predictionMSE_zero_neg`, `corollary_3_1_optimalB`,
  `corollary_3_1_optimalA`.
- **Statement discrepancy counterexample (`4n` vs `4d`)**: `printedTheorem31MSE`, `cex31F`,
  `cex31G`, `cex31PInv`, `cex31A`, `cex31ATau`, `cex31CTau`, `cex_theorem_3_1_printed_4n_ne_4d`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open MeasureTheory Complex Filter InnerProductSpace
open scoped ComplexConjugate

private abbrev Iocπ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private abbrev uIocπ : Measure ℝ := volume.restrict (Set.uIoc (-Real.pi) Real.pi)
private abbrev IIπ {E : Type*} [NormedAddCommGroup E] (φ : ℝ → E) : Prop :=
  IntervalIntegrable φ volume (-Real.pi) Real.pi

private lemma pi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private lemma clm_comp_one {ι : Type*} (M : HOp ι) : M ∘L 1 = M := by ext1 v; simp
private lemma clm_one_comp {ι : Type*} (M : HOp ι) : 1 ∘L M = M := by ext1 v; simp
private lemma norm_cexp_I_mul_real (r : ℝ) : ‖cexp (I * r)‖ = 1 := by
  rw [mul_comm]; exact norm_exp_ofReal_mul_I r

private lemma pInv_isSelfAdjoint_of_inv {ι : Type*} {d : ℕ} {f g pInv : ℝ → HOp ι} {ω : ℝ}
    (hf : (f ω).IsPositive) (hg : (g ω).IsPositive)
    (hpL : pInv ω ∘L combinedDensity d f g ω = 1) : IsSelfAdjoint (pInv ω) := by
  have hp_sa : (combinedDensity d f g ω).adjoint = combinedDensity d f g ω := by
    rw [combinedDensity_def, map_add, map_smulₛₗ,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hf.isSelfAdjoint,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hg.isSelfAdjoint,
      show (starRingEnd ℂ) ((ω : ℂ) ^ (2 * d)) = (ω : ℂ) ^ (2 * d) by
        rw [← ofReal_pow, conj_ofReal]]
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  calc (pInv ω).adjoint = 1 ∘L (pInv ω).adjoint := (clm_one_comp _).symm
    _ = (pInv ω ∘L combinedDensity d f g ω) ∘L (pInv ω).adjoint := by rw [hpL]
    _ = pInv ω ∘L (pInv ω ∘L combinedDensity d f g ω).adjoint := by
        rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.adjoint_comp, hp_sa]
    _ = pInv ω := by rw [hpL, ContinuousLinearMap.adjoint_one, clm_comp_one]

/-! ### 5. Signal and Noise Component Separation -/

/-- Optimal spectral characteristic `h_τ¹` for estimating the observed-increment component `B ζ`. -/
def optimalSpectralCharB {ι : Type*} (d τ : ℕ) (pInv : ℝ → HOp ι)
    (B C₁ : ℝ → HVec ι) (ω : ℝ) : HVec ι :=
  incFactor d τ ω • B ω - invIncFactor d τ ω • transposeOp (pInv ω) (C₁ ω)

theorem optimalSpectralCharB_def {ι : Type*} (d τ : ℕ) (pInv : ℝ → HOp ι)
    (B C₁ : ℝ → HVec ι) (ω : ℝ) :
    optimalSpectralCharB d τ pInv B C₁ ω =
      incFactor d τ ω • B ω - invIncFactor d τ ω • transposeOp (pInv ω) (C₁ ω) := by rfl

/-- Optimal spectral characteristic `h_τ²` for estimating the noise component `A η`. -/
def optimalSpectralCharA {ι : Type*} (d τ : ℕ) (g pInv : ℝ → HOp ι)
    (A_tau C₂ : ℝ → HVec ι) (ω : ℝ) : HVec ι :=
  invIncFactor d τ ω • transposeOp (pInv ω) (transposeOp (g ω) (A_tau ω) - C₂ ω)

theorem optimalSpectralCharA_def {ι : Type*} (d τ : ℕ) (g pInv : ℝ → HOp ι)
    (A_tau C₂ : ℝ → HVec ι) (ω : ℝ) :
    optimalSpectralCharA d τ g pInv A_tau C₂ ω =
      invIncFactor d τ ω • transposeOp (pInv ω) (transposeOp (g ω) (A_tau ω) - C₂ ω) := by rfl

/-- Linear decomposition `h_τ = h_τ¹ - h_τ²` when `C_τ = C₁ - C₂`. -/
theorem optimalSpectralChar_eq_sub {ι : Type*} (d τ : ℕ) (g pInv : ℝ → HOp ι)
    (B A_tau C₁ C₂ : ℝ → HVec ι) (ω : ℝ) :
    optimalSpectralChar d τ g pInv B A_tau (fun μ ↦ C₁ μ - C₂ μ) ω =
      optimalSpectralCharB d τ pInv B C₁ ω - optimalSpectralCharA d τ g pInv A_tau C₂ ω := by
  simp only [optimalSpectralChar_def, optimalSpectralCharB, optimalSpectralCharA, map_sub, map_add,
    smul_add, smul_sub]; abel

/-- Rewriting `predictionMSE d τ f g 0 (-A) h` as the pure noise-functional estimation MSE. -/
theorem predictionMSE_zero_neg {ι : Type*} (d τ : ℕ) (f g : ℝ → HOp ι) (A h : ℝ → HVec ι) :
    predictionMSE d τ f g 0 (-A) h =
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
        (spectralPairing (f ω) (h ω) (h ω) +
          spectralPairing (g ω) (A ω - (I * ω) ^ d • h ω) (A ω - (I * ω) ^ d • h ω)).re := by
  simp only [predictionMSE_def, mseIntegrand_def, Pi.zero_apply, smul_zero, zero_sub, Pi.neg_apply,
    sub_neg_eq_add, smul_neg]
  congr 2 with ω
  have hneg : spectralPairing (f ω) (-h ω) (-h ω) = spectralPairing (f ω) (h ω) (h ω) := by
    rw [show -h ω = (-1 : ℂ) • h ω by simp, spectralPairing_smul_left, spectralPairing_smul_right]
    simp
  rw [hneg, show -((I * ω) ^ d • h ω) + A ω = A ω - (I * ω) ^ d • h ω by abel]

section ComponentOptimality

variable {ι : Type*} {d τ : ℕ} {f g pInv : ℝ → HOp ι}
  {B A A_tau C₁ C₂ : ℝ → HVec ι} {a_seq b_seq a_tau c₁_seq c₂_seq : ℕ → HVec ι}

/-- Signal-component optimality: `optimalSpectralCharB` minimizes `predictionMSE d τ f g B 0`. -/
theorem corollary_3_1_optimalB (hτ : 0 < τ)
    (hb_sum : Summable fun j ↦ ‖b_seq j‖) (hc_sum : Summable fun j ↦ ‖c₁_seq j‖)
    (hB_ser : B = trigSeries b_seq) (hC_ser : C₁ = trigSeries c₁_seq)
    (hspec : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInv ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInv ω = 1)
    (hP_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInv ω)
      volume (-Real.pi) Real.pi)
    (hT_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (g ω ∘L pInv ω))
      volume (-Real.pi) Real.pi)
    (hQ_int : IntervalIntegrable (fun ω ↦ f ω ∘L pInv ω ∘L g ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ l : ℕ, b_seq l = ∑' j : ℕ, pBlock d τ pInv l j (c₁_seq j)) :
    IsOrthogonalToPast d τ f g B 0 (optimalSpectralCharB d τ pInv B C₁) ∧
      IsPastAdmissible d τ (optimalSpectralCharB d τ pInv B C₁) ∧
      ∀ h : ℝ → HVec ι, IsPastAdmissible d τ h →
        IntervalIntegrable (mseIntegrand d τ f g B 0 h) volume (-Real.pi) Real.pi →
        predictionMSE d τ f g B 0 (optimalSpectralCharB d τ pInv B C₁) ≤
          predictionMSE d τ f g B 0 h := by
  rw [show optimalSpectralCharB d τ pInv B C₁ = optimalSpectralChar d τ g pInv B 0 C₁ by
    funext ω; simp [optimalSpectralCharB, optimalSpectralChar_def]]
  have h0s : Summable fun _ : ℕ ↦ ‖(0 : HVec ι)‖ := by simp [summable_zero]
  have h0f : (0 : ℝ → HVec ι) = trigSeries (0 : ℕ → HVec ι) := by funext ω; simp [trigSeries_def]
  have h0a : ∀ᵐ (ω : ℝ) ∂Iocπ, (0 : ℝ → HVec ι) ω =
      (1 - cexp (I * ω * τ)) ^ d • (0 : ℝ → HVec ι) ω := Eventually.of_forall fun _ ↦ by simp
  have hs' : ∀ l : ℕ, b_seq l - ∑' j : ℕ, tBlock d τ g pInv l j (0 : HVec ι) =
      ∑' j : ℕ, pBlock d τ pInv l j (c₁_seq j) := fun l ↦ by simpa using hsolve l
  exact ⟨theorem_3_1_isOrthogonalToPast hτ hc_sum hC_ser (hspec.mono fun _ h ↦ h.2.2.1) h0a,
    theorem_3_1_isPastAdmissible hτ hb_sum h0s hc_sum hB_ser h0f hC_ser hP_int hT_int hs',
    fun _ hh_adm hh_int ↦ theorem_3_1_pythagorean_optimality hτ h0s hb_sum h0s hc_sum
      h0f hB_ser h0f hC_ser hspec h0a hP_int hT_int hQ_int hs' hh_adm hh_int⟩

/-- Noise-component optimality: `optimalSpectralCharA` minimizes `predictionMSE d τ f g 0 (-A)`. -/
theorem corollary_3_1_optimalA (hτ : 0 < τ)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hc_sum : Summable fun j ↦ ‖c₂_seq j‖)
    (hA_ser : A = trigSeries a_seq) (hAtau_ser : A_tau = trigSeries a_tau)
    (hC_ser : C₂ = trigSeries c₂_seq)
    (hspec : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInv ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInv ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - Complex.exp (Complex.I * ω * τ)) ^ d • A ω)
    (hP_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInv ω)
      volume (-Real.pi) Real.pi)
    (hT_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (g ω ∘L pInv ω))
      volume (-Real.pi) Real.pi)
    (hQ_int : IntervalIntegrable (fun ω ↦ f ω ∘L pInv ω ∘L g ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ l : ℕ, ∑' j : ℕ, tBlock d τ g pInv l j (a_tau j) =
      ∑' j : ℕ, pBlock d τ pInv l j (c₂_seq j)) :
    IsOrthogonalToPast d τ f g 0 (-A) (optimalSpectralCharA d τ g pInv A_tau C₂) ∧
      IsPastAdmissible d τ (optimalSpectralCharA d τ g pInv A_tau C₂) ∧
      ∀ h : ℝ → HVec ι, IsPastAdmissible d τ h →
        IntervalIntegrable (mseIntegrand d τ f g 0 (-A) h) volume (-Real.pi) Real.pi →
        predictionMSE d τ f g 0 (-A) (optimalSpectralCharA d τ g pInv A_tau C₂) ≤
          predictionMSE d τ f g 0 (-A) h := by
  rw [show optimalSpectralCharA d τ g pInv A_tau C₂ =
      optimalSpectralChar d τ g pInv 0 (-A_tau) C₂ by
    funext ω; simp only [optimalSpectralCharA, optimalSpectralChar_def, Pi.zero_apply, smul_zero,
      Pi.neg_apply, map_neg, ← smul_neg, sub_eq_add_neg, zero_add]
    congr 1; rw [← map_neg]; congr 1; abel]
  have h0s : Summable fun _ : ℕ ↦ ‖(0 : HVec ι)‖ := by simp [summable_zero]
  have h0f : (0 : ℝ → HVec ι) = trigSeries (0 : ℕ → HVec ι) := by funext ω; simp [trigSeries_def]
  have hnA : -A = trigSeries (-a_seq) := by funext ω; simp [hA_ser, trigSeries_def, ← tsum_neg]
  have hnAt : -A_tau = trigSeries (-a_tau) := by
    funext ω; simp [hAtau_ser, trigSeries_def, ← tsum_neg]
  have hnAa : ∀ᵐ (ω : ℝ) ∂Iocπ, (-A_tau) ω = (1 - cexp (I * ω * τ)) ^ d • (-A) ω :=
    hA.mono fun _ hω ↦ by simp [hω, smul_neg]
  have hs' : ∀ l : ℕ, (0 : HVec ι) - ∑' j : ℕ, tBlock d τ g pInv l j ((-a_tau) j) =
      ∑' j : ℕ, pBlock d τ pInv l j (c₂_seq j) := fun l ↦ by
    rw [show ∑' j : ℕ, tBlock d τ g pInv l j ((-a_tau) j) =
      - ∑' j : ℕ, tBlock d τ g pInv l j (a_tau j) by
      rw [← tsum_neg]; exact tsum_congr fun j ↦ by simp, zero_sub, neg_neg, hsolve l]
  exact ⟨theorem_3_1_isOrthogonalToPast hτ hc_sum hC_ser (hspec.mono fun _ h ↦ h.2.2.1) hnAa,
    theorem_3_1_isPastAdmissible hτ h0s (by simpa using hat_sum) hc_sum h0f hnAt hC_ser
      hP_int hT_int hs',
    fun _ hh_adm hh_int ↦ theorem_3_1_pythagorean_optimality hτ (by simpa using ha_sum) h0s
      (by simpa using hat_sum) hc_sum hnA h0f hnAt hC_ser hspec hnAa hP_int hT_int hQ_int hs'
      hh_adm hh_int⟩

end ComponentOptimality

/-! ### 6. Statement Discrepancy Counterexample: `4n` vs `4d` Exponent on `HVec (Fin 2)` -/

/-- Printed integral MSE expression on `HVec (Fin n)` carrying exponent `4 * n`
(`(‖1 - e^{iωτ}‖ ^ (4 * n) / ω ^ (4 * n))⁻¹`) in place of `4 * d` (`(incWeight d τ ω)⁻¹ ^ 2`). -/
def printedTheorem31MSE (n d τ : ℕ) (f g pInv : ℝ → HOp (Fin n))
    (A A_tau C_tau : ℝ → HVec (Fin n)) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
    ((incWeight d τ ω)⁻¹ * (spectralPairing (pInv ω ∘L f ω ∘L pInv ω)
        (cFRes g A_tau C_tau ω) (cFRes g A_tau C_tau ω)).re +
      (‖(1 : ℂ) - cexp (I * ω * τ)‖ ^ (4 * n) / ω ^ (4 * n))⁻¹ *
        (spectralPairing (pInv ω ∘L g ω ∘L pInv ω)
          (cGRes d τ f A C_tau ω) (cGRes d τ f A C_tau ω)).re)

theorem printedTheorem31MSE_def (n d τ : ℕ) (f g pInv : ℝ → HOp (Fin n))
    (A A_tau C_tau : ℝ → HVec (Fin n)) :
    printedTheorem31MSE n d τ f g pInv A A_tau C_tau =
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
        ((incWeight d τ ω)⁻¹ * (spectralPairing (pInv ω ∘L f ω ∘L pInv ω)
            (cFRes g A_tau C_tau ω) (cFRes g A_tau C_tau ω)).re +
          (‖(1 : ℂ) - cexp (I * ω * τ)‖ ^ (4 * n) / ω ^ (4 * n))⁻¹ *
            (spectralPairing (pInv ω ∘L g ω ∘L pInv ω)
              (cGRes d τ f A C_tau ω) (cGRes d τ f A C_tau ω)).re) := by rfl

/-- Strictly positive Hermitian signal spectral density on `HVec (Fin 2)` for `d = 1`, `τ = 1`. -/
def cex31F (ω : ℝ) : HOp (Fin 2) :=
  ((ω ^ 2 * (16 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 - 1) : ℝ) : ℂ) • 1

theorem cex31F_def (ω : ℝ) :
    cex31F ω = ((ω ^ 2 * (16 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 - 1) : ℝ) : ℂ) • 1 := by rfl

/-- Constant positive-definite noise spectral density `I` on `HVec (Fin 2)`. -/
def cex31G (_ : ℝ) : HOp (Fin 2) := 1

theorem cex31G_def (ω : ℝ) : cex31G ω = 1 := by rfl

/-- Pointwise inverse of `combinedDensity 1 cex31F cex31G` on `HVec (Fin 2)`. -/
def cex31PInv (ω : ℝ) : HOp (Fin 2) := (((16 : ℝ)⁻¹ * incWeight 1 1 ω : ℝ) : ℂ) • 1

theorem cex31PInv_def (ω : ℝ) :
    cex31PInv ω = (((16 : ℝ)⁻¹ * incWeight 1 1 ω : ℝ) : ℂ) • 1 := by rfl

/-- Target spectral vector `A(e^{iω}) = e₀` on `HVec (Fin 2)`. -/
def cex31A (_ : ℝ) : HVec (Fin 2) := stdBasis 0

theorem cex31A_def (ω : ℝ) : cex31A ω = stdBasis 0 := by rfl

/-- Differenced target vector `A_τ(e^{iω}) = (1 - e^{iω}) • e₀` on `HVec (Fin 2)`. -/
def cex31ATau (ω : ℝ) : HVec (Fin 2) := (1 - cexp (I * ω)) • stdBasis 0

theorem cex31ATau_def (ω : ℝ) : cex31ATau ω = (1 - cexp (I * ω)) • stdBasis 0 := by rfl

/-- Wiener-Hopf solution series `C_τ(e^{iω}) = (15 + e^{iω}) • e₀` on `HVec (Fin 2)`. -/
def cex31CTau (ω : ℝ) : HVec (Fin 2) := (15 + cexp (I * ω)) • stdBasis 0

theorem cex31CTau_def (ω : ℝ) : cex31CTau ω = (15 + cexp (I * ω)) • stdBasis 0 := by rfl

section Counterexample4nVs4d

private lemma norm_one_sub_cexp_sq (ω : ℝ) :
    ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 = 2 * (1 - Real.cos ω) := by
  have heq : (1 : ℂ) - cexp (I * ω) =
      ((1 - Real.cos ω : ℝ) : ℂ) + ((-Real.sin ω : ℝ) : ℂ) * I := by
    rw [mul_comm I, exp_mul_I]; push_cast; ring
  rw [← normSq_eq_norm_sq, heq, normSq_add_mul_I]; nlinarith [Real.cos_sq_add_sin_sq ω]

private lemma incWeight_one_one_inv_le {ω : ℝ} (hω : |ω| ≤ Real.pi) :
    (incWeight 1 1 ω)⁻¹ ≤ Real.pi ^ 2 / 4 := by
  rw [incWeight_def]; simp only [Nat.cast_one, mul_one]
  by_cases h0 : ω = 0
  · subst h0
    simp only [ofReal_zero, mul_zero, exp_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, inv_zero]
    positivity
  · rw [inv_div, norm_one_sub_cexp_sq]
    have h2 := mul_le_mul_of_nonneg_left (Real.cos_le_one_sub_mul_cos_sq hω)
      (by positivity : (0 : ℝ) ≤ 2)
    have hden_ge : 4 / Real.pi ^ 2 * ω ^ 2 ≤ 2 * (1 - Real.cos ω) := by ring_nf at h2 ⊢; linarith
    have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero h0
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hden_pos : 0 < 2 * (1 - Real.cos ω) := lt_of_lt_of_le (by positivity) hden_ge
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hmul : 4 * ω ^ 2 ≤ 2 * (1 - Real.cos ω) * Real.pi ^ 2 :=
      calc 4 * ω ^ 2 = 4 / Real.pi ^ 2 * ω ^ 2 * Real.pi ^ 2 := by field_simp [hpi2.ne']
        _ ≤ 2 * (1 - Real.cos ω) * Real.pi ^ 2 := mul_le_mul_of_nonneg_right hden_ge hpi2.le
    linarith

private lemma intervalIntegrable_incWeight_inv_sq : IIπ (fun ω ↦ (incWeight 1 1 ω)⁻¹ ^ 2) := by
  have hm : Measurable (fun ω : ℝ ↦ (incWeight 1 1 ω)⁻¹ ^ 2) := by
    simp only [incWeight_def]
    exact (((by fun_prop : Continuous fun ω : ℝ ↦
      ‖(1 : ℂ) - cexp (I * ω * (1 : ℕ))‖ ^ (2 * 1)).measurable.div
        (by fun_prop : Continuous fun ω : ℝ ↦ ω ^ (2 * 1)).measurable).inv).pow_const 2
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_le).mpr
    ((intervalIntegrable_const (c := (Real.pi ^ 2 / 4) ^ 2)).1.mono' hm.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ω hω
  have hnn : 0 ≤ (incWeight 1 1 ω)⁻¹ := inv_nonneg.mpr (incWeight_nonneg 1 1 ω)
  have hle := incWeight_one_one_inv_le (abs_le.mpr ⟨hω.1.le, hω.2⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith

private lemma integral_incWeight_inv_sq_sub_one_pos :
    0 < ∫ ω in (-Real.pi)..Real.pi, ((incWeight 1 1 ω)⁻¹ ^ 2 - 1) := by
  let ψ : ℝ → ℝ := fun ω ↦ (incWeight 1 1 ω)⁻¹ ^ 2 - 1
  have hψ_int : IIπ ψ := intervalIntegrable_incWeight_inv_sq.sub intervalIntegrable_const
  let ind : ℝ → ℝ := (Set.Ioc (5 / 2 : ℝ) Real.pi).indicator fun _ ↦ (1 : ℝ)
  have hind_int : IntegrableOn ind (Set.Ioc (-Real.pi) Real.pi) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc
  have hind_le : ∀ᵐ ω ∂Iocπ, ind ω ≤ ψ ω := by
    filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω0, hexp⟩
    have hexp1 : cexp (I * ω) ≠ 1 := by simpa using hexp
    have hpos_n : 0 < ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hexp1.symm))
    dsimp [ind, ψ]
    by_cases hmem : ω ∈ Set.Ioc (5 / 2 : ℝ) Real.pi
    · rw [Set.indicator_of_mem hmem]
      have hle2 : ‖(1 : ℂ) - cexp (I * ω)‖ ≤ 2 :=
        (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_cexp_I_mul_real]; norm_num)
      have hn_le4 : ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg ((1 : ℂ) - cexp (I * ω))]
      have hinv_ge : 25 / 16 ≤ (incWeight 1 1 ω)⁻¹ := by
        rw [incWeight_def]; simp only [Nat.cast_one, mul_one, inv_div, le_div_iff₀ hpos_n]
        nlinarith [hmem.1]
      nlinarith
    · rw [Set.indicator_of_notMem hmem]
      have hlt : ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 < ω ^ 2 := by
        rw [norm_one_sub_cexp_sq]; linarith [Real.one_sub_sq_div_two_lt_cos hω0]
      have hw_pos : 0 < incWeight 1 1 ω := by
        rw [incWeight_def]; simp only [Nat.cast_one, mul_one]
        exact div_pos hpos_n (sq_pos_of_ne_zero hω0)
      have hw_lt : incWeight 1 1 ω < 1 := by
        rw [incWeight_def]; simp only [Nat.cast_one, mul_one]
        exact (div_lt_one (sq_pos_of_ne_zero hω0)).mpr hlt
      have hinv : 1 < (incWeight 1 1 ω)⁻¹ := one_lt_inv_iff₀.mpr ⟨hw_pos, hw_lt⟩
      nlinarith
  have hpi3 : (3 : ℝ) < Real.pi := by
    have h := Real.sin_lt (by positivity : 0 < Real.pi / 6); rw [Real.sin_pi_div_six] at h; linarith
  have hsub : Set.Ioc (5 / 2 : ℝ) Real.pi ⊆ Set.Ioc (-Real.pi) Real.pi :=
    fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hind_eq : ∫ ω in Set.Ioc (-Real.pi) Real.pi, ind ω = Real.pi - 5 / 2 := by
    dsimp [ind]; rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le (by linarith : (5 / 2 : ℝ) ≤ Real.pi),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [intervalIntegral.integral_of_le pi_le]
  linarith [integral_mono_ae hind_int hψ_int.1 hind_le]

private lemma cex31Spec_ae : ∀ᵐ ω ∂Iocπ, (cex31F ω).IsPositive ∧ (cex31G ω).IsPositive ∧
    cex31PInv ω ∘L combinedDensity 1 cex31F cex31G ω = 1 ∧
    combinedDensity 1 cex31F cex31G ω ∘L cex31PInv ω = 1 := by
  filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω0, hexp⟩
  have hpos : 0 < ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa using hexp : cexp (I * ω) ≠ 1).symm))
  have hle2 : ‖(1 : ℂ) - cexp (I * ω)‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_cexp_I_mul_real]; norm_num)
  have hdiv : (1 : ℝ) ≤ 16 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 := by
    rw [one_le_div hpos]; nlinarith [norm_nonneg ((1 : ℂ) - cexp (I * ω))]
  have hcomb : combinedDensity 1 cex31F cex31G ω = ((16 * (incWeight 1 1 ω)⁻¹ : ℝ) : ℂ) • 1 := by
    simp only [combinedDensity_def, cex31F, cex31G, mul_one, ← add_smul]
    congr 1; rw [← ofReal_pow, ← ofReal_add,
      show (incWeight 1 1 ω)⁻¹ = ω ^ 2 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 by simp [incWeight_def]]
    congr 1; field_simp [hpos.ne']; ring
  have hw := incWeight_ne_zero (d := 1) hω0 hexp
  have hf_pos : (cex31F ω).IsPositive := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · change inner ℂ (cex31F ω x) y = inner ℂ x (cex31F ω y)
      simp only [cex31F_def, smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right,
        conj_ofReal]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, cex31F, smul_apply, one_apply_eq_self,
        inner_smul_left, conj_ofReal, RCLike.re_to_complex, re_ofReal_mul]
      exact mul_nonneg (mul_nonneg (sq_nonneg ω) (sub_nonneg.mpr hdiv))
        (by simpa [RCLike.re_to_complex] using inner_self_nonneg (𝕜 := ℂ) (x := x))
  refine ⟨hf_pos, ContinuousLinearMap.isPositive_one, ?_, ?_⟩
  · rw [hcomb, cex31PInv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      clm_comp_one, smul_smul, ← ofReal_mul,
      show (16 * (incWeight 1 1 ω)⁻¹) * ((16 : ℝ)⁻¹ * incWeight 1 1 ω) = 1 by field_simp [hw],
      ofReal_one, one_smul]
  · rw [hcomb, cex31PInv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      clm_comp_one, smul_smul, ← ofReal_mul,
      show ((16 : ℝ)⁻¹ * incWeight 1 1 ω) * (16 * (incWeight 1 1 ω)⁻¹) = 1 by field_simp [hw],
      ofReal_one, one_smul]

private lemma cex31_integrand_terms_eq {ω : ℝ} (hω0 : ω ≠ 0) (hexp : cexp (I * ω * (1 : ℕ)) ≠ 1) :
    (incWeight 1 1 ω)⁻¹ * (spectralPairing (cex31PInv ω ∘L cex31F ω ∘L cex31PInv ω)
        (cFRes cex31G cex31ATau cex31CTau ω) (cFRes cex31G cex31ATau cex31CTau ω)).re =
      16 - ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 ∧
    (spectralPairing (cex31PInv ω ∘L cex31G ω ∘L cex31PInv ω)
        (cGRes 1 1 cex31F cex31A cex31CTau ω) (cGRes 1 1 cex31F cex31A cex31CTau ω)).re =
      (incWeight 1 1 ω) ^ 2 := by
  have hnorm0 : ‖(1 : ℂ) - cexp (I * ω)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by simpa using hexp : cexp (I * ω) ≠ 1).symm)
  have hw0 : incWeight 1 1 ω ≠ 0 := incWeight_ne_zero (d := 1) hω0 hexp
  have he0 : spectralPairing (1 : HOp (Fin 2)) (stdBasis 0) (stdBasis 0) = 1 := by
    rw [spectralPairing_one, inner_stdBasis_left, stdBasis_self]
  have hcF : cFRes cex31G cex31ATau cex31CTau ω = (16 : ℂ) • stdBasis 0 := by
    simp only [cFRes_def, cex31G, cex31ATau, cex31CTau, transposeOp_one, one_apply_eq_self,
      ← add_smul]
    congr 1; ring
  have hcG : cGRes 1 1 cex31F cex31A cex31CTau ω = (16 * cexp (-I * ω)) • stdBasis 0 := by
    simp only [cGRes_def, cex31F, cex31A, cex31CTau, Nat.cast_one, mul_one, pow_one, neg_mul,
      transposeOp_smul, transposeOp_one, smul_apply, one_apply_eq_self, smul_smul, ← sub_smul]
    congr 1
    have hw_mul : (incWeight 1 1 ω : ℂ) *
        ((ω ^ 2 * (16 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 - 1) : ℝ) : ℂ) =
        16 - (‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 : ℂ) := by
      rw [← ofReal_mul, show incWeight 1 1 ω * (ω ^ 2 * (16 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 - 1)) =
          16 - ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 by
        rw [incWeight_def]; simp only [Nat.cast_one, mul_one]; field_simp [hω0, hnorm0]]
      push_cast; rfl
    have hm := mul_sub_cexp_conj 1 ω; simp only [Nat.cast_one, mul_one] at hm
    rw [hw_mul, ← hm]; ring_nf
  refine ⟨?_, ?_⟩
  · have hop : cex31PInv ω ∘L cex31F ω ∘L cex31PInv ω =
        ((((16 : ℝ)⁻¹ ^ 2 * incWeight 1 1 ω * (16 - ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2) : ℝ)) : ℂ) •
          1 := by
      simp only [cex31PInv, cex31F, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
        clm_comp_one, smul_smul, ← ofReal_mul]
      congr 2; rw [incWeight_def]; simp only [Nat.cast_one, mul_one]; field_simp [hω0, hnorm0]
    rw [hop, hcF, spectralPairing_op_smul, spectralPairing_smul_left, spectralPairing_smul_right,
      he0, mul_one, show (16 : ℂ) * star (16 : ℂ) = ((256 : ℝ) : ℂ) by norm_num, ← ofReal_mul,
      ofReal_re]
    field_simp [hw0]; ring
  · have hop : cex31PInv ω ∘L cex31G ω ∘L cex31PInv ω =
        ((((16 : ℝ)⁻¹ ^ 2 * (incWeight 1 1 ω) ^ 2 : ℝ)) : ℂ) • 1 := by
      simp only [cex31PInv, cex31G, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
        clm_comp_one, smul_smul, ← ofReal_mul]; congr 2; ring
    have hnorm16 : (16 * cexp (-I * ω)) * star (16 * cexp (-I * ω)) = ((256 : ℝ) : ℂ) := by
      rw [star_mul, show star (16 : ℂ) = 16 by norm_num, star_def, ← exp_conj]
      simp only [map_mul, map_neg, conj_I, conj_ofReal, neg_neg]
      calc 16 * cexp (-I * ω) * (cexp (I * ω) * 16)
          = 256 * (cexp (-I * ω) * cexp (I * ω)) := by ring
        _ = 256 := by rw [← exp_add, show -I * (ω : ℂ) + I * ω = 0 by ring, exp_zero, mul_one]
    rw [hop, hcG, spectralPairing_op_smul, spectralPairing_smul_left, spectralPairing_smul_right,
      he0, mul_one, ← mul_assoc _ (16 * _), mul_assoc (((16 : ℝ)⁻¹ ^ 2 * _ : ℝ) : ℂ), hnorm16,
      ← ofReal_mul, ofReal_re]; ring

/-- On `HVec (Fin 2)` (`n = 2`) with increment order `d = 1` and step `τ = 1`, all standing
positivity, invertibility, admissibility, orthogonality, and optimality hypotheses hold for
`cex31F` and `cex31G`, both the `4d` and printed `4n` MSE integrands are interval-integrable on
`[-π, π]`, and `printedTheorem31MSE` strictly exceeds the true `predictionMSE`. -/
theorem cex_theorem_3_1_printed_4n_ne_4d :
    let hStar := optimalSpectralChar 1 1 cex31G cex31PInv cex31A cex31ATau cex31CTau
    (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (cex31F ω).IsPositive ∧ (cex31G ω).IsPositive ∧
      cex31PInv ω ∘L combinedDensity 1 cex31F cex31G ω = 1 ∧
      combinedDensity 1 cex31F cex31G ω ∘L cex31PInv ω = 1) ∧
    IsOrthogonalToPast 1 1 cex31F cex31G cex31A cex31A hStar ∧
    IsPastAdmissible 1 1 hStar ∧
    (∀ h : ℝ → HVec (Fin 2), IsPastAdmissible 1 1 h →
      IntervalIntegrable (mseIntegrand 1 1 cex31F cex31G cex31A cex31A h)
        volume (-Real.pi) Real.pi →
      predictionMSE 1 1 cex31F cex31G cex31A cex31A hStar ≤
        predictionMSE 1 1 cex31F cex31G cex31A cex31A h) ∧
    IntervalIntegrable (fun ω ↦
      (incWeight 1 1 ω)⁻¹ * (spectralPairing (cex31PInv ω ∘L cex31F ω ∘L cex31PInv ω)
          (cFRes cex31G cex31ATau cex31CTau ω) (cFRes cex31G cex31ATau cex31CTau ω)).re +
      (‖(1 : ℂ) - cexp (I * ω * (1 : ℕ))‖ ^ (4 * 2) / ω ^ (4 * 2))⁻¹ *
        (spectralPairing (cex31PInv ω ∘L cex31G ω ∘L cex31PInv ω)
          (cGRes 1 1 cex31F cex31A cex31CTau ω) (cGRes 1 1 cex31F cex31A cex31CTau ω)).re)
      volume (-Real.pi) Real.pi ∧
    predictionMSE 1 1 cex31F cex31G cex31A cex31A hStar <
      printedTheorem31MSE 2 1 1 cex31F cex31G cex31PInv cex31A cex31ATau cex31CTau ∧
    printedTheorem31MSE 2 1 1 cex31F cex31G cex31PInv cex31A cex31ATau cex31CTau ≠
      predictionMSE 1 1 cex31F cex31G cex31A cex31A hStar := by
  intro hStar
  let a_seq : ℕ → HVec (Fin 2) := fun j ↦ if j = 0 then stdBasis 0 else 0
  let a_tau : ℕ → HVec (Fin 2) := fun j ↦
    if j = 0 then stdBasis 0 else if j = 1 then -stdBasis 0 else 0
  let c_seq : ℕ → HVec (Fin 2) := fun j ↦
    if j = 0 then (15 : ℂ) • stdBasis 0 else if j = 1 then stdBasis 0 else 0
  have hsum_fin : ∀ (M : ℕ) (x : ℕ → HVec (Fin 2)), (∀ j, M < j → x j = 0) →
      Summable fun j ↦ ‖x j‖ := fun M x hx ↦
    summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; simp [hx j hj]
  have ha_sum := hsum_fin 0 a_seq fun j hj ↦ by simp [a_seq, show j ≠ 0 by omega]
  have hat_sum := hsum_fin 1 a_tau fun j hj ↦ by
    simp [a_tau, show j ≠ 0 by omega, show j ≠ 1 by omega]
  have hc_sum := hsum_fin 1 c_seq fun j hj ↦ by
    simp [c_seq, show j ≠ 0 by omega, show j ≠ 1 by omega]
  have hA_ser : cex31A = trigSeries a_seq := by
    funext ω; rw [cex31A, trigSeries_def, tsum_eq_sum (s := Finset.range 1) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; simp [a_seq, show j ≠ 0 by omega]]; simp [a_seq]
  have hAt_ser : cex31ATau = trigSeries a_tau := by
    funext ω; rw [cex31ATau, trigSeries_def, tsum_eq_sum (s := Finset.range 2) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; simp [a_tau, show j ≠ 0 by omega, show j ≠ 1 by omega],
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [a_tau, sub_eq_add_neg, add_smul, neg_smul]
  have hC_ser : cex31CTau = trigSeries c_seq := by
    funext ω; rw [cex31CTau, trigSeries_def, tsum_eq_sum (s := Finset.range 2) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; simp [c_seq, show j ≠ 0 by omega, show j ≠ 1 by omega],
      Finset.sum_range_succ, Finset.sum_range_one]; simp [c_seq, add_smul]
  have hA_ae : ∀ᵐ ω ∂Iocπ, cex31ATau ω = (1 - cexp (I * ω * (1 : ℕ))) ^ 1 • cex31A ω :=
    Eventually.of_forall fun ω ↦ by simp [cex31ATau, cex31A]
  have hP_ae : (fun ω : ℝ ↦ ((incWeight 1 1 ω)⁻¹ : ℂ) • cex31PInv ω) =ᵐ[uIocπ]
      fun _ ↦ ((16 : ℂ)⁻¹ • (1 : HOp (Fin 2))) := by
    dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
    filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω, hexp⟩
    rw [cex31PInv, smul_smul, ← ofReal_inv, ← ofReal_mul,
      show (incWeight 1 1 ω)⁻¹ * ((16 : ℝ)⁻¹ * incWeight 1 1 ω) = (16 : ℝ)⁻¹ by
        field_simp [incWeight_ne_zero (d := 1) hω hexp]]; simp
  have hP_int : IIπ (fun ω ↦ ((incWeight 1 1 ω)⁻¹ : ℂ) • cex31PInv ω) :=
    intervalIntegrable_const.congr_ae hP_ae.symm
  have hT_int : IIπ (fun ω ↦ ((incWeight 1 1 ω)⁻¹ : ℂ) • (cex31G ω ∘L cex31PInv ω)) := by
    simpa [cex31G, clm_one_comp] using hP_int
  have hQ_ae : (fun ω : ℝ ↦ cex31F ω ∘L cex31PInv ω ∘L cex31G ω) =ᵐ[uIocπ] fun ω ↦
      (((1 : ℝ) - ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 / 16 : ℝ) : ℂ) • (1 : HOp (Fin 2)) := by
    dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
    filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨_, hexp⟩
    have hn1 : ‖(1 : ℂ) - cexp (I * ω)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by simpa using hexp : cexp (I * ω) ≠ 1).symm)
    simp only [cex31F, cex31PInv, cex31G, clm_comp_one, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, smul_smul, ← ofReal_mul]
    congr 2; simp only [incWeight_def, Nat.cast_one, mul_one]; field_simp [hn1]
  have hQ_int : IIπ (fun ω ↦ cex31F ω ∘L cex31PInv ω ∘L cex31G ω) :=
    ((by fun_prop : Continuous fun ω : ℝ ↦
      (((1 : ℝ) - ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 / 16 : ℝ) : ℂ) •
        (1 : HOp (Fin 2))).intervalIntegrable _ _).congr_ae hQ_ae.symm
  have hdiag : ∀ (l : ℕ) (x : ℕ → HVec (Fin 2)),
      ∑' j : ℕ, pBlock 1 1 cex31PInv l j (x j) = (16 : ℂ)⁻¹ • x l := fun l x ↦ by
    have hpb : ∀ j : ℕ, pBlock 1 1 cex31PInv l j (x j) = if j = l then (16 : ℂ)⁻¹ • x l else 0 :=
      fun j ↦ by
        have hae : (fun ω : ℝ ↦ (cexp (I * ω * ((j : ℤ) - (l : ℤ))) * ((incWeight 1 1 ω)⁻¹ : ℂ)) •
              transposeOp (cex31PInv ω)) =ᵐ[uIocπ] fun ω ↦ cexp (I * ω * ((j : ℤ) - (l : ℤ))) •
              ((16 : ℂ)⁻¹ • (1 : HOp (Fin 2))) := hP_ae.mono fun ω hω ↦ by
          dsimp only at hω ⊢; rw [← smul_smul, ← transposeOp_smul]
          exact congrArg (cexp (I * ω * ((j : ℤ) - (l : ℤ))) • transposeOp ·) hω |>.trans
            (by rw [transposeOp_smul, transposeOp_one])
        rw [pBlock_def, intervalIntegral.integral_congr_ae_restrict hae,
          intervalIntegral.integral_smul_const, ← Int.cast_sub, integral_cexp_int_mul]
        by_cases hjl : j = l
        · subst hjl; simp only [sub_self, ↓reduceIte, smul_smul, smul_apply, one_apply_eq_self]
          congr 1; field_simp [Real.pi_ne_zero]
        · simp [show ¬ ((j : ℤ) - (l : ℤ) = 0) by omega, hjl]
    simp_rw [hpb]; exact tsum_ite_eq l fun _ ↦ (16 : ℂ)⁻¹ • x l
  have hsolve : ∀ l : ℕ, a_seq l - ∑' j : ℕ, tBlock 1 1 cex31G cex31PInv l j (a_tau j) =
      ∑' j : ℕ, pBlock 1 1 cex31PInv l j (c_seq j) := fun l ↦ by
    simp_rw [show ∀ j, tBlock 1 1 cex31G cex31PInv l j = pBlock 1 1 cex31PInv l j from
      fun j ↦ by simp [tBlock_def, pBlock_def, cex31G, clm_one_comp], hdiag]
    rcases l with _ | _ | l
    · dsimp [a_seq, a_tau, c_seq]; simp only [smul_smul]; module
    · dsimp [a_seq, a_tau, c_seq]; simp only [zero_sub, smul_neg, neg_neg]
    · dsimp [a_seq, a_tau, c_seq]; simp
  let baseF : ℝ → ℝ := fun ω ↦ 16 - ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2
  have hbaseF_int : IIπ baseF := (by fun_prop : Continuous baseF).intervalIntegrable _ _
  have hae4d : (fun ω : ℝ ↦
      (incWeight 1 1 ω)⁻¹ * (spectralPairing (cex31PInv ω ∘L cex31F ω ∘L cex31PInv ω)
          (cFRes cex31G cex31ATau cex31CTau ω) (cFRes cex31G cex31ATau cex31CTau ω)).re +
      (incWeight 1 1 ω)⁻¹ ^ 2 * (spectralPairing (cex31PInv ω ∘L cex31G ω ∘L cex31PInv ω)
          (cGRes 1 1 cex31F cex31A cex31CTau ω) (cGRes 1 1 cex31F cex31A cex31CTau ω)).re)
      =ᵐ[uIocπ] fun ω ↦ baseF ω + 1 := by
    dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
    filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω0, hexp⟩
    obtain ⟨ht1, ht2⟩ := cex31_integrand_terms_eq hω0 hexp
    have hw0 : incWeight 1 1 ω ≠ 0 := incWeight_ne_zero (d := 1) hω0 hexp
    rw [ht1, ht2, show (incWeight 1 1 ω)⁻¹ ^ 2 * (incWeight 1 1 ω) ^ 2 = 1 by field_simp [hw0]]
  have hae4n : (fun ω : ℝ ↦
      (incWeight 1 1 ω)⁻¹ * (spectralPairing (cex31PInv ω ∘L cex31F ω ∘L cex31PInv ω)
          (cFRes cex31G cex31ATau cex31CTau ω) (cFRes cex31G cex31ATau cex31CTau ω)).re +
      (‖(1 : ℂ) - cexp (I * ω * (1 : ℕ))‖ ^ (4 * 2) / ω ^ (4 * 2))⁻¹ *
        (spectralPairing (cex31PInv ω ∘L cex31G ω ∘L cex31PInv ω)
          (cGRes 1 1 cex31F cex31A cex31CTau ω) (cGRes 1 1 cex31F cex31A cex31CTau ω)).re)
      =ᵐ[uIocπ] fun ω ↦ baseF ω + (incWeight 1 1 ω)⁻¹ ^ 2 := by
    dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
    filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω0, hexp⟩
    obtain ⟨ht1, ht2⟩ := cex31_integrand_terms_eq hω0 hexp
    have hw0 : incWeight 1 1 ω ≠ 0 := incWeight_ne_zero (d := 1) hω0 hexp
    have hw4 : (‖(1 : ℂ) - cexp (I * ω * (1 : ℕ))‖ ^ (4 * 2) / ω ^ (4 * 2))⁻¹ =
        (incWeight 1 1 ω)⁻¹ ^ 4 := by
      rw [incWeight_def]; simp only [Nat.cast_one, mul_one, inv_div, div_pow, ← pow_mul]
    rw [ht1, ht2, hw4]; congr 1; field_simp [hw0]
  have hpInv_sa : ∀ᵐ ω ∂Iocπ, IsSelfAdjoint (cex31PInv ω) :=
    cex31Spec_ae.mono fun _ h ↦ pInv_isSelfAdjoint_of_inv h.1 h.2.1 h.2.2.1
  have hmse_eq := theorem_3_1_mse_integral_eq (f' := cex31F) (g' := cex31G) (B := cex31A)
    (C_tau := cex31CTau) Nat.one_pos hpInv_sa (cex31Spec_ae.mono fun _ h ↦ h.2.2.2) hA_ae
  have hlt : predictionMSE 1 1 cex31F cex31G cex31A cex31A hStar <
      printedTheorem31MSE 2 1 1 cex31F cex31G cex31PInv cex31A cex31ATau cex31CTau := by
    dsimp only [hStar]; rw [hmse_eq, printedTheorem31MSE,
      intervalIntegral.integral_congr_ae_restrict hae4d,
      intervalIntegral.integral_congr_ae_restrict hae4n,
      intervalIntegral.integral_add hbaseF_int intervalIntegrable_const,
      intervalIntegral.integral_add hbaseF_int intervalIntegrable_incWeight_inv_sq]
    have hdiff : ∫ ω in (-Real.pi)..Real.pi, (1 : ℝ) <
        ∫ ω in (-Real.pi)..Real.pi, (incWeight 1 1 ω)⁻¹ ^ 2 := by
      have hpos := integral_incWeight_inv_sq_sub_one_pos
      rw [intervalIntegral.integral_sub intervalIntegrable_incWeight_inv_sq
        intervalIntegrable_const] at hpos
      linarith
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  refine ⟨cex31Spec_ae,
    theorem_3_1_isOrthogonalToPast (B := cex31A) Nat.one_pos hc_sum hC_ser
      (cex31Spec_ae.mono fun _ h ↦ h.2.2.1) hA_ae,
    theorem_3_1_isPastAdmissible Nat.one_pos ha_sum hat_sum hc_sum hA_ser hAt_ser
      hC_ser hP_int hT_int hsolve,
    fun h hh_adm hh_int ↦ theorem_3_1_pythagorean_optimality Nat.one_pos ha_sum ha_sum hat_sum
      hc_sum hA_ser hA_ser hAt_ser hC_ser cex31Spec_ae hA_ae hP_int hT_int hQ_int hsolve hh_adm
      hh_int,
    (hbaseF_int.add intervalIntegrable_incWeight_inv_sq).congr_ae hae4n.symm, hlt, hlt.ne'⟩

end Counterexample4nVs4d

end Papers.arxiv_2401_08642
