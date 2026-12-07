module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Babu, Christos Masouros,
   Constantinos B. Papadias, Yonina C. Eldar, "Precoding for Multi-Cell ISAC: from Coordinated
   Beamforming to Coordinated Multipoint and Bi-Static Sensing", arXiv:2402.18387 (v1),
   https://arxiv.org/abs/2402.18387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2402_18387.FisherInformation
public import Papers.arxiv_2402_18387.SymbolLevelPrecoding
public import Papers.arxiv_2402_18387.SystemModel

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Symbol-Level Precoding Algorithm Monotonicity, CI-Cone SINR Bounds, and Complexity

This module complements `Papers.arxiv_2402_18387.SymbolLevelPrecoding` by formalizing the
complete Eq. (45) symbol-level signal expansion, constructive-interference (CI) cone SINR lower
bounds for `(P3)` and `(P4)`, the alternating optimization monotonicity and max-update rule for
CBF-SLP `(P3.A)`/`(P3.B)`, monotonicity of Section V IPM iteration complexity in variables and
constraints, and an explicit non-vacuity witness for CBF-SLP alternating optimization.

## Main declarations

- **Eq. (45) Expansion & CI-Cone SINR Ratio Bounds**:
  `Papers.arxiv_2402_18387.vecTransposeMul_slpTxSymbol`,
  `Papers.arxiv_2402_18387.inCiCone_cbf_sinr_le`,
  `Papers.arxiv_2402_18387.inCiCone_comp_sinr_le`,
  `Papers.arxiv_2402_18387.cbfP3Feasible_sinr_le`,
  `Papers.arxiv_2402_18387.compP4SdrFeasible_sinr_le`.
- **CBF-SLP Alternating Optimization Monotonicity**:
  `Papers.arxiv_2402_18387.IsAlgo1CbfSlpStep`,
  `Papers.arxiv_2402_18387.algo1CbfSlp_step_le`,
  `Papers.arxiv_2402_18387.algo1CbfSlp_max_update_le`,
  `Papers.arxiv_2402_18387.algo1CbfSlp_monotone`.
- **IPM Complexity Monotonicity (Section V)**:
  `Papers.arxiv_2402_18387.ipmIterComplexity_mono_constraints`,
  `Papers.arxiv_2402_18387.ipmIterComplexity_mono_vars`.
- **Non-Vacuity Witness**:
  `Papers.arxiv_2402_18387.algo1CbfSlp_step_nonvacuous`.

## Source correspondence

- Equation (45): `vecTransposeMul_slpTxSymbol`.
- Equations (46), (48e), (60)–(61):
  `inCiCone_cbf_sinr_le`, `inCiCone_comp_sinr_le`, `cbfP3Feasible_sinr_le`,
  `compP4SdrFeasible_sinr_le`.
- Section IV-B alternating optimization (`(P3.A)` / `(P3.B)`): `IsAlgo1CbfSlpStep`,
  `algo1CbfSlp_step_le`, `algo1CbfSlp_max_update_le`, `algo1CbfSlp_monotone`,
  `algo1CbfSlp_step_nonvacuous`.
- Section V, Equation (63): `ipmIterComplexity_mono_constraints`, `ipmIterComplexity_mono_vars`.
-/

public section

open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2402_18387

/-! ### 1. Complete Eq. (45) Expansion and CI-Cone SINR Ratio Lower Bounds -/

section CiConeSinrBounds

/-- Complete three-way symbol-level signal expansion of Eq. (45): factoring the `k`-th M-PSK
constellation symbol `d * e^{j φ_k}` out of `∑_l (hᵀ w_l) (d * e^{j φ_l})` gives both
`(hᵀ x_s) * d` and `((e^{-j φ_k} h)ᵀ x_s) * (d * e^{j φ_k})`. -/
theorem vecTransposeMul_slpTxSymbol {K n : ℕ} (h : EuclideanSpace ℂ (Fin n))
    (w : Fin K → EuclideanSpace ℂ (Fin n)) (φ : Fin K → ℝ) (d : ℂ) (k : Fin K) :
    (∑ l : Fin K, vecTransposeMul h (w l) * (d * Complex.exp (Complex.I * (φ l : ℂ)))) =
      vecTransposeMul h (slpTxSymbol w φ) * d ∧
    vecTransposeMul h (slpTxSymbol w φ) * d =
      vecTransposeMul (phaseRotateVec (-φ k) h) (slpTxSymbol w φ) *
        (d * Complex.exp (Complex.I * (φ k : ℂ))) := by
  have hvec_sum : ∀ (st : Finset (Fin K)) (f : Fin K → EuclideanSpace ℂ (Fin n)),
      vecTransposeMul h (∑ l ∈ st, f l) = ∑ l ∈ st, vecTransposeMul h (f l) := by
    intro st f
    induction st using Finset.cons_induction with
    | empty => simp [vecTransposeMul_def]
    | cons a st ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      simp only [vecTransposeMul_def, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  have hsum : vecTransposeMul h (slpTxSymbol w φ) =
      ∑ l : Fin K, vecTransposeMul h (w l) * Complex.exp (Complex.I * (φ l : ℂ)) := by
    rw [slpTxSymbol_def, hvec_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [phaseRotateVec_def, vecTransposeMul_smul_right, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · rw [slp_rxSignal_eq h w φ k]
    ring

/-- Multi-cell CBF constructive-interference SINR lower bound: whenever `4 ≤ Mpsk`, `0 ≤ γ'`,
`0 < σCSq`, and `0 ≤ interf`, the CI cone condition `inCiCone z (γ' * √(σCSq + interf)) tan(π/M)`
implies `γ' ^ 2 ≤ ‖z‖ ^ 2 / (σCSq + interf)`. -/
theorem inCiCone_cbf_sinr_le {Mpsk : ℕ} (hM : 4 ≤ Mpsk) (z : ℂ)
    {γ' σCSq interf : ℝ} (hγ : 0 ≤ γ') (hσ : 0 < σCSq) (hinterf : 0 ≤ interf)
    (hci : inCiCone z (γ' * Real.sqrt (σCSq + interf)) (Real.tan (mpskAngle Mpsk))) :
    γ' ^ 2 ≤ ‖z‖ ^ 2 / (σCSq + interf) := by
  have hsq := (inCiCone_sinr_lower_bound hM z (sq_nonneg γ') (Real.sqrt_nonneg (σCSq + interf))
    (by simpa [Real.sqrt_sq hγ] using hci)).2
  have hden : 0 < σCSq + interf := add_pos_of_pos_of_nonneg hσ hinterf
  rw [Real.sq_sqrt hden.le] at hsq
  exact (le_div_iff₀ hden).mpr hsq

/-- CoMP constructive-interference SINR lower bound (`interf = 0`): whenever `4 ≤ Mpsk`, `0 ≤ γ'`,
and `0 < σCSq`, `inCiCone z (γ' * √σCSq) tan(π/M)` implies `γ' ^ 2 ≤ ‖z‖ ^ 2 / σCSq`. -/
theorem inCiCone_comp_sinr_le {Mpsk : ℕ} (hM : 4 ≤ Mpsk) (z : ℂ)
    {γ' σCSq : ℝ} (hγ : 0 ≤ γ') (hσ : 0 < σCSq)
    (hci : inCiCone z (γ' * Real.sqrt σCSq) (Real.tan (mpskAngle Mpsk))) :
    γ' ^ 2 ≤ ‖z‖ ^ 2 / σCSq := by
  simpa using inCiCone_cbf_sinr_le hM z hγ hσ le_rfl (by simpa using hci)

/-- Every feasible solution to `(P3)` guarantees received SINR `≥ γ'^2` at every user `U_{mk}`,
slot `s`, and CSI perturbation `e ∈ csiBall Ntx δ`. -/
theorem cbfP3Feasible_sinr_le {J K Ntx Nrx L Mpsk : ℕ} (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (δ Pleak Pt : ℝ)
    (x : Fin J → Fin L → EuclideanSpace ℂ (Fin Ntx))
    (R : Fin J → Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (t : Fin J → Fin 3 → ℝ) (γ' : ℝ)
    (hM : 4 ≤ Mpsk) (hσ : 0 < ch.sigmaCSq)
    (hfeas : CbfP3Feasible J K Ntx Nrx L Mpsk ch φ σRSq G α a adot vSteer vdot δ Pleak Pt x R t γ')
    (m : Fin J) (k : Fin K) (s : Fin L) {e : EuclideanSpace ℂ (Fin Ntx)} (he : e ∈ csiBall Ntx δ) :
    γ' ^ 2 ≤
      ‖vecTransposeMul (phaseRotateVec (-φ m k s) (ch.h m m k + e)) (x m s)‖ ^ 2 /
        (ch.sigmaCSq + ∑ n ∈ Finset.univ.erase m,
          ‖vecTransposeMul (phaseRotateVec (-φ n k s) (ch.h n m k + e)) (x n s)‖ ^ 2) := by
  rw [CbfP3Feasible_def] at hfeas
  exact inCiCone_cbf_sinr_le hM _ hfeas.1 hσ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (hfeas.2.2.2.2.2 m k s e he)

/-- Every SDR feasible solution to `(P4)` guarantees received SINR `≥ γ'^2` at every virtual user
`k`, slot `s`, and CSI perturbation `e ∈ compCsiBall J Ntx δ`. -/
theorem compP4SdrFeasible_sinr_le {J K Ntx Nrx L Mpsk : ℕ} (ch : CompChannel J K Ntx)
    (φ : Fin (J * K) → Fin L → ℝ) (σRSq : ℝ) (α : Fin J → Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (δ Pt : ℝ) (x : Fin L → EuclideanSpace ℂ (Fin (J * Ntx)))
    (R : Fin L → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) (t : Fin J → Fin 3 → ℝ) (f γ' : ℝ)
    (hM : 4 ≤ Mpsk) (hσ : 0 < ch.sigmaCSq) (hδ : 0 ≤ δ)
    (hfeas : CompP4SdrFeasible J K Ntx Nrx L Mpsk ch φ σRSq α a adot v vdot δ Pt x R t f γ')
    (k : Fin (J * K)) (s : Fin L) {e : EuclideanSpace ℂ (Fin (J * Ntx))}
    (he : e ∈ compCsiBall J Ntx δ) :
    γ' ^ 2 ≤
      ‖vecTransposeMul (phaseRotateVec (-φ k s) (ch.h k + e)) (x s)‖ ^ 2 / ch.sigmaCSq := by
  have hfeas' := hfeas
  rw [CompP4SdrFeasible_def] at hfeas'
  exact inCiCone_comp_sinr_le hM _ hfeas'.1 hσ (compP4_implies_robustCi hδ hfeas k s e he)

end CiConeSinrBounds

/-! ### 2. CBF-SLP Alternating Optimization `(P3.B) → (P3.A)` Monotonicity -/

section CbfSlpAlgorithm

/-- One alternating optimization iteration `(P3.B) → (P3.A)` for BS `m` in CBF-SLP mode over
the iterate tuple `(Iinter, Pleak, x, R, t, γ')`. -/
@[expose] def IsAlgo1CbfSlpStep {J K Ntx Nrx L : ℕ} (Mpsk : ℕ) (m : Fin J)
    (ch : CbfChannel J K Ntx) (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ Pt ρ nfR nfC : ℝ)
    (Iinter₁ Pleak₁ : ℝ) (x₁ : Fin L → EuclideanSpace ℂ (Fin Ntx))
    (R₁ : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) (t₁ : Fin 3 → ℝ) (γ'₁ : ℝ)
    (Iinter₂ Pleak₂ : ℝ) (x₂ : Fin L → EuclideanSpace ℂ (Fin Ntx))
    (R₂ : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) (t₂ : Fin 3 → ℝ) (γ'₂ : ℝ) : Prop :=
  CbfP3ASdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot Rother
    δ Iinter₁ Pleak₁ Pt x₁ R₁ t₁ γ'₁ ∧
  CbfP3ASdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot Rother
    δ Iinter₂ Pleak₂ Pt x₂ R₂ t₂ γ'₂ ∧
  ∃ (x_B : Fin L → EuclideanSpace ℂ (Fin Ntx)) (R_B : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (Iinter_m : ℝ),
    CbfP3BSdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot Rother
      t₁ γ'₁ δ Iinter₁ Pt x_B R_B Pleak₂ Iinter_m ∧
    0 ≤ Iinter_m ∧ Iinter_m ≤ Iinter₂ ∧ Iinter₂ ≤ Iinter₁ ∧
    (∀ x' R' t' γ'', CbfP3ASdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
      Rother δ Iinter₂ Pleak₂ Pt x' R' t' γ'' →
      slpObjective ρ nfR nfC (t' 0) γ'' ≤ slpObjective ρ nfR nfC (t₂ 0) γ'₂)

theorem IsAlgo1CbfSlpStep_def {J K Ntx Nrx L : ℕ} (Mpsk : ℕ) (m : Fin J)
    (ch : CbfChannel J K Ntx) (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ Pt ρ nfR nfC : ℝ)
    (Iinter₁ Pleak₁ : ℝ) (x₁ : Fin L → EuclideanSpace ℂ (Fin Ntx))
    (R₁ : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) (t₁ : Fin 3 → ℝ) (γ'₁ : ℝ)
    (Iinter₂ Pleak₂ : ℝ) (x₂ : Fin L → EuclideanSpace ℂ (Fin Ntx))
    (R₂ : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) (t₂ : Fin 3 → ℝ) (γ'₂ : ℝ) :
    IsAlgo1CbfSlpStep Mpsk m ch φ σRSq G α a adot vSteer vdot Rother δ Pt ρ nfR nfC
        Iinter₁ Pleak₁ x₁ R₁ t₁ γ'₁ Iinter₂ Pleak₂ x₂ R₂ t₂ γ'₂ =
      (CbfP3ASdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot Rother
          δ Iinter₁ Pleak₁ Pt x₁ R₁ t₁ γ'₁ ∧
        CbfP3ASdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot Rother
          δ Iinter₂ Pleak₂ Pt x₂ R₂ t₂ γ'₂ ∧
        ∃ (x_B : Fin L → EuclideanSpace ℂ (Fin Ntx)) (R_B : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ)
          (Iinter_m : ℝ),
          CbfP3BSdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot Rother
            t₁ γ'₁ δ Iinter₁ Pt x_B R_B Pleak₂ Iinter_m ∧
          0 ≤ Iinter_m ∧ Iinter_m ≤ Iinter₂ ∧ Iinter₂ ≤ Iinter₁ ∧
          (∀ x' R' t' γ'', CbfP3ASdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
            Rother δ Iinter₂ Pleak₂ Pt x' R' t' γ'' →
            slpObjective ρ nfR nfC (t' 0) γ'' ≤ slpObjective ρ nfR nfC (t₂ 0) γ'₂)) := rfl

private lemma socpCiCond_mono_thresh {n : ℕ} (h x : EuclideanSpace ℂ (Fin n)) (r : ℝ)
    {thresh₁ thresh₂ tanPsi : ℝ} (htan : 0 ≤ tanPsi) (hle : thresh₁ ≤ thresh₂)
    (hsocp : socpCiCond h x r thresh₂ tanPsi) : socpCiCond h x r thresh₁ tanPsi := by
  rw [socpCiCond_def] at hsocp ⊢
  have hmul : thresh₁ * tanPsi ≤ thresh₂ * tanPsi := mul_le_mul_of_nonneg_right hle htan
  exact ⟨by linarith [hsocp.1], by linarith [hsocp.2]⟩

/-- Single-step objective improvement in CBF-SLP alternating optimization `(P3.B) → (P3.A)`
for M-PSK constellations (`Mpsk ≥ 4`). -/
theorem algo1CbfSlp_step_le {J K Ntx Nrx L Mpsk : ℕ} (hM : 4 ≤ Mpsk)
    {m : Fin J} {ch : CbfChannel J K Ntx}
    {φ : Fin J → Fin K → Fin L → ℝ} {σRSq : ℝ}
    {G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ} {α : Fin J → ℂ}
    {a adot : Fin J → Fin Nrx → ℂ} {vSteer : Fin J → Fin J → Fin Ntx → ℂ}
    {vdot : Fin J → Fin Ntx → ℂ} {Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ}
    {δ Pt ρ nfR nfC : ℝ}
    {Iinter₁ Pleak₁ : ℝ} {x₁ : Fin L → EuclideanSpace ℂ (Fin Ntx)}
    {R₁ : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ} {t₁ : Fin 3 → ℝ} {γ'₁ : ℝ}
    {Iinter₂ Pleak₂ : ℝ} {x₂ : Fin L → EuclideanSpace ℂ (Fin Ntx)}
    {R₂ : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ} {t₂ : Fin 3 → ℝ} {γ'₂ : ℝ}
    (hstep : IsAlgo1CbfSlpStep Mpsk m ch φ σRSq G α a adot vSteer vdot Rother δ Pt ρ nfR nfC
      Iinter₁ Pleak₁ x₁ R₁ t₁ γ'₁ Iinter₂ Pleak₂ x₂ R₂ t₂ γ'₂) :
    slpObjective ρ nfR nfC (t₁ 0) γ'₁ ≤ slpObjective ρ nfR nfC (t₂ 0) γ'₂ := by
  rw [IsAlgo1CbfSlpStep_def] at hstep
  rcases hstep with ⟨hA₁, _, x_B, R_B, Iinter_m, hB, hm_nn, hm_le, hI_le, hA_opt⟩
  rw [CbfP3ASdrFeasible_def] at hA₁
  rw [CbfP3BSdrFeasible_def] at hB
  rcases hB with ⟨hfim, hci, hici, _, hleak, hpow, hschur⟩
  have hγ₁ : 0 ≤ γ'₁ := hA₁.1
  have hI₂_nn : 0 ≤ Iinter₂ := hm_nn.trans hm_le
  have hsq : Iinter₂ ^ 2 ≤ Iinter₁ ^ 2 :=
    (sq_le_sq₀ hI₂_nn (hI₂_nn.trans hI_le)).mpr hI_le
  have hthresh : γ'₁ * Real.sqrt (ch.sigmaCSq + Iinter₂ ^ 2) ≤
      γ'₁ * Real.sqrt (ch.sigmaCSq + Iinter₁ ^ 2) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add le_rfl hsq)) hγ₁
  refine hA_opt x_B R_B t₁ γ'₁ ?_
  rw [CbfP3ASdrFeasible_def]
  refine ⟨hγ₁, hfim, hleak, hpow, hschur, fun k s ↦ ?_, fun n hn k s ↦ ?_⟩
  · exact socpCiCond_mono_thresh _ _ _ (mpskAngle_tan_pos hM).le hthresh (hci k s)
  · exact (hici n hn k s).trans (div_le_div_of_nonneg_right hm_le (Real.sqrt_nonneg _))

/-- CBF-SLP max-update rule (Section IV-B): setting `Iinter₂ = max_m Iinter_m(m)` satisfies
`0 ≤ Iinter_m(m)`, `Iinter_m(m) ≤ Iinter₂`, and `Iinter₂ ≤ Iinter₁` whenever `J ≥ 2`, `K ≥ 1`,
`L ≥ 1`, `0 ≤ δ`, and every BS's `(P3.B)` solution is feasible. -/
theorem algo1CbfSlp_max_update_le {J K Ntx Nrx L Mpsk : ℕ} (hJ : 2 ≤ J) (hK : 0 < K) (hL : 0 < L)
    {ch : CbfChannel J K Ntx} (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    {tStar : Fin J → Fin 3 → ℝ} {γ'Star : Fin J → ℝ} {δ Iinter₁ Pt : ℝ} (hδ : 0 ≤ δ)
    {x_B : Fin J → Fin L → EuclideanSpace ℂ (Fin Ntx)}
    {R_B : Fin J → Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ}
    {Pleak_m Iinter_m : Fin J → ℝ}
    (hB : ∀ m : Fin J, CbfP3BSdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
      Rother (tStar m) (γ'Star m) δ Iinter₁ Pt (x_B m) (R_B m) (Pleak_m m) (Iinter_m m)) :
    let hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let Iinter₂ := Finset.univ.sup' hne Iinter_m
    (∀ m : Fin J, 0 ≤ Iinter_m m) ∧ (∀ m : Fin J, Iinter_m m ≤ Iinter₂) ∧ Iinter₂ ≤ Iinter₁ := by
  intro hne Iinter₂
  have hnn : ∀ m : Fin J, 0 ≤ Iinter_m m := fun m ↦ by
    have hm := hB m
    rw [CbfP3BSdrFeasible_def] at hm
    have hcard : 0 < (Finset.univ.erase m).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]; omega
    obtain ⟨n, hn⟩ := Finset.card_pos.mp hcard
    have hici := hm.2.2.1 n hn ⟨0, hK⟩ ⟨0, hL⟩
    have hlhs : 0 ≤
        ‖vecTransposeMul (phaseRotateVec (-φ m ⟨0, hK⟩ ⟨0, hL⟩) (ch.h m n ⟨0, hK⟩))
          (x_B m ⟨0, hL⟩)‖ + δ * ‖x_B m ⟨0, hL⟩‖ :=
      add_nonneg (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))
    have hsqrt_pos : 0 < Real.sqrt ((J - 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < J - 1))
    exact (div_nonneg_iff.mp (hlhs.trans hici)).elim (fun h ↦ h.1)
      (fun h ↦ absurd h.2 (not_le.mpr hsqrt_pos))
  refine ⟨hnn, fun m ↦ Finset.le_sup' Iinter_m (Finset.mem_univ m),
    Finset.sup'_le hne Iinter_m fun m _ ↦ ?_⟩
  have hm := hB m
  rw [CbfP3BSdrFeasible_def] at hm
  exact hm.2.2.2.1

/-- **CBF-SLP Algorithm 1 Monotonicity**: along any sequence of alternating `(P3.B)` and `(P3.A)`
solves, the CBF-SLP objective `slpObjective` is monotone non-decreasing (`Mpsk ≥ 4`). -/
theorem algo1CbfSlp_monotone {J K Ntx Nrx L Mpsk : ℕ} (hM : 4 ≤ Mpsk) (m : Fin J)
    (ch : CbfChannel J K Ntx) (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ Pt ρ nfR nfC : ℝ) (Iinter Pleak : ℕ → ℝ)
    (x : ℕ → Fin L → EuclideanSpace ℂ (Fin Ntx))
    (R : ℕ → Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (t : ℕ → Fin 3 → ℝ) (γ' : ℕ → ℝ)
    (hseq : ∀ n : ℕ, IsAlgo1CbfSlpStep Mpsk m ch φ σRSq G α a adot vSteer vdot Rother δ Pt ρ nfR nfC
      (Iinter n) (Pleak n) (x n) (R n) (t n) (γ' n)
      (Iinter (n + 1)) (Pleak (n + 1)) (x (n + 1)) (R (n + 1)) (t (n + 1)) (γ' (n + 1))) :
    Monotone (fun n : ℕ ↦ slpObjective ρ nfR nfC (t n 0) (γ' n)) :=
  monotone_nat_of_le_succ fun n ↦ algo1CbfSlp_step_le hM (hseq n)

end CbfSlpAlgorithm

/-! ### 3. Section V IPM Complexity Monotonicity -/

section ComplexityMonotonicity

/-- Monotonicity of IPM per-iteration complexity `ipmIterComplexity V C ε` (Eq. (63)) with
respect to the number of constraints `C` for `0 < ε ≤ 1`. -/
theorem ipmIterComplexity_mono_constraints (V : ℕ) {C₁ C₂ : ℕ} (hC : C₁ ≤ C₂)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ipmIterComplexity V C₁ ε ≤ ipmIterComplexity V C₂ ε := by
  rw [ipmIterComplexity_def, ipmIterComplexity_def]
  have hC_real : (C₁ : ℝ) ≤ (C₂ : ℝ) := Nat.cast_le.mpr hC
  have hrpow : (C₁ : ℝ) ^ (2.7 : ℝ) ≤ (C₂ : ℝ) ^ (2.7 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg C₁) hC_real (by norm_num)
  have hmul : (C₁ : ℝ) * (V : ℝ) ^ 2 ≤ (C₂ : ℝ) * (V : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hC_real (sq_nonneg _)
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε0 hε1)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hmul hrpow) le_rfl) (Real.sqrt_nonneg _))
    hlog

/-- Monotonicity of IPM per-iteration complexity `ipmIterComplexity V C ε` (Eq. (63)) with
respect to the number of variables `V` for `0 < ε ≤ 1`. -/
theorem ipmIterComplexity_mono_vars {V₁ V₂ : ℕ} (hV : V₁ ≤ V₂) (C : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ipmIterComplexity V₁ C ε ≤ ipmIterComplexity V₂ C ε := by
  rw [ipmIterComplexity_def, ipmIterComplexity_def]
  have hV_real : (V₁ : ℝ) ≤ (V₂ : ℝ) := Nat.cast_le.mpr hV
  have hsqrt : Real.sqrt (V₁ : ℝ) ≤ Real.sqrt (V₂ : ℝ) := Real.sqrt_le_sqrt hV_real
  have hsq : (V₁ : ℝ) ^ 2 ≤ (V₂ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg V₁) hV_real 2
  have hrpow : (V₁ : ℝ) ^ (2.7 : ℝ) ≤ (V₂ : ℝ) ^ (2.7 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg V₁) hV_real (by norm_num)
  have hpoly :
      (C : ℝ) * (V₁ : ℝ) ^ 2 + (C : ℝ) ^ (2.7 : ℝ) + (V₁ : ℝ) ^ (2.7 : ℝ) ≤
        (C : ℝ) * (V₂ : ℝ) ^ 2 + (C : ℝ) ^ (2.7 : ℝ) + (V₂ : ℝ) ^ (2.7 : ℝ) :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg C)) le_rfl) hrpow
  have hpoly_nn :
      0 ≤ (C : ℝ) * (V₁ : ℝ) ^ 2 + (C : ℝ) ^ (2.7 : ℝ) + (V₁ : ℝ) ^ (2.7 : ℝ) := by
    have h1 : 0 ≤ (C : ℝ) * (V₁ : ℝ) ^ 2 := by positivity
    have h2 : 0 ≤ (C : ℝ) ^ (2.7 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg C) _
    have h3 : 0 ≤ (V₁ : ℝ) ^ (2.7 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg V₁) _
    linarith
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε0 hε1)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hsqrt hpoly hpoly_nn (Real.sqrt_nonneg _)) hlog

end ComplexityMonotonicity

/-! ### 4. Non-Vacuity Witness for CBF-SLP Alternating Optimization -/

section SlpWitness

private def slpSgn (s : Fin 2) : ℂ := if s = 0 then 1 else -1

private lemma slpSgn_sq (s : Fin 2) : slpSgn s * slpSgn s = 1 := by
  fin_cases s <;> simp [slpSgn]

private lemma star_slpSgn (s : Fin 2) : star (slpSgn s) = slpSgn s := by
  fin_cases s <;> simp [slpSgn]

private lemma slpSgn_sum : slpSgn 0 + slpSgn 1 = 0 := by simp [slpSgn]

private noncomputable def slpWitCh : CbfChannel 2 2 2 where
  h m n k := if m = n then EuclideanSpace.single k 2 else 0
  sigmaCSq := 3

private noncomputable def slpWitPhi : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun _ k s ↦ if k = 1 ∧ s = 1 then Real.pi else 0

private def slpWitA : Fin 2 → Fin 2 → ℂ := fun _ i ↦ if i = 0 then 1 else 0
private def slpWitAdot : Fin 2 → Fin 2 → ℂ := fun _ i ↦ if i = 1 then 1 else 0
private def slpWitV : Fin 2 → Fin 2 → Fin 2 → ℂ := fun _ _ i ↦ if i = 0 then 1 else 0
private def slpWitVdot : Fin 2 → Fin 2 → ℂ := fun _ i ↦ if i = 1 then 1 else 0
private def slpWitG : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun n m ↦ targetResponse 1 (slpWitA m) (slpWitV n m)
private def slpWitRother : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ ↦ Matrix.diagonal ![0, 1]

private noncomputable def slpWitX (s : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℂ) + EuclideanSpace.single 1 (slpSgn s)

private noncomputable def slpWitR (s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  vecMulVec (slpWitX s).ofLp (star (slpWitX s).ofLp)

private lemma slpWit_noiseCov :
    cbfNoiseCov 2 1 slpWitG slpWitRother 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hicr : slpWitG 1 0 * slpWitRother 1 * (slpWitG 1 0)ᴴ = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, slpWitG, targetResponse_apply,
      slpWitA, slpWitV, slpWitRother, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  rw [cbfNoiseCov_def, herase, Finset.sum_singleton, hicr, smul_zero, zero_add]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma slpWit_sampleCov : slpSampleCov slpWitR = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  simp only [slpSampleCov_def, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.add_apply,
    slpWitR, vecMulVec_apply, Pi.star_apply, slpWitX, PiLp.add_apply]
  fin_cases i <;> fin_cases j <;> simp [slpSgn] <;> norm_num

private lemma slpWit_fim_eq (Ravg : Matrix (Fin 2) (Fin 2) ℂ) :
    cbfFimOfCov 2 (cbfNoiseCov 2 1 slpWitG slpWitRother 0)⁻¹
        1 (slpWitA 0) (slpWitAdot 0) (slpWitV 0 0) (slpWitVdot 0) Ravg =
      slepianBangsFim
        ((2 : ℂ) * (star (Ravg 0 0) + star (Ravg 1 1))) ((2 : ℂ) * star (Ravg 1 0))
        ((2 : ℂ) * star (Ravg 0 0)) := by
  rw [slpWit_noiseCov, inv_one, cbfFimOfCov_def]
  simp only [conjQuadForm_eq_sum, Fin.sum_univ_two, slpWitAdot, slpWitA, slpWitV, slpWitVdot,
    Matrix.one_apply, entryConj_apply, Complex.normSq_one, Complex.ofReal_one, star_one]
  congr 1 <;> simp

private lemma slpWit_schur (t : Fin 3 → ℝ)
    (ht0 : 1 / 8 ≤ t 0) (ht1 : 1 / 4 ≤ t 1) (ht2 : 1 / 4 ≤ t 2) :
    ∀ l : Fin 3,
      (schurLmi4 (cbfFimOfCov 2 (cbfNoiseCov 2 1 slpWitG slpWitRother 0)⁻¹
        1 (slpWitA 0) (slpWitAdot 0) (slpWitV 0 0) (slpWitVdot 0)
        (slpSampleCov slpWitR)) l (t l)).PosSemidef := by
  have hF : cbfFimOfCov 2 (cbfNoiseCov 2 1 slpWitG slpWitRother 0)⁻¹
      1 (slpWitA 0) (slpWitAdot 0) (slpWitV 0 0) (slpWitVdot 0) (slpSampleCov slpWitR) =
      Matrix.diagonal ![8, 4, 4] := by
    rw [slpWit_fim_eq, slpWit_sampleCov]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  intro l
  rw [hF]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [schurLmi4_def]
  · simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_one, schurLmi4_def]
    fin_cases l <;> simp
    · nlinarith [sq_nonneg (8 * u (Sum.inl 0) + u (Sum.inr 0)),
        sq_nonneg (u (Sum.inl 1)), sq_nonneg (u (Sum.inl 2)),
        mul_nonneg (sub_nonneg.mpr ht0) (sq_nonneg (u (Sum.inr 0)))]
    · nlinarith [sq_nonneg (4 * u (Sum.inl 1) + u (Sum.inr 0)),
        sq_nonneg (u (Sum.inl 0)), sq_nonneg (u (Sum.inl 2)),
        mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg (u (Sum.inr 0)))]
    · nlinarith [sq_nonneg (4 * u (Sum.inl 2) + u (Sum.inr 0)),
        sq_nonneg (u (Sum.inl 0)), sq_nonneg (u (Sum.inl 1)),
        mul_nonneg (sub_nonneg.mpr ht2) (sq_nonneg (u (Sum.inr 0)))]

private lemma slpWit_posSemidef_re_diag_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (i : Fin n) : 0 ≤ Complex.re (M i i) := by
  let e : Fin n → ℂ := fun j ↦ if j = i then 1 else 0
  have h := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg e)).1
  have hdot : star e ⬝ᵥ (M *ᵥ e) = M i i := by simp [dotProduct, Matrix.mulVec, e]
  rwa [hdot] at h

private lemma slpWit_schur_diag_bound {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    {x : EuclideanSpace ℂ (Fin n)} (h : (schurRankOneMatrix R x).PosSemidef) (k : Fin n) :
    ‖x k‖ ^ 2 ≤ Complex.re (R k k) := by
  let e : Fin (n + 1) → ℂ := fun i ↦
    if i.1 = k.1 then 1 else if i.1 = n then -(star (x k)) else 0
  have hq := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg e)).1
  have hdot : star e ⬝ᵥ (schurRankOneMatrix R x *ᵥ e) =
      R k k - ((‖x k‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    have hmul_k : (schurRankOneMatrix R x *ᵥ e) k.castSucc =
        R k k - x k * star (x k) := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      have hcast : (∑ i : Fin n, schurRankOneMatrix R x k.castSucc i.castSucc * e i.castSucc) =
          R k k := by
        rw [Finset.sum_eq_single k]
        · rw [schurRankOneMatrix_def]; simp [k.isLt, e]
        · intro i _ hi
          have hne : i.1 ≠ k.1 := fun h1 ↦ hi (Fin.ext h1)
          have hlt : ¬i.1 = n := ne_of_lt i.isLt
          simp [e, hne, hlt]
        · simp
      rw [hcast]
      have hlast_e : e (Fin.last n) = -(star (x k)) := by simp [e, k.isLt.ne.symm]
      have hlast_m : schurRankOneMatrix R x k.castSucc (Fin.last n) = x k := by
        rw [schurRankOneMatrix_def]; simp [k.isLt]
      rw [hlast_e, hlast_m]; ring
    have hmul_last : (schurRankOneMatrix R x *ᵥ e) (Fin.last n) = 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      have hcast : (∑ i : Fin n, schurRankOneMatrix R x (Fin.last n) i.castSucc * e i.castSucc) =
          star (x k) := by
        rw [Finset.sum_eq_single k]
        · rw [schurRankOneMatrix_def]; simp [k.isLt, e]
        · intro i _ hi
          have hne : i.1 ≠ k.1 := fun h1 ↦ hi (Fin.ext h1)
          have hlt : ¬i.1 = n := ne_of_lt i.isLt
          simp [e, hne, hlt]
        · simp
      rw [hcast]
      have hlast_e : e (Fin.last n) = -(star (x k)) := by simp [e, k.isLt.ne.symm]
      have hlast_m : schurRankOneMatrix R x (Fin.last n) (Fin.last n) = 1 := by
        rw [schurRankOneMatrix_def]; simp
      rw [hlast_e, hlast_m]; ring
    have hsum_e : (∑ i : Fin n, star (e i.castSucc) * (schurRankOneMatrix R x *ᵥ e) i.castSucc) =
        R k k - x k * star (x k) := by
      rw [Finset.sum_eq_single k]
      · simp only [e, Fin.val_castSucc, ↓reduceIte, star_one, one_mul, hmul_k]
      · intro i _ hi
        have hne : i.1 ≠ k.1 := fun h1 ↦ hi (Fin.ext h1)
        have hlt : ¬i.1 = n := ne_of_lt i.isLt
        simp [e, hne, hlt]
      · simp
    simp only [Pi.star_apply]
    rw [hsum_e, hmul_last, mul_zero, add_zero]
    have hxx : x k * star (x k) = ((‖x k‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul']; norm_cast
    rw [hxx]
  rw [hdot, Complex.sub_re, Complex.ofReal_re] at hq
  linarith

/-- Non-vacuity witness for CBF-SLP alternating optimization `IsAlgo1CbfSlpStep` on an explicit
`J = 2, K = 2, Ntx = 2, Nrx = 2, L = 2, Mpsk = 4` system configuration with positive transmit
power `Pt = 2`, positive inter-cell interference budget `Iinter = 1`, positive leakage budget
`Pleak = 1`, positive communication noise variance `σ_C² = 3`, positive sensing noise variance
`σ_R² = 1`, strictly positive-definite Fisher information matrix `diag(8, 4, 4)`, and exact
optimal value achieved at `t 0 = 1 / 8`, `γ' = 1`. -/
theorem algo1CbfSlp_step_nonvacuous :
    ∃ (ch : CbfChannel 2 2 2) (φ : Fin 2 → Fin 2 → Fin 2 → ℝ) (σRSq : ℝ)
      (G : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (α : Fin 2 → ℂ)
      (a adot : Fin 2 → Fin 2 → ℂ) (vSteer : Fin 2 → Fin 2 → Fin 2 → ℂ)
      (vdot : Fin 2 → Fin 2 → ℂ) (Rother : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (x : Fin 2 → EuclideanSpace ℂ (Fin 2)) (R : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (t : Fin 3 → ℝ),
      IsAlgo1CbfSlpStep 4 (0 : Fin 2) ch φ σRSq G α a adot vSteer vdot Rother
        0 2 (1 / 2) 1 1 1 1 x R t 1 1 1 x R t 1 := by
  let tStar : Fin 3 → ℝ := ![1 / 8, 1 / 4, 1 / 4]
  have hA : CbfP3ASdrFeasible 2 2 2 2 2 4 (0 : Fin 2) slpWitCh slpWitPhi 1 slpWitG
      (fun _ ↦ 1) slpWitA slpWitAdot slpWitV slpWitVdot slpWitRother 0 1 1 2
      slpWitX slpWitR tStar 1 := by
    rw [CbfP3ASdrFeasible_def]
    refine ⟨zero_le_one, slpWit_schur tStar le_rfl le_rfl le_rfl, fun _ ↦ ?_, ?_, fun s ↦ ?_,
      fun k s ↦ ?_, fun n _ k s ↦ ?_⟩
    · simp [cbfSlpLeakage_def, slpWit_sampleCov, conjQuadForm_eq_sum, slpWitV]
    · simp [cbfSlpPower_def, slpWit_sampleCov]
    · exact ⟨schurRankOneMatrix_posSemidef _, Matrix.posSemidef_vecMulVec_self_star _⟩
    · have hmul : vecTransposeMul (phaseRotateVec (-slpWitPhi 0 k s) (slpWitCh.h 0 0 k))
          (slpWitX s) = 2 := by
        fin_cases k <;> fin_cases s
        · simp [slpWitPhi, slpWitCh, phaseRotateVec_def, slpWitX, slpSgn, vecTransposeMul_def]
        · simp [slpWitPhi, slpWitCh, phaseRotateVec_def, slpWitX, slpSgn, vecTransposeMul_def]
        · simp [slpWitPhi, slpWitCh, phaseRotateVec_def, slpWitX, slpSgn, vecTransposeMul_def]
        · simp only [slpWitPhi, Fin.mk_one, Fin.isValue, and_self, ↓reduceIte, slpWitCh,
            phaseRotateVec_def, Complex.ofReal_neg, mul_neg]
          rw [mul_comm Complex.I _, Complex.exp_neg_pi_mul_I, vecTransposeMul_smul_left]
          simp [slpWitX, slpSgn, vecTransposeMul_def]
      have hre : ⟪liftChannelReal (phaseRotateVec (-slpWitPhi 0 k s) (slpWitCh.h 0 0 k)),
          liftTxReNegIm (slpWitX s)⟫_ℝ = 2 := by
        rw [← re_vecTransposeMul_eq_inner, hmul]; norm_num
      have him : ⟪liftChannelReal (phaseRotateVec (-slpWitPhi 0 k s) (slpWitCh.h 0 0 k)),
          liftTxImRe (slpWitX s)⟫_ℝ = 0 := by
        rw [← im_vecTransposeMul_eq_inner, hmul]; norm_num
      have hsqrt : Real.sqrt (slpWitCh.sigmaCSq + (1 : ℝ) ^ 2) = 2 := by
        rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num [slpWitCh]
      have htan : Real.tan (mpskAngle 4) = 1 := by simp [mpskAngle_def]
      simp only [socpCiCond_def, inner_sub_right, inner_neg_right, hre, him, htan, hsqrt,
        one_smul, zero_mul, add_zero]
      constructor <;> norm_num
    · have hn1 : n = 1 := by fin_cases n <;> simp_all
      subst hn1
      simp [slpWitCh, phaseRotateVec_def]
  have hB : CbfP3BSdrFeasible 2 2 2 2 2 4 (0 : Fin 2) slpWitCh slpWitPhi 1 slpWitG
      (fun _ ↦ 1) slpWitA slpWitAdot slpWitV slpWitVdot slpWitRother tStar 1 0 1 2
      slpWitX slpWitR 1 0 := by
    have hA' := hA
    rw [CbfP3ASdrFeasible_def] at hA'
    rw [CbfP3BSdrFeasible_def]
    refine ⟨hA'.2.1, hA'.2.2.2.2.2.1, fun n hn k s ↦ ?_, zero_le_one, hA'.2.2.1, hA'.2.2.2.1,
      hA'.2.2.2.2.1⟩
    have hn1 : n = 1 := by fin_cases n <;> simp_all
    subst hn1
    simp [slpWitCh, phaseRotateVec_def]
  refine ⟨slpWitCh, slpWitPhi, 1, slpWitG, fun _ ↦ 1, slpWitA, slpWitAdot, slpWitV, slpWitVdot,
    slpWitRother, slpWitX, slpWitR, tStar, ?_⟩
  rw [IsAlgo1CbfSlpStep_def]
  refine ⟨hA, hA, slpWitX, slpWitR, 0, hB, le_rfl, zero_le_one, le_rfl, fun x' R' t' γ'' hA' ↦ ?_⟩
  rw [CbfP3ASdrFeasible_def] at hA'
  rcases hA' with ⟨hγ', hfim, _, hpow, hschur, hci, _⟩
  let Ravg := slpSampleCov R'
  have hRavg_psd : Ravg.PosSemidef := slpSampleCov_posSemidef fun s ↦ (hschur s).2
  have hPowTr : Complex.re (Ravg 0 0) + Complex.re (Ravg 1 1) ≤ 2 := by
    have hp := hpow
    rw [cbfSlpPower_def] at hp
    simpa [Ravg, Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hp
  have ht_ge : 1 / 8 ≤ t' 0 := by
    have hsch0 := hfim 0
    rw [slpWit_fim_eq] at hsch0
    let v : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim ![1, 0, 0] ![-8]
    have hv := hsch0.dotProduct_mulVec_nonneg v
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_one, schurLmi4_def, slepianBangsFim_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, v, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, star_trivial] at hv
    have hF00 : (2 * ((2 : ℂ) * (star (Ravg 0 0) + star (Ravg 1 1))).re) ≤ 8 := by
      have hre : ((2 : ℂ) * (star (Ravg 0 0) + star (Ravg 1 1))).re =
          2 * ((Ravg 0 0).re + (Ravg 1 1).re) := by
        simp [Complex.mul_re, Complex.add_re]
      rw [hre]; linarith
    norm_num at hv
    nlinarith
  have hγ_le : γ'' ≤ 1 := by
    have hci_cone (k s : Fin 2) :
        inCiCone (vecTransposeMul (phaseRotateVec (-slpWitPhi 0 k s) (slpWitCh.h 0 0 k)) (x' s))
          (γ'' * 2) (Real.tan (mpskAngle 4)) := by
      have hsqrt : Real.sqrt (slpWitCh.sigmaCSq + (1 : ℝ) ^ 2) = 2 := by
        rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num [slpWitCh]
      have hc := hci k s
      rw [hsqrt] at hc
      have hci_iff := (robustCi_iff_socp (phaseRotateVec (-slpWitPhi 0 k s) (slpWitCh.h 0 0 k))
        (x' s) le_rfl (γ'' * 2) (Real.tan (mpskAngle 4))).mpr (by simpa [socpCiCond_def] using hc)
      simpa only [inCiCone_def, add_zero] using hci_iff 0 (zero_mem_csiBall 2 0)
    have hnorm_bound (k s : Fin 2) :
        4 * γ'' ^ 2 ≤ 4 * ‖x' s k‖ ^ 2 := by
      have hlow := (inCiCone_sinr_lower_bound (by norm_num : 4 ≤ 4)
        (vecTransposeMul (phaseRotateVec (-slpWitPhi 0 k s) (slpWitCh.h 0 0 k)) (x' s))
        (sq_nonneg γ'') (by norm_num : (0 : ℝ) ≤ 2)
        (by simpa [Real.sqrt_sq hγ'] using hci_cone k s)).2
      have hnorm_z :
          ‖vecTransposeMul (phaseRotateVec (-slpWitPhi 0 k s) (slpWitCh.h 0 0 k)) (x' s)‖ ^ 2 =
            4 * ‖x' s k‖ ^ 2 := by
        have hz : ‖vecTransposeMul (phaseRotateVec (-slpWitPhi 0 k s) (slpWitCh.h 0 0 k)) (x' s)‖ =
            2 * ‖x' s k‖ := by
          have hrot : ‖vecTransposeMul (phaseRotateVec (-slpWitPhi 0 k s) (slpWitCh.h 0 0 k))
              (x' s)‖ = ‖vecTransposeMul (slpWitCh.h 0 0 k) (x' s)‖ := by
            rw [phaseRotateVec_def, vecTransposeMul_smul_left, norm_mul,
              Complex.norm_exp_I_mul_ofReal, one_mul]
          rw [hrot]
          have hch : vecTransposeMul (slpWitCh.h 0 0 k) (x' s) = 2 * x' s k := by
            simp [slpWitCh, vecTransposeMul_def]
          rw [hch, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        rw [hz]; ring
      rw [hnorm_z] at hlow
      linarith
    have hsum_x (s : Fin 2) :
        8 * γ'' ^ 2 ≤ 4 * (Complex.re (R' s 0 0) + Complex.re (R' s 1 1)) := by
      have h0 := hnorm_bound 0 s
      have h1 := hnorm_bound 1 s
      have hd0 := slpWit_schur_diag_bound (hschur s).1 0
      have hd1 := slpWit_schur_diag_bound (hschur s).1 1
      linarith
    have hsum_avg : 16 * γ'' ^ 2 ≤
        4 * (Complex.re ((R' 0 0 0 + R' 1 0 0) + (R' 0 1 1 + R' 1 1 1))) := by
      have hs0 := hsum_x 0
      have hs1 := hsum_x 1
      simp only [Complex.add_re]
      linarith
    have hRavg_sum : Complex.re (Ravg 0 0) + Complex.re (Ravg 1 1) =
        (1 / 2 : ℝ) * Complex.re ((R' 0 0 0 + R' 1 0 0) + (R' 0 1 1 + R' 1 1 1)) := by
      simp [Ravg, slpSampleCov_def, Fin.sum_univ_two, Complex.add_re]
      ring
    have hsq1 : γ'' ^ 2 ≤ 1 := by linarith
    nlinarith
  rw [slpObjective_def, slpObjective_def]
  have hst : tStar 0 = 1 / 8 := rfl
  rw [hst]
  linarith

end SlpWitness

end Papers.arxiv_2402_18387
