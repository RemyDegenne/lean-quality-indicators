module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Viguerie and Elisa Iacomini,
   "Aging and mortality of persons with HIV: a novel Kalman Filtering and DMD framework",
   arXiv:2503.16297v1, https://arxiv.org/abs/2503.16297v1. Original paper copyright (c) 2025
   Alex Viguerie and Elisa Iacomini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-!
# Ensemble Kalman Inversion for Age-Structured HIV Mortality (`arXiv:2503.16297v1`, Section 2.2)

Formalization of the Ensemble Kalman Inversion (EKI) operators and iterative filtering algorithm
used to reconstruct age-dependent mortality curves of persons with diagnosed HIV (PWDH) in
Viguerie and Iacomini (`arXiv:2503.16297v1`, Section 2.2):

1. **Ensemble sample moments and empirical EKI covariances**: ensemble sample mean `ekiMean`,
   cross-covariance `ekiCrossCov`, and observation covariance `ekiObsCov`, with linearity,
   zero-sample boundary behavior, anomaly zero-sum, translation invariance, and symmetry.
2. **Cumulative year-step age-structured mortality operator**: the discrete annual death output
   `ekiAccumulatedMortality` and its step-by-step accumulator `ekiMortalityLoop`, closed-form
   coordinate evaluation, step recurrence, nonnegativity, and strict positivity.
3. **Positive semidefiniteness and regularized innovation invertibility**: positive
   semidefiniteness of `ekiObsCov`, and positive definiteness, symmetry, strictly positive
   determinant, unit status, and exact two-sided invertibility of `ekiRegObsCov` whenever the
   noise covariance $\Gamma$ is symmetric positive definite (`Matrix.PosDef.inv`).
4. **Single-step and iterated EKI updates and invariant subspace property**: Kalman gain `ekiGain`,
   single-step update `ekiStep`, multi-step inner filtering loop `ekiFilterIter`, final ensemble
   mean estimator `ekiEstimate`, zero-innovation fixed-point property, and the Schillings–Stuart
   invariant subspace theorems showing every iterate and estimate stays in the initial ensemble
   span.
5. **Non-degenerate intended-domain witness**: `exists_nondegenerate_eki_witness` instantiating a
   three-member ensemble over two age-parameter nodes and two age-bracket death observations.

## Main declarations

- `ekiMean`, `ekiMean_const`, `sum_sub_ekiMean_eq_zero`, `ekiCrossCov`,
  `ekiCrossCov_add_const`, `ekiObsCov`, `ekiObsCov_eq_ekiCrossCov_self`, `isSymm_ekiObsCov`.
- `ekiAccumulatedMortality`, `ekiAccumulatedMortality_apply`,
  `ekiAccumulatedMortality_succ`, `ekiMortalityLoop`,
  `ekiMortalityLoop_eq_ekiAccumulatedMortality`, `ekiAccumulatedMortality_nonneg`,
  `ekiAccumulatedMortality_pos`.
- `posSemidef_ekiObsCov`, `ekiRegObsCov`, `posDef_ekiRegObsCov`, `isSymm_ekiRegObsCov`,
  `det_pos_ekiRegObsCov`, `isUnit_ekiRegObsCov`, `ekiRegObsCov_mul_inv`,
  `inv_mul_ekiRegObsCov`, `posDef_inv_ekiRegObsCov`.
- `ekiGain`, `ekiStep`, `ekiStep_eq_self_of_innovation_eq`,
  `ekiStep_sub_mem_anomaly_span`, `ekiStep_mem_span`, `ekiFilterIter`, `ekiEstimate`,
  `ekiFilterIter_mem_span`, `ekiEstimate_mem_span`.
- `exists_nondegenerate_eki_witness`.

## Source correspondence

- `arXiv:2503.16297v1`, Section 2.2 (`\label{alg_gen}` / `\label{alg:InvKF}`):
  - Sample moments and estimator: `ekiMean`, `ekiEstimate`.
  - Cumulative annual mortality loop: `ekiAccumulatedMortality`, `ekiMortalityLoop`,
    `ekiMortalityLoop_eq_ekiAccumulatedMortality`.
  - Empirical cross- and observation covariances: `ekiCrossCov`, `ekiObsCov`.
  - Regularized innovation matrix and update: `ekiRegObsCov`, `posDef_ekiRegObsCov`,
    `isUnit_ekiRegObsCov`, `ekiGain`, `ekiStep`.
  - Multi-step inner filtering loop and invariant subspace: `ekiFilterIter`,
    `ekiFilterIter_mem_span`, `ekiEstimate_mem_span`.
-/

@[expose] public section

namespace Papers.arxiv_2503_16297

open scoped Matrix

/-! ### Ensemble sample moments and empirical EKI covariances -/
section EnsembleMoments

variable {J : ℕ} {α : Type*} [AddCommGroup α] [Module ℝ α]

/-- Empirical ensemble sample mean $\overline{x} = J^{-1} \sum_{j=1}^J x_j$. -/
noncomputable def ekiMean (ens : Fin J → α) : α :=
  (J : ℝ)⁻¹ • ∑ j : Fin J, ens j

lemma ekiMean_def (ens : Fin J → α) :
    ekiMean ens = (J : ℝ)⁻¹ • ∑ j : Fin J, ens j := rfl

@[simp, grind =] lemma ekiMean_zero_samples (ens : Fin 0 → α) :
    ekiMean ens = 0 := by
  simp [ekiMean]

@[simp, grind =] lemma ekiMean_zero :
    ekiMean (0 : Fin J → α) = 0 := by
  simp [ekiMean]

@[simp, grind =] lemma ekiMean_fun_apply {ι : Type*} (ens : Fin J → ι → ℝ) (i : ι) :
    ekiMean ens i = (J : ℝ)⁻¹ * ∑ j : Fin J, ens j i := by
  simp [ekiMean, Finset.sum_apply]

@[simp] lemma ekiMean_const [NeZero J] (x : α) :
    ekiMean (fun _ : Fin J ↦ x) = x := by
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  rw [ekiMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hJ, one_smul]

@[simp, grind =] lemma ekiMean_add (ens₁ ens₂ : Fin J → α) :
    ekiMean (ens₁ + ens₂) = ekiMean ens₁ + ekiMean ens₂ := by
  simp [ekiMean, Finset.sum_add_distrib, smul_add]

@[simp, grind =] lemma ekiMean_smul (c : ℝ) (ens : Fin J → α) :
    ekiMean (c • ens) = c • ekiMean ens := by
  simp only [ekiMean_def, Pi.smul_apply, ← Finset.smul_sum]
  rw [smul_comm]

/-- Linearity of `ekiMean` under ensemble subtraction. -/
theorem ekiMean_sub (ens₁ ens₂ : Fin J → α) :
    ekiMean (ens₁ - ens₂) = ekiMean ens₁ - ekiMean ens₂ := by
  simp [ekiMean, Finset.sum_sub_distrib, smul_sub]

/-- Centered ensemble anomalies sum to zero whenever the ensemble size $J \ge 1$. -/
theorem sum_sub_ekiMean_eq_zero [NeZero J] (ens : Fin J → α) :
    ∑ j : Fin J, (ens j - ekiMean ens) = 0 := by
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ekiMean_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hJ, one_smul, sub_self]

/-- Centered anomalies are invariant under constant ensemble shifts when $J \ge 1$. -/
theorem sub_ekiMean_add_const [NeZero J] (ens : Fin J → α) (c : α) (j : Fin J) :
    (ens j + c) - ekiMean (fun k ↦ ens k + c) = ens j - ekiMean ens := by
  change (ens j + c) - ekiMean (ens + fun _ ↦ c) = ens j - ekiMean ens
  rw [ekiMean_add, ekiMean_const]
  abel

/-- Empirical ensemble mean lies in the $\mathbb{R}$-linear span of the ensemble members. -/
theorem ekiMean_mem_span (ens : Fin J → α) :
    ekiMean ens ∈ Submodule.span ℝ (Set.range ens) :=
  Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩

end EnsembleMoments

section EmpiricalCovariances

variable {J : ℕ} {p d : Type*}

/-- Empirical cross-covariance matrix
$C(\mu) = J^{-1} \sum_{j=1}^J (\mu_j - \overline{\mu}) \otimes (G_j - \overline{G})$. -/
noncomputable def ekiCrossCov (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ) : Matrix p d ℝ :=
  (J : ℝ)⁻¹ • ∑ j : Fin J, Matrix.vecMulVec (μ j - ekiMean μ) (G j - ekiMean G)

lemma ekiCrossCov_def (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ) :
    ekiCrossCov μ G =
      (J : ℝ)⁻¹ • ∑ j : Fin J, Matrix.vecMulVec (μ j - ekiMean μ) (G j - ekiMean G) := rfl

@[simp, grind =] lemma ekiCrossCov_apply (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ)
    (i : p) (k : d) :
    ekiCrossCov μ G i k =
      (J : ℝ)⁻¹ * ∑ j : Fin J, (μ j i - ekiMean μ i) * (G j k - ekiMean G k) := by
  simp [ekiCrossCov, Matrix.sum_apply, Matrix.vecMulVec_apply]

@[simp, grind =] lemma ekiCrossCov_zero_samples (μ : Fin 0 → p → ℝ) (G : Fin 0 → d → ℝ) :
    ekiCrossCov μ G = 0 := by
  simp [ekiCrossCov]

/-- Translation invariance of `ekiCrossCov` under constant parameter and observation shifts when
$J \ge 1$. -/
theorem ekiCrossCov_add_const [NeZero J] (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ)
    (cμ : p → ℝ) (cG : d → ℝ) :
    ekiCrossCov (fun j ↦ μ j + cμ) (fun j ↦ G j + cG) = ekiCrossCov μ G := by
  simp only [ekiCrossCov_def, sub_ekiMean_add_const]

/-- Empirical observation covariance matrix
$D(\mu) = J^{-1} \sum_{j=1}^J (G_j - \overline{G}) \otimes (G_j - \overline{G})$. -/
noncomputable def ekiObsCov (G : Fin J → d → ℝ) : Matrix d d ℝ :=
  (J : ℝ)⁻¹ • ∑ j : Fin J, Matrix.vecMulVec (G j - ekiMean G) (G j - ekiMean G)

lemma ekiObsCov_def (G : Fin J → d → ℝ) :
    ekiObsCov G =
      (J : ℝ)⁻¹ • ∑ j : Fin J, Matrix.vecMulVec (G j - ekiMean G) (G j - ekiMean G) := rfl

@[simp, grind =] lemma ekiObsCov_apply (G : Fin J → d → ℝ) (i k : d) :
    ekiObsCov G i k =
      (J : ℝ)⁻¹ * ∑ j : Fin J, (G j i - ekiMean G i) * (G j k - ekiMean G k) := by
  simp [ekiObsCov, Matrix.sum_apply, Matrix.vecMulVec_apply]

@[simp, grind =] lemma ekiObsCov_zero_samples (G : Fin 0 → d → ℝ) :
    ekiObsCov G = 0 := by
  simp [ekiObsCov]

/-- Self-covariance equality $D(\mu) = C(\mathcal{G}, \mathcal{G})$. -/
theorem ekiObsCov_eq_ekiCrossCov_self (G : Fin J → d → ℝ) :
    ekiObsCov G = ekiCrossCov G G := rfl

/-- Transpose invariance $(D(\mu))^\top = D(\mu)$. -/
@[simp] theorem transpose_ekiObsCov (G : Fin J → d → ℝ) :
    (ekiObsCov G)ᵀ = ekiObsCov G := by
  ext i k
  simp [mul_comm]

/-- Symmetry of the empirical observation covariance matrix `ekiObsCov G`. -/
theorem isSymm_ekiObsCov (G : Fin J → d → ℝ) : (ekiObsCov G).IsSymm :=
  transpose_ekiObsCov G

/-- Translation invariance of `ekiObsCov` under constant observation shifts when $J \ge 1$. -/
theorem ekiObsCov_add_const [NeZero J] (G : Fin J → d → ℝ) (cG : d → ℝ) :
    ekiObsCov (fun j ↦ G j + cG) = ekiObsCov G := by
  rw [ekiObsCov_eq_ekiCrossCov_self, ekiCrossCov_add_const, ← ekiObsCov_eq_ekiCrossCov_self]

end EmpiricalCovariances

/-! ### Cumulative year-step age-structured mortality operator -/
section AccumulatedMortality

/-- Cumulative annual age-bracketed mortality output
$\mathcal{G}(u, \mu) = \sum_{k=1}^m \Delta t\,\mathrm{diag}(\mu)\,u_k$. -/
noncomputable def ekiAccumulatedMortality {m : ℕ} {a : Type*} [Fintype a] [DecidableEq a]
    (dt : ℝ) (μ : a → ℝ) (u : Fin m → a → ℝ) : a → ℝ :=
  ∑ k : Fin m, dt • (Matrix.diagonal μ *ᵥ u k)

lemma ekiAccumulatedMortality_def {m : ℕ} {a : Type*} [Fintype a] [DecidableEq a]
    (dt : ℝ) (μ : a → ℝ) (u : Fin m → a → ℝ) :
    ekiAccumulatedMortality dt μ u = ∑ k : Fin m, dt • (Matrix.diagonal μ *ᵥ u k) := rfl

@[simp, grind =] lemma ekiAccumulatedMortality_apply {m : ℕ} {a : Type*}
    [Fintype a] [DecidableEq a] (dt : ℝ) (μ : a → ℝ) (u : Fin m → a → ℝ) (i : a) :
    ekiAccumulatedMortality dt μ u i = dt * μ i * ∑ k : Fin m, u k i := by
  simp only [ekiAccumulatedMortality, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_diagonal, ← mul_assoc, ← Finset.mul_sum]

@[simp, grind =] lemma ekiAccumulatedMortality_zero {a : Type*} [Fintype a] [DecidableEq a]
    (dt : ℝ) (μ : a → ℝ) (u : Fin 0 → a → ℝ) :
    ekiAccumulatedMortality dt μ u = 0 := by
  simp [ekiAccumulatedMortality]

/-- Single-step recurrence splitting off the terminal time step of `ekiAccumulatedMortality`. -/
theorem ekiAccumulatedMortality_succ {m : ℕ} {a : Type*} [Fintype a] [DecidableEq a]
    (dt : ℝ) (μ : a → ℝ) (u : Fin (m + 1) → a → ℝ) :
    ekiAccumulatedMortality dt μ u =
      ekiAccumulatedMortality dt μ (u ∘ Fin.castSucc) +
        dt • (Matrix.diagonal μ *ᵥ u (Fin.last m)) := by
  simp [ekiAccumulatedMortality, Fin.sum_univ_castSucc]

/-- Iterative running mortality accumulator initialized at $0$ and incremented by
$\Delta t\,\mathrm{diag}(\mu)\,u_k$ at each sub-year time step. -/
noncomputable def ekiMortalityLoop {a : Type*} [Fintype a] [DecidableEq a]
    (dt : ℝ) (μ : a → ℝ) (u : ℕ → a → ℝ) : ℕ → a → ℝ
  | 0 => 0
  | k + 1 => ekiMortalityLoop dt μ u k + dt • (Matrix.diagonal μ *ᵥ u k)

@[simp, grind =] lemma ekiMortalityLoop_zero {a : Type*} [Fintype a] [DecidableEq a]
    (dt : ℝ) (μ : a → ℝ) (u : ℕ → a → ℝ) :
    ekiMortalityLoop dt μ u 0 = 0 := rfl

@[simp, grind =] lemma ekiMortalityLoop_succ {a : Type*} [Fintype a] [DecidableEq a]
    (dt : ℝ) (μ : a → ℝ) (u : ℕ → a → ℝ) (k : ℕ) :
    ekiMortalityLoop dt μ u (k + 1) =
      ekiMortalityLoop dt μ u k + dt • (Matrix.diagonal μ *ᵥ u k) := rfl

/-- Exact equivalence between the running time-stepping loop `ekiMortalityLoop` after `m` steps
and the cumulative mortality operator `ekiAccumulatedMortality`. -/
theorem ekiMortalityLoop_eq_ekiAccumulatedMortality {a : Type*} [Fintype a] [DecidableEq a]
    (dt : ℝ) (μ : a → ℝ) (u : ℕ → a → ℝ) (m : ℕ) :
    ekiMortalityLoop dt μ u m = ekiAccumulatedMortality dt μ (fun k : Fin m ↦ u k.1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ekiMortalityLoop_succ, ih, ekiAccumulatedMortality_succ]
    rfl

/-- Nonnegativity of `ekiAccumulatedMortality` under nonnegative time step, mortality rates, and
population age distributions. -/
theorem ekiAccumulatedMortality_nonneg {m : ℕ} {a : Type*} [Fintype a] [DecidableEq a]
    {dt : ℝ} (hdt : 0 ≤ dt) {μ : a → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {u : Fin m → a → ℝ} (hu : ∀ k i, 0 ≤ u k i) (i : a) :
    0 ≤ ekiAccumulatedMortality dt μ u i := by
  rw [ekiAccumulatedMortality_apply]
  exact mul_nonneg (mul_nonneg hdt (hμ i)) (Finset.sum_nonneg fun k _ ↦ hu k i)

/-- Strict positivity of `ekiAccumulatedMortality` at age $i$ when $m \ge 1$, $\Delta t > 0$,
$\mu_i > 0$, and $u_{k, i} > 0$ at every time step $k$. -/
theorem ekiAccumulatedMortality_pos {m : ℕ} [NeZero m] {a : Type*} [Fintype a] [DecidableEq a]
    {dt : ℝ} (hdt : 0 < dt) {μ : a → ℝ} {u : Fin m → a → ℝ} {i : a}
    (hμ : 0 < μ i) (hu : ∀ k, 0 < u k i) :
    0 < ekiAccumulatedMortality dt μ u i := by
  rw [ekiAccumulatedMortality_apply]
  exact mul_pos (mul_pos hdt hμ) (Finset.sum_pos (fun k _ ↦ hu k) Finset.univ_nonempty)

end AccumulatedMortality

/-! ### Positive semidefiniteness and regularized innovation invertibility -/
section InnovationRegularization

variable {J : ℕ} {d : Type*}

/-- Positive semidefiniteness of the empirical observation covariance matrix `ekiObsCov G` over a
finite observation index type `d`. -/
theorem posSemidef_ekiObsCov [Finite d] (G : Fin J → d → ℝ) :
    (ekiObsCov G).PosSemidef := by
  rw [ekiObsCov_def]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg J))
  refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  simpa using Matrix.posSemidef_vecMulVec_self_star (G j - ekiMean G)

/-- Regularized EKI innovation covariance matrix $D(\mu) + \Gamma^{-1}$. -/
noncomputable def ekiRegObsCov [Fintype d] [DecidableEq d]
    (G : Fin J → d → ℝ) (Γ : Matrix d d ℝ) : Matrix d d ℝ :=
  ekiObsCov G + Γ⁻¹

lemma ekiRegObsCov_def [Fintype d] [DecidableEq d] (G : Fin J → d → ℝ) (Γ : Matrix d d ℝ) :
    ekiRegObsCov G Γ = ekiObsCov G + Γ⁻¹ := rfl

@[simp, grind =] lemma ekiRegObsCov_apply [Fintype d] [DecidableEq d]
    (G : Fin J → d → ℝ) (Γ : Matrix d d ℝ) (i k : d) :
    ekiRegObsCov G Γ i k = ekiObsCov G i k + Γ⁻¹ i k := rfl

/-- Symmetric positive definiteness of `ekiRegObsCov G Γ` whenever `Γ` is symmetric positive
definite. -/
theorem posDef_ekiRegObsCov [Fintype d] [DecidableEq d] (G : Fin J → d → ℝ)
    {Γ : Matrix d d ℝ} (hΓ : Γ.PosDef) :
    (ekiRegObsCov G Γ).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_ekiObsCov G) hΓ.inv

/-- Symmetry of `ekiRegObsCov G Γ` when `Γ` is symmetric positive definite. -/
theorem isSymm_ekiRegObsCov [Fintype d] [DecidableEq d] (G : Fin J → d → ℝ)
    {Γ : Matrix d d ℝ} (hΓ : Γ.PosDef) :
    (ekiRegObsCov G Γ).IsSymm :=
  (posDef_ekiRegObsCov G hΓ).isHermitian

/-- Strict positivity of `(ekiRegObsCov G Γ).det` when `Γ` is symmetric positive definite. -/
theorem det_pos_ekiRegObsCov [Fintype d] [DecidableEq d] (G : Fin J → d → ℝ)
    {Γ : Matrix d d ℝ} (hΓ : Γ.PosDef) :
    0 < (ekiRegObsCov G Γ).det :=
  (posDef_ekiRegObsCov G hΓ).det_pos

/-- Invertibility (`IsUnit`) of `ekiRegObsCov G Γ` when `Γ` is symmetric positive definite. -/
theorem isUnit_ekiRegObsCov [Fintype d] [DecidableEq d] (G : Fin J → d → ℝ)
    {Γ : Matrix d d ℝ} (hΓ : Γ.PosDef) :
    IsUnit (ekiRegObsCov G Γ) :=
  (posDef_ekiRegObsCov G hΓ).isUnit

/-- Right-inverse identity `(D(\mu) + \Gamma^{-1})(D(\mu) + \Gamma^{-1})^{-1} = I` when `Γ` is
symmetric positive definite. -/
theorem ekiRegObsCov_mul_inv [Fintype d] [DecidableEq d] (G : Fin J → d → ℝ)
    {Γ : Matrix d d ℝ} (hΓ : Γ.PosDef) :
    ekiRegObsCov G Γ * (ekiRegObsCov G Γ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_ekiRegObsCov G hΓ))

/-- Left-inverse identity `(D(\mu) + \Gamma^{-1})^{-1}(D(\mu) + \Gamma^{-1}) = I` when `Γ` is
symmetric positive definite. -/
theorem inv_mul_ekiRegObsCov [Fintype d] [DecidableEq d] (G : Fin J → d → ℝ)
    {Γ : Matrix d d ℝ} (hΓ : Γ.PosDef) :
    (ekiRegObsCov G Γ)⁻¹ * ekiRegObsCov G Γ = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_ekiRegObsCov G hΓ))

/-- Symmetric positive definiteness of `(ekiRegObsCov G Γ)⁻¹` when `Γ` is symmetric positive
definite. -/
theorem posDef_inv_ekiRegObsCov [Fintype d] [DecidableEq d] (G : Fin J → d → ℝ)
    {Γ : Matrix d d ℝ} (hΓ : Γ.PosDef) :
    (ekiRegObsCov G Γ)⁻¹.PosDef :=
  (posDef_ekiRegObsCov G hΓ).inv

end InnovationRegularization

/-! ### Single-step and iterated EKI updates and invariant subspace theorem -/
section EkiUpdateAndSubspace

variable {J : ℕ} {p d : Type*} [Fintype d] [DecidableEq d]

/-- Ensemble Kalman gain matrix $K(\mu) = C(\mu)(D(\mu) + \Gamma^{-1})^{-1}$. -/
noncomputable def ekiGain (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ)
    (Γ : Matrix d d ℝ) : Matrix p d ℝ :=
  ekiCrossCov μ G * (ekiObsCov G + Γ⁻¹)⁻¹

lemma ekiGain_def (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ) (Γ : Matrix d d ℝ) :
    ekiGain μ G Γ = ekiCrossCov μ G * (ekiObsCov G + Γ⁻¹)⁻¹ := rfl

lemma ekiGain_eq_ekiCrossCov_mul_inv_ekiRegObsCov (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ)
    (Γ : Matrix d d ℝ) :
    ekiGain μ G Γ = ekiCrossCov μ G * (ekiRegObsCov G Γ)⁻¹ := rfl

@[simp, grind =] lemma ekiGain_apply (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ)
    (Γ : Matrix d d ℝ) (i : p) (k : d) :
    ekiGain μ G Γ i k = ∑ l : d, ekiCrossCov μ G i l * (ekiRegObsCov G Γ)⁻¹ l k := by
  simp [ekiGain, ekiRegObsCov, Matrix.mul_apply]

@[simp, grind =] lemma ekiGain_zero_samples (μ : Fin 0 → p → ℝ) (G : Fin 0 → d → ℝ)
    (Γ : Matrix d d ℝ) :
    ekiGain μ G Γ = 0 := by
  simp [ekiGain]

/-- Translation invariance of `ekiGain` under constant parameter and observation shifts when
$J \ge 1$. -/
theorem ekiGain_add_const [NeZero J] (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ)
    (Γ : Matrix d d ℝ) (cμ : p → ℝ) (cG : d → ℝ) :
    ekiGain (fun j ↦ μ j + cμ) (fun j ↦ G j + cG) Γ = ekiGain μ G Γ := by
  rw [ekiGain_eq_ekiCrossCov_mul_inv_ekiRegObsCov, ekiGain_eq_ekiCrossCov_mul_inv_ekiRegObsCov,
    ekiCrossCov_add_const, ekiRegObsCov_def, ekiObsCov_add_const]
  rfl

/-- Single-step EKI ensemble update
$\mu_j^{\mathrm{next}} = \mu_j + C(\mu)(D(\mu) + \Gamma^{-1})^{-1}(y + \eta_j - G_j)$. -/
noncomputable def ekiStep (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ) (Γ : Matrix d d ℝ)
    (y : d → ℝ) (η : Fin J → d → ℝ) (j : Fin J) : p → ℝ :=
  μ j + ekiGain μ G Γ *ᵥ (y + η j - G j)

lemma ekiStep_def (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ) (Γ : Matrix d d ℝ)
    (y : d → ℝ) (η : Fin J → d → ℝ) (j : Fin J) :
    ekiStep μ G Γ y η j = μ j + ekiGain μ G Γ *ᵥ (y + η j - G j) := rfl

@[simp, grind =] lemma ekiStep_apply (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ)
    (Γ : Matrix d d ℝ) (y : d → ℝ) (η : Fin J → d → ℝ) (j : Fin J) (i : p) :
    ekiStep μ G Γ y η j i = μ j i + (ekiGain μ G Γ *ᵥ (y + η j - G j)) i := rfl

/-- Update displacement `ekiStep μ G Γ y η j - μ j` equals the Kalman gain applied to the
perturbed innovation `y + η j - G j`. -/
theorem ekiStep_sub_self (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ) (Γ : Matrix d d ℝ)
    (y : d → ℝ) (η : Fin J → d → ℝ) (j : Fin J) :
    ekiStep μ G Γ y η j - μ j = ekiGain μ G Γ *ᵥ (y + η j - G j) := by
  rw [ekiStep_def, add_sub_cancel_left]

/-- Exact fixed-point property: zero innovation `y + η j = G j` leaves member `j` unchanged. -/
theorem ekiStep_eq_self_of_innovation_eq (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ)
    (Γ : Matrix d d ℝ) (y : d → ℝ) (η : Fin J → d → ℝ) (j : Fin J) (h : y + η j = G j) :
    ekiStep μ G Γ y η j = μ j := by
  simp [ekiStep, h]

/-- Single-step anomaly subspace property: the update increment `ekiStep μ G Γ y η j - μ j` lies
in the $\mathbb{R}$-linear span of the centered parameter anomalies `μ k - ekiMean μ`. -/
theorem ekiStep_sub_mem_anomaly_span (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ)
    (Γ : Matrix d d ℝ) (y : d → ℝ) (η : Fin J → d → ℝ) (j : Fin J) :
    ekiStep μ G Γ y η j - μ j ∈ Submodule.span ℝ (Set.range fun k : Fin J ↦ μ k - ekiMean μ) := by
  let v : d → ℝ := (ekiObsCov G + Γ⁻¹)⁻¹ *ᵥ (y + η j - G j)
  have hdisp : ekiStep μ G Γ y η j - μ j =
      ∑ k : Fin J, ((J : ℝ)⁻¹ * ((G k - ekiMean G) ⬝ᵥ v)) • (μ k - ekiMean μ) := by
    rw [ekiStep_sub_self, ekiGain_def, ← Matrix.mulVec_mulVec]
    change ekiCrossCov μ G *ᵥ v = _
    rw [ekiCrossCov_def, Matrix.smul_mulVec, Matrix.sum_mulVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  rw [hdisp]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨k, rfl⟩

/-- Schillings–Stuart single-step invariant subspace theorem: every updated particle
`ekiStep μ G Γ y η j` remains in the $\mathbb{R}$-linear span of the ensemble `μ`. -/
theorem ekiStep_mem_span (μ : Fin J → p → ℝ) (G : Fin J → d → ℝ)
    (Γ : Matrix d d ℝ) (y : d → ℝ) (η : Fin J → d → ℝ) (j : Fin J) :
    ekiStep μ G Γ y η j ∈ Submodule.span ℝ (Set.range μ) := by
  have hanom_le :
      Submodule.span ℝ (Set.range fun k : Fin J ↦ μ k - ekiMean μ) ≤
        Submodule.span ℝ (Set.range μ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨k, rfl⟩) (ekiMean_mem_span μ)
  have hinc : ekiStep μ G Γ y η j - μ j ∈ Submodule.span ℝ (Set.range μ) :=
    hanom_le (ekiStep_sub_mem_anomaly_span μ G Γ y η j)
  have hsum : μ j + (ekiStep μ G Γ y η j - μ j) ∈ Submodule.span ℝ (Set.range μ) :=
    Submodule.add_mem _ (Submodule.subset_span ⟨j, rfl⟩) hinc
  simpa only [add_sub_cancel] using hsum

/-- Iterated EKI inner loop executing `n_kf` update steps for a forward observation map `obs`
and step-wise noise realizations `η`. -/
noncomputable def ekiFilterIter (obs : (p → ℝ) → d → ℝ) (Γ : Matrix d d ℝ)
    (y : d → ℝ) (μ₀ : Fin J → p → ℝ) :
    {n_kf : ℕ} → (Fin n_kf → Fin J → d → ℝ) → Fin J → p → ℝ
  | 0, _ => μ₀
  | n + 1, η =>
      let prev := ekiFilterIter obs Γ y μ₀ (fun k : Fin n ↦ η k.castSucc)
      ekiStep prev (fun j ↦ obs (prev j)) Γ y (η (Fin.last n))

@[simp, grind =] lemma ekiFilterIter_zero (obs : (p → ℝ) → d → ℝ) (Γ : Matrix d d ℝ)
    (y : d → ℝ) (μ₀ : Fin J → p → ℝ) (η : Fin 0 → Fin J → d → ℝ) :
    ekiFilterIter obs Γ y μ₀ η = μ₀ := rfl

@[simp, grind =] lemma ekiFilterIter_succ {n : ℕ} (obs : (p → ℝ) → d → ℝ)
    (Γ : Matrix d d ℝ) (y : d → ℝ) (μ₀ : Fin J → p → ℝ)
    (η : Fin (n + 1) → Fin J → d → ℝ) :
    ekiFilterIter obs Γ y μ₀ η =
      ekiStep (ekiFilterIter obs Γ y μ₀ (fun k : Fin n ↦ η k.castSucc))
        (fun j ↦ obs (ekiFilterIter obs Γ y μ₀ (fun k : Fin n ↦ η k.castSucc) j))
        Γ y (η (Fin.last n)) := rfl

/-- EKI solution estimate given by the ensemble mean at the terminal filtering step. -/
noncomputable def ekiEstimate {n_kf : ℕ} (obs : (p → ℝ) → d → ℝ) (Γ : Matrix d d ℝ)
    (y : d → ℝ) (μ₀ : Fin J → p → ℝ) (η : Fin n_kf → Fin J → d → ℝ) : p → ℝ :=
  ekiMean (ekiFilterIter obs Γ y μ₀ η)

lemma ekiEstimate_def {n_kf : ℕ} (obs : (p → ℝ) → d → ℝ) (Γ : Matrix d d ℝ)
    (y : d → ℝ) (μ₀ : Fin J → p → ℝ) (η : Fin n_kf → Fin J → d → ℝ) :
    ekiEstimate obs Γ y μ₀ η = ekiMean (ekiFilterIter obs Γ y μ₀ η) := rfl

@[simp, grind =] lemma ekiEstimate_apply {n_kf : ℕ} (obs : (p → ℝ) → d → ℝ) (Γ : Matrix d d ℝ)
    (y : d → ℝ) (μ₀ : Fin J → p → ℝ) (η : Fin n_kf → Fin J → d → ℝ) (i : p) :
    ekiEstimate obs Γ y μ₀ η i = ekiMean (ekiFilterIter obs Γ y μ₀ η) i := rfl

@[simp, grind =] lemma ekiEstimate_zero (obs : (p → ℝ) → d → ℝ) (Γ : Matrix d d ℝ)
    (y : d → ℝ) (μ₀ : Fin J → p → ℝ) (η : Fin 0 → Fin J → d → ℝ) :
    ekiEstimate obs Γ y μ₀ η = ekiMean μ₀ := rfl

/-- Multi-step Schillings–Stuart invariant subspace theorem: after any `n_kf` EKI steps, every
ensemble member stays in the $\mathbb{R}$-linear span of the initial ensemble `μ₀`. -/
theorem ekiFilterIter_mem_span {n_kf : ℕ} (obs : (p → ℝ) → d → ℝ) (Γ : Matrix d d ℝ)
    (y : d → ℝ) (μ₀ : Fin J → p → ℝ) (η : Fin n_kf → Fin J → d → ℝ) (j : Fin J) :
    ekiFilterIter obs Γ y μ₀ η j ∈ Submodule.span ℝ (Set.range μ₀) := by
  induction n_kf generalizing j with
  | zero => exact Submodule.subset_span ⟨j, rfl⟩
  | succ n ih =>
    let prev := ekiFilterIter obs Γ y μ₀ (fun k : Fin n ↦ η k.castSucc)
    have hprev_le : Submodule.span ℝ (Set.range prev) ≤ Submodule.span ℝ (Set.range μ₀) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact ih (fun m ↦ η m.castSucc) k
    rw [ekiFilterIter_succ]
    exact hprev_le (ekiStep_mem_span prev (fun m ↦ obs (prev m)) Γ y (η (Fin.last n)) j)

/-- The terminal EKI ensemble mean `ekiEstimate` lies in the $\mathbb{R}$-linear span of the
initial ensemble `μ₀`. -/
theorem ekiEstimate_mem_span {n_kf : ℕ} (obs : (p → ℝ) → d → ℝ) (Γ : Matrix d d ℝ)
    (y : d → ℝ) (μ₀ : Fin J → p → ℝ) (η : Fin n_kf → Fin J → d → ℝ) :
    ekiEstimate obs Γ y μ₀ η ∈ Submodule.span ℝ (Set.range μ₀) := by
  rw [ekiEstimate_def, ekiMean_def]
  exact Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun j _ ↦
    ekiFilterIter_mem_span obs Γ y μ₀ η j

end EkiUpdateAndSubspace

/-! ### Non-degenerate intended-domain witness -/
section IntendedDomainWitness

/-- Non-degenerate three-particle, two-age-group EKI witness: strictly positive mortality rates
and population trajectories produce strictly positive accumulated deaths via
`ekiAccumulatedMortality`, a symmetric positive-definite diagonal noise covariance $\Gamma$,
a positive-definite invertible regularized innovation covariance `ekiRegObsCov G Γ`, and a
nonzero Kalman gain `ekiGain μ G Γ`. -/
theorem exists_nondegenerate_eki_witness :
    ∃ (μ : Fin 3 → Fin 2 → ℝ) (u : Fin 3 → Fin 2 → Fin 2 → ℝ) (dΓ : Fin 2 → ℝ),
      (∀ j i, 0 < μ j i) ∧
      (∀ j k i, 0 < u j k i) ∧
      (∀ i, 0 < dΓ i) ∧
      (let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal dΓ
       let G : Fin 3 → Fin 2 → ℝ := fun j ↦ ekiAccumulatedMortality (1 / 2) (μ j) (u j)
       (∀ j i, 0 < G j i) ∧
       Γ.PosDef ∧
       (ekiRegObsCov G Γ).PosDef ∧
       IsUnit (ekiRegObsCov G Γ) ∧
       ekiGain μ G Γ ≠ 0) := by
  let μ : Fin 3 → Fin 2 → ℝ := fun
    | 0, 0 => 1 / 100 | 0, 1 => 2 / 100
    | 1, 0 => 2 / 100 | 1, 1 => 4 / 100
    | 2, 0 => 3 / 100 | 2, 1 => 3 / 100
  let u : Fin 3 → Fin 2 → Fin 2 → ℝ := fun _ _ ↦ fun
    | 0 => 100 | 1 => 200
  let dΓ : Fin 2 → ℝ := fun i ↦ (i.1 : ℝ) + 1
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal dΓ
  let G : Fin 3 → Fin 2 → ℝ := fun j ↦ ekiAccumulatedMortality (1 / 2) (μ j) (u j)
  have hμ_pos : ∀ j i, 0 < μ j i := by
    intro j i; fin_cases j <;> fin_cases i <;> norm_num [μ]
  have hu_pos : ∀ j k i, 0 < u j k i := by
    intro j k i; fin_cases i <;> norm_num [u]
  have hdΓ_pos : ∀ i, 0 < dΓ i := fun i ↦ by positivity
  have hG_pos : ∀ j i, 0 < G j i := fun j i ↦
    ekiAccumulatedMortality_pos (by norm_num) (hμ_pos j i) (fun k ↦ hu_pos j k i)
  have hΓ_posDef : Γ.PosDef := Matrix.PosDef.diagonal hdΓ_pos
  have hReg_posDef : (ekiRegObsCov G Γ).PosDef := posDef_ekiRegObsCov G hΓ_posDef
  have hReg_unit : IsUnit (ekiRegObsCov G Γ) := isUnit_ekiRegObsCov G hΓ_posDef
  have hCross_ne : ekiCrossCov μ G ≠ 0 := by
    have hEntry : ekiCrossCov μ G 0 0 ≠ 0 := by
      simp only [ekiCrossCov_apply, ekiMean_fun_apply, G, ekiAccumulatedMortality_apply,
        Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, μ, u]
      norm_num
    intro hZero
    apply hEntry
    rw [hZero, Matrix.zero_apply]
  have hGain_ne : ekiGain μ G Γ ≠ 0 := by
    intro hZero
    apply hCross_ne
    have hMul : ekiGain μ G Γ * ekiRegObsCov G Γ = 0 := by rw [hZero, Matrix.zero_mul]
    rw [ekiGain_eq_ekiCrossCov_mul_inv_ekiRegObsCov, Matrix.mul_assoc,
      inv_mul_ekiRegObsCov G hΓ_posDef, Matrix.mul_one] at hMul
    exact hMul
  exact ⟨μ, u, dΓ, hμ_pos, hu_pos, hdΓ_pos, hG_pos, hΓ_posDef, hReg_posDef, hReg_unit, hGain_ne⟩

end IntendedDomainWitness

end Papers.arxiv_2503_16297
