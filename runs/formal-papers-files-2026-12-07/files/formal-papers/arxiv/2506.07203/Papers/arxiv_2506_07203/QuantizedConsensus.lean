module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Piljae Jang, "Adaptive
   Consensus with Exponential Decay", arXiv:2506.07203 (v1), https://arxiv.org/abs/2506.07203v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2506_07203.Defs
public import Papers.arxiv_2506_07203.Krasovskii

import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Quantized Adaptive Consensus: Krasovskii Regularization, Solutions, and Decay

This module formalizes the uniform quantizer Krasovskii regularization, coupled state-and-estimator
Krasovskii differential inclusion, global trajectory existence, almost-everywhere shared selector
decomposition, absolutely continuous Lyapunov differential inequality, and exponential practical
consensus bounds under standard Lean axioms for Woocheol Choi and Piljae Jang,
*Adaptive Consensus with Exponential Decay*, `arXiv:2506.07203v1`:

1. **Uniform quantizer Krasovskii regularization and stacked hull bounds**:
   closed-interval inclusion $\mathcal{K}[\Delta_u](y) \subseteq [-\sigma / 2, \sigma / 2]$, exact
   two-regime characterization separating singleton continuity points
   $y \notin (\mathbb{Z} + 1 / 2)\sigma$ from half-integer jump points
   $\mathcal{K}[\Delta_u]((k + 1 / 2)\sigma) = [-\sigma / 2, \sigma / 2]$, and coordinatewise and
   Euclidean squared-norm bounds on `krasovskiiReg (stackedQuantizerErr σ)`.
2. **Coupled Krasovskii trajectory, global existence, and shared selector decomposition**:
   coupled state-and-estimator vector field `quantizedCoupledDrift`, global forward Krasovskii
   solution predicate `IsQuantizedConsensusKrasovskiiSol`, affine continuous-multiplier
   decomposition into nominal closed-loop drift plus `quantizedErrMultiplier` applied to
   `stackedQuantizerErr`, global existence for arbitrary initial conditions under positive
   quantizer step and bounded continuous regressors (`exists_quantizedConsensusKrasovskiiSol`), and
   almost-everywhere shared Krasovskii selector representation
   (`ae_shared_selector_of_isQuantizedConsensusKrasovskiiSol`).
3. **AC Lyapunov differential inequality and exponential practical consensus**:
   coupled Lyapunov functional `quantizedConsensusLyapunov` and decay rate `quantizedDecayRate`
   ($\min\{\gamma / 2, q\}$), almost-everywhere dissipation inequality absorbing both state and
   parameter-update quantization disturbances via Frobenius Cauchy–Schwarz and Young's inequality
   (`ae_deriv_quantizedConsensusLyapunov_le`), and strict $O(\sigma^2)$ exponential Lyapunov decay
   (`quantizedConsensusLyapunov_exp_decay_lt`).

The non-strict $O(\sigma^2)$ / $O(\sigma)$ consensus theorems and double-integrator benchmark
witness live in `Papers/arxiv_2506_07203/QuantizedDecay.lean`.

## Main declarations

- **Uniform quantizer Krasovskii calculus**:
  `krasovskiiReg_quantizerErr_subset_Icc`, `krasovskiiReg_quantizerErr_eq_singleton`,
  `krasovskiiReg_quantizerErr_half_int`, `stackedQuantizerErr`,
  `mem_Icc_of_mem_krasovskiiReg_stackedQuantizerErr`,
  `dotProduct_le_of_mem_krasovskiiReg_stackedQuantizerErr`.
- **Coupled Krasovskii system, existence, and shared selector**:
  `quantizedCoupledDrift`, `IsQuantizedConsensusKrasovskiiSol`, `quantizedNominalDrift`,
  `quantizedErrMultiplier`, `quantizedCoupledDrift_eq_nominal_add_errMultiplier`,
  `exists_quantizedConsensusKrasovskiiSol`,
  `ae_shared_selector_of_isQuantizedConsensusKrasovskiiSol`.
- **Quantized AC Lyapunov differential inequality**:
  `quantizedConsensusLyapunov`, `quantizedConsensusLyapunov_nonneg`, `quantizedDecayRate`,
  `quantizedDecayRate_pos`, `ae_deriv_quantizedConsensusLyapunov_le`,
  `quantizedConsensusLyapunov_exp_decay_lt`.

## Source correspondence

Corresponds to Section 4 of `AdCL_v7.tex` (`arXiv:2506.07203v1`,
lines 349–491):
- Discontinuous ODEs and uniform quantizer Krasovskii hull (`\label{discon}`,
  lines 354–378):
  `krasovskiiReg_quantizerErr_subset_Icc`, `krasovskiiReg_quantizerErr_eq_singleton`,
  `krasovskiiReg_quantizerErr_half_int`, `stackedQuantizerErr`,
  `mem_Icc_of_mem_krasovskiiReg_stackedQuantizerErr`,
  `dotProduct_le_of_mem_krasovskiiReg_stackedQuantizerErr`.
- Coupled quantized state-and-estimator Krasovskii inclusion, global existence, and vectorial
  selector representation (`\label{eq-2-4}`, lines 382–400):
  `quantizedCoupledDrift`, `IsQuantizedConsensusKrasovskiiSol`,
  `quantizedCoupledDrift_eq_nominal_add_errMultiplier`,
  `exists_quantizedConsensusKrasovskiiSol`,
  `ae_shared_selector_of_isQuantizedConsensusKrasovskiiSol`.
- Theorem 4.1 and AC Lyapunov differential inequality (`\label{eq-4-7}`, lines 369–379 and 401–491):
  `quantizedConsensusLyapunov`, `quantizedDecayRate`, `ae_deriv_quantizedConsensusLyapunov_le`,
  `quantizedConsensusLyapunov_exp_decay_lt`.

## Formalization notes

- In line 403 (and line 290), the Lyapunov function is written with a factor $\frac{1}{2}$ on
  $\sum_{i=1}^n \mathrm{tr}(\tilde{\theta}_i^\top \tilde{\theta}_i)$, whereas differentiating
  $x^\top (\mathcal{L} \otimes P) x$ produces $-2 \tilde{\Theta}^\top \Phi^\top (\mathcal{L}
  \otimes B^\top P) x$ with factor $2$; `quantizedConsensusLyapunov` omits the $\frac{1}{2}$ factor
  so that $\frac{d}{dt} \sum_i \|\tilde{\theta}_i\|^2 = 2 \sum_i \tilde{\theta}_i^\top
  \dot{\tilde{\theta}}_i$ cancels the nominal cross-term identically.
- In lines 431–441, subtracting the quantized update law
  $\dot{\hat{\theta}}_i$ from the unquantized cross-term leaves an estimator quantization mismatch
  $E_\theta(t) = 2 \sum_{i=1}^n \tilde{\theta}_i(t)^\top \Phi_i(t, x_i(t))^\top B^\top P
  \sum_{j=1}^n a_{ij}(v_i(t) - v_j(t))$ driven by the shared Krasovskii selector $v(t)$ of the
  coupled $(x, \hat{\theta})$ inclusion. Using the standing boundedness of $\Phi_i$, Cauchy–Schwarz
  and Young's inequality bound $E_\theta(t) \le q \sum_{i=1}^n \|\tilde{\theta}_i(t)\|^2 +
  J_\theta \|v(t)\|^2$, which is absorbed by $-2 q \sum_{i=1}^n \|\tilde{\theta}_i(t)\|^2$ to
  preserve the exact $-\min\{\gamma / 2, q\} V(t) + O(\sigma^2)$ decay rate.
- Line 445 contains a display typo writing $\gamma x^\top (\mathcal{L}^2 \otimes P B B^\top P) x$
  in place of $\gamma x^\top (\mathcal{L} \otimes P) x$ (superseded by the split bound on line
  463), and line 487 absorbs the stacked vector dimension factor $n p / 4$ from
  $\|v(s)\|^2 \le n p (\sigma / 2)^2$ into the asymptotic $O(\sigma^2)$ constant.
-/

@[expose] public section

namespace Papers.arxiv_2506_07203

open Filter Function MeasureTheory Metric Set
open scoped Matrix Kronecker Matrix.Norms.Elementwise Topology

/-! ### 1. Uniform Quantizer Krasovskii Regularization and Stacked Hull Bounds -/

section QuantizerKrasovskii

/-- For `0 < σ`, the Krasovskii regularization of `quantizerErr σ` at any `y : ℝ` is contained in
`[-σ / 2, σ / 2]`. -/
theorem krasovskiiReg_quantizerErr_subset_Icc {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    krasovskiiReg (quantizerErr σ) y ⊆ Set.Icc (-σ / 2) (σ / 2) :=
  krasovskiiReg_subset_of_closed_convex isClosed_Icc (convex_Icc (-σ / 2) (σ / 2))
    ⟨1, zero_lt_one, fun z _ ↦ ⟨(neg_div_two_lt_quantizerErr hσ z).le, quantizerErr_le hσ z⟩⟩

/-- Away from the half-integer jump lattice `(ℤ + 1 / 2) * σ`, `quantizerErr σ` is locally affine
and hence its Krasovskii regularization collapses to `{quantizerErr σ y}`. -/
theorem krasovskiiReg_quantizerErr_eq_singleton {σ y : ℝ} (hσ : 0 < σ)
    (hy : ∀ k : ℤ, y ≠ ((k : ℝ) + 1 / 2) * σ) :
    krasovskiiReg (quantizerErr σ) y = {quantizerErr σ y} := by
  set k : ℤ := ⌊y / σ + 1 / 2⌋
  have hk_le : (k : ℝ) ≤ y / σ + 1 / 2 := Int.floor_le (y / σ + 1 / 2)
  have hk_lt : y / σ + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (y / σ + 1 / 2)
  have hk_ne : (k : ℝ) ≠ y / σ + 1 / 2 := fun heq ↦ hy (k - 1) <| by
    have hydiv : y / σ = ((k - 1 : ℤ) : ℝ) + 1 / 2 := by push_cast; linarith
    calc y = (y / σ) * σ := (div_mul_cancel₀ y hσ.ne').symm
      _ = (((k - 1 : ℤ) : ℝ) + 1 / 2) * σ := by rw [hydiv]
  have hk_strict : (k : ℝ) < y / σ + 1 / 2 := lt_of_le_of_ne hk_le hk_ne
  have ha : ((k : ℝ) - 1 / 2) * σ < y := by
    have hmul := mul_lt_mul_of_pos_right (by linarith : (k : ℝ) - 1 / 2 < y / σ) hσ
    rwa [div_mul_cancel₀ y hσ.ne'] at hmul
  have hb : y < ((k : ℝ) + 1 / 2) * σ := by
    have hmul := mul_lt_mul_of_pos_right (by linarith : y / σ < (k : ℝ) + 1 / 2) hσ
    rwa [div_mul_cancel₀ y hσ.ne'] at hmul
  have hloc : quantizerErr σ =ᶠ[𝓝 y] fun z : ℝ ↦ (k : ℝ) * σ - z := by
    filter_upwards [Ioo_mem_nhds ha hb] with z hz
    have hz1 : (k : ℝ) - 1 / 2 < z / σ := (lt_div_iff₀ hσ).mpr hz.1
    have hz2 : z / σ < (k : ℝ) + 1 / 2 := (div_lt_iff₀ hσ).mpr hz.2
    have hfl : ⌊z / σ + 1 / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [quantizerErr_def, uniformQuantizer_def, hfl]
  exact krasovskiiReg_eq_singleton_of_continuousAt
    (((continuous_const.sub continuous_id).continuousAt).congr hloc.symm)

/-- At every half-integer jump point `((k : ℝ) + 1 / 2) * σ` (`0 < σ`), the Krasovskii
regularization of `quantizerErr σ` equals the full closed interval `[-σ / 2, σ / 2]`. -/
theorem krasovskiiReg_quantizerErr_half_int {σ : ℝ} (hσ : 0 < σ) (k : ℤ) :
    krasovskiiReg (quantizerErr σ) (((k : ℝ) + 1 / 2) * σ) = Set.Icc (-σ / 2) (σ / 2) := by
  set y : ℝ := ((k : ℝ) + 1 / 2) * σ
  refine Subset.antisymm (krasovskiiReg_quantizerErr_subset_Icc hσ y) ?_
  have hright_val : quantizerErr σ y = σ / 2 := by
    rw [quantizerErr_def, uniformQuantizer_def]
    have harg : y / σ + 1 / 2 = ((k + 1 : ℤ) : ℝ) := by
      dsimp only [y]; rw [mul_div_cancel_right₀ _ hσ.ne']; push_cast; ring
    rw [harg, Int.floor_intCast]; dsimp only [y]; push_cast; ring
  have hright : σ / 2 ∈ krasovskiiReg (quantizerErr σ) y :=
    hright_val ▸ self_mem_krasovskiiReg (quantizerErr σ) y
  let xs : ℕ → ℝ := fun n ↦ y - σ / ((n : ℝ) + 2)
  have hxs_val : ∀ n : ℕ, quantizerErr σ (xs n) = -σ / 2 + σ / ((n : ℝ) + 2) := fun n ↦ by
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hn2
    have hinv_lt : 1 / ((n : ℝ) + 2) < 1 :=
      (div_lt_one hn2).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have harg : xs n / σ + 1 / 2 = (k : ℝ) + 1 - 1 / ((n : ℝ) + 2) := by
      dsimp only [xs, y]; field_simp [hσ.ne', hn2.ne']; ring
    have hfl : ⌊xs n / σ + 1 / 2⌋ = k := by
      rw [harg]; exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [quantizerErr_def, uniformQuantizer_def, hfl]; dsimp only [xs, y]; ring
  have hdecay : Tendsto (fun n : ℕ ↦ σ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul σ
  have hxs_lim : Tendsto xs atTop (𝓝 y) := by
    simpa only [xs, sub_zero] using tendsto_const_nhds.sub hdecay
  have hws_lim : Tendsto (fun n : ℕ ↦ quantizerErr σ (xs n)) atTop (𝓝 (-σ / 2)) := by
    have hlim : Tendsto (fun n : ℕ ↦ -σ / 2 + σ / ((n : ℝ) + 2)) atTop (𝓝 (-σ / 2 + 0)) :=
      tendsto_const_nhds.add hdecay
    simpa only [hxs_val, add_zero] using hlim
  have hleft : -σ / 2 ∈ krasovskiiReg (quantizerErr σ) y :=
    mem_krasovskiiReg_of_tendsto hxs_lim hws_lim fun n ↦ self_mem_krasovskiiReg (quantizerErr σ) _
  exact (convex_krasovskiiReg (quantizerErr σ) y).ordConnected.out hleft hright

/-- Stacked multi-agent quantization error `stackVec (fun i ↦ vecQuantizerErr σ (z.1 i))` on the
coupled state-estimator space `(Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)`. -/
noncomputable def stackedQuantizerErr {n p m : ℕ} (σ : ℝ)
    (z : (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) : Fin n × Fin p → ℝ :=
  stackVec (fun i ↦ vecQuantizerErr σ (z.1 i))

/-- Definitional unfolding of `stackedQuantizerErr`. -/
theorem stackedQuantizerErr_def {n p m : ℕ} (σ : ℝ)
    (z : (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) :
    stackedQuantizerErr σ z = stackVec (fun i ↦ vecQuantizerErr σ (z.1 i)) := rfl

/-- Coordinatewise evaluation of `stackedQuantizerErr`. -/
@[simp, grind =]
lemma stackedQuantizerErr_apply {n p m : ℕ} (σ : ℝ)
    (z : (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) (il : Fin n × Fin p) :
    stackedQuantizerErr σ z il = quantizerErr σ (z.1 il.1 il.2) := by
  rw [stackedQuantizerErr_def, stackVec_apply, vecQuantizerErr_apply]

/-- Every selector `v ∈ krasovskiiReg (stackedQuantizerErr σ) z` (`0 < σ`) takes values in the
coordinate box `[-σ / 2, σ / 2]`. -/
theorem mem_Icc_of_mem_krasovskiiReg_stackedQuantizerErr {n p m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {z : (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)} {v : Fin n × Fin p → ℝ}
    (hv : v ∈ krasovskiiReg (stackedQuantizerErr σ) z) (il : Fin n × Fin p) :
    v il ∈ Set.Icc (-σ / 2) (σ / 2) :=
  krasovskiiReg_pi_subset_Icc (a := fun _ ↦ -σ / 2) (b := fun _ ↦ σ / 2)
    (fun y jk ↦ by
      rw [stackedQuantizerErr_apply]
      exact ⟨(neg_div_two_lt_quantizerErr hσ _).le, quantizerErr_le hσ _⟩) z v hv il

/-- Squared Euclidean dot-product bound `v ⬝ᵥ v ≤ (n * p : ℝ) * (σ / 2) ^ 2` for every Krasovskii
selector `v ∈ krasovskiiReg (stackedQuantizerErr σ) z` (`0 < σ`). -/
theorem dotProduct_le_of_mem_krasovskiiReg_stackedQuantizerErr {n p m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {z : (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)} {v : Fin n × Fin p → ℝ}
    (hv : v ∈ krasovskiiReg (stackedQuantizerErr σ) z) :
    v ⬝ᵥ v ≤ (n * p : ℝ) * (σ / 2) ^ 2 := by
  simp only [dotProduct, ← sq]
  calc ∑ il : Fin n × Fin p, (v il) ^ 2
      ≤ ∑ _il : Fin n × Fin p, (σ / 2) ^ 2 := Finset.sum_le_sum fun il _ ↦ by
        obtain ⟨hlo, hhi⟩ := mem_Icc_of_mem_krasovskiiReg_stackedQuantizerErr hσ hv il
        rw [← sq_abs (v il)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, hhi⟩) 2
    _ = (n * p : ℝ) * (σ / 2) ^ 2 := by simp [mul_assoc]

private lemma norm_stackedQuantizerErr_le {n p m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (z : (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) :
    ‖stackedQuantizerErr σ z‖ ≤ σ / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun il ↦ ?_
  rw [stackedQuantizerErr_apply, Real.norm_eq_abs, quantizerErr_def]
  exact abs_uniformQuantizer_sub_le hσ _

end QuantizerKrasovskii

/-! ### 2. Coupled Krasovskii Trajectory, Global Existence, and Shared Selector Decomposition -/

section CoupledKrasovskii

section PrivateBoundAndContinuityHelpers

private lemma exists_entry_bound_of_isBounded {n p q m : ℕ}
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    (hΦ_bdd : ∀ i : Fin n, Bornology.IsBounded (Set.range (Function.uncurry (Φ i)))) :
    ∃ C ≥ (0 : ℝ), ∀ (i : Fin n) (t : ℝ) (y : Fin p → ℝ) (l : Fin q) (k : Fin m),
      |Φ i t y l k| ≤ C := by
  have hi : ∀ i : Fin n, ∃ R ≥ (0 : ℝ), ∀ t y, ‖Φ i t y‖ ≤ R := fun i ↦ by
    obtain ⟨R, hR⟩ := (hΦ_bdd i).subset_closedBall 0
    refine ⟨max R 0, le_max_right R 0, fun t y ↦ ?_⟩
    have hmem : Φ i t y ∈ Metric.closedBall 0 R := hR ⟨(t, y), rfl⟩
    exact (mem_closedBall_zero_iff.mp hmem).trans (le_max_left R 0)
  choose R hR_nn hR using hi
  refine ⟨∑ i : Fin n, R i, Finset.sum_nonneg fun i _ ↦ hR_nn i, fun i t y l k ↦ ?_⟩
  have h1 : |Φ i t y l k| ≤ ‖Φ i t y‖ := by
    simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm (Φ i t y) (i := l) (j := k)
  exact h1.trans ((hR i t y).trans (Finset.single_le_sum (fun j _ ↦ hR_nn j) (Finset.mem_univ i)))

private lemma continuous_mulVec_of_continuous {X : Type*} [TopologicalSpace X] {d₁ d₂ : ℕ}
    {M : X → Matrix (Fin d₁) (Fin d₂) ℝ} {v : X → Fin d₂ → ℝ}
    (hM : ∀ a b, Continuous (fun x ↦ M x a b)) (hv : Continuous v) :
    Continuous (fun x ↦ M x *ᵥ v x) := by
  refine continuous_pi fun a ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum Finset.univ fun b _ ↦ (hM a b).mul ((continuous_apply b).comp hv)

private lemma norm_mulVec_le {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) (v : Fin d₂ → ℝ) :
    ‖M *ᵥ v‖ ≤ (∑ a : Fin d₁, ∑ b : Fin d₂, |M a b|) * ‖v‖ := by
  have hsum_nn : 0 ≤ ∑ a : Fin d₁, ∑ b : Fin d₂, |M a b| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hsum_nn (norm_nonneg v))).mpr fun a ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  have hrow : ∑ b : Fin d₂, |M a b| ≤ ∑ a' : Fin d₁, ∑ b : Fin d₂, |M a' b| :=
    Finset.single_le_sum (f := fun a' : Fin d₁ ↦ ∑ b : Fin d₂, |M a' b|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
  calc |∑ b : Fin d₂, M a b * v b|
      ≤ ∑ b : Fin d₂, |M a b * v b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : Fin d₂, |M a b| * |v b| := Finset.sum_congr rfl fun b _ ↦ abs_mul _ _
    _ ≤ ∑ b : Fin d₂, |M a b| * ‖v‖ := Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v b)
          (abs_nonneg _)
    _ = (∑ b : Fin d₂, |M a b|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ a' : Fin d₁, ∑ b : Fin d₂, |M a' b|) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hrow (norm_nonneg v)

end PrivateBoundAndContinuityHelpers

variable {n p q m r : ℕ}

/-- Coupled state and parameter-estimator drift `(quantizedStateDrift, quantizedUpdateDrift)` on
`(Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)`. -/
noncomputable def quantizedCoupledDrift (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α σ : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ) (t : ℝ) (z : (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) :
    (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ) :=
  (quantizedStateDrift G A B P α σ Φ θ z.1 t z.2,
    quantizedUpdateDrift G B P σ Φ tHist xHist θ z.1 t z.2)

/-- Definitional unfolding of `quantizedCoupledDrift`. -/
theorem quantizedCoupledDrift_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α σ : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ) (t : ℝ) (z : (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) :
    quantizedCoupledDrift G A B P α σ Φ tHist xHist θ t z =
      (quantizedStateDrift G A B P α σ Φ θ z.1 t z.2,
        quantizedUpdateDrift G B P σ Φ tHist xHist θ z.1 t z.2) := rfl

/-- First (state) component of `quantizedCoupledDrift`. -/
@[simp, grind =]
lemma quantizedCoupledDrift_fst (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α σ : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ) (t : ℝ) (z : (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) :
    (quantizedCoupledDrift G A B P α σ Φ tHist xHist θ t z).1 =
      quantizedStateDrift G A B P α σ Φ θ z.1 t z.2 := rfl

/-- Second (parameter-estimator) component of `quantizedCoupledDrift`. -/
@[simp, grind =]
lemma quantizedCoupledDrift_snd (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α σ : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ) (t : ℝ) (z : (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) :
    (quantizedCoupledDrift G A B P α σ Φ tHist xHist θ t z).2 =
      quantizedUpdateDrift G B P σ Φ tHist xHist θ z.1 t z.2 := rfl

/-- Global forward Krasovskii trajectory predicate on `[t₀, ∞)` for the coupled quantized consensus
and concurrent-learning adaptive update system. -/
def IsQuantizedConsensusKrasovskiiSol (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α σ : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ) (t₀ : ℝ)
    (x : ℝ → Fin n → Fin p → ℝ) (θHat : ℝ → Fin n → Fin m → ℝ) : Prop :=
  IsNonautKrasovskiiSolFrom (quantizedCoupledDrift G A B P α σ Φ tHist xHist θ) t₀
    (fun t ↦ (x t, θHat t))

/-- Definitional unfolding of `IsQuantizedConsensusKrasovskiiSol`. -/
theorem isQuantizedConsensusKrasovskiiSol_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α σ : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ) (t₀ : ℝ)
    (x : ℝ → Fin n → Fin p → ℝ) (θHat : ℝ → Fin n → Fin m → ℝ) :
    IsQuantizedConsensusKrasovskiiSol G A B P α σ Φ tHist xHist θ t₀ x θHat =
      IsNonautKrasovskiiSolFrom (quantizedCoupledDrift G A B P α σ Φ tHist xHist θ) t₀
        (fun t ↦ (x t, θHat t)) := rfl

/-- Equivalence characterization of `IsQuantizedConsensusKrasovskiiSol`. -/
@[simp, grind =]
lemma isQuantizedConsensusKrasovskiiSol_iff {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    {α σ : ℝ} {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    {θ : Fin n → Fin m → ℝ} {t₀ : ℝ}
    {x : ℝ → Fin n → Fin p → ℝ} {θHat : ℝ → Fin n → Fin m → ℝ} :
    IsQuantizedConsensusKrasovskiiSol G A B P α σ Φ tHist xHist θ t₀ x θHat ↔
      IsNonautKrasovskiiSolFrom (quantizedCoupledDrift G A B P α σ Φ tHist xHist θ) t₀
        (fun t ↦ (x t, θHat t)) := Iff.rfl

/-- Nominal unquantized coupled drift `(closedLoopStateDrift, concurrentUpdateDrift)` on
`ℝ × ((Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ))`. -/
def quantizedNominalDrift (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ)
    (tz : ℝ × ((Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ))) :
    (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ) :=
  (closedLoopStateDrift G A B P α Φ θ tz.2.1 tz.1 tz.2.2,
    concurrentUpdateDrift G B P Φ tHist xHist θ tz.2.1 tz.1 tz.2.2)

/-- Definitional unfolding of `quantizedNominalDrift`. -/
theorem quantizedNominalDrift_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ)
    (tz : ℝ × ((Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ))) :
    quantizedNominalDrift G A B P α Φ tHist xHist θ tz =
      (closedLoopStateDrift G A B P α Φ θ tz.2.1 tz.1 tz.2.2,
        concurrentUpdateDrift G B P Φ tHist xHist θ tz.2.1 tz.1 tz.2.2) := rfl

/-- Constant state-quantization error linear multiplier for `quantizedErrMultiplier`. -/
noncomputable def stateErrCLM (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ) (α : ℝ) :
    (Fin n × Fin p → ℝ) →L[ℝ] ((Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (fun i ↦ B *ᵥ (α • (feedbackGain B P *ᵥ
            ∑ j : Fin n, G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j))), 0)
      map_add' := fun u v ↦ by
        ext i k
        · have hsub : ∀ j : Fin n,
              G.adjMatrix ℝ i j • (unstackVec (u + v) i - unstackVec (u + v) j) =
                G.adjMatrix ℝ i j • (unstackVec u i - unstackVec u j) +
                  G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j) := fun j ↦ by
            ext l; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, unstackVec_apply,
              smul_eq_mul]; ring
          simp only [Prod.fst_add, Pi.add_apply, hsub, Finset.sum_add_distrib, Matrix.mulVec_add,
            smul_add]
        · simp
      map_smul' := fun c v ↦ by
        ext i k
        · have hsmul : ∀ j : Fin n,
              G.adjMatrix ℝ i j • (unstackVec (c • v) i - unstackVec (c • v) j) =
                c • (G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j)) := fun j ↦ by
            ext l; simp only [Pi.sub_apply, Pi.smul_apply, unstackVec_apply, smul_eq_mul]; ring
          simp only [RingHom.id_apply, Prod.smul_fst, Pi.smul_apply, hsmul, ← Finset.smul_sum,
            Matrix.mulVec_smul, smul_eq_mul]
          ring
        · simp }

private lemma stateErrCLM_apply (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ) (α : ℝ)
    (v : Fin n × Fin p → ℝ) :
    stateErrCLM G B P α (m := m) v =
      (fun i ↦ B *ᵥ (α • (feedbackGain B P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j))), 0) := rfl

/-- Elementary basis linear multiplier for the estimator quantization disturbance. -/
noncomputable def updateBasisCLM (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (i : Fin n) (l : Fin q) (k : Fin m) :
    (Fin n × Fin p → ℝ) →L[ℝ] ((Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (0, Pi.single i (Pi.single k
          ((Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j))) l)))
      map_add' := fun u v ↦ by
        ext i' k'
        · simp
        · have hsub : ∀ j : Fin n,
              G.adjMatrix ℝ i j • (unstackVec (u + v) i - unstackVec (u + v) j) =
                G.adjMatrix ℝ i j • (unstackVec u i - unstackVec u j) +
                  G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j) := fun j ↦ by
            ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, unstackVec_apply,
              smul_eq_mul]; ring
          simp only [Prod.snd_add, Pi.add_apply, hsub, Finset.sum_add_distrib, Matrix.mulVec_add,
            Pi.single_add]
      map_smul' := fun c v ↦ by
        ext i' k'
        · simp
        · have hsmul : ∀ j : Fin n,
              G.adjMatrix ℝ i j • (unstackVec (c • v) i - unstackVec (c • v) j) =
                c • (G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j)) := fun j ↦ by
            ext a; simp only [Pi.sub_apply, Pi.smul_apply, unstackVec_apply, smul_eq_mul]; ring
          simp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, hsmul, ← Finset.smul_sum,
            Matrix.mulVec_smul, smul_eq_mul]
          by_cases hi : i' = i <;> by_cases hk : k' = k <;> simp [hi, hk] }

private lemma updateBasisCLM_apply (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (i : Fin n) (l : Fin q) (k : Fin m) (v : Fin n × Fin p → ℝ) :
    updateBasisCLM G B P i l k v =
      (0, Pi.single i (Pi.single k
        ((Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j))) l))) :=
  rfl

/-- Continuous linear multiplier `G₁(t, z)` mapping a stacked quantization error vector `v` into the
coupled `(state, estimator)` disturbance space. -/
noncomputable def quantizedErrMultiplier (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ) (α : ℝ)
    (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tz : ℝ × ((Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ))) :
    (Fin n × Fin p → ℝ) →L[ℝ] ((Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) :=
  stateErrCLM G B P α +
    ∑ i : Fin n, ∑ l : Fin q, ∑ k : Fin m,
      Φ i tz.1 (tz.2.1 i) l k • updateBasisCLM G B P i l k

/-- Action of `quantizedErrMultiplier` on any stacked vector `v : Fin n × Fin p → ℝ`. -/
@[simp, grind =]
theorem quantizedErrMultiplier_apply (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ) (α : ℝ)
    (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tz : ℝ × ((Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)))
    (v : Fin n × Fin p → ℝ) :
    quantizedErrMultiplier G B P α Φ tz v =
      (fun i ↦ B *ᵥ (α • (feedbackGain B P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j))),
        fun i ↦ (Φ i tz.1 (tz.2.1 i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j)))) := by
  have happ : quantizedErrMultiplier G B P α Φ tz v = stateErrCLM G B P α (m := m) v +
      ∑ i : Fin n, ∑ l : Fin q, ∑ k : Fin m,
        Φ i tz.1 (tz.2.1 i) l k • updateBasisCLM G B P i l k v := by
    simp [quantizedErrMultiplier]
  rw [happ, stateErrCLM_apply]
  simp_rw [updateBasisCLM_apply]
  ext i a
  · simp only [Prod.fst_add, Pi.add_apply, Prod.fst_sum, Prod.smul_fst, Pi.zero_apply,
      smul_zero, Finset.sum_const_zero, add_zero]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i
      (fun i' _ hi' ↦ Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [Pi.single_eq_of_ne hi'.symm]; simp)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [Pi.single_eq_same]]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single a
      (fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk.symm, mul_zero])
      (fun ha ↦ absurd (Finset.mem_univ a) ha), Pi.single_eq_same]

/-- Exact affine decomposition of `quantizedCoupledDrift` into `quantizedNominalDrift` plus
`quantizedErrMultiplier` applied to `stackedQuantizerErr`. -/
theorem quantizedCoupledDrift_eq_nominal_add_errMultiplier
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α σ : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ) (t : ℝ) (z : (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) :
    quantizedCoupledDrift G A B P α σ Φ tHist xHist θ t z =
      quantizedNominalDrift G A B P α Φ tHist xHist θ (t, z) +
        quantizedErrMultiplier G B P α Φ (t, z) (stackedQuantizerErr σ z) := by
  rw [quantizedCoupledDrift_def, quantizedNominalDrift_def, quantizedErrMultiplier_apply,
    stackedQuantizerErr_def, unstackVec_stackVec]
  ext i a
  · exact congr_fun (quantizedStateDrift_eq_closedLoopStateDrift_add_err G A B P α σ Φ θ z.1 t z.2
      i) a
  · simp only [Prod.snd_add, Pi.add_apply, quantizedUpdateDrift_apply, concurrentUpdateDrift_apply]
    have hsum : (∑ j : Fin n, G.adjMatrix ℝ i j • (vecQuantizer σ (z.1 i) - vecQuantizer σ (z.1 j)))
        = (∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)) +
            ∑ j : Fin n, G.adjMatrix ℝ i j •
              (vecQuantizerErr σ (z.1 i) - vecQuantizerErr σ (z.1 j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_add]; congr 1; ext l
      simp only [Pi.sub_apply, Pi.add_apply, vecQuantizer_apply, vecQuantizerErr_apply,
        quantizerErr_def]
      ring
    rw [hsum, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
    simp only [Pi.sub_apply, Pi.add_apply]
    ring

private lemma continuous_quantizedNominalDrift (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α : ℝ) {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    (hΦ_cont : ∀ i : Fin n, Continuous (Function.uncurry (Φ i)))
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ) :
    Continuous (quantizedNominalDrift G A B P α Φ tHist xHist θ) := by
  let TZ := ℝ × ((Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ))
  have hxi : ∀ i : Fin n, Continuous (fun tz : TZ ↦ tz.2.1 i) := fun i ↦
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hθi : ∀ i : Fin n, Continuous (fun tz : TZ ↦ tz.2.2 i) := fun i ↦
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have hΦ_entry : ∀ (i : Fin n) (l : Fin q) (k : Fin m),
      Continuous (fun tz : TZ ↦ Φ i tz.1 (tz.2.1 i) l k) := fun i l k ↦
    ((hΦ_cont i).comp (continuous_fst.prodMk (hxi i))).matrix_elem l k
  have hdiff : ∀ i : Fin n,
      Continuous (fun tz : TZ ↦ ∑ j : Fin n, G.adjMatrix ℝ i j • (tz.2.1 i - tz.2.1 j)) :=
    fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      ((hxi i).sub (hxi j)).const_smul (G.adjMatrix ℝ i j)
  refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
  · have hAx := continuous_mulVec_of_continuous (fun _ _ ↦ continuous_const) (hxi i)
      (M := fun _ ↦ A)
    have hfb : Continuous (fun tz : TZ ↦
        α • (feedbackGain B P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (tz.2.1 i - tz.2.1 j))) :=
      (continuous_mulVec_of_continuous (fun _ _ ↦ continuous_const) (hdiff i)
        (M := fun _ ↦ feedbackGain B P)).const_smul α
    have hpe : Continuous (fun tz : TZ ↦ paramErr tz.2.2 θ i) :=
      ((hθi i).sub continuous_const).congr fun tz ↦ (paramErr_apply tz.2.2 θ i).symm
    have hΦpe := continuous_mulVec_of_continuous (hΦ_entry i) hpe
    have hB := continuous_mulVec_of_continuous (fun _ _ ↦ continuous_const) (hfb.sub hΦpe)
      (M := fun _ ↦ B)
    exact (hAx.add hB).congr fun tz ↦
      (closedLoopStateDrift_apply G A B P α Φ θ tz.2.1 tz.1 tz.2.2 i).symm
  · have hBP : Continuous (fun tz : TZ ↦
        Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (tz.2.1 i - tz.2.1 j))) :=
      continuous_mulVec_of_continuous (fun _ _ ↦ continuous_const)
        (continuous_mulVec_of_continuous (fun _ _ ↦ continuous_const) (hdiff i) (M := fun _ ↦ P))
        (M := fun _ ↦ Bᵀ)
    have hgrad := continuous_mulVec_of_continuous (fun k l ↦ hΦ_entry i l k) hBP
      (M := fun tz ↦ (Φ i tz.1 (tz.2.1 i))ᵀ)
    have hθ_sub : Continuous (fun tz : TZ ↦ tz.2.2 i - θ i) := (hθi i).sub continuous_const
    have hgram := continuous_mulVec_of_continuous (fun _ _ ↦ continuous_const)
      hθ_sub (M := fun _ ↦ historyGram Φ tHist xHist i)
    exact (hgrad.sub hgram).congr fun tz ↦
      (concurrentUpdateDrift_apply G B P Φ tHist xHist θ tz.2.1 tz.1 tz.2.2 i).symm

private lemma continuous_quantizedErrMultiplier (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ) (α : ℝ)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    (hΦ_cont : ∀ i : Fin n, Continuous (Function.uncurry (Φ i))) :
    Continuous (quantizedErrMultiplier G B P α Φ) := by
  refine continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun l _ ↦ continuous_finsetSum Finset.univ fun k _ ↦ ?_)
  have harg : Continuous (fun tz : ℝ × ((Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) ↦
      (tz.1, tz.2.1 i)) :=
    continuous_fst.prodMk ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  exact (((hΦ_cont i).comp harg).matrix_elem l k).smul continuous_const

private lemma exists_errMultiplier_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ) (α : ℝ)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    (hΦ_bdd : ∀ i : Fin n, Bornology.IsBounded (Set.range (Function.uncurry (Φ i)))) :
    ∃ M ≥ (0 : ℝ), ∀ (t : ℝ) (z : (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)),
      ‖quantizedErrMultiplier G B P α Φ (t, z)‖ ≤ M := by
  obtain ⟨CΦ, hCΦ_nn, hCΦ⟩ := exists_entry_bound_of_isBounded hΦ_bdd
  refine ⟨‖stateErrCLM G B P α (m := m)‖ +
      ∑ i : Fin n, ∑ l : Fin q, ∑ k : Fin m, CΦ * ‖updateBasisCLM G B P i l k‖,
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg hCΦ_nn (norm_nonneg _)), fun t z ↦ ?_⟩
  calc ‖quantizedErrMultiplier G B P α Φ (t, z)‖
      ≤ ‖stateErrCLM G B P α (m := m)‖ +
          ‖∑ i : Fin n, ∑ l : Fin q, ∑ k : Fin m,
            Φ i t (z.1 i) l k • updateBasisCLM G B P i l k‖ := norm_add_le _ _
    _ ≤ ‖stateErrCLM G B P α (m := m)‖ +
          ∑ i : Fin n, ∑ l : Fin q, ∑ k : Fin m,
            ‖Φ i t (z.1 i) l k • updateBasisCLM G B P i l k‖ := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ norm_sum_le _ _))
    _ ≤ ‖stateErrCLM G B P α (m := m)‖ +
          ∑ i : Fin n, ∑ l : Fin q, ∑ k : Fin m, CΦ * ‖updateBasisCLM G B P i l k‖ := by
        gcongr with i _ l _ k _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hCΦ i t (z.1 i) l k) (norm_nonneg _)

/-- **Global forward Krasovskii existence for quantized adaptive consensus.**
Under positive quantizer step `0 < σ` and jointly continuous, globally bounded uncertainty
regressors `Φ i`, for every initial time `t₀`, initial agent state `x₀`, and initial parameter
estimate `θHat₀`, there exists a global Krasovskii trajectory `(x, θHat)` on `[t₀, ∞)` starting at
`(x₀, θHat₀)`. -/
theorem exists_quantizedConsensusKrasovskiiSol (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    (hΦ_cont : ∀ i : Fin n, Continuous (Function.uncurry (Φ i)))
    (hΦ_bdd : ∀ i : Fin n, Bornology.IsBounded (Set.range (Function.uncurry (Φ i))))
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ) (t₀ : ℝ)
    (x₀ : Fin n → Fin p → ℝ) (θHat₀ : Fin n → Fin m → ℝ) :
    ∃ (x : ℝ → Fin n → Fin p → ℝ) (θHat : ℝ → Fin n → Fin m → ℝ),
      x t₀ = x₀ ∧ θHat t₀ = θHat₀ ∧
        IsQuantizedConsensusKrasovskiiSol G A B P α σ Φ tHist xHist θ t₀ x θHat := by
  obtain ⟨CΦ, _, hCΦ⟩ := exists_entry_bound_of_isBounded hΦ_bdd
  obtain ⟨M_G₁, hM_G₁_nn, hG₁_le⟩ := exists_errMultiplier_bound G B P α hΦ_bdd
  set cA : ℝ := ∑ a : Fin p, ∑ b : Fin p, |A a b|
  set cB : ℝ := ∑ a : Fin p, ∑ b : Fin q, |B a b|
  set cBt : ℝ := ∑ a : Fin q, ∑ b : Fin p, |Bᵀ a b|
  set cP : ℝ := ∑ a : Fin p, ∑ b : Fin p, |P a b|
  set cK : ℝ := ∑ a : Fin q, ∑ b : Fin p, |feedbackGain B P a b|
  set cAdj : ℝ := ∑ i : Fin n, ∑ j : Fin n, |G.adjMatrix ℝ i j|
  set cGram : ℝ := ∑ i : Fin n, ∑ a : Fin m, ∑ b : Fin m, |historyGram Φ tHist xHist i a b|
  set cΦ_mat : ℝ := (q : ℝ) * (m : ℝ) * CΦ
  have hcA_nn : 0 ≤ cA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcB_nn : 0 ≤ cB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcBt_nn : 0 ≤ cBt := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcP_nn : 0 ≤ cP := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcK_nn : 0 ≤ cK := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcAdj_nn : 0 ≤ cAdj := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcGram_nn : 0 ≤ cGram := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcΦ_nn : 0 ≤ cΦ_mat := by positivity
  set C₁ : ℝ := cA + cB * (|α| * cK * (2 * cAdj) + cΦ_mat) +
    cΦ_mat * cBt * cP * (2 * cAdj) + cGram
  set C₂ : ℝ := (cB * cΦ_mat + cGram) * ‖θ‖ + M_G₁ * (σ / 2)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hg₀_growth : ∀ (t : ℝ) (z : (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)),
      ‖quantizedNominalDrift G A B P α Φ tHist xHist θ (t, z)‖ ≤
        C₁ * ‖z‖ + (cB * cΦ_mat + cGram) * ‖θ‖ := fun t z ↦ by
    have hz1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    have hz2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    have hdiff_le : ∀ i : Fin n,
        ‖∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)‖ ≤ (2 * cAdj) * ‖z‖ := fun i ↦ by
      have hrow : (∑ j : Fin n, |G.adjMatrix ℝ i j|) ≤ cAdj :=
        Finset.single_le_sum (f := fun i' : Fin n ↦ ∑ j : Fin n, |G.adjMatrix ℝ i' j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      calc ‖∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)‖
          ≤ ∑ j : Fin n, ‖G.adjMatrix ℝ i j • (z.1 i - z.1 j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin n, |G.adjMatrix ℝ i j| * (2 * ‖z‖) := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            linarith [norm_sub_le (z.1 i) (z.1 j), (norm_le_pi_norm z.1 i).trans hz1,
              (norm_le_pi_norm z.1 j).trans hz1]
        _ = (∑ j : Fin n, |G.adjMatrix ℝ i j|) * (2 * ‖z‖) := (Finset.sum_mul _ _ _).symm
        _ ≤ cAdj * (2 * ‖z‖) := mul_le_mul_of_nonneg_right hrow (by positivity)
        _ = (2 * cAdj) * ‖z‖ := by ring
    have hΦ_sum_le : ∀ i : Fin n,
        (∑ l : Fin q, ∑ k : Fin m, |Φ i t (z.1 i) l k|) ≤ cΦ_mat := fun i ↦ by
      calc ∑ l : Fin q, ∑ k : Fin m, |Φ i t (z.1 i) l k|
          ≤ ∑ _l : Fin q, ∑ _k : Fin m, CΦ :=
            Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ hCΦ i t (z.1 i) l k
        _ = cΦ_mat := by simp [cΦ_mat, mul_assoc]
    have hΦt_sum_le : ∀ i : Fin n,
        (∑ k : Fin m, ∑ l : Fin q, |(Φ i t (z.1 i))ᵀ k l|) ≤ cΦ_mat := fun i ↦ by
      calc ∑ k : Fin m, ∑ l : Fin q, |(Φ i t (z.1 i))ᵀ k l|
          ≤ ∑ _k : Fin m, ∑ _l : Fin q, CΦ :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hCΦ i t (z.1 i) l k
        _ = cΦ_mat := by simp [cΦ_mat]; ring
    have hstate_le : ‖closedLoopStateDrift G A B P α Φ θ z.1 t z.2‖ ≤
        (cA + cB * (|α| * cK * (2 * cAdj) + cΦ_mat)) * ‖z‖ + cB * cΦ_mat * ‖θ‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      rw [closedLoopStateDrift_apply]
      have h1 : ‖A *ᵥ z.1 i‖ ≤ cA * ‖z‖ :=
        (norm_mulVec_le A (z.1 i)).trans
          (mul_le_mul_of_nonneg_left ((norm_le_pi_norm z.1 i).trans hz1) hcA_nn)
      have hpe : ‖paramErr z.2 θ i‖ ≤ ‖z‖ + ‖θ‖ := by
        rw [paramErr_apply]
        linarith [norm_sub_le (z.2 i) (θ i), (norm_le_pi_norm z.2 i).trans hz2,
          norm_le_pi_norm θ i]
      have h2 : ‖Φ i t (z.1 i) *ᵥ paramErr z.2 θ i‖ ≤ cΦ_mat * (‖z‖ + ‖θ‖) :=
        (norm_mulVec_le _ _).trans (le_trans
          (mul_le_mul_of_nonneg_right (hΦ_sum_le i) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hpe hcΦ_nn))
      have h3 : ‖α • (feedbackGain B P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j))‖ ≤
          (|α| * cK * (2 * cAdj)) * ‖z‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hK := (norm_mulVec_le (feedbackGain B P) _).trans
          (mul_le_mul_of_nonneg_left (hdiff_le i) hcK_nn)
        linarith [mul_le_mul_of_nonneg_left hK (abs_nonneg α)]
      have h4 : ‖B *ᵥ (α • (feedbackGain B P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)) -
            Φ i t (z.1 i) *ᵥ paramErr z.2 θ i)‖ ≤
          cB * ((|α| * cK * (2 * cAdj)) * ‖z‖ + cΦ_mat * (‖z‖ + ‖θ‖)) :=
        (norm_mulVec_le B _).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h3 h2)) hcB_nn)
      linarith [norm_add_le (A *ᵥ z.1 i)
        (B *ᵥ (α • (feedbackGain B P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)) -
          Φ i t (z.1 i) *ᵥ paramErr z.2 θ i))]
    have hupd_le : ‖concurrentUpdateDrift G B P Φ tHist xHist θ z.1 t z.2‖ ≤
        (cΦ_mat * cBt * cP * (2 * cAdj) + cGram) * ‖z‖ + cGram * ‖θ‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      rw [concurrentUpdateDrift_apply]
      have hP_le : ‖P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)‖ ≤
          cP * ((2 * cAdj) * ‖z‖) :=
        (norm_mulVec_le P _).trans (mul_le_mul_of_nonneg_left (hdiff_le i) hcP_nn)
      have hBt_le : ‖Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j))‖ ≤
          cBt * (cP * ((2 * cAdj) * ‖z‖)) :=
        (norm_mulVec_le Bᵀ _).trans (mul_le_mul_of_nonneg_left hP_le hcBt_nn)
      have hgrad_le : ‖(Φ i t (z.1 i))ᵀ *ᵥ
          (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)))‖ ≤
          (cΦ_mat * cBt * cP * (2 * cAdj)) * ‖z‖ := by
        have h := (norm_mulVec_le (Φ i t (z.1 i))ᵀ _).trans
          (le_trans (mul_le_mul_of_nonneg_right (hΦt_sum_le i) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hBt_le hcΦ_nn))
        linarith
      have hgi_le : (∑ a : Fin m, ∑ b : Fin m, |historyGram Φ tHist xHist i a b|) ≤ cGram :=
        Finset.single_le_sum
          (f := fun i' : Fin n ↦ ∑ a : Fin m, ∑ b : Fin m, |historyGram Φ tHist xHist i' a b|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
      have hpe : ‖z.2 i - θ i‖ ≤ ‖z‖ + ‖θ‖ := by
        linarith [norm_sub_le (z.2 i) (θ i), (norm_le_pi_norm z.2 i).trans hz2,
          norm_le_pi_norm θ i]
      have hgram_le : ‖historyGram Φ tHist xHist i *ᵥ (z.2 i - θ i)‖ ≤ cGram * (‖z‖ + ‖θ‖) :=
        (norm_mulVec_le _ _).trans (le_trans
          (mul_le_mul_of_nonneg_right hgi_le (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hpe hcGram_nn))
      linarith [norm_sub_le
        ((Φ i t (z.1 i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j))))
        (historyGram Φ tHist xHist i *ᵥ (z.2 i - θ i))]
    have hrem_x : 0 ≤ (cΦ_mat * cBt * cP * (2 * cAdj) + cGram) * ‖z‖ + cGram * ‖θ‖ := by positivity
    have hrem_u : 0 ≤ (cA + cB * (|α| * cK * (2 * cAdj) + cΦ_mat)) * ‖z‖ + cB * cΦ_mat * ‖θ‖ := by
      positivity
    rw [quantizedNominalDrift_def, Prod.norm_def]
    refine max_le (hstate_le.trans ?_) (hupd_le.trans ?_) <;> linarith
  obtain ⟨z, hz0, hsol_aff⟩ := exists_isNonautKrasovskiiSolFrom_affine_bounded
    (continuous_quantizedNominalDrift G A B P α hΦ_cont tHist xHist θ)
    (continuous_quantizedErrMultiplier G B P α hΦ_cont)
    (norm_stackedQuantizerErr_le hσ) (t₀ := t₀)
    (fun _ _ ↦ ⟨C₁, hC₁_nn, C₂, hC₂_nn, fun t _ z ↦ by
      have h1 := hg₀_growth t z
      have h2 := mul_le_mul_of_nonneg_right (hG₁_le t z) (by positivity : 0 ≤ σ / 2)
      dsimp only [C₂]; linarith⟩)
    (x₀, θHat₀)
  have hfun_eq : (fun t y ↦ quantizedNominalDrift G A B P α Φ tHist xHist θ (t, y) +
      quantizedErrMultiplier G B P α Φ (t, y) (stackedQuantizerErr σ y)) =
      quantizedCoupledDrift G A B P α σ Φ tHist xHist θ := by
    ext t y i a <;> rw [quantizedCoupledDrift_eq_nominal_add_errMultiplier]
  rw [hfun_eq] at hsol_aff
  exact ⟨fun t ↦ (z t).1, fun t ↦ (z t).2, congrArg Prod.fst hz0, congrArg Prod.snd hz0,
    isQuantizedConsensusKrasovskiiSol_iff.mpr hsol_aff⟩

/-- **Almost-everywhere shared Krasovskii selector decomposition.**
Along any global Krasovskii solution `(x, θHat)` of the quantized adaptive consensus system with
`0 < σ` and continuous uncertainty regressors `Φ i`, on every compact horizon `[t₀, T]`
(`t₀ ≤ T`) there exists at almost every `t ∈ [t₀, T]` a single Krasovskii selector
`v ∈ krasovskiiReg (stackedQuantizerErr σ) (x t, θHat t)` simultaneously driving the stacked state
derivative in Kronecker Laplacian form and every agent's parameter-estimator derivative. -/
theorem ae_shared_selector_of_isQuantizedConsensusKrasovskiiSol
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    (hΦ_cont : ∀ i : Fin n, Continuous (Function.uncurry (Φ i)))
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ) {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {x : ℝ → Fin n → Fin p → ℝ} {θHat : ℝ → Fin n → Fin m → ℝ}
    (hSol : IsQuantizedConsensusKrasovskiiSol G A B P α σ Φ tHist xHist θ t₀ x θHat) :
    ∀ᵐ t ∂volume.restrict (Set.Icc t₀ T),
      HasDerivAt (fun s ↦ stackVec (x s)) (deriv (fun s ↦ stackVec (x s)) t) t ∧
      (∀ i : Fin n, HasDerivAt (fun s ↦ θHat s i) (deriv (fun s ↦ θHat s i) t) t) ∧
      ∃ v ∈ krasovskiiReg (stackedQuantizerErr σ) (x t, θHat t),
        deriv (fun s ↦ stackVec (x s)) t =
          stackVec (closedLoopStateDrift G A B P α Φ θ (x t) t (θHat t)) +
            α • ((G.lapMatrix ℝ ⊗ₖ (B * feedbackGain B P)) *ᵥ v) ∧
        ∀ i : Fin n,
          deriv (fun s ↦ θHat s i) t =
            concurrentUpdateDrift G B P Φ tHist xHist θ (x t) t (θHat t) i +
              (Φ i t (x t i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ
                ∑ j : Fin n, G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j))) := by
  let z : ℝ → (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ) := fun s ↦ (x s, θHat s)
  have hz : IsNonautKrasovskiiSolFrom (quantizedCoupledDrift G A B P α σ Φ tHist xHist θ) t₀ z :=
    isQuantizedConsensusKrasovskiiSol_iff.mp hSol
  have hg₀_cont := continuous_quantizedNominalDrift G A B P α hΦ_cont tHist xHist θ
  have hG₁_cont := continuous_quantizedErrMultiplier G B P α hΦ_cont
  filter_upwards [hz.ae_hasDerivAt_mem ht₀T] with t ⟨hdz, hmem⟩
  have hdx : HasDerivAt x (deriv z t).1 t :=
    (ContinuousLinearMap.fst ℝ (Fin n → Fin p → ℝ) (Fin n → Fin m → ℝ)).hasFDerivAt.comp_hasDerivAt
      t hdz
  have hdθ : HasDerivAt θHat (deriv z t).2 t :=
    (ContinuousLinearMap.snd ℝ (Fin n → Fin p → ℝ) (Fin n → Fin m → ℝ)).hasFDerivAt.comp_hasDerivAt
      t hdz
  have hdxi : ∀ i : Fin n, HasDerivAt (fun s ↦ x s i) ((deriv z t).1 i) t := fun i ↦
    (ContinuousLinearMap.proj
      (R := ℝ) (φ := fun _ : Fin n ↦ Fin p → ℝ) i).hasFDerivAt.comp_hasDerivAt t hdx
  have hdθi : ∀ i : Fin n, HasDerivAt (fun s ↦ θHat s i) ((deriv z t).2 i) t := fun i ↦
    (ContinuousLinearMap.proj
      (R := ℝ) (φ := fun _ : Fin n ↦ Fin m → ℝ) i).hasFDerivAt.comp_hasDerivAt t hdθ
  have hd_stack : HasDerivAt (fun s ↦ stackVec (x s)) (stackVec (deriv z t).1) t :=
    hasDerivAt_stackVec hdxi
  have hderiv_stack_eq : deriv (fun s ↦ stackVec (x s)) t = stackVec (deriv z t).1 :=
    hd_stack.deriv
  have hderiv_θi_eq : ∀ i : Fin n, deriv (fun s ↦ θHat s i) t = (deriv z t).2 i :=
    fun i ↦ (hdθi i).deriv
  have hfun_t : quantizedCoupledDrift G A B P α σ Φ tHist xHist θ t =
      fun y ↦ quantizedNominalDrift G A B P α Φ tHist xHist θ (t, y) +
        quantizedErrMultiplier G B P α Φ (t, y) (stackedQuantizerErr σ y) := by
    ext y i a <;> rw [quantizedCoupledDrift_eq_nominal_add_errMultiplier]
  have hg₀_at : ContinuousAt
      (fun y ↦ quantizedNominalDrift G A B P α Φ tHist xHist θ (t, y)) (z t) :=
    (hg₀_cont.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hG₁_at : ContinuousAt (fun y ↦ quantizedErrMultiplier G B P α Φ (t, y)) (z t) :=
    (hG₁_cont.comp (continuous_const.prodMk continuous_id)).continuousAt
  rw [hfun_t, krasovskiiReg_affine_of_continuousAt_of_bounded hg₀_at hG₁_at
    ⟨1, zero_lt_one, σ / 2, fun y _ ↦ norm_stackedQuantizerErr_le hσ y⟩] at hmem
  obtain ⟨v, hv, hdz_eq⟩ := hmem
  rw [quantizedNominalDrift_def, quantizedErrMultiplier_apply] at hdz_eq
  have hdz1 : (deriv z t).1 = closedLoopStateDrift G A B P α Φ θ (x t) t (θHat t) +
      fun i ↦ B *ᵥ (α • (feedbackGain B P *ᵥ
        ∑ j : Fin n, G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j))) :=
    congrArg Prod.fst hdz_eq
  have hdz2 : (deriv z t).2 = concurrentUpdateDrift G B P Φ tHist xHist θ (x t) t (θHat t) +
      fun i ↦ (Φ i t (x t i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ
        ∑ j : Fin n, G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j))) :=
    congrArg Prod.snd hdz_eq
  refine ⟨hderiv_stack_eq ▸ hd_stack, fun i ↦ hderiv_θi_eq i ▸ hdθi i, v, hv, ?_, ?_⟩
  · rw [hderiv_stack_eq, hdz1, stackVec_add]
    congr 1; ext ⟨i, l⟩
    conv_rhs => rw [← stackVec_unstackVec v]
    simp only [stackVec_apply, Pi.smul_apply, kronecker_lapMatrix_mulVec_stackVec,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  · intro i
    rw [hderiv_θi_eq i]
    exact congr_fun hdz2 i

end CoupledKrasovskii

/-! ### 3. AC Lyapunov Differential Inequality and Strict Exponential Lyapunov Bound -/

section QuantizedLyapunovAndConsensus

section PrivateFrobeniusHelpers

private def frobNormSq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (M : Matrix ι₁ ι₂ ℝ) : ℝ :=
  ∑ a : ι₁, ∑ b : ι₂, (M a b) ^ 2

private lemma frobNormSq_nonneg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) : 0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ ↦ by simpa only [sq] using sq_nonneg (u i)

private lemma mulVec_dotProduct_self_le_frobNormSq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (v : ι₂ → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ frobNormSq M * (v ⬝ᵥ v) := by
  have hrow : ∀ a : ι₁, ((M *ᵥ v) a) ^ 2 ≤ (∑ b : ι₂, (M a b) ^ 2) * (v ⬝ᵥ v) := fun a ↦ by
    simpa only [Matrix.mulVec, dotProduct, ← sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M a) v
  calc (M *ᵥ v) ⬝ᵥ (M *ᵥ v)
      = ∑ a : ι₁, ((M *ᵥ v) a) ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ a : ι₁, (∑ b : ι₂, (M a b) ^ 2) * (v ⬝ᵥ v) := Finset.sum_le_sum fun a _ ↦ hrow a
    _ = frobNormSq M * (v ⬝ᵥ v) := (Finset.sum_mul _ _ _).symm

private lemma sq_dotProduct_mulVec_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (u : ι₁ → ℝ) (v : ι₂ → ℝ) :
    (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ u) * frobNormSq M * (v ⬝ᵥ v) := by
  have hcs : (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ u) * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) := by
    simpa only [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (M *ᵥ v)
  have hmv := mul_le_mul_of_nonneg_left (mulVec_dotProduct_self_le_frobNormSq M v)
    (dotProduct_self_nonneg u)
  linarith

private lemma mul_dotProduct_mulVec_le_young {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (u : ι₁ → ℝ) (v : ι₂ → ℝ) :
    κ * (u ⬝ᵥ (M *ᵥ v)) ≤
      ε * (u ⬝ᵥ u) + ((κ ^ 2 * frobNormSq M) / (4 * ε)) * (v ⬝ᵥ v) := by
  set A : ℝ := ε * (u ⬝ᵥ u)
  set B : ℝ := ((κ ^ 2 * frobNormSq M) / (4 * ε)) * (v ⬝ᵥ v)
  have hA : 0 ≤ A := mul_nonneg hε.le (dotProduct_self_nonneg u)
  have hB : 0 ≤ B := mul_nonneg
    (div_nonneg (mul_nonneg (sq_nonneg κ) (frobNormSq_nonneg M)) (by positivity))
    (dotProduct_self_nonneg v)
  have hsq : (κ * (u ⬝ᵥ (M *ᵥ v))) ^ 2 ≤ 4 * A * B := by
    have hcs := mul_le_mul_of_nonneg_left (sq_dotProduct_mulVec_le M u v) (sq_nonneg κ)
    have h4AB : 4 * A * B = κ ^ 2 * ((u ⬝ᵥ u) * frobNormSq M * (v ⬝ᵥ v)) := by
      dsimp only [A, B]; field_simp [hε.ne']
    calc (κ * (u ⬝ᵥ (M *ᵥ v))) ^ 2
        = κ ^ 2 * (u ⬝ᵥ (M *ᵥ v)) ^ 2 := mul_pow κ _ 2
      _ ≤ κ ^ 2 * ((u ⬝ᵥ u) * frobNormSq M * (v ⬝ᵥ v)) := hcs
      _ = 4 * A * B := h4AB.symm
  by_contra! hlt
  nlinarith [sq_nonneg (A - B)]

private lemma frobNormSq_mul_le_of_entry_le {p q m : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    {M : Matrix (Fin q) (Fin m) ℝ} {C : ℝ} (hM : ∀ l k, |M l k| ≤ C) :
    frobNormSq (B * M) ≤ frobNormSq B * (m : ℝ) * (q : ℝ) * C ^ 2 := by
  have hM_sq : ∀ k : Fin m, (∑ l : Fin q, (M l k) ^ 2) ≤ (q : ℝ) * C ^ 2 := fun k ↦ by
    calc ∑ l : Fin q, (M l k) ^ 2
        ≤ ∑ _l : Fin q, C ^ 2 := Finset.sum_le_sum fun l _ ↦ by
          rw [← sq_abs (M l k)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM l k) 2
      _ = (q : ℝ) * C ^ 2 := by simp
  have hentry : ∀ (a : Fin p) (k : Fin m),
      ((B * M) a k) ^ 2 ≤ (∑ l : Fin q, (B a l) ^ 2) * ((q : ℝ) * C ^ 2) := fun a k ↦ by
    have hcs : ((B * M) a k) ^ 2 ≤
        (∑ l : Fin q, (B a l) ^ 2) * (∑ l : Fin q, (M l k) ^ 2) := by
      simpa only [Matrix.mul_apply] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B a) (fun l ↦ M l k)
    exact hcs.trans (mul_le_mul_of_nonneg_left (hM_sq k) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  calc frobNormSq (B * M)
      = ∑ a : Fin p, ∑ k : Fin m, ((B * M) a k) ^ 2 := rfl
    _ ≤ ∑ a : Fin p, ∑ _k : Fin m, (∑ l : Fin q, (B a l) ^ 2) * ((q : ℝ) * C ^ 2) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun k _ ↦ hentry a k
    _ = ∑ a : Fin p, (∑ l : Fin q, (B a l) ^ 2) * ((m : ℝ) * (q : ℝ) * C ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = frobNormSq B * (m : ℝ) * (q : ℝ) * C ^ 2 := by
        rw [← Finset.sum_mul]; dsimp only [frobNormSq]; ring

private lemma two_mul_dotProduct_mulVec_eq_symm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (u : ι → ℝ) :
    2 * (u ⬝ᵥ (M *ᵥ u)) = u ⬝ᵥ ((Mᵀ + M) *ᵥ u) := by
  have htr : u ⬝ᵥ (Mᵀ *ᵥ u) = u ⬝ᵥ (M *ᵥ u) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      Matrix.transpose_transpose]
  rw [Matrix.add_mulVec, dotProduct_add, htr, two_mul]

private lemma dotProduct_mulVec_symm_local {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hM.eq, Matrix.vecMul_transpose, dotProduct_comm, hM.eq]

private lemma acOnInterval_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr fun t _ ↦ by simp [Finset.sum_insert hi]

end PrivateFrobeniusHelpers

variable {n p q m r : ℕ}

/-- Positive definiteness projection for a solution `P` of `IsConsensusARE A B P`. -/
theorem IsConsensusARE.posDef {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsConsensusARE A B P) : P.PosDef :=
  (isConsensusARE_iff.mp hP).1

/-- Coupled state-and-estimator Lyapunov functional
$V(x, \hat{\theta}) = x^\top (\mathcal{L} \otimes P) x + \sum_{i=1}^n \|\hat{\theta}_i -
\theta_i\|_2^2$. -/
def quantizedConsensusLyapunov (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Matrix (Fin p) (Fin p) ℝ) (θ : Fin n → Fin m → ℝ)
    (x : Fin n → Fin p → ℝ) (θHat : Fin n → Fin m → ℝ) : ℝ :=
  stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x) +
    ∑ i : Fin n, paramErr θHat θ i ⬝ᵥ paramErr θHat θ i

/-- Definitional unfolding of `quantizedConsensusLyapunov`. -/
theorem quantizedConsensusLyapunov_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Matrix (Fin p) (Fin p) ℝ) (θ : Fin n → Fin m → ℝ)
    (x : Fin n → Fin p → ℝ) (θHat : Fin n → Fin m → ℝ) :
    quantizedConsensusLyapunov G P θ x θHat =
      stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x) +
        ∑ i : Fin n, paramErr θHat θ i ⬝ᵥ paramErr θHat θ i := rfl

/-- Nonnegativity of `quantizedConsensusLyapunov` whenever `P` is positive semidefinite. -/
theorem quantizedConsensusLyapunov_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosSemidef) (θ : Fin n → Fin m → ℝ)
    (x : Fin n → Fin p → ℝ) (θHat : Fin n → Fin m → ℝ) :
    0 ≤ quantizedConsensusLyapunov G P θ x θHat := by
  rw [quantizedConsensusLyapunov_def]
  have h1 : 0 ≤ stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x) := by
    simpa only [star_trivial] using
      (posSemidef_kronecker (G.posSemidef_lapMatrix ℝ) hP).dotProduct_mulVec_nonneg (stackVec x)
  exact add_nonneg h1 (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _)

/-- Exponential Lyapunov decay rate $\min\{\gamma / 2, q\}$ for quantized adaptive consensus. -/
noncomputable def quantizedDecayRate (G : SimpleGraph (Fin n)) (P : Matrix (Fin p) (Fin p) ℝ)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    (hn : 0 < n) (hCond : IsConditionOne Φ tHist xHist) : ℝ :=
  min (lyapunovStateRate G P / 2) (conditionOneRate hn hCond)

/-- Definitional unfolding of `quantizedDecayRate`. -/
theorem quantizedDecayRate_def (G : SimpleGraph (Fin n)) (P : Matrix (Fin p) (Fin p) ℝ)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    (hn : 0 < n) (hCond : IsConditionOne Φ tHist xHist) :
    quantizedDecayRate G P hn hCond =
      min (lyapunovStateRate G P / 2) (conditionOneRate hn hCond) := rfl

/-- Strict positivity of `quantizedDecayRate` for `2 ≤ n`, connected `G`, `P.PosDef`, and
`IsConditionOne`. -/
theorem quantizedDecayRate_pos (G : SimpleGraph (Fin n)) (hn2 : 2 ≤ n) (hG : G.Connected)
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    (hn : 0 < n) (hCond : IsConditionOne Φ tHist xHist) :
    0 < quantizedDecayRate G P hn hCond := by
  rw [quantizedDecayRate_def]
  exact lt_min (half_pos (lyapunovStateRate_pos G hn2 hG hP)) (conditionOneRate_pos hn hCond)

private lemma quantizedLyapunov_ac_on_interval (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α σ : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ)
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {x : ℝ → Fin n → Fin p → ℝ} {θHat : ℝ → Fin n → Fin m → ℝ}
    (hSol : IsQuantizedConsensusKrasovskiiSol G A B P α σ Φ tHist xHist θ t₀ x θHat) :
    AbsolutelyContinuousOnInterval
      (fun s ↦ quantizedConsensusLyapunov G P θ (x s) (θHat s)) t₀ T := by
  have hz_ac : AbsolutelyContinuousOnInterval (fun s ↦ (x s, θHat s)) t₀ T :=
    ((isQuantizedConsensusKrasovskiiSol_iff.mp hSol).solOn_of_le ht₀T).2.1
  let coord₁ : Fin n → Fin p →
      ((Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) →L[ℝ] ℝ := fun i l ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) l).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin p → ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin n → Fin p → ℝ) (Fin n → Fin m → ℝ)))
  let coord₂ : Fin n → Fin m →
      ((Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) →L[ℝ] ℝ := fun i k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin m → ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (Fin n → Fin p → ℝ) (Fin n → Fin m → ℝ)))
  let φ : ((Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)) → ℝ := fun w ↦
    (∑ a : Fin n × Fin p, ∑ b : Fin n × Fin p,
      (G.lapMatrix ℝ ⊗ₖ P) a b * (coord₁ a.1 a.2 w * coord₁ b.1 b.2 w)) +
      ∑ i : Fin n, ∑ k : Fin m, (coord₂ i k w - θ i k) * (coord₂ i k w - θ i k)
  have hφ_cd : ContDiff ℝ 1 φ :=
    (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
      contDiff_const.mul ((coord₁ a.1 a.2).contDiff.mul (coord₁ b.1 b.2).contDiff)).add
      (ContDiff.sum fun i _ ↦ ContDiff.sum fun k _ ↦
        ((coord₂ i k).contDiff.sub contDiff_const).mul
          ((coord₂ i k).contDiff.sub contDiff_const))
  have hfun : (φ ∘ fun s ↦ (x s, θHat s)) =
      fun s ↦ quantizedConsensusLyapunov G P θ (x s) (θHat s) := by
    ext s
    simp only [Function.comp_apply, φ, coord₁, coord₂, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      quantizedConsensusLyapunov_def, dotProduct, Matrix.mulVec, Finset.mul_sum, stackVec_apply,
      paramErr_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  exact hfun ▸ hz_ac.comp_of_contDiffAt fun _ _ ↦ hφ_cd.contDiffAt

private lemma quantized_nominal_quadForm_identity (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ}
    {P : Matrix (Fin p) (Fin p) ℝ} (hCARE : Aᵀ * P + P * A - P * B * Bᵀ * P + 1 = 0)
    (hP_symm : P.IsSymm) (α : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (θ : Fin n → Fin m → ℝ) (xs : Fin n → Fin p → ℝ) (s : ℝ) (θHats : Fin n → Fin m → ℝ) :
    2 * (stackVec xs ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ
        stackVec (closedLoopStateDrift G A B P α Φ θ xs s θHats))) =
      - (stackVec xs ⬝ᵥ (((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
          (((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ
          stackVec xs)) -
        2 * ∑ i : Fin n, (θHats i - θ i) ⬝ᵥ
          ((Φ i s (xs i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (xs i - xs j)))) := by
  set L : Matrix (Fin n) (Fin n) ℝ := G.lapMatrix ℝ
  have hL_symm : L.IsSymm := G.isSymm_lapMatrix ℝ
  have hLP_symm : (L ⊗ₖ P).IsSymm := by
    ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply, hL_symm.apply, hP_symm.apply]
  set X : Fin n × Fin p → ℝ := stackVec xs
  rw [stackVec_closedLoopStateDrift, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have htermA : 2 * (X ⬝ᵥ ((L ⊗ₖ P) *ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A) *ᵥ X))) =
      X ⬝ᵥ ((L ⊗ₖ (P * B * Bᵀ * P)) *ᵥ X) -
        X ⬝ᵥ ((L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ X) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      two_mul_dotProduct_mulVec_eq_symm]
    have hsymA : (L ⊗ₖ (P * A))ᵀ + (L ⊗ₖ (P * A)) =
        L ⊗ₖ (P * B * Bᵀ * P) - L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
      have hPA : Aᵀ * P + P * A = P * B * Bᵀ * P - 1 := by
        have h0 := congrArg (fun M ↦ M + (P * B * Bᵀ * P - 1)) hCARE
        abel_nf at h0 ⊢; exact h0
      ext ⟨i, k⟩ ⟨j, l⟩
      have htr_eq : (L ⊗ₖ (P * A))ᵀ (i, k) (j, l) = (L ⊗ₖ (Aᵀ * P)) (i, k) (j, l) := by
        simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply, hL_symm.apply]
        congr 1
        have htr : (P * A)ᵀ = Aᵀ * P := by rw [Matrix.transpose_mul, hP_symm.eq]
        exact congrFun (congrFun htr k) l
      have hadd_eq : ((L ⊗ₖ (Aᵀ * P)) + (L ⊗ₖ (P * A))) (i, k) (j, l) =
          (L ⊗ₖ (Aᵀ * P + P * A)) (i, k) (j, l) := by
        simp only [Matrix.add_apply, Matrix.kroneckerMap_apply]; ring
      have hsub_eq : (L ⊗ₖ (P * B * Bᵀ * P - 1)) (i, k) (j, l) =
          (L ⊗ₖ (P * B * Bᵀ * P) - L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) (i, k) (j, l) := by
        simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply]; ring
      rw [Matrix.add_apply, htr_eq, ← Matrix.add_apply, hadd_eq, hPA, hsub_eq]
    rw [hsymA, Matrix.sub_mulVec, dotProduct_sub]
  have htermK : 2 * (α * (X ⬝ᵥ ((L ⊗ₖ P) *ᵥ ((L ⊗ₖ (B * feedbackGain B P)) *ᵥ X)))) =
      - (X ⬝ᵥ ((((2 * α) • (L ^ 2)) ⊗ₖ (P * B * Bᵀ * P)) *ᵥ X)) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, ← sq, ← mul_assoc, mul_comm 2 α,
      mul_assoc, two_mul_dotProduct_mulVec_eq_symm]
    have hsymK : ((L ^ 2) ⊗ₖ (P * (B * feedbackGain B P)))ᵀ +
        ((L ^ 2) ⊗ₖ (P * (B * feedbackGain B P))) =
        -(((2 : ℝ) • (L ^ 2)) ⊗ₖ (P * B * Bᵀ * P)) := by
      have hL2_symm : (L ^ 2).IsSymm := by
        rw [sq, Matrix.IsSymm, Matrix.transpose_mul, hL_symm.eq]
      have htrK : ((P * (B * feedbackGain B P))ᵀ + P * (B * feedbackGain B P)) =
          -((2 : ℝ) • (P * B * Bᵀ * P)) := by
        have h0 := feedbackGain_transpose_mul_add_mul_feedbackGain B hP_symm
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hP_symm.eq, ← Matrix.mul_assoc P B]
        exact h0
      ext ⟨i, k⟩ ⟨j, l⟩
      rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
        Matrix.kroneckerMap_apply, hL2_symm.apply]
      have hkl : (P * (B * feedbackGain B P)) l k + (P * (B * feedbackGain B P)) k l =
          -(2 * (P * B * Bᵀ * P) k l) := by
        have hk := congrFun (congrFun htrK k) l
        simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul] at hk
        exact hk
      rw [show (L ^ 2) i j * (P * (B * feedbackGain B P)) l k +
          (L ^ 2) i j * (P * (B * feedbackGain B P)) k l =
          (L ^ 2) i j * ((P * (B * feedbackGain B P)) l k +
            (P * (B * feedbackGain B P)) k l) by ring, hkl]
      simp only [Matrix.neg_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsymK, Matrix.neg_mulVec, dotProduct_neg]
    have hsmul_kr : α • (((2 : ℝ) • (L ^ 2)) ⊗ₖ (P * B * Bᵀ * P)) =
        ((2 * α) • (L ^ 2)) ⊗ₖ (P * B * Bᵀ * P) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; ring
    calc α * -(X ⬝ᵥ ((((2 : ℝ) • (L ^ 2)) ⊗ₖ (P * B * Bᵀ * P)) *ᵥ X))
        = -(X ⬝ᵥ ((α • (((2 : ℝ) • (L ^ 2)) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ X)) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
      _ = -(X ⬝ᵥ ((((α * 2) • (L ^ 2)) ⊗ₖ (P * B * Bᵀ * P)) *ᵥ X)) := by
          rw [hsmul_kr, mul_comm α 2]
  have htermCross :
      X ⬝ᵥ ((L ⊗ₖ P) *ᵥ stackVec (fun i ↦ (B * Φ i s (xs i)) *ᵥ (θHats i - θ i))) =
        ∑ i : Fin n, (θHats i - θ i) ⬝ᵥ
          ((Φ i s (xs i))ᵀ *ᵥ
            (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (xs i - xs j)))) := by
    rw [dotProduct_mulVec_symm_local hLP_symm, sum_paramErr_dotProduct_eq_stackVec_dotProduct]
  have hcomb : X ⬝ᵥ ((L ⊗ₖ (P * B * Bᵀ * P)) *ᵥ X) -
      X ⬝ᵥ ((L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ X) +
      -(X ⬝ᵥ ((((2 * α) • (L ^ 2)) ⊗ₖ (P * B * Bᵀ * P)) *ᵥ X)) =
      -(X ⬝ᵥ (((L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
        (((2 * α) • (L ^ 2) - L) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ X)) := by
    have hkr_sub : (((2 * α) • (L ^ 2) - L) ⊗ₖ (P * B * Bᵀ * P)) =
        (((2 * α) • (L ^ 2)) ⊗ₖ (P * B * Bᵀ * P)) - (L ⊗ₖ (P * B * Bᵀ * P)) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]; ring
    rw [Matrix.add_mulVec, dotProduct_add, hkr_sub, Matrix.sub_mulVec, dotProduct_sub]; ring
  linarith [htermA, htermK, htermCross, hcomb]

/-- **Almost-everywhere AC Lyapunov differential inequality for quantized adaptive consensus.**
There exists a nonnegative constant `B_const` depending only on `(G, B, P, α, Φ, tHist, xHist)`
(independent of `σ`, `θ`, `t₀`, `T`, `x`, and `θHat`) such that along every Krasovskii solution on
`[t₀, T]` (`t₀ ≤ T`, `0 < σ`), `s ↦ quantizedConsensusLyapunov G P θ (x s) (θHat s)` is absolutely
continuous on `[t₀, T]` and satisfies
`deriv W s ≤ - quantizedDecayRate ... * W s + B_const * σ ^ 2` almost everywhere on `[t₀, T]`. -/
theorem ae_deriv_quantizedConsensusLyapunov_le
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) (hG : G.Connected)
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsConsensusARE A B P)
    {α : ℝ} (hα : 1 / (2 * G.algebraicConnectivity) ≤ α)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    (hΦ_cont : ∀ i : Fin n, Continuous (Function.uncurry (Φ i)))
    (hΦ_bdd : ∀ i : Fin n, Bornology.IsBounded (Set.range (Function.uncurry (Φ i))))
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    (hCond : IsConditionOne Φ tHist xHist) :
    ∃ B_const ≥ (0 : ℝ),
      ∀ {σ : ℝ}, 0 < σ →
      ∀ (θ : Fin n → Fin m → ℝ) {t₀ T : ℝ}, t₀ ≤ T →
      ∀ {x : ℝ → Fin n → Fin p → ℝ} {θHat : ℝ → Fin n → Fin m → ℝ},
      IsQuantizedConsensusKrasovskiiSol G A B P α σ Φ tHist xHist θ t₀ x θHat →
        AbsolutelyContinuousOnInterval
          (fun s ↦ quantizedConsensusLyapunov G P θ (x s) (θHat s)) t₀ T ∧
        ∀ᵐ s ∂volume.restrict (Set.Icc t₀ T),
          deriv (fun τ ↦ quantizedConsensusLyapunov G P θ (x τ) (θHat τ)) s ≤
            -quantizedDecayRate G P (by omega) hCond *
              quantizedConsensusLyapunov G P θ (x s) (θHat s) + B_const * σ ^ 2 := by
  obtain ⟨hP_pd, hCARE⟩ := isConsensusARE_iff.mp hP
  have hP_symm : P.IsSymm := hP_pd.isHermitian.isSymm
  set L : Matrix (Fin n) (Fin n) ℝ := G.lapMatrix ℝ
  have hL_symm : L.IsSymm := G.isSymm_lapMatrix ℝ
  have hLP_symm : (L ⊗ₖ P).IsSymm := by
    ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply, hL_symm.apply, hP_symm.apply]
  have ha_pos : 0 < G.algebraicConnectivity := algebraicConnectivity_pos_of_connected G hn hG
  have hn_pos : 0 < n := by omega
  have hq_pos : 0 < conditionOneRate hn_pos hCond := conditionOneRate_pos hn_pos hCond
  obtain ⟨CΦ, _, hCΦ⟩ := exists_entry_bound_of_isBounded hΦ_bdd
  set M_Φ : ℝ := frobNormSq B * (m : ℝ) * (q : ℝ) * CΦ ^ 2
  have hM_Φ_nn : 0 ≤ M_Φ := mul_nonneg
    (mul_nonneg (mul_nonneg (frobNormSq_nonneg B) (Nat.cast_nonneg m)) (Nat.cast_nonneg q))
    (sq_nonneg CΦ)
  set J_x : ℝ :=
    (2 * α ^ 2 * frobNormSq ((L ^ 2) ⊗ₖ (P * B * Bᵀ * P))) / G.algebraicConnectivity
  set J_θ : ℝ := ((M_Φ + 1) * frobNormSq (L ⊗ₖ P)) / conditionOneRate hn_pos hCond
  set B_const : ℝ := (J_x + J_θ) * ((n * p : ℝ) / 4)
  have hJx_nn : 0 ≤ J_x := div_nonneg (mul_nonneg (by positivity) (frobNormSq_nonneg _)) ha_pos.le
  have hJθ_nn : 0 ≤ J_θ := div_nonneg (mul_nonneg (by linarith) (frobNormSq_nonneg _)) hq_pos.le
  have hB_nn : 0 ≤ B_const := mul_nonneg (add_nonneg hJx_nn hJθ_nn) (by positivity)
  refine ⟨B_const, hB_nn, fun {σ} hσ θ {t₀ T} ht₀T {x θHat} hSol ↦ ?_⟩
  refine ⟨quantizedLyapunov_ac_on_interval G A B P α σ Φ tHist xHist θ ht₀T hSol, ?_⟩
  filter_upwards [ae_shared_selector_of_isQuantizedConsensusKrasovskiiSol G A B P α hσ hΦ_cont
    tHist xHist θ ht₀T hSol] with s ⟨hd_stack, hd_θi, v, hv, hdx_eq, hdθ_eq⟩
  have hd_W₁ := hasDerivAt_quadForm hLP_symm hd_stack
  have hd_Wi : ∀ i : Fin n, HasDerivAt
      (fun τ ↦ paramErr (θHat τ) θ i ⬝ᵥ paramErr (θHat τ) θ i)
      (2 * (paramErr (θHat s) θ i ⬝ᵥ deriv (fun τ ↦ θHat τ i) s)) s := fun i ↦ by
    have hd_pe : HasDerivAt (fun τ ↦ paramErr (θHat τ) θ i) (deriv (fun τ ↦ θHat τ i) s) s := by
      simpa only [paramErr_def] using (hd_θi i).sub_const (θ i)
    simpa only [Matrix.one_mulVec] using hasDerivAt_quadForm Matrix.isSymm_one hd_pe
  have hd_W : deriv (fun τ ↦ quantizedConsensusLyapunov G P θ (x τ) (θHat τ)) s =
      2 * (stackVec (x s) ⬝ᵥ ((L ⊗ₖ P) *ᵥ deriv (fun τ ↦ stackVec (x τ)) s)) +
        2 * ∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ deriv (fun τ ↦ θHat τ i) s := by
    have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd_Wi i
    have htot := hd_W₁.add hsum_d
    have hderiv_tot : deriv (fun τ ↦ quantizedConsensusLyapunov G P θ (x τ) (θHat τ)) s =
        (2 * (stackVec (x s) ⬝ᵥ ((L ⊗ₖ P) *ᵥ deriv (fun τ ↦ stackVec (x τ)) s)) +
          ∑ i : Fin n, 2 * (paramErr (θHat s) θ i ⬝ᵥ deriv (fun τ ↦ θHat τ i) s)) :=
      htot.deriv
    rw [hderiv_tot, Finset.mul_sum]
  set X : Fin n × Fin p → ℝ := stackVec (x s)
  have hQ_nominal := quantized_nominal_quadForm_identity G hCARE hP_symm α Φ θ (x s) s (θHat s)
  have hEx_eq :
      2 * (X ⬝ᵥ ((L ⊗ₖ P) *ᵥ (α • ((L ⊗ₖ (B * feedbackGain B P)) *ᵥ v)))) =
        (-2 * α) *
          (stackVec (consensusErr (x s)) ⬝ᵥ (((L ^ 2) ⊗ₖ (P * B * Bᵀ * P)) *ᵥ v)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec,
      ← Matrix.mul_kronecker_mul, ← sq]
    have hPBK : P * (B * feedbackGain B P) = -(P * B * Bᵀ * P) := by
      rw [feedbackGain_def]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    have hkr_neg : ((L ^ 2) ⊗ₖ (-(P * B * Bᵀ * P))) = -((L ^ 2) ⊗ₖ (P * B * Bᵀ * P)) := by
      ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply]
    rw [hPBK, hkr_neg, Matrix.neg_mulVec, dotProduct_neg,
      dotProduct_kronecker_lapMatrix_sq_consensusErr]
    ring
  have hEθ_pair :
      (∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ
        ((Φ i s (x s i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j))))) =
        stackVec (fun i ↦ (B * Φ i s (x s i)) *ᵥ paramErr (θHat s) θ i) ⬝ᵥ ((L ⊗ₖ P) *ᵥ v) := by
    have hv_LP : (L ⊗ₖ P) *ᵥ v =
        stackVec (fun i ↦ P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j •
          (unstackVec v i - unstackVec v j)) := by
      conv_lhs => rw [← stackVec_unstackVec v]
      ext ⟨i, l⟩; exact kronecker_lapMatrix_mulVec_stackVec G P (unstackVec v) i l
    rw [hv_LP, dotProduct_stackVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set w := ∑ j : Fin n, G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j)
    calc paramErr (θHat s) θ i ⬝ᵥ ((Φ i s (x s i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ w)))
        = paramErr (θHat s) θ i ⬝ᵥ ((B * Φ i s (x s i))ᵀ *ᵥ (P *ᵥ w)) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
      _ = ((B * Φ i s (x s i)) *ᵥ paramErr (θHat s) θ i) ⬝ᵥ (P *ᵥ w) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hθ_sum_eq :
      2 * (∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ deriv (fun τ ↦ θHat τ i) s) =
        2 * (∑ i : Fin n, (θHat s i - θ i) ⬝ᵥ
            ((Φ i s (x s i))ᵀ *ᵥ
              (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x s i - x s j))))) -
          2 * (∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ
            (historyGram Φ tHist xHist i *ᵥ paramErr (θHat s) θ i)) +
          2 * (stackVec (fun i ↦ (B * Φ i s (x s i)) *ᵥ paramErr (θHat s) θ i) ⬝ᵥ
            ((L ⊗ₖ P) *ᵥ v)) := by
    have hsplit : (∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ deriv (fun τ ↦ θHat τ i) s) =
        (∑ i : Fin n, (θHat s i - θ i) ⬝ᵥ
            ((Φ i s (x s i))ᵀ *ᵥ
              (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x s i - x s j))))) -
          (∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ
            (historyGram Φ tHist xHist i *ᵥ paramErr (θHat s) θ i)) +
          (∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ
            ((Φ i s (x s i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ
              ∑ j : Fin n, G.adjMatrix ℝ i j • (unstackVec v i - unstackVec v j))))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdθ_eq i, concurrentUpdateDrift_apply, dotProduct_add, dotProduct_sub, paramErr_apply]
    rw [hsplit, hEθ_pair]; ring
  have hd_W_exact : deriv (fun τ ↦ quantizedConsensusLyapunov G P θ (x τ) (θHat τ)) s =
      - (X ⬝ᵥ (((L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
          (((2 * α) • (L ^ 2) - L) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ X)) -
        2 * (∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ
          (historyGram Φ tHist xHist i *ᵥ paramErr (θHat s) θ i)) +
        (-2 * α) *
          (stackVec (consensusErr (x s)) ⬝ᵥ (((L ^ 2) ⊗ₖ (P * B * Bᵀ * P)) *ᵥ v)) +
        2 * (stackVec (fun i ↦ (B * Φ i s (x s i)) *ᵥ paramErr (θHat s) θ i) ⬝ᵥ
          ((L ⊗ₖ P) *ᵥ v)) := by
    rw [hd_W, hdx_eq, Matrix.mulVec_add, dotProduct_add, mul_add, hQ_nominal, hEx_eq, hθ_sum_eq]
    ring
  have hstate_diss :
      (lyapunovStateRate G P / 2) * (X ⬝ᵥ ((L ⊗ₖ P) *ᵥ X)) +
          (G.algebraicConnectivity / 2) *
            (stackVec (consensusErr (x s)) ⬝ᵥ stackVec (consensusErr (x s))) ≤
        X ⬝ᵥ (((L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
          (((2 * α) • (L ^ 2) - L) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ X) := by
    rw [Matrix.add_mulVec, dotProduct_add]
    have hsplit_L := split_lapMatrix_kronecker_one_ge G hn hP_pd (x s)
    have hpsd_fb : 0 ≤ X ⬝ᵥ ((((2 * α) • (L ^ 2) - L) ⊗ₖ (P * B * Bᵀ * P)) *ᵥ X) := by
      simpa only [star_trivial] using
        (posSemidef_kronecker_lapMatrix_sq_sub_mul_feedback G hn hG hP_symm B
          hα).dotProduct_mulVec_nonneg X
    linarith
  have hgram_coerc :
      conditionOneRate hn_pos hCond *
          (∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i) ≤
        ∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ
          (historyGram Φ tHist xHist i *ᵥ paramErr (θHat s) θ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      conditionOneRate_mul_dotProduct_le hn_pos hCond i (paramErr (θHat s) θ i)
  have hEx_bound :
      (-2 * α) *
          (stackVec (consensusErr (x s)) ⬝ᵥ (((L ^ 2) ⊗ₖ (P * B * Bᵀ * P)) *ᵥ v)) ≤
        (G.algebraicConnectivity / 2) *
            (stackVec (consensusErr (x s)) ⬝ᵥ stackVec (consensusErr (x s))) +
          J_x * (v ⬝ᵥ v) := by
    have hy := mul_dotProduct_mulVec_le_young ((L ^ 2) ⊗ₖ (P * B * Bᵀ * P))
      (half_pos ha_pos) (-2 * α) (stackVec (consensusErr (x s))) v
    have hJeq : (((-2 * α) ^ 2 * frobNormSq ((L ^ 2) ⊗ₖ (P * B * Bᵀ * P))) /
        (4 * (G.algebraicConnectivity / 2))) = J_x := by
      dsimp only [J_x]; field_simp [ha_pos.ne']; ring
    rwa [hJeq] at hy
  set uθ : Fin n × Fin p → ℝ :=
    stackVec (fun i ↦ (B * Φ i s (x s i)) *ᵥ paramErr (θHat s) θ i)
  have huθ_le : uθ ⬝ᵥ uθ ≤
      (M_Φ + 1) * ∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i := by
    rw [dotProduct_stackVec]
    calc ∑ i : Fin n, ((B * Φ i s (x s i)) *ᵥ paramErr (θHat s) θ i) ⬝ᵥ
            ((B * Φ i s (x s i)) *ᵥ paramErr (θHat s) θ i)
        ≤ ∑ i : Fin n, (M_Φ + 1) * (paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i) :=
          Finset.sum_le_sum fun i _ ↦ by
            have h1 := mulVec_dotProduct_self_le_frobNormSq (B * Φ i s (x s i))
              (paramErr (θHat s) θ i)
            have h2 := frobNormSq_mul_le_of_entry_le B fun l k ↦ hCΦ i s (x s i) l k
            have h3 : frobNormSq (B * Φ i s (x s i)) ≤ M_Φ + 1 := by
              dsimp only [M_Φ] at h2 ⊢; linarith
            exact h1.trans (mul_le_mul_of_nonneg_right h3 (dotProduct_self_nonneg _))
      _ = (M_Φ + 1) * ∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i :=
          (Finset.mul_sum _ _ _).symm
  have hEθ_bound :
      2 * (uθ ⬝ᵥ ((L ⊗ₖ P) *ᵥ v)) ≤
        conditionOneRate hn_pos hCond *
            (∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i) +
          J_θ * (v ⬝ᵥ v) := by
    have hM1_pos : 0 < M_Φ + 1 := by linarith
    have hε_pos : 0 < conditionOneRate hn_pos hCond / (M_Φ + 1) := div_pos hq_pos hM1_pos
    have hy := mul_dotProduct_mulVec_le_young (L ⊗ₖ P) hε_pos 2 uθ v
    have hJeq : ((2 ^ 2 * frobNormSq (L ⊗ₖ P)) /
        (4 * (conditionOneRate hn_pos hCond / (M_Φ + 1)))) = J_θ := by
      dsimp only [J_θ]; field_simp [hq_pos.ne', hM1_pos.ne']; ring
    rw [hJeq] at hy
    have h1 : (conditionOneRate hn_pos hCond / (M_Φ + 1)) * (uθ ⬝ᵥ uθ) ≤
        conditionOneRate hn_pos hCond *
          ∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i := by
      calc (conditionOneRate hn_pos hCond / (M_Φ + 1)) * (uθ ⬝ᵥ uθ)
          ≤ (conditionOneRate hn_pos hCond / (M_Φ + 1)) *
              ((M_Φ + 1) * ∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i) :=
            mul_le_mul_of_nonneg_left huθ_le hε_pos.le
        _ = conditionOneRate hn_pos hCond *
              ∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i := by
            field_simp [hM1_pos.ne']
    linarith
  have hX_nn : 0 ≤ X ⬝ᵥ ((L ⊗ₖ P) *ᵥ X) := by
    simpa only [star_trivial] using
      (posSemidef_kronecker (G.posSemidef_lapMatrix ℝ) hP_pd.posSemidef).dotProduct_mulVec_nonneg X
  have hθ_nn : 0 ≤ ∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i :=
    Finset.sum_nonneg fun i _ ↦ dotProduct_self_nonneg _
  have hμ_le1 : quantizedDecayRate G P hn_pos hCond ≤ lyapunovStateRate G P / 2 := min_le_left _ _
  have hμ_le2 : quantizedDecayRate G P hn_pos hCond ≤ conditionOneRate hn_pos hCond :=
    min_le_right _ _
  have hv_le : v ⬝ᵥ v ≤ ((n * p : ℝ) / 4) * σ ^ 2 := by
    have h := dotProduct_le_of_mem_krasovskiiReg_stackedQuantizerErr hσ hv
    linarith [show (n * p : ℝ) * (σ / 2) ^ 2 = ((n * p : ℝ) / 4) * σ ^ 2 by ring]
  have hJB_le : (J_x + J_θ) * (v ⬝ᵥ v) ≤ B_const * σ ^ 2 := by
    dsimp only [B_const]
    calc (J_x + J_θ) * (v ⬝ᵥ v)
        ≤ (J_x + J_θ) * (((n * p : ℝ) / 4) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left hv_le (add_nonneg hJx_nn hJθ_nn)
      _ = (J_x + J_θ) * ((n * p : ℝ) / 4) * σ ^ 2 := by ring
  rw [hd_W_exact, quantizedConsensusLyapunov_def]
  linarith [mul_le_mul_of_nonneg_right hμ_le1 hX_nn, mul_le_mul_of_nonneg_right hμ_le2 hθ_nn]

/-- Strict asymptotic $O(\sigma^2)$ Lyapunov bound: there exists `C > 0` independent of `σ`, `θ`,
`t₀`, `x`, and `θHat` such that for every `σ > 0`, every Krasovskii trajectory, and every `t ≥ t₀`,
`quantizedConsensusLyapunov G P θ (x t) (θHat t) < exp(-μ * (t - t₀)) * V(t₀) + C * σ ^ 2`. -/
theorem quantizedConsensusLyapunov_exp_decay_lt
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) (hG : G.Connected)
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsConsensusARE A B P)
    {α : ℝ} (hα : 1 / (2 * G.algebraicConnectivity) ≤ α)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    (hΦ_cont : ∀ i : Fin n, Continuous (Function.uncurry (Φ i)))
    (hΦ_bdd : ∀ i : Fin n, Bornology.IsBounded (Set.range (Function.uncurry (Φ i))))
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    (hCond : IsConditionOne Φ tHist xHist) :
    ∃ C > (0 : ℝ),
      ∀ {σ : ℝ}, 0 < σ →
      ∀ (θ : Fin n → Fin m → ℝ) (t₀ : ℝ)
        (x : ℝ → Fin n → Fin p → ℝ) (θHat : ℝ → Fin n → Fin m → ℝ),
      IsQuantizedConsensusKrasovskiiSol G A B P α σ Φ tHist xHist θ t₀ x θHat →
      ∀ t ≥ t₀,
        quantizedConsensusLyapunov G P θ (x t) (θHat t) <
          Real.exp (-quantizedDecayRate G P (by omega) hCond * (t - t₀)) *
            quantizedConsensusLyapunov G P θ (x t₀) (θHat t₀) + C * σ ^ 2 := by
  obtain ⟨B_const, hB_nn, hae_lyap⟩ :=
    ae_deriv_quantizedConsensusLyapunov_le G hn hG hP hα hΦ_cont hΦ_bdd hCond
  have hn_pos : 0 < n := by omega
  set μ : ℝ := quantizedDecayRate G P hn_pos hCond
  have hμ_pos : 0 < μ := quantizedDecayRate_pos G hn hG hP.posDef hn_pos hCond
  refine ⟨(B_const + 1) / μ, div_pos (by linarith) hμ_pos,
    fun {σ} hσ θ t₀ x θHat hSol t ht ↦ ?_⟩
  obtain ⟨hW_ac, hderiv⟩ := hae_lyap hσ θ ht hSol
  have hB_strict : 0 < (B_const + 1) * σ ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hσ)
  have hderiv_strict : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ t),
      deriv (fun τ ↦ quantizedConsensusLyapunov G P θ (x τ) (θHat τ)) s ≤
        -μ * quantizedConsensusLyapunov G P θ (x s) (θHat s) + (B_const + 1) * σ ^ 2 := by
    filter_upwards [hderiv] with s hs
    nlinarith [sq_pos_of_pos hσ]
  have hlt := ac_exp_decay_lt_of_ae_deriv_le ht hμ_pos hB_strict hW_ac hderiv_strict
  have hdiv : ((B_const + 1) * σ ^ 2) / μ = ((B_const + 1) / μ) * σ ^ 2 := by ring
  rwa [hdiv] at hlt

end QuantizedLyapunovAndConsensus

end Papers.arxiv_2506_07203
