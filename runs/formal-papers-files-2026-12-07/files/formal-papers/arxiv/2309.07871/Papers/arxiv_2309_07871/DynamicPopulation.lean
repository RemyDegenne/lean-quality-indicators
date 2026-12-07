module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Kiran Rokade, and Francesca
   Parise, "Gradient Dynamics in Linear Quadratic Network Games with Time-Varying Connectivity
   and Population Fluctuation", arXiv:2309.07871 (v1), https://arxiv.org/abs/2309.07871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2309_07871.DynamicNetwork

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Linear Quadratic Games over Dynamic Populations: Convergence and $\varepsilon$-Nash Guarantees

This module formalizes Section 4 (`\label{sec:dyn_pop}`) and Appendix 7.3–7.4 of Al Taha, Rokade,
and Parise (`arXiv:2309.07871v1`), analyzing projected gradient play when players randomly enter
and leave the game at each iteration:

1. **Diagonal participation matrices $P^k \in \{0, 1\}^{N \times N}$ and $\bar{P}$**:
   `Papers.arxiv_2309_07871.IsDiagIndicatorMatrix` formalizes diagonal indicator matrices
   $P^k \in \{0, 1\}^{N \times N}$ ($P_{ii}^k \in \{0, 1\}$, $P_{ij}^k = 0$ for $i \neq j$), and
   `Papers.arxiv_2309_07871.IsDiagPosProbMatrix` formalizes positive diagonal participation
   probabilities $\bar{P}_{ii} \in (0, 1]$. `Papers.arxiv_2309_07871.l2_opNorm_mul_diag_le` and
   `isLQUniqueEqAssump_mul_diag` show $\|\bar{A}\bar{P}\|_2 \le \|\bar{A}\|_2$,
   so Assumption 1 for $\bar{A}$ implies Assumption 1 for $\bar{A}\bar{P}$.
2. **Dynamic population projected gradient dynamics (`\label{eq:grad_for_dyn_pop}`)**:
   `Papers.arxiv_2309_07871.dynPopGradDyn` defines the compensated piecewise iteration
   $$s_i^{k+1} = \begin{cases}
     \Pi_{\mathcal{S}_i}[s_i^k - (\tau^k / \bar{P}_{ii}) \nabla_{s_i} J_i(s_i^k, s_{-i}^k, A^k P^k)]
       & \text{if } P_{ii}^k = 1, \\
     s_i^k & \text{if } P_{ii}^k = 0,
   \end{cases}$$
   its strategy-set invariance, reduction to `dynNetGradDyn` when $P^k = \mathbb{I}_N$, and its
   stochastic approximation rewrite $s^{k+1} = \Pi_{\mathcal{S}}[s^k - \tau^k(F(s^k, \bar{A}\bar{P})
   + w^k)]$.
3. **Almost sure convergence to the expected-network equilibrium (Proposition 2,
   `\label{prop:dyn_pop}`)**: `Papers.arxiv_2309_07871.tendsto_dynPopGradDyn_ae` proves that under
   Assumption 1 (for $\tilde{A} = \bar{A}\bar{P}$), Assumption 2, and $\|\theta_i\|_2 \le
   \theta_{\max}$, the iterates $s^k$ converge almost surely to the unique Nash equilibrium
   $\bar{s}$ of $\mathcal{G}(Q, \theta, \alpha, \bar{A}\bar{P})$.
4. **High-probability $\varepsilon$-Nash guarantee (Corollary 2,
   `\label{cor:epsilon_Nash_dynamic_pop}`)**: `epsNash_dynPop_real_le` proves
   that under Assumption 1 (for $\tilde{A} = \bar{A}$), for any $k \ge 0$ and $\delta > 0$, with
   probability at least $1 - \delta$, the Nash equilibrium $\bar{s}$ of $\mathcal{G}(Q, \theta,
   \alpha, \bar{A}\bar{P})$ is an $\varepsilon_{N,\delta}$-Nash equilibrium of the stage game
   $\mathcal{G}(Q, \theta, \alpha, A^k P^k)$.

## Main declarations

* `Papers.arxiv_2309_07871.IsDiagIndicatorMatrix`, `Papers.arxiv_2309_07871.IsDiagPosProbMatrix`:
  diagonal participation realizations $P^k \in \{0, 1\}^{N \times N}$ and expectations $\bar{P}$.
* `l2_opNorm_mul_diag_le`, `isLQUniqueEqAssump_mul_diag`:
  spectral contraction $\|\bar{A}\bar{P}\|_2 \le \|\bar{A}\|_2$ and preservation of Assumption 1.
* `Papers.arxiv_2309_07871.dynPopGradDyn`, `Papers.arxiv_2309_07871.dynPopGradDyn_apply`,
  `Papers.arxiv_2309_07871.dynPopGradDyn_mem`: dynamic population projected gradient play.
* `Papers.arxiv_2309_07871.tendsto_dynPopGradDyn_ae`: Proposition 2 (`\label{prop:dyn_pop}`).
* `Papers.arxiv_2309_07871.epsNash_dynPop_real_le`: Corollary 2
  (`\label{cor:epsilon_Nash_dynamic_pop}`).

## Source correspondence

Anchored to `ms.tex` (`arXiv:2309.07871v1`):

* Section 4 participation matrices: `IsDiagIndicatorMatrix`, `isDiagIndicatorMatrix_def`,
  `isDiagIndicatorMatrix_iff`, `IsDiagPosProbMatrix`, `isDiagPosProbMatrix_def`,
  `isDiagPosProbMatrix_iff`, `mul_apply_of_diag_right`, `isNonnegNoSelfLoopMatrix_mul_of_diag`,
  `l2_opNorm_mul_diag_le`, `isLQSpectralAssump_mul_diag`, `isLQUniqueEqAssump_mul_diag`.
* `\label{eq:grad_for_dyn_pop}`: `dynPopGradDyn`, `dynPopGradDyn_def`, `dynPopGradDyn_zero`,
  `dynPopGradDyn_succ`, `dynPopGradDyn_apply`, `dynPopGradDyn_mem`,
  `dynPopGradDyn_eq_dynNetGradDyn_of_one`, `dynPopGradDyn_succ_eq_hilbertProjection_perturbed`.
* `\label{prop:dyn_pop}`: `tendsto_dynPopGradDyn_ae`.
* `\label{cor:epsilon_Nash_dynamic_pop}`: `epsNash_dynPop_real_le`.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Matrix Kronecker NNReal ENNReal InnerProductSpace Matrix.Norms.L2Operator
  ProbabilityTheory

namespace Papers.arxiv_2309_07871

/-! ### 1. Diagonal Participation Matrices and Spectral Preservation -/

/-- A diagonal matrix $P \in \{0, 1\}^{N \times N}$ representing player participation
($P_{ii} \in \{0, 1\}$ and $P_{ij} = 0$ for $i \neq j$). -/
def IsDiagIndicatorMatrix {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i, P i i = 0 ∨ P i i = 1) ∧ ∀ i j, i ≠ j → P i j = 0

/-- Definitional expansion of `IsDiagIndicatorMatrix`. -/
theorem isDiagIndicatorMatrix_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    IsDiagIndicatorMatrix P = ((∀ i, P i i = 0 ∨ P i i = 1) ∧ ∀ i j, i ≠ j → P i j = 0) :=
  rfl

/-- Logical characterization of `IsDiagIndicatorMatrix`. -/
@[grind =]
theorem isDiagIndicatorMatrix_iff {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} :
    IsDiagIndicatorMatrix P ↔ (∀ i, P i i = 0 ∨ P i i = 1) ∧ ∀ i j, i ≠ j → P i j = 0 :=
  Iff.rfl

/-- Every entry of a `IsDiagIndicatorMatrix` lies in $[0, 1]$. -/
theorem IsDiagIndicatorMatrix.mem_Icc {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsDiagIndicatorMatrix P) (i j : Fin N) :
    P i j ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_ne i j with rfl | hij
  · rcases hP.1 i with h0 | h1
    · simp [h0]
    · simp [h1]
  · simp [hP.2 i j hij]

/-- A diagonal matrix $\bar{P} \in \mathbb{R}^{N \times N}$ with strictly positive participation
probabilities $\bar{P}_{ii} \in (0, 1]$ and zero off-diagonal entries. -/
def IsDiagPosProbMatrix {N : ℕ} (Pbar : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i, Pbar i i ∈ Set.Ioc (0 : ℝ) 1) ∧ ∀ i j, i ≠ j → Pbar i j = 0

/-- Definitional expansion of `IsDiagPosProbMatrix`. -/
theorem isDiagPosProbMatrix_def {N : ℕ} (Pbar : Matrix (Fin N) (Fin N) ℝ) :
    IsDiagPosProbMatrix Pbar =
      ((∀ i, Pbar i i ∈ Set.Ioc (0 : ℝ) 1) ∧ ∀ i j, i ≠ j → Pbar i j = 0) :=
  rfl

/-- Logical characterization of `IsDiagPosProbMatrix`. -/
@[grind =]
theorem isDiagPosProbMatrix_iff {N : ℕ} {Pbar : Matrix (Fin N) (Fin N) ℝ} :
    IsDiagPosProbMatrix Pbar ↔
      (∀ i, Pbar i i ∈ Set.Ioc (0 : ℝ) 1) ∧ ∀ i j, i ≠ j → Pbar i j = 0 :=
  Iff.rfl

/-- Strict positivity of diagonal participation probabilities $\bar{P}_{ii} > 0$. -/
theorem IsDiagPosProbMatrix.pos {N : ℕ} {Pbar : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsDiagPosProbMatrix Pbar) (i : Fin N) : 0 < Pbar i i :=
  (hP.1 i).1

/-- Upper bound $\bar{P}_{ii} \le 1$ on diagonal participation probabilities. -/
theorem IsDiagPosProbMatrix.le_one {N : ℕ} {Pbar : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsDiagPosProbMatrix Pbar) (i : Fin N) : Pbar i i ≤ 1 :=
  (hP.1 i).2

/-- Every entry of a `IsDiagPosProbMatrix` lies in $[0, 1]$. -/
theorem IsDiagPosProbMatrix.mem_Icc {N : ℕ} {Pbar : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsDiagPosProbMatrix Pbar) (i j : Fin N) :
    Pbar i j ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨(hP.pos i).le, hP.le_one i⟩
  · simp [hP.2 i j hij]

/-- Right multiplication by a diagonal matrix $D$ scales column $j$ by $D_{jj}$:
$(M D)_{ij} = M_{ij} D_{jj}$. -/
theorem mul_apply_of_diag_right {N : ℕ} (M D : Matrix (Fin N) (Fin N) ℝ)
    (hD : ∀ i j, i ≠ j → D i j = 0) (i j : Fin N) :
    (M * D) i j = M i j * D j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · intro b _ hbj
    rw [hD b j hbj, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma mul_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_left hb.2 ha.1).trans (by linarith [ha.2])⟩

/-- Multiplying a loopless $[0, 1]$ matrix $M$ on the right by a diagonal $[0, 1]$ matrix $D$
preserves `IsNonnegNoSelfLoopMatrix`. -/
theorem isNonnegNoSelfLoopMatrix_mul_of_diag {N : ℕ} {M D : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsNonnegNoSelfLoopMatrix M) (hD_mem : ∀ i j, D i j ∈ Set.Icc (0 : ℝ) 1)
    (hD_off : ∀ i j, i ≠ j → D i j = 0) :
    IsNonnegNoSelfLoopMatrix (M * D) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [mul_apply_of_diag_right M D hD_off i j]
    exact mul_mem_Icc (hM.1 i j) (hD_mem j j)
  · rw [mul_apply_of_diag_right M D hD_off i i, hM.2 i, zero_mul]

/-- Right multiplication by a $[0, 1]$-valued diagonal matrix does not increase the $\ell^2$
operator norm: $\|M D\|_2 \le \|M\|_2$. -/
theorem l2_opNorm_mul_diag_le {N : ℕ} (M D : Matrix (Fin N) (Fin N) ℝ)
    (hD_mem : ∀ i j, D i j ∈ Set.Icc (0 : ℝ) 1) (hD_off : ∀ i j, i ≠ j → D i j = 0) :
    ‖M * D‖ ≤ ‖M‖ := by
  have hD_diag : D = Matrix.diagonal (fun i ↦ D i i) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hD_off i j hij]
  have hD_norm : ‖D‖ ≤ 1 := by
    rw [hD_diag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hD_mem i i).1]
    exact (hD_mem i i).2
  calc ‖M * D‖
      ≤ ‖M‖ * ‖D‖ := norm_mul_le M D
    _ ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left hD_norm (norm_nonneg M)
    _ = ‖M‖ := mul_one ‖M‖

/-- Assumption 1(ii) (`\label{a:unique}`) for $\bar{A}$ implies Assumption 1(ii) for
$\bar{A}\bar{P}$ whenever $\bar{P}$ has diagonal entries in $(0, 1]$. -/
theorem isLQSpectralAssump_mul_diag {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} {α : ℝ} {Abar Pbar : Matrix (Fin N) (Fin N) ℝ}
    {hQ : ∀ i, (Q i).IsHermitian} (hP : IsDiagPosProbMatrix Pbar)
    (hspec : IsLQSpectralAssump Q α Abar hQ) :
    IsLQSpectralAssump Q α (Abar * Pbar) hQ := by
  rw [isLQSpectralAssump_iff] at hspec ⊢
  have hnorm : ‖Abar * Pbar‖ ≤ ‖Abar‖ :=
    l2_opNorm_mul_diag_le Abar Pbar hP.mem_Icc hP.2
  have hmul : (|α| / (N : ℝ)) * ‖Abar * Pbar‖ ≤ (|α| / (N : ℝ)) * ‖Abar‖ :=
    mul_le_mul_of_nonneg_left hnorm (by positivity)
  linarith

/-- Assumption 1 (`\label{a:eq_uniq}`) for $\tilde{A} = \bar{A}$ implies Assumption 1 for
$\tilde{A} = \bar{A}\bar{P}$. -/
theorem isLQUniqueEqAssump_mul_diag {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} {α : ℝ} {Abar Pbar : Matrix (Fin N) (Fin N) ℝ}
    {hQ : ∀ i, (Q i).IsHermitian}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsDiagPosProbMatrix Pbar) (hAssump : IsLQUniqueEqAssump Q α Abar hQ S Sbar) :
    IsLQUniqueEqAssump Q α (Abar * Pbar) hQ S Sbar :=
  ⟨hAssump.1, isLQSpectralAssump_mul_diag hP hAssump.2⟩

/-! ### 2. Dynamic Population Projected Gradient Dynamics -/

/-- Projected gradient dynamics over a dynamic population (`\label{eq:grad_for_dyn_pop}`):
$$s_i^{k+1} = \begin{cases}
  \Pi_{\mathcal{S}_i}\Big[s_i^k - \dfrac{\tau^k}{\bar{P}_{ii}}
    \nabla_{s_i} J_i(s_i^k, s_{-i}^k, A^k P^k)\Big] & \text{if } P_{ii}^k = 1,\\
  s_i^k & \text{if } P_{ii}^k = 0.
\end{cases}$$ -/
noncomputable def dynPopGradDyn {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A P : ℕ → Matrix (Fin N) (Fin N) ℝ) (Pbar : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) (s₀ : NetworkStrategy N n) :
    ℕ → NetworkStrategy N n
  | 0 => s₀
  | k + 1 => by
      classical
      exact WithLp.toLp 2 fun i : Fin N ↦
        if P k i i = 1 then
          GameTheory.hilbertProjection (S i) (hne i) (hcomp i) (hconv i)
            (dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ k i -
              (τ k / Pbar i i) •
                gameJacobian Q θ α (A k * P k)
                  (dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ k) i)
        else
          dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ k i

/-- Definitional expansion of `dynPopGradDyn`. -/
theorem dynPopGradDyn_def {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A P : ℕ → Matrix (Fin N) (Fin N) ℝ) (Pbar : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) (s₀ : NetworkStrategy N n) (k : ℕ) :
    dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ k =
      match k with
      | 0 => s₀
      | m + 1 => by
          classical
          exact WithLp.toLp 2 fun i : Fin N ↦
            if P m i i = 1 then
              GameTheory.hilbertProjection (S i) (hne i) (hcomp i) (hconv i)
                (dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ m i -
                  (τ m / Pbar i i) •
                    gameJacobian Q θ α (A m * P m)
                      (dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ m) i)
            else
              dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ m i := by
  cases k <;> rfl

/-- Initial value `dynPopGradDyn ... 0 = s₀`. -/
@[simp, grind =]
theorem dynPopGradDyn_zero {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A P : ℕ → Matrix (Fin N) (Fin N) ℝ) (Pbar : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) (s₀ : NetworkStrategy N n) :
    dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ 0 = s₀ :=
  rfl

/-- One-step recursion for `dynPopGradDyn`. -/
@[simp, grind =]
theorem dynPopGradDyn_succ {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A P : ℕ → Matrix (Fin N) (Fin N) ℝ) (Pbar : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) (s₀ : NetworkStrategy N n) (k : ℕ) :
    dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ (k + 1) = by
      classical
      exact WithLp.toLp 2 fun i : Fin N ↦
        if P k i i = 1 then
          GameTheory.hilbertProjection (S i) (hne i) (hcomp i) (hconv i)
            (dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ k i -
              (τ k / Pbar i i) •
                gameJacobian Q θ α (A k * P k)
                  (dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ k) i)
        else
          dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ k i :=
  rfl

/-- Coordinatewise update formula for `dynPopGradDyn`. -/
theorem dynPopGradDyn_apply {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A P : ℕ → Matrix (Fin N) (Fin N) ℝ) (Pbar : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) (s₀ : NetworkStrategy N n) (k : ℕ) (i : Fin N) :
    dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ (k + 1) i = by
      classical
      exact if P k i i = 1 then
        GameTheory.hilbertProjection (S i) (hne i) (hcomp i) (hconv i)
          (dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ k i -
            (τ k / Pbar i i) •
              gameJacobian Q θ α (A k * P k)
                (dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ k) i)
      else
        dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ k i := by
  classical
  rw [dynPopGradDyn_succ]

/-- Every iterate $s^k$ of `dynPopGradDyn` starting in $\mathcal{S}$ remains in $\mathcal{S}$. -/
theorem dynPopGradDyn_mem {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A P : ℕ → Matrix (Fin N) (Fin N) ℝ) (Pbar : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) {s₀ : NetworkStrategy N n}
    (hs₀ : s₀ ∈ GameTheory.piLpStrategySet S) (k : ℕ) :
    dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ k ∈ GameTheory.piLpStrategySet S := by
  classical
  induction k with
  | zero => exact hs₀
  | succ m ih =>
    intro i
    rw [dynPopGradDyn_apply]
    split_ifs
    · exact GameTheory.hilbertProjection_mem (S i) (hne i) (hcomp i) (hconv i) _
    · exact ih i

/-- When all players participate at every step ($P^k = \mathbb{I}_N$ and $\bar{P} = \mathbb{I}_N$),
`dynPopGradDyn` reduces to `dynNetGradDyn`. -/
theorem dynPopGradDyn_eq_dynNetGradDyn_of_one {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) (s₀ : NetworkStrategy N n) (k : ℕ) :
    dynPopGradDyn Q θ α A (fun _ ↦ 1) 1 S hne hcomp hconv τ s₀ k =
      dynNetGradDyn Q θ α A S hne hcomp hconv τ s₀ k := by
  classical
  induction k with
  | zero => rfl
  | succ m ih =>
    ext i
    rw [dynPopGradDyn_apply, dynNetGradDyn_apply, ih]
    simp [gameJacobian_apply]

/-- Stochastic approximation rewrite of `dynPopGradDyn` (Appendix 7.3, `ms.tex:538-553`):
when $P^k \in \{0, 1\}^{N \times N}$ is diagonal, $\bar{P}_{ii} > 0$, and $s^k \in \mathcal{S}$,
$$s^{k+1} = \Pi_{\mathcal{S}}\big[s^k - \tau^k \big(F(s^k, \bar{A}\bar{P}) + w^k\big)\big],$$
where $w_i^k = \frac{\alpha}{N}\sum_{j=1}^N \big((\bar{A}\bar{P})_{ij} - \tilde{A}_{ij}^k\big)
s_j^k + \frac{1}{\bar{P}_{ii}}(P_{ii}^k - \bar{P}_{ii})(Q_i s_i^k - \theta_i)$ and
$\tilde{A}_{ij}^k = \frac{1}{\bar{P}_{ii}} P_{ii}^k A_{ij}^k P_{jj}^k$. -/
theorem dynPopGradDyn_succ_eq_hilbertProjection_perturbed {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A P : ℕ → Matrix (Fin N) (Fin N) ℝ) (Abar Pbar : Matrix (Fin N) (Fin N) ℝ)
    (hPbar : IsDiagPosProbMatrix Pbar)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) {s₀ : NetworkStrategy N n}
    (hs₀ : s₀ ∈ GameTheory.piLpStrategySet S) (k : ℕ)
    (hPk : IsDiagIndicatorMatrix (P k)) :
    let sk := dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ k
    let Atildek : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i j ↦ (1 / Pbar i i) * (P k i i * A k i j * P k j j)
    let wk : NetworkStrategy N n := WithLp.toLp 2 fun i : Fin N ↦
      (α / (N : ℝ)) • ∑ j : Fin N, ((Abar * Pbar) i j - Atildek i j) • sk j +
        ((1 / Pbar i i) * (P k i i - Pbar i i)) • ((Q i).toEuclideanLin (sk i) - θ i)
    dynPopGradDyn Q θ α A P Pbar S hne hcomp hconv τ s₀ (k + 1) =
      GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
        (GameTheory.nonempty_piLpStrategySet hne)
        (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
        (GameTheory.convex_piLpStrategySet hconv)
        (sk - τ k • (gameJacobian Q θ α (Abar * Pbar) sk + wk)) := by
  classical
  intro sk Atildek wk
  have hsk_mem : sk ∈ GameTheory.piLpStrategySet S :=
    dynPopGradDyn_mem Q θ α A P Pbar S hne hcomp hconv τ hs₀ k
  refine PiLp.ext fun i ↦ ?_
  rw [dynPopGradDyn_apply, hilbertProjection_piLpStrategySet_apply hne hcomp hconv]
  have hPbar_ne : Pbar i i ≠ 0 := (hPbar.pos i).ne'
  have hvec :
      gameJacobian Q θ α (Abar * Pbar) sk i + wk i =
        (P k i i / Pbar i i) • gameJacobian Q θ α (A k * P k) sk i := by
    have hwk_i : wk i =
        (α / (N : ℝ)) • ∑ j : Fin N, ((Abar * Pbar) i j - Atildek i j) • sk j +
          ((1 / Pbar i i) * (P k i i - Pbar i i)) • ((Q i).toEuclideanLin (sk i) - θ i) := rfl
    have hsum_cancel :
        -((α / (N : ℝ)) • ∑ j : Fin N, (Abar * Pbar) i j • sk j) +
          (α / (N : ℝ)) • ∑ j : Fin N, ((Abar * Pbar) i j - Atildek i j) • sk j =
          -((α / (N : ℝ)) • ∑ j : Fin N, Atildek i j • sk j) := by
      rw [← smul_neg, ← smul_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← smul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_smul]
      abel
    have hsum_Atilde :
        (α / (N : ℝ)) • ∑ j : Fin N, Atildek i j • sk j =
          (P k i i / Pbar i i) • ((α / (N : ℝ)) • ∑ j : Fin N, (A k * P k) i j • sk j) := by
      rw [smul_smul, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, smul_smul, mul_apply_of_diag_right (A k) (P k) hPk.2 i j]
      dsimp only [Atildek]
      rw [Matrix.of_apply]
      congr 1
      ring
    let qv : EuclideanSpace ℝ (Fin n) := (Q i).toEuclideanLin (sk i) - θ i
    have hQ_comb :
        qv + ((1 / Pbar i i) * (P k i i - Pbar i i)) • qv = (P k i i / Pbar i i) • qv := by
      calc qv + ((1 / Pbar i i) * (P k i i - Pbar i i)) • qv
          = (1 : ℝ) • qv + ((1 / Pbar i i) * (P k i i - Pbar i i)) • qv := by rw [one_smul]
        _ = (1 + (1 / Pbar i i) * (P k i i - Pbar i i)) • qv := (add_smul _ _ _).symm
        _ = (P k i i / Pbar i i) • qv := by
            congr 1
            field_simp [hPbar_ne]
            ring
    rw [hwk_i, gameJacobian_apply, gameJacobian_apply]
    change qv - (α / (N : ℝ)) • ∑ j : Fin N, (Abar * Pbar) i j • sk j +
        ((α / (N : ℝ)) • ∑ j : Fin N, ((Abar * Pbar) i j - Atildek i j) • sk j +
          ((1 / Pbar i i) * (P k i i - Pbar i i)) • qv) =
      (P k i i / Pbar i i) • (qv - (α / (N : ℝ)) • ∑ j : Fin N, (A k * P k) i j • sk j)
    calc qv - (α / (N : ℝ)) • ∑ j : Fin N, (Abar * Pbar) i j • sk j +
            ((α / (N : ℝ)) • ∑ j : Fin N, ((Abar * Pbar) i j - Atildek i j) • sk j +
              ((1 / Pbar i i) * (P k i i - Pbar i i)) • qv)
        = (qv + ((1 / Pbar i i) * (P k i i - Pbar i i)) • qv) +
            (-((α / (N : ℝ)) • ∑ j : Fin N, (Abar * Pbar) i j • sk j) +
              (α / (N : ℝ)) • ∑ j : Fin N, ((Abar * Pbar) i j - Atildek i j) • sk j) := by abel
      _ = (P k i i / Pbar i i) • qv -
            (α / (N : ℝ)) • ∑ j : Fin N, Atildek i j • sk j := by
          rw [hQ_comb, hsum_cancel, sub_eq_add_neg]
      _ = (P k i i / Pbar i i) • qv -
            (P k i i / Pbar i i) • ((α / (N : ℝ)) • ∑ j : Fin N, (A k * P k) i j • sk j) := by
          rw [hsum_Atilde]
      _ = (P k i i / Pbar i i) •
            (qv - (α / (N : ℝ)) • ∑ j : Fin N, (A k * P k) i j • sk j) :=
          (smul_sub _ _ _).symm
  rcases hPk.1 i with hP0 | hP1
  · split_ifs
    · linarith
    · have hzero_arg :
          (sk - τ k • (gameJacobian Q θ α (Abar * Pbar) sk + wk)) i = sk i := by
        rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, hvec, hP0, zero_div, zero_smul,
          smul_zero, sub_zero]
      rw [hzero_arg, GameTheory.eq_hilbertProjection_iff]
      refine ⟨hsk_mem i, fun y _ ↦ ?_⟩
      dsimp only [sk]
      simp
  · split_ifs
    have hone_arg :
        (sk - τ k • (gameJacobian Q θ α (Abar * Pbar) sk + wk)) i =
          sk i - (τ k / Pbar i i) • gameJacobian Q θ α (A k * P k) sk i := by
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, hvec, hP1, smul_smul, mul_one_div]
    rw [hone_arg]

/-! ### 3. Proposition 2: Almost Sure Convergence over Dynamic Populations -/

private lemma measurable_dynPopGradDyn {N n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {A P : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ} (Pbar : Matrix (Fin N) (Fin N) ℝ)
    (hA_meas : ∀ k, Measurable (A k)) (hP_meas : ∀ k, Measurable (P k))
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) (s₀ : NetworkStrategy N n) (k : ℕ) :
    Measurable[natSampleFiltration (fun m ω ↦ (A m ω, P m ω))
      (fun m ↦ (hA_meas m).prodMk (hP_meas m)) k]
      (fun ω ↦ dynPopGradDyn Q θ α (fun m ↦ A m ω) (fun m ↦ P m ω) Pbar S
        hne hcomp hconv τ s₀ k) := by
  classical
  let X : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ :=
    fun m ω ↦ (A m ω, P m ω)
  have hX_meas : ∀ m, Measurable (X m) := fun m ↦ (hA_meas m).prodMk (hP_meas m)
  let ℱ := natSampleFiltration X hX_meas
  induction k with
  | zero =>
    have h0 :
        (fun ω ↦ dynPopGradDyn Q θ α (fun m ↦ A m ω) (fun m ↦ P m ω) Pbar S
          hne hcomp hconv τ s₀ 0) = fun _ ↦ s₀ :=
      funext fun ω ↦ dynPopGradDyn_zero _ _ _ _ _ _ _ _ _ _ _ _
    rw [h0]
    exact measurable_const
  | succ m ih =>
    have hXm : Measurable[ℱ (m + 1)] (X m) :=
      (comap_measurable (X m)).mono (le_natSampleFiltration_succ X hX_meas m) le_rfl
    have hAm : Measurable[ℱ (m + 1)] (A m) := measurable_fst.comp hXm
    have hPm : Measurable[ℱ (m + 1)] (P m) := measurable_snd.comp hXm
    have hAm_entry : ∀ i j, Measurable[ℱ (m + 1)] (fun ω ↦ A m ω i j) :=
      fun i j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hAm)
    have hPm_entry : ∀ i j, Measurable[ℱ (m + 1)] (fun ω ↦ P m ω i j) :=
      fun i j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hPm)
    have hAP_entry : ∀ i j, Measurable[ℱ (m + 1)] (fun ω ↦ (A m ω * P m ω) i j) := by
      intro i j
      have heq : (fun ω ↦ (A m ω * P m ω) i j) =
          fun ω ↦ ∑ r : Fin N, A m ω i r * P m ω r j := by
        ext ω
        rw [Matrix.mul_apply]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun r _ ↦ (hAm_entry i r).mul (hPm_entry r j)
    have hsm : Measurable[ℱ (m + 1)]
        (fun ω ↦ dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
          hne hcomp hconv τ s₀ m) :=
      ih.mono (ℱ.mono m.le_succ) le_rfl
    have hF : Measurable[ℱ (m + 1)] (fun ω ↦ gameJacobian Q θ α (A m ω * P m ω)
        (dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
          hne hcomp hconv τ s₀ m)) :=
      measurable_gameJacobian_comp Q θ α hAP_entry hsm
    have hcoord : ∀ i : Fin N, Measurable[ℱ (m + 1)] (fun ω ↦
        if P m ω i i = 1 then
          GameTheory.hilbertProjection (S i) (hne i) (hcomp i) (hconv i)
            (dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
                hne hcomp hconv τ s₀ m i -
              (τ m / Pbar i i) •
                gameJacobian Q θ α (A m ω * P m ω)
                  (dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
                    hne hcomp hconv τ s₀ m) i)
        else
          dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
            hne hcomp hconv τ s₀ m i) := by
      intro i
      have hsmi : Measurable[ℱ (m + 1)] (fun ω ↦
          dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
            hne hcomp hconv τ s₀ m i) :=
        (measurable_networkStrategy_apply i).comp hsm
      have hFi : Measurable[ℱ (m + 1)] (fun ω ↦
          gameJacobian Q θ α (A m ω * P m ω)
            (dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
              hne hcomp hconv τ s₀ m) i) :=
        (measurable_networkStrategy_apply i).comp hF
      have hproj : Measurable (GameTheory.hilbertProjection (S i) (hne i) (hcomp i) (hconv i)) :=
        (GameTheory.continuous_hilbertProjection (S i) (hne i) (hcomp i) (hconv i)).measurable
      have hset : MeasurableSet[ℱ (m + 1)] {ω | P m ω i i = 1} :=
        (hPm_entry i i) (measurableSet_singleton 1)
      exact Measurable.ite hset (hproj.comp (hsmi.sub (hFi.const_smul (τ m / Pbar i i)))) hsmi
    have hsucc :
        (fun ω ↦ dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
          hne hcomp hconv τ s₀ (m + 1)) =
        fun ω ↦ WithLp.toLp 2 fun i : Fin N ↦
          if P m ω i i = 1 then
            GameTheory.hilbertProjection (S i) (hne i) (hcomp i) (hconv i)
              (dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
                  hne hcomp hconv τ s₀ m i -
                (τ m / Pbar i i) •
                  gameJacobian Q θ α (A m ω * P m ω)
                    (dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
                      hne hcomp hconv τ s₀ m) i)
          else
            dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
              hne hcomp hconv τ s₀ m i :=
      funext fun ω ↦ dynPopGradDyn_succ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hpi : Measurable[ℱ (m + 1)] (fun ω (i : Fin N) ↦
        if P m ω i i = 1 then
          GameTheory.hilbertProjection (S i) (hne i) (hcomp i) (hconv i)
            (dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
                hne hcomp hconv τ s₀ m i -
              (τ m / Pbar i i) •
                gameJacobian Q θ α (A m ω * P m ω)
                  (dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
                    hne hcomp hconv τ s₀ m) i)
        else
          dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S
            hne hcomp hconv τ s₀ m i) :=
      (@measurable_pi_iff _ _ _ (ℱ (m + 1)) _ _).mpr hcoord
    rw [hsucc]
    exact (WithLp.measurable_toLp 2 (∀ _ : Fin N, EuclideanSpace ℝ (Fin n))).comp hpi

private lemma integral_tildeA_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A P : Ω → Matrix (Fin N) (Fin N) ℝ}
    {Abar Pbar : Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : Measurable A) (hP_meas : Measurable P)
    (hA_indep_P : ProbabilityTheory.IndepFun A P μ)
    (hP_diag_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ P ω i i) μ)
    (hA_mat : ∀ᵐ ω ∂μ, IsNonnegNoSelfLoopMatrix (A ω))
    (hA_mean : ∀ i j, ∫ ω, A ω i j ∂μ = Abar i j)
    (hP_mean : ∀ i, ∫ ω, P ω i i ∂μ = Pbar i i)
    (hPbar : IsDiagPosProbMatrix Pbar) (i j : Fin N) :
    ∫ ω, (1 / Pbar i i) * (P ω i i * A ω i j * P ω j j) ∂μ = (Abar * Pbar) i j := by
  rw [mul_apply_of_diag_right Abar Pbar hPbar.2 i j, integral_const_mul]
  rcases eq_or_ne i j with rfl | hij
  · have hAii : Abar i i = 0 := by
      rw [← hA_mean i i]
      have h0 : (fun ω ↦ A ω i i) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hA_mat] with ω hω using hω.2 i
      rw [integral_congr_ae h0, integral_zero]
    have h0 : (fun ω ↦ P ω i i * A ω i i * P ω i i) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hA_mat] with ω hω
      simp [hω.2 i]
    rw [integral_congr_ae h0, integral_zero, mul_zero, hAii, zero_mul]
  · have hA_ij_meas : Measurable (fun ω ↦ A ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA_meas)
    have hP_ii_meas : Measurable (fun ω ↦ P ω i i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hP_meas)
    have hP_jj_meas : Measurable (fun ω ↦ P ω j j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply j).comp hP_meas)
    have hφ : Measurable (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    have hPii : Measurable (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply i)
    have hPjj : Measurable (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M j j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply j)
    have hψ : Measurable (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i i * M j j) :=
      hPii.mul hPjj
    have hAP_ind : ProbabilityTheory.IndepFun (fun ω ↦ A ω i j)
        (fun ω ↦ P ω i i * P ω j j) μ :=
      hA_indep_P.comp hφ hψ
    have hPP_ind : ProbabilityTheory.IndepFun (fun ω ↦ P ω i i) (fun ω ↦ P ω j j) μ :=
      hP_diag_indep.indepFun hij
    have hrearr : (fun ω ↦ P ω i i * A ω i j * P ω j j) =
        fun ω ↦ A ω i j * (P ω i i * P ω j j) := by
      ext ω
      ring
    rw [hrearr,
      hAP_ind.integral_fun_mul_eq_mul_integral hA_ij_meas.aestronglyMeasurable
        (hP_ii_meas.mul hP_jj_meas).aestronglyMeasurable,
      hPP_ind.integral_fun_mul_eq_mul_integral hP_ii_meas.aestronglyMeasurable
        hP_jj_meas.aestronglyMeasurable,
      hA_mean i j, hP_mean i, hP_mean j]
    have hne : Pbar i i ≠ 0 := (hPbar.pos i).ne'
    field_simp [hne]

private lemma dynPop_perturbation_sq_le {N n : ℕ} [NeZero N]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {Ak Pk Abar Pbar : Matrix (Fin N) (Fin N) ℝ}
    (hAk : IsNonnegNoSelfLoopMatrix Ak) (hPk : IsDiagIndicatorMatrix Pk)
    (hAbar_mem : ∀ i j, Abar i j ∈ Set.Icc (0 : ℝ) 1) (hPbar : IsDiagPosProbMatrix Pbar)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsLQStrategySetAssump S Sbar) {θ_max : ℝ} (hθ : ∀ i, ‖θ i‖ ≤ θ_max)
    {sk : NetworkStrategy N n} (hsk : sk ∈ GameTheory.piLpStrategySet S) :
    let Atildek : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i j ↦ (1 / Pbar i i) * (Pk i i * Ak i j * Pk j j)
    let wk : NetworkStrategy N n := WithLp.toLp 2 fun i : Fin N ↦
      (α / (N : ℝ)) • ∑ j : Fin N, ((Abar * Pbar) i j - Atildek i j) • sk j +
        ((1 / Pbar i i) * (Pk i i - Pbar i i)) • ((Q i).toEuclideanLin (sk i) - θ i)
    let invSum : ℝ := ∑ r : Fin N, (Pbar r r)⁻¹
    let qMax : ℝ := ∑ r : Fin N, ‖(Q r).toEuclideanLin.toContinuousLinearMap‖
    ‖wk‖ ^ 2 ≤ (N : ℝ) * (|α| * (1 + invSum) * strategyMaxNorm Sbar +
      invSum * (qMax * strategyMaxNorm Sbar + θ_max)) ^ 2 := by
  intro Atildek wk invSum qMax
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsMax_nonneg : 0 ≤ strategyMaxNorm Sbar := hS.strategyMaxNorm_nonneg
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  have hθ_max_nonneg : 0 ≤ θ_max := (norm_nonneg (θ i₀)).trans (hθ i₀)
  have hinv_le : ∀ i : Fin N, (Pbar i i)⁻¹ ≤ invSum := fun i ↦
    Finset.single_le_sum (f := fun r : Fin N ↦ (Pbar r r)⁻¹)
      (fun r _ ↦ inv_nonneg.mpr (hPbar.pos r).le) (Finset.mem_univ i)
  have hinvSum_nonneg : 0 ≤ invSum := (inv_nonneg.mpr (hPbar.pos i₀).le).trans (hinv_le i₀)
  have hq_le : ∀ i : Fin N, ‖(Q i).toEuclideanLin.toContinuousLinearMap‖ ≤ qMax := fun i ↦
    Finset.single_le_sum (f := fun r : Fin N ↦ ‖(Q r).toEuclideanLin.toContinuousLinearMap‖)
      (fun r _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hqMax_nonneg : 0 ≤ qMax := (norm_nonneg _).trans (hq_le i₀)
  have hAPbar_mem : ∀ i j, (Abar * Pbar) i j ∈ Set.Icc (0 : ℝ) 1 := by
    intro i j
    rw [mul_apply_of_diag_right Abar Pbar hPbar.2 i j]
    exact mul_mem_Icc (hAbar_mem i j) (hPbar.mem_Icc j j)
  let M_bound : ℝ := |α| * (1 + invSum) * strategyMaxNorm Sbar +
    invSum * (qMax * strategyMaxNorm Sbar + θ_max)
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ i : Fin N, ‖wk i‖ ^ 2
      ≤ ∑ _i : Fin N, M_bound ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hwi_norm : ‖wk i‖ ≤ M_bound := by
          have hAtilde_entry : ∀ j : Fin N,
              |(Abar * Pbar) i j - Atildek i j| ≤ 1 + invSum := by
            intro j
            have h1 : 0 ≤ (Abar * Pbar) i j := (hAPbar_mem i j).1
            have h2 : (Abar * Pbar) i j ≤ 1 := (hAPbar_mem i j).2
            have hprod_mem : Pk i i * Ak i j * Pk j j ∈ Set.Icc (0 : ℝ) 1 :=
              mul_mem_Icc (mul_mem_Icc (hPk.mem_Icc i i) (hAk.1 i j)) (hPk.mem_Icc j j)
            have hAt_nonneg : 0 ≤ Atildek i j := by
              dsimp only [Atildek]
              rw [Matrix.of_apply, one_div]
              exact mul_nonneg (inv_nonneg.mpr (hPbar.pos i).le) hprod_mem.1
            have hAt_le : Atildek i j ≤ invSum := by
              dsimp only [Atildek]
              rw [Matrix.of_apply, one_div]
              calc (Pbar i i)⁻¹ * (Pk i i * Ak i j * Pk j j)
                  ≤ (Pbar i i)⁻¹ * 1 :=
                    mul_le_mul_of_nonneg_left hprod_mem.2 (inv_nonneg.mpr (hPbar.pos i).le)
                _ = (Pbar i i)⁻¹ := mul_one _
                _ ≤ invSum := hinv_le i
            rw [abs_le]
            constructor <;> linarith
          have hsum_norm :
              ‖(α / (N : ℝ)) • ∑ j : Fin N, ((Abar * Pbar) i j - Atildek i j) • sk j‖ ≤
                |α| * (1 + invSum) * strategyMaxNorm Sbar := by
            rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
            have hsum_le :
                ‖∑ j : Fin N, ((Abar * Pbar) i j - Atildek i j) • sk j‖ ≤
                  (N : ℝ) * ((1 + invSum) * strategyMaxNorm Sbar) := by
              calc ‖∑ j : Fin N, ((Abar * Pbar) i j - Atildek i j) • sk j‖
                  ≤ ∑ j : Fin N, ‖((Abar * Pbar) i j - Atildek i j) • sk j‖ :=
                    norm_sum_le _ _
                _ ≤ ∑ _j : Fin N, (1 + invSum) * strategyMaxNorm Sbar := by
                    refine Finset.sum_le_sum fun j _ ↦ ?_
                    rw [norm_smul, Real.norm_eq_abs]
                    exact mul_le_mul (hAtilde_entry j)
                      (hS.norm_le_strategyMaxNorm (hsk j)) (norm_nonneg _) (by positivity)
                _ = (N : ℝ) * ((1 + invSum) * strategyMaxNorm Sbar) := by simp
            calc |α| / (N : ℝ) *
                    ‖∑ j : Fin N, ((Abar * Pbar) i j - Atildek i j) • sk j‖
                ≤ |α| / (N : ℝ) * ((N : ℝ) * ((1 + invSum) * strategyMaxNorm Sbar)) :=
                  mul_le_mul_of_nonneg_left hsum_le (by positivity)
              _ = |α| * (1 + invSum) * strategyMaxNorm Sbar := by
                  field_simp [hN_pos.ne']
          have hP_diff : |Pk i i - Pbar i i| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [(hPk.mem_Icc i i).1, (hPk.mem_Icc i i).2,
              (hPbar.pos i).le, hPbar.le_one i]
          have hQ_diff : ‖(Q i).toEuclideanLin (sk i) - θ i‖ ≤
              qMax * strategyMaxNorm Sbar + θ_max := by
            calc ‖(Q i).toEuclideanLin (sk i) - θ i‖
                ≤ ‖(Q i).toEuclideanLin (sk i)‖ + ‖θ i‖ := norm_sub_le _ _
              _ ≤ ‖(Q i).toEuclideanLin.toContinuousLinearMap‖ * ‖sk i‖ + θ_max :=
                  add_le_add ((Q i).toEuclideanLin.toContinuousLinearMap.le_opNorm _) (hθ i)
              _ ≤ qMax * strategyMaxNorm Sbar + θ_max :=
                  add_le_add (mul_le_mul (hq_le i) (hS.norm_le_strategyMaxNorm (hsk i))
                    (norm_nonneg _) hqMax_nonneg) le_rfl
          have h2_norm :
              ‖((1 / Pbar i i) * (Pk i i - Pbar i i)) •
                  ((Q i).toEuclideanLin (sk i) - θ i)‖ ≤
                invSum * (qMax * strategyMaxNorm Sbar + θ_max) := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, one_div, abs_inv,
              abs_of_pos (hPbar.pos i)]
            have hcoeff : (Pbar i i)⁻¹ * |Pk i i - Pbar i i| ≤ invSum :=
              ((mul_le_mul_of_nonneg_left hP_diff (inv_nonneg.mpr (hPbar.pos i).le)).trans
                (by simp)).trans (hinv_le i)
            exact mul_le_mul hcoeff hQ_diff (norm_nonneg _) hinvSum_nonneg
          have hwi_eq : wk i =
              (α / (N : ℝ)) • ∑ j : Fin N, ((Abar * Pbar) i j - Atildek i j) • sk j +
                ((1 / Pbar i i) * (Pk i i - Pbar i i)) •
                  ((Q i).toEuclideanLin (sk i) - θ i) := rfl
          rw [hwi_eq]
          exact (norm_add_le _ _).trans (add_le_add hsum_norm h2_norm)
        exact pow_le_pow_left₀ (norm_nonneg _) hwi_norm 2
    _ = (N : ℝ) * M_bound ^ 2 := by simp

private lemma dynPop_inner_condExp_zero {N n : ℕ} [NeZero N] [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hQ_pos : ∀ i, (Q i).PosDef)
    {A P : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ} {Abar Pbar : Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : ∀ k, Measurable (A k)) (hP_meas : ∀ k, Measurable (P k))
    (hAP_indep : ProbabilityTheory.iIndepFun (fun k ω ↦ (A k ω, P k ω)) μ)
    (hA_indep_P : ∀ k, ProbabilityTheory.IndepFun (A k) (P k) μ)
    (hP_diag_indep : ∀ k, ProbabilityTheory.iIndepFun (fun i ω ↦ P k ω i i) μ)
    (hA_mat : ∀ k, ∀ᵐ ω ∂μ, IsNonnegNoSelfLoopMatrix (A k ω))
    (hP_mat : ∀ k, ∀ᵐ ω ∂μ, IsDiagIndicatorMatrix (P k ω))
    (hA_mean : ∀ k i j, ∫ ω, A k ω i j ∂μ = Abar i j)
    (hP_mean : ∀ k i, ∫ ω, P k ω i i ∂μ = Pbar i i)
    (hPbar : IsDiagPosProbMatrix Pbar)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hAssump : IsLQUniqueEqAssump Q α (Abar * Pbar) (fun i ↦ (hQ_pos i).1) S Sbar)
    {τ : ℕ → ℝ} (hτ : IsLQStepSizeAssump τ)
    {θ_max : ℝ} (hθ : ∀ i, ‖θ i‖ ≤ θ_max)
    {s₀ : NetworkStrategy N n} (hs₀ : s₀ ∈ GameTheory.piLpStrategySet S)
    (sbar : NetworkStrategy N n) (hsbar : IsLQNashEquilibrium Q θ α (Abar * Pbar) S sbar)
    (k : ℕ) :
    let hS := hAssump.1
    let X : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ :=
      fun m ω ↦ (A m ω, P m ω)
    let ℱ := natSampleFiltration X (fun m ↦ (hA_meas m).prodMk (hP_meas m))
    let s : ℕ → Ω → NetworkStrategy N n := fun m ω ↦
      dynPopGradDyn Q θ α (fun r ↦ A r ω) (fun r ↦ P r ω) Pbar S (fun i ↦ (hS.1 i).1)
        (fun i ↦ (hS.1 i).2.2.isComplete) (fun i ↦ (hS.1 i).2.1) τ s₀ m
    let Atildek : Ω → Matrix (Fin N) (Fin N) ℝ := fun ω ↦
      Matrix.of fun i j ↦ (1 / Pbar i i) * (P k ω i i * A k ω i j * P k ω j j)
    let u : Ω → NetworkStrategy N n := fun ω ↦ (s k ω - sbar) -
      τ k • (gameJacobian Q θ α (Abar * Pbar) (s k ω) -
        gameJacobian Q θ α (Abar * Pbar) sbar)
    let w : Ω → NetworkStrategy N n := fun ω ↦ WithLp.toLp 2 fun i : Fin N ↦
      (α / (N : ℝ)) • ∑ j : Fin N, ((Abar * Pbar) i j - Atildek ω i j) • s k ω j +
        ((1 / Pbar i i) * (P k ω i i - Pbar i i)) • ((Q i).toEuclideanLin (s k ω i) - θ i)
    Integrable (fun ω ↦ inner ℝ (u ω) (w ω)) μ ∧
      μ[fun ω ↦ inner ℝ (u ω) (w ω) | ℱ k] =ᵐ[μ] 0 := by
  intro hS X ℱ s Atildek u w
  have hs_meas : Measurable[ℱ k] (s k) :=
    measurable_dynPopGradDyn θ α Pbar hA_meas hP_meas _ _ _ τ s₀ k
  have hs_mem : ∀ ω, s k ω ∈ GameTheory.piLpStrategySet S := fun ω ↦
    dynPopGradDyn_mem Q θ α (fun m ↦ A m ω) (fun m ↦ P m ω) Pbar S _ _ _ τ hs₀ k
  have hu_meas : Measurable[ℱ k] u := by
    have hF_meas : Measurable[ℱ k] (fun ω ↦ gameJacobian Q θ α (Abar * Pbar) (s k ω)) :=
      measurable_gameJacobian_comp Q θ α (fun _ _ ↦ measurable_const) hs_meas
    exact (hs_meas.sub measurable_const).sub ((hF_meas.sub measurable_const).const_smul (τ k))
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  let qMax : ℝ := ∑ r : Fin N, ‖(Q r).toEuclideanLin.toContinuousLinearMap‖
  have hq_le : ∀ i : Fin N, ‖(Q i).toEuclideanLin.toContinuousLinearMap‖ ≤ qMax := fun i ↦
    Finset.single_le_sum (f := fun r : Fin N ↦ ‖(Q r).toEuclideanLin.toContinuousLinearMap‖)
      (fun r _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hqMax_nonneg : 0 ≤ qMax := (norm_nonneg _).trans (hq_le i₀)
  let B0 : ℝ := 2 * (Real.sqrt (N : ℝ) * strategyMaxNorm Sbar)
  let L : ℝ := lipschitzConstF Q α (Abar * Pbar) (fun i ↦ (hQ_pos i).1)
  let Bu : ℝ := B0 + τ k * (L * B0)
  have hBu_nonneg : 0 ≤ Bu := by
    have hsMax_nonneg : 0 ≤ strategyMaxNorm Sbar := hS.strategyMaxNorm_nonneg
    have hL : 0 < L := lipschitzConstF_pos hAssump.2
    have hτ_nonneg : 0 ≤ τ k := hτ.nonneg k
    positivity
  have hBu : ∀ ω, ‖u ω‖ ≤ Bu := by
    intro ω
    have hsub_le : ‖s k ω - sbar‖ ≤ B0 := by
      calc ‖s k ω - sbar‖
          ≤ ‖s k ω‖ + ‖sbar‖ := norm_sub_le _ _
        _ ≤ Real.sqrt (N : ℝ) * strategyMaxNorm Sbar +
              Real.sqrt (N : ℝ) * strategyMaxNorm Sbar :=
            add_le_add (norm_le_sqrt_mul_strategyMaxNorm hS (hs_mem ω))
              (norm_le_sqrt_mul_strategyMaxNorm hS hsbar.1)
        _ = B0 := by ring
    have hlip_le :
        ‖gameJacobian Q θ α (Abar * Pbar) (s k ω) -
            gameJacobian Q θ α (Abar * Pbar) sbar‖ ≤ L * B0 :=
      (norm_gameJacobian_sub_le θ α (Abar * Pbar) hQ_pos (s k ω) sbar).trans
        (mul_le_mul_of_nonneg_left hsub_le (lipschitzConstF_pos hAssump.2).le)
    calc ‖u ω‖
        ≤ ‖s k ω - sbar‖ + ‖τ k • (gameJacobian Q θ α (Abar * Pbar) (s k ω) -
            gameJacobian Q θ α (Abar * Pbar) sbar)‖ := norm_sub_le _ _
      _ = ‖s k ω - sbar‖ + τ k * ‖gameJacobian Q θ α (Abar * Pbar) (s k ω) -
            gameJacobian Q θ α (Abar * Pbar) sbar‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hτ.nonneg k)]
      _ ≤ B0 + τ k * (L * B0) := add_le_add hsub_le
          (mul_le_mul_of_nonneg_left hlip_le (hτ.nonneg k))
  have hX_meas : ∀ m, Measurable (X m) := fun m ↦ (hA_meas m).prodMk (hP_meas m)
  have hXk_meas : Measurable (X k) := hX_meas k
  have hindep_k : ProbabilityTheory.Indep (MeasurableSpace.comap (X k) inferInstance) (ℱ k) μ :=
    indep_comap_natSampleFiltration X hX_meas hAP_indep k
  have hterm1 : ∀ i j : Fin N,
      Integrable (fun ω ↦ inner ℝ (u ω i) (s k ω j) * (Atildek ω i j - (Abar * Pbar) i j)) μ ∧
        μ[fun ω ↦ inner ℝ (u ω i) (s k ω j) * (Atildek ω i j - (Abar * Pbar) i j) | ℱ k]
          =ᵐ[μ] 0 := by
    intro i j
    have hAt_meas_comap : Measurable[MeasurableSpace.comap (X k) inferInstance]
        (fun ω ↦ Atildek ω i j) := by
      have hA_c : Measurable[MeasurableSpace.comap (X k) inferInstance] (fun ω ↦ A k ω i j) :=
        (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_fst.comp (comap_measurable (X k))))
      have hPii_c : Measurable[MeasurableSpace.comap (X k) inferInstance] (fun ω ↦ P k ω i i) :=
        (measurable_pi_apply i).comp ((measurable_pi_apply i).comp
          (measurable_snd.comp (comap_measurable (X k))))
      have hPjj_c : Measurable[MeasurableSpace.comap (X k) inferInstance] (fun ω ↦ P k ω j j) :=
        (measurable_pi_apply j).comp ((measurable_pi_apply j).comp
          (measurable_snd.comp (comap_measurable (X k))))
      exact ((hPii_c.mul hA_c).mul hPjj_c).const_mul (1 / Pbar i i)
    have hAt_int : Integrable (fun ω ↦ Atildek ω i j) μ := by
      refine Integrable.of_bound
        ((hAt_meas_comap.mono hXk_meas.comap_le le_rfl).aestronglyMeasurable) (Pbar i i)⁻¹ ?_
      filter_upwards [hA_mat k, hP_mat k] with ω hAk hPk
      have hprod_mem : P k ω i i * A k ω i j * P k ω j j ∈ Set.Icc (0 : ℝ) 1 :=
        mul_mem_Icc (mul_mem_Icc (hPk.mem_Icc i i) (hAk.1 i j)) (hPk.mem_Icc j j)
      dsimp only [Atildek]
      rw [Matrix.of_apply, one_div,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hPbar.pos i).le) hprod_mem.1)]
      calc (Pbar i i)⁻¹ * (P k ω i i * A k ω i j * P k ω j j)
          ≤ (Pbar i i)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hprod_mem.2 (inv_nonneg.mpr (hPbar.pos i).le)
        _ = (Pbar i i)⁻¹ := mul_one _
    have hd_int : Integrable (fun ω ↦ Atildek ω i j - (Abar * Pbar) i j) μ :=
      hAt_int.sub (integrable_const _)
    have hd_meas : Measurable[MeasurableSpace.comap (X k) inferInstance]
        (fun ω ↦ Atildek ω i j - (Abar * Pbar) i j) :=
      hAt_meas_comap.sub measurable_const
    have hd_mean : ∫ ω, (Atildek ω i j - (Abar * Pbar) i j) ∂μ = 0 := by
      rw [integral_sub hAt_int (integrable_const _)]
      dsimp only [Atildek]
      simp only [Matrix.of_apply]
      rw [integral_tildeA_eq (hA_meas k) (hP_meas k) (hA_indep_P k) (hP_diag_indep k)
          (hA_mat k) (hA_mean k) (hP_mean k) hPbar i j,
        integral_const, probReal_univ, one_smul, sub_self]
    exact condExp_inner_mul_eq_zero (ℱ.le k) hXk_meas.comap_le hindep_k
      ((measurable_networkStrategy_apply i).comp hu_meas)
      ((measurable_networkStrategy_apply j).comp hs_meas)
      hBu_nonneg (fun ω ↦ (PiLp.norm_apply_le (u ω) i).trans (hBu ω))
      (fun ω ↦ (PiLp.norm_apply_le (s k ω) j).trans
        (norm_le_sqrt_mul_strategyMaxNorm hS (hs_mem ω)))
      hd_meas hd_int hd_mean
  have hterm2 : ∀ i : Fin N,
      Integrable (fun ω ↦ ((1 / Pbar i i) *
        inner ℝ (u ω i) ((Q i).toEuclideanLin (s k ω i) - θ i)) * (P k ω i i - Pbar i i)) μ ∧
        μ[fun ω ↦ ((1 / Pbar i i) *
          inner ℝ (u ω i) ((Q i).toEuclideanLin (s k ω i) - θ i)) * (P k ω i i - Pbar i i) |
          ℱ k] =ᵐ[μ] 0 := by
    intro i
    have hP_c : Measurable[MeasurableSpace.comap (X k) inferInstance] (fun ω ↦ P k ω i i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply i).comp
        (measurable_snd.comp (comap_measurable (X k))))
    have hP_int : Integrable (fun ω ↦ P k ω i i) μ :=
      Integrable.of_mem_Icc 0 1
        ((hP_c.mono hXk_meas.comap_le le_rfl).aemeasurable)
        (by filter_upwards [hP_mat k] with ω hω using hω.mem_Icc i i)
    have hd_int : Integrable (fun ω ↦ P k ω i i - Pbar i i) μ :=
      hP_int.sub (integrable_const _)
    have hd_meas : Measurable[MeasurableSpace.comap (X k) inferInstance]
        (fun ω ↦ P k ω i i - Pbar i i) :=
      hP_c.sub measurable_const
    have hd_mean : ∫ ω, (P k ω i i - Pbar i i) ∂μ = 0 := by
      rw [integral_sub hP_int (integrable_const _), hP_mean k i, integral_const,
        probReal_univ, one_smul, sub_self]
    have hQv_meas : Measurable[ℱ k] (fun ω ↦ (Q i).toEuclideanLin (s k ω i) - θ i) :=
      ((Q i).toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
        ((measurable_networkStrategy_apply i).comp hs_meas)).sub measurable_const
    have hQv_bdd : ∀ ω, ‖(Q i).toEuclideanLin (s k ω i) - θ i‖ ≤
        qMax * strategyMaxNorm Sbar + θ_max := by
      intro ω
      calc ‖(Q i).toEuclideanLin (s k ω i) - θ i‖
          ≤ ‖(Q i).toEuclideanLin (s k ω i)‖ + ‖θ i‖ := norm_sub_le _ _
        _ ≤ ‖(Q i).toEuclideanLin.toContinuousLinearMap‖ * ‖s k ω i‖ + θ_max :=
            add_le_add ((Q i).toEuclideanLin.toContinuousLinearMap.le_opNorm _) (hθ i)
        _ ≤ qMax * strategyMaxNorm Sbar + θ_max :=
            add_le_add (mul_le_mul (hq_le i) (hS.norm_le_strategyMaxNorm (hs_mem ω i))
              (norm_nonneg _) hqMax_nonneg) le_rfl
    have hbase := condExp_inner_mul_eq_zero (ℱ.le k) hXk_meas.comap_le hindep_k
      ((measurable_networkStrategy_apply i).comp hu_meas) hQv_meas
      hBu_nonneg (fun ω ↦ (PiLp.norm_apply_le (u ω) i).trans (hBu ω))
      hQv_bdd hd_meas hd_int hd_mean
    have hscale : (fun ω ↦ ((1 / Pbar i i) *
        inner ℝ (u ω i) ((Q i).toEuclideanLin (s k ω i) - θ i)) * (P k ω i i - Pbar i i)) =
        fun ω ↦ (1 / Pbar i i) *
          (inner ℝ (u ω i) ((Q i).toEuclideanLin (s k ω i) - θ i) * (P k ω i i - Pbar i i)) := by
      ext ω
      ring
    refine ⟨?_, ?_⟩
    · rw [hscale]
      exact hbase.1.const_mul (1 / Pbar i i)
    · have hsmul : (fun ω ↦ (1 / Pbar i i) *
          (inner ℝ (u ω i) ((Q i).toEuclideanLin (s k ω i) - θ i) * (P k ω i i - Pbar i i))) =
          fun ω ↦ (1 / Pbar i i) •
            (inner ℝ (u ω i) ((Q i).toEuclideanLin (s k ω i) - θ i) * (P k ω i i - Pbar i i)) :=
        rfl
      rw [hscale, hsmul]
      refine (condExp_smul (1 / Pbar i i) _ (ℱ k)).trans ?_
      filter_upwards [hbase.2] with ω hω
      dsimp only [Function.comp_apply] at hω
      rw [Pi.smul_apply, hω, Pi.zero_apply, smul_zero]
  have hprod1 := integrable_and_condExp_sum_zero (ℱ := ℱ k)
    (fun (p : Fin N × Fin N) ω ↦
      inner ℝ (u ω p.1) (s k ω p.2) * (Atildek ω p.1 p.2 - (Abar * Pbar) p.1 p.2))
    (fun p ↦ hterm1 p.1 p.2)
  have hprod2 := integrable_and_condExp_sum_zero (ℱ := ℱ k)
    (fun (i : Fin N) ω ↦ ((1 / Pbar i i) *
      inner ℝ (u ω i) ((Q i).toEuclideanLin (s k ω i) - θ i)) * (P k ω i i - Pbar i i))
    hterm2
  have hinner_expand : ∀ ω, inner ℝ (u ω) (w ω) =
      (-(α / (N : ℝ))) * (∑ p : Fin N × Fin N,
        inner ℝ (u ω p.1) (s k ω p.2) * (Atildek ω p.1 p.2 - (Abar * Pbar) p.1 p.2)) +
      ∑ i : Fin N, ((1 / Pbar i i) *
        inner ℝ (u ω i) ((Q i).toEuclideanLin (s k ω i) - θ i)) * (P k ω i i - Pbar i i) := by
    intro ω
    rw [PiLp.inner_apply, ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwi : w ω i =
        (α / (N : ℝ)) • ∑ j : Fin N, ((Abar * Pbar) i j - Atildek ω i j) • s k ω j +
          ((1 / Pbar i i) * (P k ω i i - Pbar i i)) •
            ((Q i).toEuclideanLin (s k ω i) - θ i) := rfl
    rw [hwi, inner_add_right, real_inner_smul_right, inner_sum, real_inner_smul_right]
    dsimp only
    have hsum1 :
        (α / (N : ℝ)) *
            ∑ j : Fin N, inner ℝ (u ω i) (((Abar * Pbar) i j - Atildek ω i j) • s k ω j) =
          -(α / (N : ℝ)) *
            ∑ j : Fin N, inner ℝ (u ω i) (s k ω j) * (Atildek ω i j - (Abar * Pbar) i j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right]
      ring
    rw [hsum1]
    ring
  let f₁ : Ω → ℝ := fun ω ↦ (-(α / (N : ℝ))) * ∑ p : Fin N × Fin N,
    inner ℝ (u ω p.1) (s k ω p.2) * (Atildek ω p.1 p.2 - (Abar * Pbar) p.1 p.2)
  let f₂ : Ω → ℝ := fun ω ↦ ∑ i : Fin N, ((1 / Pbar i i) *
    inner ℝ (u ω i) ((Q i).toEuclideanLin (s k ω i) - θ i)) * (P k ω i i - Pbar i i)
  have hf₁_int : Integrable f₁ μ := hprod1.1.const_mul _
  have hf₁_cond : μ[f₁ | ℱ k] =ᵐ[μ] 0 := by
    have hsmul : f₁ = fun ω ↦ (-(α / (N : ℝ))) • ∑ p : Fin N × Fin N,
        inner ℝ (u ω p.1) (s k ω p.2) * (Atildek ω p.1 p.2 - (Abar * Pbar) p.1 p.2) := rfl
    rw [hsmul]
    refine (condExp_smul (-(α / (N : ℝ))) _ (ℱ k)).trans ?_
    filter_upwards [hprod1.2] with ω hω
    rw [Pi.smul_apply, hω, Pi.zero_apply, smul_zero]
  have heq_fn : (fun ω ↦ inner ℝ (u ω) (w ω)) = f₁ + f₂ := funext hinner_expand
  rw [heq_fn]
  refine ⟨hf₁_int.add hprod2.1, ?_⟩
  refine (condExp_add hf₁_int hprod2.1 (ℱ k)).trans ?_
  filter_upwards [hf₁_cond, hprod2.2] with ω h1 h2
  change μ[f₁ | ℱ k] ω + μ[f₂ | ℱ k] ω = 0
  rw [h1, h2, Pi.zero_apply, add_zero]

/-- Proposition 2 (`\label{prop:dyn_pop}`): under Assumption 1 (for $\tilde{A} = \bar{A}\bar{P}$),
Assumption 2, and uniform bound $\|\theta_i\|_2 \le \theta_{\max}$, for any initial strategy
profile $s^0 \in \mathcal{S}$, the dynamic population gradient dynamics \eqref{eq:grad_for_dyn_pop}
converge almost surely to the unique Nash equilibrium of the LQ game $\mathcal{G}(Q, \theta,
\alpha, \bar{A}\bar{P})$ played over the expected network $\bar{A}\bar{P}$. -/
theorem tendsto_dynPopGradDyn_ae {N n : ℕ} [NeZero N] [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hQ_pos : ∀ i, (Q i).PosDef)
    {A P : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ} {Abar Pbar : Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : ∀ k, Measurable (A k)) (hP_meas : ∀ k, Measurable (P k))
    (hAP_indep : ProbabilityTheory.iIndepFun (fun k ω ↦ (A k ω, P k ω)) μ)
    (hA_indep_P : ∀ k, ProbabilityTheory.IndepFun (A k) (P k) μ)
    (hP_diag_indep : ∀ k, ProbabilityTheory.iIndepFun (fun i ω ↦ P k ω i i) μ)
    (hA_mat : ∀ k, ∀ᵐ ω ∂μ, IsNonnegNoSelfLoopMatrix (A k ω))
    (hP_mat : ∀ k, ∀ᵐ ω ∂μ, IsDiagIndicatorMatrix (P k ω))
    (hA_mean : ∀ k i j, ∫ ω, A k ω i j ∂μ = Abar i j)
    (hP_mean : ∀ k i, ∫ ω, P k ω i i ∂μ = Pbar i i)
    (hPbar : IsDiagPosProbMatrix Pbar)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hAssump : IsLQUniqueEqAssump Q α (Abar * Pbar) (fun i ↦ (hQ_pos i).1) S Sbar)
    {τ : ℕ → ℝ} (hτ : IsLQStepSizeAssump τ)
    {θ_max : ℝ} (hθ : ∀ i, ‖θ i‖ ≤ θ_max)
    {s₀ : NetworkStrategy N n} (hs₀ : s₀ ∈ GameTheory.piLpStrategySet S) :
    ∃! sbar : NetworkStrategy N n, IsLQNashEquilibrium Q θ α (Abar * Pbar) S sbar ∧
      ∀ᵐ ω ∂μ, Tendsto
        (dynPopGradDyn Q θ α (fun m ↦ A m ω) (fun m ↦ P m ω) Pbar S
          (fun i ↦ (hAssump.1.1 i).1)
          (fun i ↦ (hAssump.1.1 i).2.2.isComplete)
          (fun i ↦ (hAssump.1.1 i).2.1) τ s₀)
        atTop (𝓝 sbar) := by
  have hAbar_diag : ∀ i, Abar i i = 0 := by
    intro i
    rw [← hA_mean 0 i i]
    have h0 : (fun ω ↦ A 0 ω i i) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hA_mat 0] with ω hω using hω.2 i
    rw [integral_congr_ae h0, integral_zero]
  have hAPbar_diag : ∀ i, (Abar * Pbar) i i = 0 := by
    intro i
    rw [mul_apply_of_diag_right Abar Pbar hPbar.2 i i, hAbar_diag i, zero_mul]
  obtain ⟨sbar, hsbar, hsbar_uniq⟩ :=
    existsUnique_isLQNashEquilibrium θ α hQ_pos hAPbar_diag hAssump
  refine ⟨sbar, ⟨hsbar, ?_⟩, fun s' ⟨hs', _⟩ ↦ hsbar_uniq s' hs'⟩
  have hAbar_mem : ∀ i j, Abar i j ∈ Set.Icc (0 : ℝ) 1 := by
    intro i j
    rw [← hA_mean 0 i j]
    have hint_A : Integrable (fun ω ↦ A 0 ω i j) μ :=
      Integrable.of_mem_Icc 0 1 (hA_meas 0).eval_matrix.aemeasurable
        (by filter_upwards [hA_mat 0] with ω hω using hω.1 i j)
    refine ⟨?_, ?_⟩
    · refine integral_nonneg_of_ae ?_
      filter_upwards [hA_mat 0] with ω hω using (hω.1 i j).1
    · have hle := integral_mono_ae hint_A (integrable_const (1 : ℝ))
        (by filter_upwards [hA_mat 0] with ω hω using (hω.1 i j).2)
      simpa using hle
  let hS := hAssump.1
  let hne := fun i ↦ (hS.1 i).1
  let hcomp := fun i ↦ (hS.1 i).2.2.isComplete
  let hconv := fun i ↦ (hS.1 i).2.1
  let ℱ := natSampleFiltration (fun m ω ↦ (A m ω, P m ω))
    (fun m ↦ (hA_meas m).prodMk (hP_meas m))
  let s : ℕ → Ω → NetworkStrategy N n := fun k ω ↦
    dynPopGradDyn Q θ α (fun m ↦ A m ω) (fun m ↦ P m ω) Pbar S hne hcomp hconv τ s₀ k
  let Atilde : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ := fun k ω ↦
    Matrix.of fun i j ↦ (1 / Pbar i i) * (P k ω i i * A k ω i j * P k ω j j)
  let w : ℕ → Ω → NetworkStrategy N n := fun k ω ↦ WithLp.toLp 2 fun i : Fin N ↦
    (α / (N : ℝ)) • ∑ j : Fin N, ((Abar * Pbar) i j - Atilde k ω i j) • s k ω j +
      ((1 / Pbar i i) * (P k ω i i - Pbar i i)) • ((Q i).toEuclideanLin (s k ω i) - θ i)
  have hsMax_nonneg : 0 ≤ strategyMaxNorm Sbar := hS.strategyMaxNorm_nonneg
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  have hθ_max_nonneg : 0 ≤ θ_max := (norm_nonneg (θ i₀)).trans (hθ i₀)
  let invSum : ℝ := ∑ r : Fin N, (Pbar r r)⁻¹
  have hinv_le : ∀ i : Fin N, (Pbar i i)⁻¹ ≤ invSum := fun i ↦
    Finset.single_le_sum (f := fun r : Fin N ↦ (Pbar r r)⁻¹)
      (fun r _ ↦ inv_nonneg.mpr (hPbar.pos r).le) (Finset.mem_univ i)
  have hinvSum_nonneg : 0 ≤ invSum := (inv_nonneg.mpr (hPbar.pos i₀).le).trans (hinv_le i₀)
  let qMax : ℝ := ∑ r : Fin N, ‖(Q r).toEuclideanLin.toContinuousLinearMap‖
  have hqMax_nonneg : 0 ≤ qMax := Finset.sum_nonneg fun r _ ↦ norm_nonneg _
  let C : ℝ := (N : ℝ) * (|α| * (1 + invSum) * strategyMaxNorm Sbar +
    invSum * (qMax * strategyMaxNorm Sbar + θ_max)) ^ 2
  refine ae_tendsto_of_perturbed_hilbertProjection_stepSize θ α hQ_pos hAPbar_diag hAssump hτ
    (ℱ := ℱ) (s := s) (w := w) hsbar
    (fun k ↦ measurable_dynPopGradDyn θ α Pbar hA_meas hP_meas hne hcomp hconv τ s₀ k)
    (fun k ω ↦
      dynPopGradDyn_mem Q θ α (fun m ↦ A m ω) (fun m ↦ P m ω) Pbar S hne hcomp hconv τ hs₀ k)
    (fun k ↦ by
      filter_upwards [hP_mat k] with ω hPk
      exact dynPopGradDyn_succ_eq_hilbertProjection_perturbed Q θ α
        (fun m ↦ A m ω) (fun m ↦ P m ω) Abar Pbar hPbar S hne hcomp hconv τ hs₀ k hPk)
    (C := C) (by positivity)
    (fun k ↦ by
      filter_upwards [hA_mat k, hP_mat k] with ω hAk hPk
      exact dynPop_perturbation_sq_le θ α hAk hPk hAbar_mem hPbar hS hθ
        (dynPopGradDyn_mem Q θ α (fun m ↦ A m ω) (fun m ↦ P m ω) Pbar S hne hcomp hconv τ hs₀ k))
    (fun k ↦ (dynPop_inner_condExp_zero θ α hQ_pos hA_meas hP_meas hAP_indep hA_indep_P
      hP_diag_indep hA_mat hP_mat hA_mean hP_mean hPbar hAssump hτ hθ hs₀ sbar hsbar k).1)
    (fun k ↦ (dynPop_inner_condExp_zero θ α hQ_pos hA_meas hP_meas hAP_indep hA_indep_P
      hP_diag_indep hA_mat hP_mat hA_mean hP_mean hPbar hAssump hτ hθ hs₀ sbar hsbar k).2)

/-! ### 4. Corollary 2: High-Probability $\varepsilon$-Nash Equilibrium Guarantee -/

private lemma iIndepFun_mul_of_indepFun {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Fin N → Ω → ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hY_indep : ProbabilityTheory.iIndepFun Y μ)
    (hXY_indep : ProbabilityTheory.IndepFun (fun ω j ↦ X j ω) (fun ω j ↦ Y j ω) μ) :
    ProbabilityTheory.iIndepFun (fun j ω ↦ X j ω * Y j ω) μ := by
  have hpi :
      Measure.pi (fun j : Fin N ↦ (μ.map (X j)).prod (μ.map (Y j))) =
        μ.map (fun ω j ↦ (X j ω, Y j ω)) := by
    refine Measure.pi_eq_generateFrom (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod)
      (fun j ↦ (μ.map (X j)).toFiniteSpanningSetsIn.prod (μ.map (Y j)).toFiniteSpanningSetsIn)
      fun s hs ↦ ?_
    choose A hA B hB hAB using hs
    have hpre :
        (fun ω j ↦ (X j ω, Y j ω)) ⁻¹' Set.univ.pi s =
          ((fun ω j ↦ X j ω) ⁻¹' Set.univ.pi A) ∩ ((fun ω j ↦ Y j ω) ⁻¹' Set.univ.pi B) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_inter_iff]
      refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨h1, h2⟩ j ↦ ?_⟩
      · have hj := h j
        rw [← hAB j] at hj
        exact hj.1
      · have hj := h j
        rw [← hAB j] at hj
        exact hj.2
      · rw [← hAB j]
        exact ⟨h1 j, h2 j⟩
    have hX_pi_meas : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi hA
    have hY_pi_meas : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi hB
    have hXY_meas : Measurable (fun ω j ↦ (X j ω, Y j ω)) :=
      measurable_pi_iff.mpr fun j ↦ (hX_meas j).prodMk (hY_meas j)
    rw [Measure.map_apply hXY_meas (MeasurableSet.univ_pi fun j ↦ (hAB j ▸ (hA j).prod (hB j))),
      hpre, hXY_indep.measure_inter_preimage_eq_mul _ _ hX_pi_meas hY_pi_meas,
      ← Measure.map_apply (measurable_pi_iff.mpr hX_meas) hX_pi_meas,
      ← Measure.map_apply (measurable_pi_iff.mpr hY_meas) hY_pi_meas,
      hX_indep.map_fun_eq_pi_map fun j ↦ (hX_meas j).aemeasurable,
      hY_indep.map_fun_eq_pi_map fun j ↦ (hY_meas j).aemeasurable,
      Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← hAB j, Measure.prod_prod]
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (f := fun j ω ↦ X j ω * Y j ω)
    (fun j ↦ ((hX_meas j).mul (hY_meas j)).aemeasurable)]
  have hXY_meas : Measurable (fun ω j ↦ (X j ω, Y j ω)) :=
    measurable_pi_iff.mpr fun j ↦ (hX_meas j).prodMk (hY_meas j)
  have hmul_meas : Measurable (fun p : Fin N → ℝ × ℝ ↦ fun j ↦ (p j).1 * (p j).2) :=
    measurable_pi_iff.mpr fun j ↦
      (measurable_fst.comp (measurable_pi_apply j)).mul
        (measurable_snd.comp (measurable_pi_apply j))
  have hcomp_eq : (fun ω j ↦ X j ω * Y j ω) =
      (fun p : Fin N → ℝ × ℝ ↦ fun j ↦ (p j).1 * (p j).2) ∘ (fun ω j ↦ (X j ω, Y j ω)) := rfl
  have hmul_pair : Measurable (fun q : ℝ × ℝ ↦ q.1 * q.2) :=
    measurable_fst.mul measurable_snd
  rw [hcomp_eq, ← Measure.map_map hmul_meas hXY_meas, ← hpi,
    Measure.pi_map_pi (f := fun _ (q : ℝ × ℝ) ↦ q.1 * q.2) fun _ ↦ hmul_pair.aemeasurable]
  congr 1
  ext j : 1
  have hj_ind : ProbabilityTheory.IndepFun (X j) (Y j) μ :=
    hXY_indep.comp (measurable_pi_apply j) (measurable_pi_apply j)
  rw [← hj_ind.map_prod_eq_prod_map_map (hX_meas j).aemeasurable (hY_meas j).aemeasurable,
    Measure.map_map hmul_pair ((hX_meas j).prodMk (hY_meas j))]
  rfl

/-- Corollary 2 (`\label{cor:epsilon_Nash_dynamic_pop}`): under Assumption 1 (for $\tilde{A} =
\bar{A}$), for any $k \ge 0$ and any $\delta > 0$, with probability at least $1 - \delta$ the
unique Nash equilibrium $\bar{s}$ of the LQ game $\mathcal{G}(Q, \theta, \alpha, \bar{A}\bar{P})$
played over the expected network $\bar{A}\bar{P}$ is an $\varepsilon_{N,\delta}$-Nash equilibrium
of the stage game $\mathcal{G}(Q, \theta, \alpha, A^k P^k)$. -/
theorem epsNash_dynPop_real_le {N n : ℕ} [NeZero N] [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hQ_pos : ∀ i, (Q i).PosDef)
    {A P : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ} {Abar Pbar : Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : ∀ k, Measurable (A k)) (hP_meas : ∀ k, Measurable (P k))
    (hA_indep_P : ∀ k, ProbabilityTheory.IndepFun (A k) (P k) μ)
    (hA_row_indep : ∀ k i, ProbabilityTheory.iIndepFun (fun j ω ↦ A k ω i j) μ)
    (hP_diag_indep : ∀ k, ProbabilityTheory.iIndepFun (fun i ω ↦ P k ω i i) μ)
    (hA_mat : ∀ k, ∀ᵐ ω ∂μ, IsNonnegNoSelfLoopMatrix (A k ω))
    (hP_mat : ∀ k, ∀ᵐ ω ∂μ, IsDiagIndicatorMatrix (P k ω))
    (hA_mean : ∀ k i j, ∫ ω, A k ω i j ∂μ = Abar i j)
    (hP_mean : ∀ k i, ∫ ω, P k ω i i ∂μ = Pbar i i)
    (hPbar : IsDiagPosProbMatrix Pbar)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hAssump : IsLQUniqueEqAssump Q α Abar (fun i ↦ (hQ_pos i).1) S Sbar)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃! sbar : NetworkStrategy N n, IsLQNashEquilibrium Q θ α (Abar * Pbar) S sbar ∧
      1 - δ ≤ μ.real {ω | IsLQEpsNashEquilibrium Q θ α (A k ω * P k ω) S
        (epsNashBound N n α (strategyMaxNorm Sbar) δ) sbar} := by
  have hAbar_diag : ∀ i, Abar i i = 0 := by
    intro i
    rw [← hA_mean 0 i i]
    have h0 : (fun ω ↦ A 0 ω i i) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hA_mat 0] with ω hω using hω.2 i
    rw [integral_congr_ae h0, integral_zero]
  have hAPbar_diag : ∀ i, (Abar * Pbar) i i = 0 := by
    intro i
    rw [mul_apply_of_diag_right Abar Pbar hPbar.2 i i, hAbar_diag i, zero_mul]
  have hAssumpAP := isLQUniqueEqAssump_mul_diag hPbar hAssump
  obtain ⟨sbar, hsbar, hsbar_uniq⟩ :=
    existsUnique_isLQNashEquilibrium θ α hQ_pos hAPbar_diag hAssumpAP
  refine ⟨sbar, ⟨hsbar, ?_⟩, fun s' ⟨hs', _⟩ ↦ hsbar_uniq s' hs'⟩
  let M : Ω → Matrix (Fin N) (Fin N) ℝ :=
    fun ω ↦ Matrix.of fun i j ↦ A k ω i j * P k ω j j
  have hM_meas : ∀ i j, Measurable (fun ω ↦ M ω i j) := by
    intro i j
    have hA_ij : Measurable (fun ω ↦ A k ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hA_meas k))
    have hP_jj : Measurable (fun ω ↦ P k ω j j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply j).comp (hP_meas k))
    exact hA_ij.mul hP_jj
  have hM_row_indep : ∀ i, ProbabilityTheory.iIndepFun (fun j ω ↦ M ω i j) μ := by
    intro i
    have hA_ij : ∀ j, Measurable (fun ω ↦ A k ω i j) :=
      fun j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hA_meas k))
    have hP_jj : ∀ j, Measurable (fun ω ↦ P k ω j j) :=
      fun j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply j).comp (hP_meas k))
    have hφ : Measurable (fun M : Matrix (Fin N) (Fin N) ℝ ↦ fun j ↦ M i j) :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
    have hψ : Measurable (fun M : Matrix (Fin N) (Fin N) ℝ ↦ fun j ↦ M j j) :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).comp (measurable_pi_apply j)
    have hXY : ProbabilityTheory.IndepFun
        (fun ω j ↦ A k ω i j) (fun ω j ↦ P k ω j j) μ :=
      (hA_indep_P k).comp hφ hψ
    exact iIndepFun_mul_of_indepFun hA_ij hP_jj (hA_row_indep k i) (hP_diag_indep k) hXY
  have hM_mat : ∀ᵐ ω ∂μ, IsNonnegNoSelfLoopMatrix (M ω) := by
    filter_upwards [hA_mat k, hP_mat k] with ω hAk hPk
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [M]
      rw [Matrix.of_apply]
      exact mul_mem_Icc (hAk.1 i j) (hPk.mem_Icc j j)
    · dsimp only [M]
      rw [Matrix.of_apply, hAk.2 i, zero_mul]
  have hM_mean : ∀ i j, ∫ ω, M ω i j ∂μ = (Abar * Pbar) i j := by
    intro i j
    have hA_ij : Measurable (fun ω ↦ A k ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hA_meas k))
    have hP_jj : Measurable (fun ω ↦ P k ω j j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply j).comp (hP_meas k))
    have hφ : Measurable (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    have hψ : Measurable (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M j j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply j)
    have hind : ProbabilityTheory.IndepFun (fun ω ↦ A k ω i j) (fun ω ↦ P k ω j j) μ :=
      (hA_indep_P k).comp hφ hψ
    dsimp only [M]
    simp_rw [Matrix.of_apply]
    rw [hind.integral_fun_mul_eq_mul_integral hA_ij.aestronglyMeasurable
      hP_jj.aestronglyMeasurable, hA_mean k i j, hP_mean k j,
      mul_apply_of_diag_right Abar Pbar hPbar.2 i j]
  have hbound := measureReal_epsNash_ge_of_entrywise_indep θ α hM_meas hM_row_indep hM_mat
    hM_mean hAssumpAP.1 hsbar hδ
  have hcongr :
      μ.real {ω | IsLQEpsNashEquilibrium Q θ α (M ω) S
          (epsNashBound N n α (strategyMaxNorm Sbar) δ) sbar} =
        μ.real {ω | IsLQEpsNashEquilibrium Q θ α (A k ω * P k ω) S
          (epsNashBound N n α (strategyMaxNorm Sbar) δ) sbar} := by
    refine measureReal_congr ?_
    filter_upwards [hP_mat k] with ω hPk
    have hMeq : M ω = A k ω * P k ω := by
      ext i j
      dsimp only [M]
      rw [Matrix.of_apply, mul_apply_of_diag_right (A k ω) (P k ω) hPk.2 i j]
    simp [hMeq]
  exact hbound.trans_eq hcongr

end Papers.arxiv_2309_07871
