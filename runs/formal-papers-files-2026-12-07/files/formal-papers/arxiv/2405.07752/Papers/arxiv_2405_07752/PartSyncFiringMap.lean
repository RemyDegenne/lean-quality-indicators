module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Fernandez, Matteo Tanzi,
   "Feedback-delay dependence of the stability of cluster periodic orbits in populations of
   degrade-and-fire oscillators with common activator", arXiv:2405.07752 (v1),
   https://arxiv.org/abs/2405.07752v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Papers.arxiv_2405_07752.PartSyncDefs

/-!
# Smooth Firing Maps and Trajectory Equivalence (Sections 4.4–4.5)

This module formalizes cyclic cluster rotations, smooth finite-dimensional firing maps
`firingStepMap` and their `K`-fold composition `returnPhi`, and exact equivalence with the
infinite-dimensional trajectory cluster return map on an open neighborhood of any `τ = 0`
partially synchronized fixed point for Sections 4.4–4.5 of Bastien Fernandez and Matteo Tanzi,
*Feedback-delay dependence of the stability of cluster periodic orbits in populations of
degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`), under standard Lean
axioms. The Jacobian bridge to `equidistJacobianM` is in `PartSyncFiringMapJac.lean`.

## Main declarations

* `Papers.arxiv_2405_07752.rotateDist`, `Papers.arxiv_2405_07752.rotateDistPow`: cyclic
  rotation of cluster distributions across firing steps.
* `Papers.arxiv_2405_07752.packClusterState`, `Papers.arxiv_2405_07752.unpackClusterY`,
  `Papers.arxiv_2405_07752.unpackClusterA`, `Papers.arxiv_2405_07752.firingStepMap`,
  `Papers.arxiv_2405_07752.clusterReturnPhi`, `Papers.arxiv_2405_07752.returnPhi`:
  smooth (`ContDiff ℝ ⊤`) finite-dimensional firing maps and composed cluster return map.
* `Papers.arxiv_2405_07752.firingStepMap_eq_traj_step`,
  `Papers.arxiv_2405_07752.returnPhi_eq_returnMapCluster`,
  `Papers.arxiv_2405_07752.eventually_returnPhi_eq_returnMapCluster`: exact trajectory
  equivalence of `firingStepMap` and `returnPhi` with `dfTrajX`/`dfTrajA` and
  `returnMapClusterY`/`returnMapClusterA`.

## Source correspondence

* Section 4.4 (`STABPARTSYNC`, lines 647–662): firing maps, smoothness, and finite-dimensional
  reduction near a `τ = 0` fixed point.
* Section 4.5 (`TWOCLUST`, lines 740–756): firing map `(FIRINGMAP)` for `K`-cluster orbits.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### 1. Cyclic Cluster Rotations -/

/-- Cyclic permutation `k ↦ (k + K - 1) mod K` on `Fin K` mapping new cluster indices to old
cluster indices after cluster `K - 1` fires and moves to index `0`. -/
def rotateFinEquiv {K : ℕ} (hK : 0 < K) : Fin K ≃ Fin K where
  toFun k := ⟨(k.1 + K - 1) % K, Nat.mod_lt _ hK⟩
  invFun j := ⟨(j.1 + 1) % K, Nat.mod_lt _ hK⟩
  left_inv k := Fin.ext <| by
    dsimp only
    rcases Nat.eq_zero_or_pos k.1 with h0 | hpos
    · rw [h0, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hK Nat.one_pos), Nat.sub_add_cancel hK,
        Nat.mod_self]
    · have heq : k.1 + K - 1 = (k.1 - 1) + K := by omega
      have hlt : k.1 - 1 < K := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hpos,
        Nat.mod_eq_of_lt k.isLt]
  right_inv j := Fin.ext <| by
    dsimp only
    by_cases hlast : j.1 + 1 < K
    · rw [Nat.mod_eq_of_lt hlast, show j.1 + 1 + K - 1 = j.1 + K by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have hj : j.1 + 1 = K := by omega
      rw [hj, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hK Nat.one_pos)]; omega

@[simp]
theorem rotateFinEquiv_apply_val {K : ℕ} (hK : 0 < K) (k : Fin K) :
    (rotateFinEquiv hK k).1 = (k.1 + K - 1) % K := by rfl

@[simp]
theorem rotateFinEquiv_symm_apply_val {K : ℕ} (hK : 0 < K) (j : Fin K) :
    ((rotateFinEquiv hK).symm j).1 = (j.1 + 1) % K := by rfl

/-- Cyclically rotated cluster distribution after cluster `K - 1` fires and moves to index `0`. -/
def rotateDist {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) : ClusterDist N K where
  sizes k := c.sizes (rotateFinEquiv hK k)
  pos _ := c.pos _
  sum_eq := (Equiv.sum_comp (rotateFinEquiv hK) c.sizes).trans c.sum_eq

@[simp]
theorem rotateDist_sizes {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (k : Fin K) :
    (rotateDist hK c).sizes k = c.sizes ⟨(k.1 + K - 1) % K, Nat.mod_lt _ hK⟩ := by rfl

/-- `m`-fold cyclic rotation of a cluster distribution `c`. -/
def rotateDistPow {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (m : ℕ) : ClusterDist N K :=
  (rotateDist hK)^[m] c

@[simp]
theorem rotateDistPow_zero {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) :
    rotateDistPow hK c 0 = c := by rfl

@[simp]
theorem rotateDistPow_succ {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (m : ℕ) :
    rotateDistPow hK c (m + 1) = rotateDist hK (rotateDistPow hK c m) :=
  Function.iterate_succ_apply' (rotateDist hK) m c

@[simp]
theorem rotateDistPow_sizes {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (m : ℕ) (k : Fin K) :
    (rotateDistPow hK c m).sizes k =
      c.sizes ⟨(k.1 + m * (K - 1)) % K, Nat.mod_lt _ hK⟩ := by
  induction m generalizing k with
  | zero => simp [Nat.mod_eq_of_lt k.isLt]
  | succ m ih =>
    rw [rotateDistPow_succ, rotateDist_sizes, ih]
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, show k.1 + K - 1 + m * (K - 1) = k.1 + (m + 1) * (K - 1) by
      rw [Nat.add_mul, one_mul]; omega]

@[simp]
theorem rotateDistPow_K {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) :
    rotateDistPow hK c K = c := by
  ext k; rw [rotateDistPow_sizes]
  congr 1; apply Fin.ext; dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]

@[simp]
theorem rotateDistPow_uniform {N K : ℕ} (hK : 0 < K) {c : ClusterDist N K}
    (hc : ∀ k, c.sizes k = 1) (m : ℕ) : rotateDistPow hK c m = c := by
  ext k; rw [rotateDistPow_sizes, hc, hc]

/-! ### 2. Smooth Explicit Firing Maps on `ℝ × (Fin K → ℝ)` -/

/-- Pack Poincaré-section cluster coordinates `(y, A)` (with `y_{K-1} = 0`) into a vector
`u : Fin K → ℝ` storing `y_k` for `k < K - 1` and `A` at index `K - 1`. -/
def packClusterState {K : ℕ} (_hK : 0 < K) (y : Fin K → ℝ) (A : ℝ) : Fin K → ℝ :=
  fun k ↦ if k.1 < K - 1 then y k else A

/-- Unpack cluster repressor coordinates `y : Fin K → ℝ` (with `y_{K-1} = 0`) from `u`. -/
def unpackClusterY {K : ℕ} (u : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ if k.1 < K - 1 then u k else 0

/-- Unpack the current activator coordinate `A = u_{K-1}` from `u : Fin K → ℝ`. -/
def unpackClusterA {K : ℕ} (hK : 0 < K) (u : Fin K → ℝ) : ℝ :=
  u ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩

@[simp]
theorem packClusterState_apply {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) (A : ℝ) (k : Fin K) :
    packClusterState hK y A k = if k.1 < K - 1 then y k else A := by rfl

@[simp]
theorem unpackClusterY_apply {K : ℕ} (u : Fin K → ℝ) (k : Fin K) :
    unpackClusterY u k = if k.1 < K - 1 then u k else 0 := by rfl

theorem unpackClusterY_last {K : ℕ} (hK : 0 < K) (u : Fin K → ℝ) :
    unpackClusterY u ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 := by simp

theorem unpackClusterA_def {K : ℕ} (hK : 0 < K) (u : Fin K → ℝ) :
    unpackClusterA hK u = u ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := by rfl

@[simp]
theorem unpackClusterA_packClusterState {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) (A : ℝ) :
    unpackClusterA hK (packClusterState hK y A) = A := by
  simp [unpackClusterA_def]

@[simp]
theorem unpackClusterY_packClusterState {K : ℕ} (hK : 0 < K) {y : Fin K → ℝ}
    (hy : y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0) (A : ℝ) :
    unpackClusterY (packClusterState hK y A) = y := by
  ext k; by_cases hk : k.1 < K - 1
  · simp [hk]
  · have hk_eq : k = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    simp [hk_eq, hy]

@[simp]
theorem packClusterState_unpack {K : ℕ} (hK : 0 < K) (u : Fin K → ℝ) :
    packClusterState hK (unpackClusterY u) (unpackClusterA hK u) = u := by
  ext k; by_cases hk : k.1 < K - 1
  · simp [hk]
  · have hk_eq : k = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    simp [hk_eq, unpackClusterA_def]

/-- Mean repressor concentration `(1/N) ∑_{k < K - 1} n_k u_k` on the section `y_{K-1} = 0`. -/
noncomputable def clusterPrefixMean {N K : ℕ} (_hK : 0 < K) (c : ClusterDist N K)
    (u : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, if k.1 < K - 1 then (c.sizes k : ℝ) * u k else 0) / (N : ℝ)

theorem clusterPrefixMean_def {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (u : Fin K → ℝ) :
    clusterPrefixMean hK c u =
      (∑ k : Fin K, if k.1 < K - 1 then (c.sizes k : ℝ) * u k else 0) / (N : ℝ) := by rfl

theorem meanConc_clusterExpand_unpackClusterY {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (u : Fin K → ℝ) :
    meanConc (clusterExpand c (unpackClusterY u)) = clusterPrefixMean hK c u := by
  rw [meanConc_clusterExpand, clusterPrefixMean_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.1 < K - 1 <;> simp [hk]

/-- Explicit closed-form backward affine activator evaluation `ϕ_{m - ·}^{-τ}(A)`. -/
noncomputable def bwdAffineEval (β m τ A : ℝ) : ℝ :=
  A * Real.exp (β * τ) - (m / β + 1 / β ^ 2) * (Real.exp (β * τ) - 1) + τ / β

theorem bwdAffineEval_def (β m τ A : ℝ) :
    bwdAffineEval β m τ A =
      A * Real.exp (β * τ) - (m / β + 1 / β ^ 2) * (Real.exp (β * τ) - 1) + τ / β := by rfl

@[simp]
theorem bwdAffineEval_zero_tau (β m A : ℝ) : bwdAffineEval β m 0 A = A := by
  simp [bwdAffineEval_def]

theorem bwdLinearProfile_neg_eq_bwdAffineEval {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {β : ℝ} (hβ : β ≠ 0) (τ : ℝ) (u : Fin K → ℝ) :
    bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hK u) (-τ) =
      bwdAffineEval β (clusterPrefixMean hK c u) τ (unpackClusterA hK u) := by
  rw [bwdLinearProfile_def, meanConc_clusterExpand_unpackClusterY hK c u, phiFlow_bwd_affine hβ,
    bwdAffineEval_def]

/-- Explicit closed-form forward affine activator evaluation `ϕ_{m - ·}^t(A)`. -/
noncomputable def fwdAffineEval (β m t A : ℝ) : ℝ :=
  A * Real.exp (-β * t) + (m / β + 1 / β ^ 2) * (1 - Real.exp (-β * t)) - t / β

theorem fwdAffineEval_def (β m t A : ℝ) :
    fwdAffineEval β m t A =
      A * Real.exp (-β * t) + (m / β + 1 / β ^ 2) * (1 - Real.exp (-β * t)) - t / β := by rfl

theorem phiFlow_affine_eq_fwdAffineEval {β : ℝ} (hβ : β ≠ 0) (m t A : ℝ) :
    phiFlow β (fun s ↦ m - s) t A = fwdAffineEval β m t A :=
  phiFlow_affine hβ m t A

/-- Time elapsed during one firing step: `u_{K-2}` if `2 ≤ K`, or `R + ν Abwd` if `K = 1`. -/
noncomputable def firingStepTime {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (R β ν τ : ℝ) (u : Fin K → ℝ) : ℝ :=
  if h2 : 2 ≤ K then u ⟨K - 2, by omega⟩
  else R + ν * bwdAffineEval β (clusterPrefixMean hK c u) τ (unpackClusterA hK u)

theorem firingStepTime_of_two_le {N K : ℕ} (hK : 0 < K) (h2 : 2 ≤ K) (c : ClusterDist N K)
    (R β ν τ : ℝ) (u : Fin K → ℝ) :
    firingStepTime hK c R β ν τ u = u ⟨K - 2, by omega⟩ := by
  simp [firingStepTime, h2]

theorem firingStepTime_of_one {N K : ℕ} (hK : 0 < K) (h1 : K = 1) (c : ClusterDist N K)
    (R β ν τ : ℝ) (u : Fin K → ℝ) :
    firingStepTime hK c R β ν τ u =
      R + ν * bwdAffineEval β (clusterPrefixMean hK c u) τ (unpackClusterA hK u) := by
  simp [firingStepTime, h1]

/-- Smooth explicit single-firing map advancing the packed state `u : Fin K → ℝ` from the
firing of cluster `K - 1` to the next firing event (Sections 4.4–4.5). -/
noncomputable def firingStepMap {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (R β ν τ : ℝ) (u : Fin K → ℝ) : Fin K → ℝ :=
  let m₀ := clusterPrefixMean hK c u
  let Abwd := bwdAffineEval β m₀ τ (unpackClusterA hK u)
  let rVal := R + ν * Abwd
  let mFwd := m₀ + (c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) / (N : ℝ) * rVal
  if h2 : 2 ≤ K then
    let Δt := u ⟨K - 2, by omega⟩
    fun r ↦
      if r.1 = 0 then rVal - Δt
      else if hr : r.1 < K - 1 then u ⟨r.1 - 1, by omega⟩ - Δt
      else fwdAffineEval β mFwd Δt (unpackClusterA hK u)
  else
    fun _ ↦ fwdAffineEval β mFwd rVal (unpackClusterA hK u)

/-- Unfolded evaluation lemma for `firingStepMap` (used instead of cross-file unfolding). -/
theorem firingStepMap_apply {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (R β ν τ : ℝ) (u : Fin K → ℝ) (r : Fin K) :
    firingStepMap hK c R β ν τ u r =
      let m₀ := clusterPrefixMean hK c u
      let Abwd := bwdAffineEval β m₀ τ (unpackClusterA hK u)
      let rVal := R + ν * Abwd
      let mFwd := m₀ + (c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) / (N : ℝ) * rVal
      if h2 : 2 ≤ K then
        let Δt := u ⟨K - 2, by omega⟩
        if r.1 = 0 then rVal - Δt
        else if _hr : r.1 < K - 1 then u ⟨r.1 - 1, by omega⟩ - Δt
        else fwdAffineEval β mFwd Δt (unpackClusterA hK u)
      else
        fwdAffineEval β mFwd rVal (unpackClusterA hK u) := by
  by_cases h2 : 2 ≤ K <;> simp only [firingStepMap, h2, ↓reduceDIte]

theorem firingStepMap_one_eq_syncReturnMap {N : ℕ} (c : ClusterDist N 1)
    {R β ν τ : ℝ} (hβ : β ≠ 0) (u : Fin 1 → ℝ) :
    firingStepMap Nat.one_pos c R β ν τ u ⟨0, Nat.one_pos⟩ =
      syncReturnMap R β ν τ (u ⟨0, Nat.one_pos⟩) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c.N_pos Nat.one_pos).ne'
  have hsz : c.sizes ⟨0, Nat.one_pos⟩ = N := by simpa using c.sum_eq
  have hm0 : clusterPrefixMean Nat.one_pos c u = 0 := by simp [clusterPrefixMean_def]
  have hrVal : R + ν * bwdAffineEval β 0 τ (u ⟨0, Nat.one_pos⟩) =
      syncR R β ν τ + syncNu β ν τ * u ⟨0, Nat.one_pos⟩ := by
    rw [bwdAffineEval_def, syncR_def, syncNu_def]; field_simp [hβ]; ring
  dsimp only [firingStepMap]
  simp only [Nat.not_ofNat_le_one, ↓reduceDIte, unpackClusterA_def, Nat.sub_self, hm0, hsz,
    div_self hN, one_mul, zero_add, hrVal, fwdAffineEval_def, syncReturnMap_def]
  field_simp [hβ]; ring

private theorem contDiff_snd_apply {K : ℕ} (k : Fin K) :
    ContDiff ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦ p.2 k) :=
  contDiff_pi.mp contDiff_snd k

private theorem contDiff_clusterPrefixMean {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) :
    ContDiff ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦ clusterPrefixMean hK c p.2) := by
  unfold clusterPrefixMean
  refine (ContDiff.sum fun k _ ↦ ?_).div_const _
  by_cases hk : k.1 < K - 1
  · simp only [hk, ↓reduceIte]; exact contDiff_const.mul (contDiff_snd_apply k)
  · simp only [hk, ↓reduceIte]; exact contDiff_const

private theorem contDiff_bwdAffineEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) {m τ A : E → ℝ} (hm : ContDiff ℝ ⊤ m) (hτ : ContDiff ℝ ⊤ τ) (hA : ContDiff ℝ ⊤ A) :
    ContDiff ℝ ⊤ (fun x ↦ bwdAffineEval β (m x) (τ x) (A x)) := by
  unfold bwdAffineEval
  have hexp : ContDiff ℝ ⊤ (fun x ↦ Real.exp (β * τ x)) :=
    Real.contDiff_exp.comp (contDiff_const.mul hτ)
  exact ((hA.mul hexp).sub (((hm.div_const β).add contDiff_const).mul
    (hexp.sub contDiff_const))).add (hτ.div_const β)

private theorem contDiff_fwdAffineEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) {m t A : E → ℝ} (hm : ContDiff ℝ ⊤ m) (ht : ContDiff ℝ ⊤ t) (hA : ContDiff ℝ ⊤ A) :
    ContDiff ℝ ⊤ (fun x ↦ fwdAffineEval β (m x) (t x) (A x)) := by
  unfold fwdAffineEval
  have hexp : ContDiff ℝ ⊤ (fun x ↦ Real.exp (-β * t x)) :=
    Real.contDiff_exp.comp (contDiff_const.mul ht)
  exact ((hA.mul hexp).add (((hm.div_const β).add contDiff_const).mul
    (contDiff_const.sub hexp))).sub (ht.div_const β)

/-- `firingStepMap` is `C^∞` jointly in `(τ, u) : ℝ × (Fin K → ℝ)`. -/
theorem contDiff_firingStepMap {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (R β ν : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦ firingStepMap hK c R β ν p.1 p.2) := by
  have hm0 := contDiff_clusterPrefixMean hK c
  have hA : ContDiff ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦ unpackClusterA hK p.2) :=
    contDiff_snd_apply (⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : Fin K)
  have hAbwd := contDiff_bwdAffineEval β hm0 contDiff_fst hA
  have hrVal : ContDiff ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦
      R + ν * bwdAffineEval β (clusterPrefixMean hK c p.2) p.1 (unpackClusterA hK p.2)) :=
    contDiff_const.add (contDiff_const.mul hAbwd)
  have hmFwd : ContDiff ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦
      clusterPrefixMean hK c p.2 +
        (c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) / (N : ℝ) *
          (R + ν * bwdAffineEval β (clusterPrefixMean hK c p.2) p.1 (unpackClusterA hK p.2))) :=
    hm0.add (contDiff_const.mul hrVal)
  refine contDiff_pi.mpr fun r ↦ ?_
  by_cases h2 : 2 ≤ K
  · simp only [firingStepMap, h2, ↓reduceDIte]
    have hΔt : ContDiff ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦ p.2 ⟨K - 2, by omega⟩) :=
      contDiff_snd_apply (⟨K - 2, by omega⟩ : Fin K)
    by_cases hr0 : r.1 = 0
    · simp only [hr0, ↓reduceIte]; exact hrVal.sub hΔt
    · by_cases hrl : r.1 < K - 1
      · simp only [hr0, hrl, ↓reduceIte, ↓reduceDIte]
        exact (contDiff_snd_apply (⟨r.1 - 1, by omega⟩ : Fin K)).sub hΔt
      · simp only [hr0, hrl, ↓reduceIte, ↓reduceDIte]
        exact contDiff_fwdAffineEval β hmFwd hΔt hA
  · simp only [firingStepMap, h2, ↓reduceDIte]
    exact contDiff_fwdAffineEval β hmFwd hrVal hA

/-- `m`-step composition of firing maps following the cyclically rotated cluster distributions. -/
noncomputable def clusterReturnPhi {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (R β ν : ℝ) :
    ℕ → ℝ × (Fin K → ℝ) → (Fin K → ℝ)
  | 0, p => p.2
  | m + 1, p =>
      firingStepMap hK (rotateDistPow hK c m) R β ν p.1 (clusterReturnPhi hK c R β ν m p)

@[simp]
theorem clusterReturnPhi_zero {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (R β ν : ℝ)
    (p : ℝ × (Fin K → ℝ)) : clusterReturnPhi hK c R β ν 0 p = p.2 := by rfl

@[simp]
theorem clusterReturnPhi_succ {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (R β ν : ℝ)
    (m : ℕ) (p : ℝ × (Fin K → ℝ)) :
    clusterReturnPhi hK c R β ν (m + 1) p =
      firingStepMap hK (rotateDistPow hK c m) R β ν p.1 (clusterReturnPhi hK c R β ν m p) := by
  rfl

/-- `clusterReturnPhi ... m` is `C^∞` jointly in `(τ, u) : ℝ × (Fin K → ℝ)` for every `m : ℕ`. -/
theorem contDiff_clusterReturnPhi {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (R β ν : ℝ) (m : ℕ) :
    ContDiff ℝ ⊤ (clusterReturnPhi hK c R β ν m) := by
  induction m with
  | zero => exact contDiff_snd
  | succ m ih =>
    have hstep := contDiff_firingStepMap hK (rotateDistPow hK c m) R β ν
    have hpair : ContDiff ℝ ⊤
        (fun p : ℝ × (Fin K → ℝ) ↦ (p.1, clusterReturnPhi hK c R β ν m p)) :=
      contDiff_fst.prodMk ih
    have hcomp := hstep.fun_comp hpair
    rw [show clusterReturnPhi hK c R β ν (m + 1) =
        fun p : ℝ × (Fin K → ℝ) ↦
          firingStepMap hK (rotateDistPow hK c m) R β ν p.1 (clusterReturnPhi hK c R β ν m p)
        from funext (clusterReturnPhi_succ hK c R β ν m)]
    exact hcomp

/-- Full-period smooth cluster return map `Φ(τ, u) = clusterReturnPhi ... K (τ, u)`. -/
noncomputable def returnPhi {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (R β ν τ : ℝ) (u : Fin K → ℝ) : Fin K → ℝ :=
  clusterReturnPhi hK c R β ν K (τ, u)

theorem returnPhi_def {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (R β ν τ : ℝ) (u : Fin K → ℝ) :
    returnPhi hK c R β ν τ u = clusterReturnPhi hK c R β ν K (τ, u) := by rfl

theorem contDiff_returnPhi {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (R β ν : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦ returnPhi hK c R β ν p.1 p.2) :=
  contDiff_clusterReturnPhi hK c R β ν K

theorem clusterReturnPhi_uniform_eq_iterate {N K : ℕ} (hK : 0 < K) {c : ClusterDist N K}
    (hc : ∀ k, c.sizes k = 1) (R β ν τ : ℝ) (m : ℕ) (u : Fin K → ℝ) :
    clusterReturnPhi hK c R β ν m (τ, u) = (firingStepMap hK c R β ν τ)^[m] u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [clusterReturnPhi_succ, rotateDistPow_uniform hK hc m, ih, Function.iterate_succ_apply']

theorem returnPhi_uniform_eq_iterate {N K : ℕ} (hK : 0 < K) {c : ClusterDist N K}
    (hc : ∀ k, c.sizes k = 1) (R β ν τ : ℝ) (u : Fin K → ℝ) :
    returnPhi hK c R β ν τ u = (firingStepMap hK c R β ν τ)^[K] u :=
  clusterReturnPhi_uniform_eq_iterate hK hc R β ν τ K u

/-! ### 3. Permutation Equivariance and Exact Trajectory Equivalence -/

private theorem meanConc_comp_perm {N : ℕ} (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    meanConc (v ∘ σ) = meanConc v := by
  rw [meanConc_def, meanConc_def, Function.comp_def, Equiv.sum_comp σ v]

private theorem dfTraj_comp_perm {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s)
    (σ : Equiv.Perm (Fin N)) :
    (∀ t, 0 ≤ t → dfTrajX R β ν τ (x₀ ∘ σ) A_init t = (dfTrajX R β ν τ x₀ A_init t) ∘ σ) ∧
      (∀ s, -τ ≤ s → dfTrajA R β ν τ (x₀ ∘ σ) A_init s = dfTrajA R β ν τ x₀ A_init s) := by
  have htr := isDFTrajectory_dfTraj (β := β) hN hR hν hτ hx₀ hA_init
  have htr' : IsDFTrajectory R β ν τ (x₀ ∘ σ) A_init
      (fun t ↦ (dfTrajX R β ν τ x₀ A_init t) ∘ σ) (dfTrajA R β ν τ x₀ A_init) :=
    { init_x := by ext i; exact congrFun htr.init_x (σ i)
      init_A := htr.init_A
      x_nonneg := fun t ht i ↦ htr.x_nonneg t ht (σ i)
      A_nonneg := htr.A_nonneg
      x_before_first := fun i t ht hle ↦ htr.x_before_first (σ i) t ht hle
      x_between_firings := fun i k t hgt hle ↦ htr.x_between_firings (σ i) k t hgt hle
      mean_integrable := fun t ht ↦ by
        simpa only [meanConc_comp_perm] using htr.mean_integrable t ht
      evol_A := fun t ht ↦ by
        simpa only [meanConc_comp_perm] using htr.evol_A t ht }
  obtain ⟨hx, hA⟩ := htr'.eq_dfTraj hN hR hν hτ
  exact ⟨fun t ht ↦ (hx t ht).symm, fun s hs ↦ (hA s hs).symm⟩

/-- Cyclic oscillator shift `i ↦ (i + n_{K-1}) mod N` aligning old cluster blocks of `c` with
the rotated cluster blocks of `rotateDist hK c`. -/
def permRotate {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) : Equiv.Perm (Fin N) :=
  let s := c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  have hN : 0 < N := c.N_pos hK
  have hs : s ≤ N := c.sizes_le_N _
  { toFun := fun i ↦ ⟨(i.1 + s) % N, Nat.mod_lt _ hN⟩
    invFun := fun j ↦ ⟨(j.1 + (N - s)) % N, Nat.mod_lt _ hN⟩
    left_inv := fun i ↦ Fin.ext <| by
      dsimp only
      rw [Nat.mod_add_mod, show i.1 + s + (N - s) = i.1 + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    right_inv := fun j ↦ Fin.ext <| by
      dsimp only
      rw [Nat.mod_add_mod, show j.1 + (N - s) + s = j.1 + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }

private def permRotatePow {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) :
    ℕ → Equiv.Perm (Fin N)
  | 0 => Equiv.refl (Fin N)
  | m + 1 => (permRotatePow hK c m).trans (permRotate hK (rotateDistPow hK c m))

private theorem clusterPrefix_rotateDist {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {m : ℕ} (hm : m < K) :
    clusterPrefix (rotateDist hK c) (m + 1) =
      c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ + clusterPrefix c m := by
  induction m with
  | zero =>
    rw [clusterPrefix_succ _ hK, clusterPrefix_zero, zero_add, clusterPrefix_zero, add_zero,
      rotateDist_sizes]
    congr 1; apply Fin.ext; dsimp only
    rw [zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hK Nat.one_pos)]
  | succ m ih =>
    rw [clusterPrefix_succ _ hm, ih (by omega), clusterPrefix_succ c (by omega),
      rotateDist_sizes, add_assoc]
    congr 3; apply Fin.ext; dsimp only
    rw [show m + 1 + K - 1 = m + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem clusterAssign_permRotate {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (i : Fin N) :
    clusterAssign (rotateDist hK c) (permRotate hK c i) =
      (rotateFinEquiv hK).symm (clusterAssign c i) := by
  set s := c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  have hpreLast : clusterPrefix c (K - 1) + s = N := by
    have h := clusterPrefix_succ c (Nat.sub_lt hK Nat.one_pos)
    rw [Nat.sub_add_cancel hK, clusterPrefix_K] at h; exact h.symm
  have hs_spec := clusterAssign_spec c i
  rw [clusterAssign_eq_iff]
  by_cases hlast : (clusterAssign c i).1 < K - 1
  · have hhi : i.1 < clusterPrefix c (K - 1) :=
      hs_spec.2.trans_le (clusterPrefix_mono c (by omega))
    have hval : (permRotate hK c i).1 = i.1 + s := by
      change (i.1 + s) % N = i.1 + s; exact Nat.mod_eq_of_lt (by omega)
    have hsymm : ((rotateFinEquiv hK).symm (clusterAssign c i)).1 = (clusterAssign c i).1 + 1 := by
      rw [rotateFinEquiv_symm_apply_val, Nat.mod_eq_of_lt (by omega)]
    rw [hsymm, hval, clusterPrefix_rotateDist hK c (by omega),
      clusterPrefix_rotateDist hK c (by omega)]
    omega
  · have hkeq : (clusterAssign c i).1 = K - 1 := by omega
    have hlo : clusterPrefix c (K - 1) ≤ i.1 := by simpa [hkeq] using hs_spec.1
    have hval : (permRotate hK c i).1 = i.1 - clusterPrefix c (K - 1) := by
      change (i.1 + s) % N = i.1 - clusterPrefix c (K - 1)
      have hsub : i.1 + s = (i.1 - clusterPrefix c (K - 1)) + N := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hsymm : ((rotateFinEquiv hK).symm (clusterAssign c i)).1 = 0 := by
      rw [rotateFinEquiv_symm_apply_val, hkeq, Nat.sub_add_cancel hK, Nat.mod_self]
    rw [hsymm, hval, clusterPrefix_zero, zero_add, clusterPrefix_rotateDist hK c hK,
      clusterPrefix_zero, add_zero]
    exact ⟨Nat.zero_le _, by omega⟩

/-- Single firing-step trajectory bridge: evolving `(dfTrajX, dfTrajA)` from `(clusterExpand c y,
bwdLinearProfile β (clusterExpand c y) A)` over time `Δt = firingStepTime hK c R β ν τ u` agrees
with `firingStepMap hK c R β ν τ u` up to the cyclic oscillator shift `permRotate hK c`. -/
theorem firingStepMap_eq_traj_step {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {R β ν τ : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    {u : Fin K → ℝ}
    (hanti : StrictAnti (unpackClusterY u))
    (hA_nn : ∀ s ∈ Icc (-τ) 0,
      0 ≤ bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hK u) s)
    (hmax : unpackClusterY u ⟨0, hK⟩ <
      R + ν * bwdAffineEval β (clusterPrefixMean hK c u) τ (unpackClusterA hK u))
    (hτ_le : τ ≤ firingStepTime hK c R β ν τ u) :
    let y := unpackClusterY u
    let A := unpackClusterA hK u
    let x₀ := clusterExpand c y
    let A_init := bwdLinearProfile β x₀ A
    let Δt := firingStepTime hK c R β ν τ u
    let u' := firingStepMap hK c R β ν τ u
    let c' := rotateDist hK c
    0 < Δt ∧
      dfTrajX R β ν τ x₀ A_init Δt =
        (fun i ↦ clusterExpand c' (unpackClusterY u') (permRotate hK c i)) ∧
      (∀ s ∈ Icc (-τ) 0,
        dfTrajA R β ν τ x₀ A_init (Δt + s) =
          bwdLinearProfile β (clusterExpand c' (unpackClusterY u')) (unpackClusterA hK u') s) := by
  intro y A x₀ A_init Δt u' c'
  have hN : 0 < N := c.N_pos hK
  have hy_nn : ∀ k : Fin K, 0 ≤ y k := fun k ↦ by
    have := hanti.antitone (show k ≤ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from by
      change k.1 ≤ K - 1; omega)
    simpa [y] using this
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν hτ (x₀ := x₀)
    (clusterExpand_nonneg (c := c) hy_nn) hA_nn
  set m₀ := clusterPrefixMean hK c u
  set Abwd := bwdAffineEval β m₀ τ A
  set rVal := R + ν * Abwd
  set mFwd := m₀ + (c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) / (N : ℝ) * rVal
  have hAbwd_eq : A_init (-τ) = Abwd := bwdLinearProfile_neg_eq_bwdAffineEval hK c hβ.ne' τ u
  have hAbwd_nn : 0 ≤ Abwd := hAbwd_eq ▸ hA_nn (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩
  have hrVal_pos : 0 < rVal := by dsimp [rVal]; linarith [mul_nonneg hν hAbwd_nn]
  have hΔt_pos : 0 < Δt := by
    dsimp [Δt]; by_cases h2 : 2 ≤ K
    · rw [firingStepTime_of_two_le hK h2]
      have hlt : y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ < y ⟨K - 2, by omega⟩ :=
        hanti (show (⟨K - 2, by omega⟩ : Fin K) < ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ by
          change K - 2 < K - 1; omega)
      have hk2 : K - 2 < K - 1 := by omega
      simpa [y, hk2] using hlt
    · rw [firingStepTime_of_one hK (by omega)]; exact hrVal_pos
  have hΔt_le_rVal : Δt ≤ rVal := by
    dsimp [Δt]; by_cases h2 : 2 ≤ K
    · rw [firingStepTime_of_two_le hK h2]
      have hle : y ⟨K - 2, by omega⟩ ≤ y ⟨0, hK⟩ :=
        hanti.antitone (show (⟨0, hK⟩ : Fin K) ≤ ⟨K - 2, by omega⟩ from Nat.zero_le _)
      have hk2 : K - 2 < K - 1 := by omega
      simp only [y, unpackClusterY_apply, hk2, ↓reduceIte] at hle
      exact hle.trans hmax.le
    · rw [firingStepTime_of_one hK (by omega)]
  have hx_seg : ∀ t, 0 < t → t ≤ Δt → ∀ i : Fin N,
      dfTrajX R β ν τ x₀ A_init t i =
        if (clusterAssign c i).1 < K - 1 then y (clusterAssign c i) - t else rVal - t := by
    intro t ht0 htΔ i
    by_cases hk : (clusterAssign c i).1 < K - 1
    · have h2 : 2 ≤ K := by omega
      have hΔ_le_yk : Δt ≤ y (clusterAssign c i) := by
        dsimp [Δt]; rw [firingStepTime_of_two_le hK h2]
        have hle := hanti.antitone (show clusterAssign c i ≤ ⟨K - 2, by omega⟩ from by
          change (clusterAssign c i).1 ≤ K - 2; omega)
        have hk2 : K - 2 < K - 1 := by omega
        simpa [y, hk2] using hle
      simp only [hk, ↓reduceIte]
      have hxb := htraj.x_before_first i t ht0.le
        (by dsimp only [x₀]; rw [clusterExpand_apply]; exact htΔ.trans hΔ_le_yk)
      dsimp only [x₀, A_init, y, A] at hxb ⊢
      rwa [clusterExpand_apply] at hxb
    · simp only [hk, ↓reduceIte]
      have hxi0 : x₀ i = 0 := by
        have hkeq : clusterAssign c i = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ :=
          Fin.ext (by dsimp; omega)
        dsimp only [x₀]; rw [clusterExpand_apply, hkeq]; exact unpackClusterY_last hK u
      have hF0 : firingSeq R ν τ (x₀ i) (dfTrajA R β ν τ x₀ A_init) 0 = 0 := by
        rw [firingSeq_zero, hxi0]
      have hF1 : firingSeq R ν τ (x₀ i) (dfTrajA R β ν τ x₀ A_init) 1 = rVal := by
        rw [firingSeq_succ, hF0, zero_add, zero_sub,
          htraj.init_A (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩]
        exact congrArg (R + ν * ·) hAbwd_eq
      have hxb := htraj.x_between_firings i 0 t (hF0 ▸ ht0) (hF1 ▸ htΔ.trans hΔt_le_rVal)
      rwa [hF1] at hxb
  have hmean_seg : ∀ t, 0 < t → t ≤ Δt →
      meanConc (dfTrajX R β ν τ x₀ A_init t) = mFwd - t := by
    intro t ht0 htΔ
    let z : Fin K → ℝ := fun k ↦ if k.1 < K - 1 then y k - t else rVal - t
    have hxe : dfTrajX R β ν τ x₀ A_init t = clusterExpand c z :=
      funext fun i ↦ (hx_seg t ht0 htΔ i).trans (clusterExpand_apply c z i).symm
    rw [hxe, meanConc_clusterExpand]
    have hsplit : ∑ k : Fin K, (c.sizes k : ℝ) * z k =
        (∑ k : Fin K, if k.1 < K - 1 then (c.sizes k : ℝ) * u k else 0) +
          (c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) * rVal -
          (∑ k : Fin K, (c.sizes k : ℝ)) * t := by
      have h1 : ∀ k : Fin K, (c.sizes k : ℝ) * z k =
          ((if k.1 < K - 1 then (c.sizes k : ℝ) * u k else 0) +
            if k = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ then (c.sizes k : ℝ) * rVal else 0) -
            (c.sizes k : ℝ) * t := fun k ↦ by
        by_cases hk : k.1 < K - 1
        · have hne : k ≠ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [z, y, hk, hne]; ring
        · have heq : k = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
          simp [z, heq]; ring
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    have hsumN : (∑ k : Fin K, (c.sizes k : ℝ)) = (N : ℝ) := by exact_mod_cast c.sum_eq
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [hsplit, hsumN]; dsimp [mFwd, m₀, clusterPrefixMean]; field_simp [hN0]
  have hA_seg : ∀ t, 0 ≤ t → t ≤ Δt →
      dfTrajA R β ν τ x₀ A_init t = phiFlow β (fun s ↦ mFwd - s) t A := by
    intro t ht0 htΔ
    rw [htraj.evol_A t ht0, htraj.init_A 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩, bwdLinearProfile_zero,
      phiFlow_def, phiFlow_def]
    congr 2; refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ (s : ℝ) ∂volume, s ≠ 0 :=
      ae_iff.mpr (by simp only [ne_eq, Decidable.not_not]; exact measure_singleton _)
    filter_upwards [hae] with s hs hsu
    rw [uIoc_of_le ht0] at hsu
    rw [hmean_seg s (lt_of_le_of_ne hsu.1.le (Ne.symm hs)) (hsu.2.trans htΔ)]
  have hx_Δt : dfTrajX R β ν τ x₀ A_init Δt =
      (fun i ↦ clusterExpand c' (unpackClusterY u') (permRotate hK c i)) := by
    ext i; rw [hx_seg Δt hΔt_pos le_rfl i, clusterExpand_apply, clusterAssign_permRotate]
    by_cases h2 : 2 ≤ K
    · have hΔ_eq : Δt = u ⟨K - 2, by omega⟩ := firingStepTime_of_two_le hK h2 c R β ν τ u
      by_cases hk : (clusterAssign c i).1 < K - 1
      · have hsymm : ((rotateFinEquiv hK).symm (clusterAssign c i)).1 =
            (clusterAssign c i).1 + 1 := by
          rw [rotateFinEquiv_symm_apply_val, Nat.mod_eq_of_lt (by omega)]
        by_cases hk2 : (clusterAssign c i).1 < K - 2
        · have hlt' : ((rotateFinEquiv hK).symm (clusterAssign c i)).1 < K - 1 := by omega
          have hne0 : ((rotateFinEquiv hK).symm (clusterAssign c i)).1 ≠ 0 := by omega
          simp only [hk, ↓reduceIte, unpackClusterY_apply, hlt', u', firingStepMap, h2, ↓reduceDIte,
            hne0, hΔ_eq, y]
          congr 2; apply Fin.ext; dsimp only; omega
        · have hkeq : clusterAssign c i = ⟨K - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          have hnotlt : ¬ ((rotateFinEquiv hK).symm (clusterAssign c i)).1 < K - 1 := by omega
          simp only [hk, ↓reduceIte, unpackClusterY_apply, hnotlt, y, hΔ_eq]
          rw [hkeq, sub_self]
      · have hkeq : (clusterAssign c i).1 = K - 1 := by omega
        have hsymm : ((rotateFinEquiv hK).symm (clusterAssign c i)).1 = 0 := by
          rw [rotateFinEquiv_symm_apply_val, hkeq, Nat.sub_add_cancel hK, Nat.mod_self]
        have hlt0 : (0 : ℕ) < K - 1 := by omega
        simp only [hk, ↓reduceIte, unpackClusterY_apply, u', firingStepMap, h2, ↓reduceDIte,
          hsymm, hlt0, hΔ_eq, rVal, Abwd, m₀, A]
    · have hK1 : K = 1 := by omega
      have hΔ_eq : Δt = rVal := firingStepTime_of_one hK hK1 c R β ν τ u
      have hnot1 : ¬ (clusterAssign c i).1 < K - 1 := by omega
      have hnot2 : ¬ ((rotateFinEquiv hK).symm (clusterAssign c i)).1 < K - 1 := by omega
      simp only [hnot1, ↓reduceIte, unpackClusterY_apply, hnot2, hΔ_eq, sub_self]
  have hA_Δt : dfTrajA R β ν τ x₀ A_init Δt = unpackClusterA hK u' := by
    rw [hA_seg Δt hΔt_pos.le le_rfl, phiFlow_affine_eq_fwdAffineEval hβ.ne']
    by_cases h2 : 2 ≤ K
    · have hΔ_eq : Δt = u ⟨K - 2, by omega⟩ := firingStepTime_of_two_le hK h2 c R β ν τ u
      have hne0 : K - 1 ≠ 0 := by omega
      simp [unpackClusterA_def, u', firingStepMap, h2, hne0, hΔ_eq, mFwd, rVal, Abwd, m₀, A]
    · have hK1 : K = 1 := by omega
      have hΔ_eq : Δt = rVal := firingStepTime_of_one hK hK1 c R β ν τ u
      simp [unpackClusterA_def, u', firingStepMap, h2, hΔ_eq, mFwd, rVal, Abwd, m₀, A]
  refine ⟨hΔt_pos, hx_Δt, fun s hs ↦ ?_⟩
  rw [hA_seg (Δt + s) (by linarith [hs.1, hτ_le]) (by linarith [hs.2])]
  have hc : Continuous (fun w ↦ Real.exp (β * w) * (mFwd - w)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.sub continuous_id)
  rw [phiFlow_add A (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hm_end : meanConc (clusterExpand c' (unpackClusterY u')) = mFwd - Δt := by
    have := hmean_seg Δt hΔt_pos le_rfl
    rw [hx_Δt] at this
    simpa [Function.comp_def] using (meanConc_comp_perm
      (clusterExpand c' (unpackClusterY u')) (permRotate hK c)).symm.trans this
  rw [bwdLinearProfile_def, hm_end, ← hA_seg Δt hΔt_pos.le le_rfl, hA_Δt]
  congr 1; ext w; ring

private theorem permRotatePow_K {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) :
    permRotatePow hK c K = Equiv.refl (Fin N) := by
  have hval : ∀ m (i : Fin N),
      (permRotatePow hK c m i).1 = (i.1 + ∑ j ∈ Finset.range m,
        (rotateDistPow hK c j).sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩) % N := by
    intro m; induction m with
    | zero => intro i; simp [permRotatePow, Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      intro i
      change ((permRotatePow hK c m i).1 + (rotateDistPow hK c m).sizes ⟨K - 1, _⟩) % N = _
      rw [ih i, Nat.mod_add_mod, Finset.sum_range_succ, Nat.add_assoc]
  have hsum : ∑ j ∈ Finset.range K,
      (rotateDistPow hK c j).sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = N := by
    have hbij : ∑ j : Fin K,
        (rotateDistPow hK c j.1).sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = N := by
      let e : Fin K ≃ Fin K :=
        { toFun := fun j ↦ ⟨K - 1 - j.1, by omega⟩
          invFun := fun k ↦ ⟨K - 1 - k.1, by omega⟩
          left_inv := fun j ↦ Fin.ext (by dsimp; omega)
          right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        ((Equiv.sum_comp e c.sizes).trans c.sum_eq)
      rw [rotateDistPow_sizes]
      congr 1; apply Fin.ext; dsimp only [e]
      have h1 : j.1 * (K - 1) + j.1 = j.1 * K := by
        calc j.1 * (K - 1) + j.1 = j.1 * (K - 1 + 1) := by ring
          _ = j.1 * K := by rw [Nat.sub_add_cancel hK]
      have h2 : K - 1 + j.1 * (K - 1) = (K - 1 - j.1) + j.1 * K := by omega
      rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rfl
    rw [← Fin.sum_univ_eq_sum_range]; exact hbij
  ext i; rw [hval K i, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]; rfl

private theorem sum_firingStepTime_eq_returnTime {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {R β ν τ : ℝ} (hβ : β ≠ 0) (u : Fin K → ℝ) :
    (∑ j ∈ Finset.range K,
      firingStepTime hK (rotateDistPow hK c j) R β ν τ (clusterReturnPhi hK c R β ν j (τ, u))) =
      returnTime R ν τ
        (bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hK u)) := by
  rw [returnTime_def, bwdLinearProfile_neg_eq_bwdAffineEval hK c hβ τ u]
  set rVal := R + ν * bwdAffineEval β (clusterPrefixMean hK c u) τ (unpackClusterA hK u)
  by_cases h2 : 2 ≤ K
  · have hind : ∀ m : ℕ, 1 ≤ m → (hmK : m ≤ K - 1) →
        clusterReturnPhi hK c R β ν m (τ, u) ⟨m - 1, by omega⟩ +
          (∑ j ∈ Finset.range m,
            firingStepTime hK (rotateDistPow hK c j) R β ν τ
              (clusterReturnPhi hK c R β ν j (τ, u))) = rVal := by
      intro m; induction m with
      | zero => intro hm1; omega
      | succ m ih =>
        intro hm1 hmK
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp [firingStepTime_of_two_le hK h2, firingStepMap, h2, rVal]
        · have hprev := ih hmpos (by omega)
          have hstep : clusterReturnPhi hK c R β ν (m + 1) (τ, u) ⟨m, by omega⟩ =
              clusterReturnPhi hK c R β ν m (τ, u) ⟨m - 1, by omega⟩ -
                firingStepTime hK (rotateDistPow hK c m) R β ν τ
                  (clusterReturnPhi hK c R β ν m (τ, u)) := by
            rw [clusterReturnPhi_succ, firingStepTime_of_two_le hK h2]
            have hne0 : m ≠ 0 := hmpos.ne'
            have hlt : m < K - 1 := by omega
            simp [firingStepMap, h2, hne0, hlt]
          have hsub : (⟨m + 1 - 1, by omega⟩ : Fin K) = ⟨m, by omega⟩ := Fin.ext rfl
          rw [Finset.sum_range_succ, hsub, hstep]; linarith
    have hlast := hind (K - 1) (by omega) le_rfl
    have hrange : Finset.range K = Finset.range ((K - 1) + 1) := by congr 1; omega
    have hidx : (⟨K - 1 - 1, by omega⟩ : Fin K) = ⟨K - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hlast
    rw [hrange, Finset.sum_range_succ, firingStepTime_of_two_le hK h2]
    linarith
  · have hK1 : K = 1 := by omega
    subst hK1
    simp [firingStepTime_of_one Nat.one_pos rfl, rVal]

/-- Full-period trajectory equivalence: when all `K` firing steps stay strictly ordered with
positive inter-firing gaps `≥ τ`, `returnPhi` agrees identically with `(returnMapClusterY,
returnMapClusterA)` on `bwdLinearProfile`. -/
theorem returnPhi_eq_returnMapCluster {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {R β ν τ : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    {u : Fin K → ℝ}
    (hvalid : ∀ m < K,
      let u_m := clusterReturnPhi hK c R β ν m (τ, u)
      let c_m := rotateDistPow hK c m
      StrictAnti (unpackClusterY u_m) ∧
      (∀ s ∈ Icc (-τ) 0,
        0 ≤ bwdLinearProfile β (clusterExpand c_m (unpackClusterY u_m)) (unpackClusterA hK u_m) s) ∧
      unpackClusterY u_m ⟨0, hK⟩ <
        R + ν * bwdAffineEval β (clusterPrefixMean hK c_m u_m) τ (unpackClusterA hK u_m) ∧
      τ ≤ firingStepTime hK c_m R β ν τ u_m) :
    let y := unpackClusterY u
    let A_init := bwdLinearProfile β (clusterExpand c y) (unpackClusterA hK u)
    let u' := returnPhi hK c R β ν τ u
    unpackClusterY u' = returnMapClusterY c R β ν τ y A_init ∧
      (∀ s ∈ Icc (-τ) 0,
        returnMapClusterA c R β ν τ y A_init s =
          bwdLinearProfile β (clusterExpand c (unpackClusterY u')) (unpackClusterA hK u') s) := by
  intro y A_init u'
  have hN := c.N_pos hK
  have hy_nn : ∀ k, 0 ≤ y k := fun k ↦ by
    have := (hvalid 0 hK).1.antitone (show k ≤ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from by
      change k.1 ≤ K - 1; omega)
    simpa [y] using this
  have hA0_nn : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s := (hvalid 0 hK).2.1
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν hτ (x₀ := clusterExpand c y)
    (clusterExpand_nonneg (c := c) hy_nn) hA0_nn
  let T : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m,
    firingStepTime hK (rotateDistPow hK c j) R β ν τ (clusterReturnPhi hK c R β ν j (τ, u))
  have hind : ∀ m ≤ K,
      0 ≤ T m ∧
      dfTrajX R β ν τ (clusterExpand c y) A_init (T m) =
        (fun i ↦ clusterExpand (rotateDistPow hK c m)
          (unpackClusterY (clusterReturnPhi hK c R β ν m (τ, u))) (permRotatePow hK c m i)) ∧
      (∀ s ∈ Icc (-τ) 0,
        dfTrajA R β ν τ (clusterExpand c y) A_init (T m + s) =
          bwdLinearProfile β
            (clusterExpand (rotateDistPow hK c m)
              (unpackClusterY (clusterReturnPhi hK c R β ν m (τ, u))))
            (unpackClusterA hK (clusterReturnPhi hK c R β ν m (τ, u))) s) := by
    intro m hm; induction m with
    | zero =>
      refine ⟨by simp [T], ?_, fun s hs ↦ ?_⟩
      · ext i; simp [T, permRotatePow, y, dfTrajX_of_nonpos]
      · simp only [T, Finset.range_zero, Finset.sum_empty, zero_add]
        exact htraj.init_A s hs
    | succ m ih =>
      obtain ⟨hTm_nn, ihX, ihA⟩ := ih (by omega)
      obtain ⟨hm_anti, hm_Ann, hm_max, hm_τ⟩ := hvalid m (by omega)
      set u_m := clusterReturnPhi hK c R β ν m (τ, u)
      set c_m := rotateDistPow hK c m
      set y_m := unpackClusterY u_m
      set Δt_m := firingStepTime hK c_m R β ν τ u_m
      have hstep := firingStepMap_eq_traj_step hK c_m hR hβ hν hτ hm_anti hm_Ann hm_max hm_τ
      have hym_nn : ∀ k, 0 ≤ y_m k := fun k ↦ by
        have := hm_anti.antitone (show k ≤ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from by
          change k.1 ≤ K - 1; omega)
        simpa [y_m] using this
      have hsh := htraj.shift hR hν hτ hTm_nn
      obtain ⟨hshX, hshA⟩ := hsh.eq_dfTraj hN hR hν hτ
      have hcong := dfTraj_congr_on_Icc (β := β) hN hR hν hτ
        (x₀ := fun i ↦ clusterExpand c_m y_m (permRotatePow hK c m i))
        (A₁ := fun s ↦ dfTrajA R β ν τ (clusterExpand c y) A_init (s + T m))
        (A₂ := fun s ↦ bwdLinearProfile β (clusterExpand c_m y_m) (unpackClusterA hK u_m) s)
        (fun i ↦ clusterExpand_nonneg (c := c_m) hym_nn _)
        (fun s hs ↦ by rw [add_comm, ihA s hs]; exact hm_Ann s hs)
        (fun s hs ↦ by rw [add_comm, ihA s hs])
      obtain ⟨hpermX, hpermA⟩ := dfTraj_comp_perm (β := β) hN hR hν hτ
        (clusterExpand_nonneg (c := c_m) hym_nn) hm_Ann (permRotatePow hK c m)
      rw [Function.comp_def] at hpermX hpermA
      have hT_succ : T (m + 1) = Δt_m + T m := by
        dsimp [T, Δt_m, c_m, u_m]; rw [Finset.sum_range_succ, add_comm]
      refine ⟨by rw [hT_succ]; linarith [hstep.1, hTm_nn], ?_, fun s hs ↦ ?_⟩
      · rw [hT_succ]
        have h1 := hshX Δt_m hstep.1.le
        rw [ihX] at h1
        rw [h1, hcong.1 Δt_m hstep.1.le, hpermX Δt_m hstep.1.le]
        ext i; change dfTrajX R β ν τ (clusterExpand c_m y_m) _ Δt_m (permRotatePow hK c m i) = _
        rw [hstep.2.1]; dsimp only
        rw [← rotateDistPow_succ, clusterReturnPhi_succ]; rfl
      · rw [hT_succ, add_comm Δt_m (T m), add_assoc, add_comm (T m), add_comm Δt_m s]
        have h1 := hshA (s + Δt_m) (by linarith [hs.1, hstep.1])
        rw [ihX] at h1
        rw [h1, hcong.2 (s + Δt_m) (by linarith [hs.1, hstep.1]),
          hpermA (s + Δt_m) (by linarith [hs.1, hstep.1]), add_comm s Δt_m,
          rotateDistPow_succ, clusterReturnPhi_succ]
        exact hstep.2.2 s hs
  obtain ⟨_, hXK, hAK⟩ := hind K le_rfl
  have hTK : T K = returnTime R ν τ A_init := sum_firingStepTime_eq_returnTime hK c hβ.ne' u
  have hσK : permRotatePow hK c K = Equiv.refl (Fin N) := permRotatePow_K hK c
  rw [hTK, rotateDistPow_K] at hXK hAK
  rw [hσK] at hXK
  refine ⟨funext fun k ↦ ?_, fun s hs ↦ ?_⟩
  · rw [returnMapClusterY_apply, returnMapTrajX_def, hXK]
    exact (clusterExpand_clusterRep c (unpackClusterY u') k).symm
  · rw [returnMapClusterA_apply]; exact hAK s hs

private theorem bwdThreshold_le_mul {N : ℕ} {β τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    bwdThreshold β τ x₀ ≤ τ * (meanConc x₀ + τ) := by
  rw [bwdThreshold_def]
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-β * u) * (meanConc x₀ + u)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add continuous_id)
  have hm := meanConc_nonneg hx₀
  calc ∫ s in (0 : ℝ)..τ, Real.exp (-β * s) * (meanConc x₀ + s)
      ≤ ∫ _ in (0 : ℝ)..τ, (meanConc x₀ + τ) :=
        intervalIntegral.integral_mono_on hτ (hcont.intervalIntegrable 0 τ)
          intervalIntegrable_const fun u hu ↦
            (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hu.1])) (by linarith [hu.2])
              (by linarith [hu.1]) zero_le_one).trans_eq (one_mul _)
    _ = τ * (meanConc x₀ + τ) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- At `τ = 0`, every intermediate firing state along a partially synchronized fixed point is
strictly ordered with strictly positive activator and strictly sub-return maximum coordinate,
and `returnPhi` fixes `packClusterState hK yFP (AFP 0)`. -/
theorem isPartSyncFixedPoint_zero_step_props {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    {yFP : Fin K → ℝ} {AFP : ℝ → ℝ} (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP) :
    let uFP := packClusterState hK yFP (AFP 0)
    (∀ m < K,
      let u_m := clusterReturnPhi hK c R β ν m (0, uFP)
      let c_m := rotateDistPow hK c m
      StrictAnti (unpackClusterY u_m) ∧
      0 < unpackClusterA hK u_m ∧
      unpackClusterY u_m ⟨0, hK⟩ < R + ν * unpackClusterA hK u_m ∧
      0 < firingStepTime hK c_m R β ν 0 u_m) ∧
    returnPhi hK c R β ν 0 uFP = uFP := by
  intro uFP
  have hN := c.N_pos hK
  have hνβ : ν < β := condOrder_lt_beta hR hβ hcond
  have h0mem : (0 : ℝ) ∈ Icc (-(0 : ℝ)) 0 := ⟨neg_zero.le, le_rfl⟩
  have hA0_pos : 0 < AFP 0 := hFP.A_pos hR hβ hν hνβ le_rfl hR 0 h0mem
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le le_rfl
    (x₀ := clusterExpand c yFP) (clusterExpand_nonneg (c := c) hFP.y_nonneg) hFP.A_nonneg_init
  have hLipNN : Real.toNNReal (β * aMax R β ν) =
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR hνβ).le⟩ :=
    Real.toNNReal_of_nonneg (mul_nonneg hβ.le (aMax_pos hR hνβ).le)
  have hord := firingMap_order_preserved hN hR hν hνβ hcond le_rfl htraj
    (clusterExpand_mem_Icc hFP.y_mem_box) hFP.A_mem_box (hLipNN ▸ hFP.A_lip)
    (by rw [clusterExpand_last hK hN, hFP.last_zero])
    (by rw [maxConc_clusterExpand hK, hFP.maxConc_eq]; simpa [returnTime_def] using
      hFP.max_lt_returnTime)
  have hA_const : ∀ k : Fin K, dfTrajA R β ν 0 (clusterExpand c yFP) AFP (yFP k) = AFP 0 := by
    intro k
    have hk := hord.2.1 (clusterRep c k)
    have hfix : dfTrajX R β ν 0 (clusterExpand c yFP) AFP (R + ν * AFP (-0)) (clusterRep c k) =
        yFP k := by
      have := congrFun hFP.fixed_y k
      simpa [returnMapClusterY_apply, returnMapTrajX_def, returnTime_def] using this
    rw [hfix, clusterExpand_clusterRep, sub_zero, neg_zero] at hk
    have : ν * (dfTrajA R β ν 0 (clusterExpand c yFP) AFP (yFP k) - AFP 0) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hν.ne')
  set rVal0 := R + ν * AFP 0
  have hrVal0_gt : yFP ⟨0, hK⟩ < rVal0 := by
    simpa [returnTime_def, neg_zero] using hFP.max_lt_returnTime
  have hstep_all : ∀ m < K,
      let u_m := clusterReturnPhi hK c R β ν m (0, uFP)
      let c_m := rotateDistPow hK c m
      let Tm := yFP ⟨K - 1 - m, by omega⟩
      StrictAnti (unpackClusterY u_m) ∧
      unpackClusterA hK u_m = AFP 0 ∧
      unpackClusterY u_m ⟨0, hK⟩ < rVal0 ∧
      (∀ k : Fin K, (hk : k.1 < K - 1 - m) →
        unpackClusterY u_m ⟨m + k.1, by omega⟩ = yFP k - Tm) ∧
      (∀ s ∈ Icc (-(0 : ℝ)) 0,
        dfTrajA R β ν 0 (clusterExpand c yFP) AFP (Tm + s) =
          bwdLinearProfile β (clusterExpand c_m (unpackClusterY u_m)) (unpackClusterA hK u_m) s) ∧
      (∃ σ : Equiv.Perm (Fin N),
        dfTrajX R β ν 0 (clusterExpand c yFP) AFP Tm =
          fun i ↦ clusterExpand c_m (unpackClusterY u_m) (σ i)) := by
    intro m hm; induction m with
    | zero =>
      have hyu : unpackClusterY uFP = yFP := unpackClusterY_packClusterState hK hFP.last_zero _
      have hAu : unpackClusterA hK uFP = AFP 0 := unpackClusterA_packClusterState hK yFP _
      have hT0 : yFP ⟨K - 1 - 0, by omega⟩ = 0 := by simpa using hFP.last_zero
      refine ⟨by simpa [hyu] using hFP.strictAnti, hAu, ?_, fun k hk ↦ ?_, fun s hs ↦ ?_,
        ⟨Equiv.refl _, ?_⟩⟩
      · rw [clusterReturnPhi_zero, hyu]; exact hrVal0_gt
      · have hidx : (⟨0 + k.1, by omega⟩ : Fin K) = k := Fin.ext (by dsimp; omega)
        rw [clusterReturnPhi_zero, hyu, hidx, hT0, sub_zero]
      · obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
        rw [clusterReturnPhi_zero, rotateDistPow_zero, hT0, add_zero, htraj.init_A 0 h0mem,
          bwdLinearProfile_zero, hAu]
      · ext i
        rw [clusterReturnPhi_zero, rotateDistPow_zero, hT0,
          dfTrajX_of_nonpos _ _ _ _ _ _ le_rfl, hyu]; rfl
    | succ m ih =>
      obtain ⟨hm_anti, hm_A, hm_max, hm_rem, hm_Aeq, σ, hm_Xeq⟩ := ih (by omega)
      have h2 : 2 ≤ K := by omega
      set u_m := clusterReturnPhi hK c R β ν m (0, uFP)
      set c_m := rotateDistPow hK c m
      set Tm := yFP ⟨K - 1 - m, by omega⟩
      set Tm1 := yFP ⟨K - 1 - (m + 1), by omega⟩
      have hΔ_eq : firingStepTime hK c_m R β ν 0 u_m = Tm1 - Tm := by
        rw [firingStepTime_of_two_le hK h2]
        have hrem := hm_rem ⟨K - 1 - (m + 1), by omega⟩ (by dsimp; omega)
        have hidx : (⟨m + (K - 1 - (m + 1)), by omega⟩ : Fin K) = ⟨K - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, unpackClusterY_apply] at hrem
        simpa [show K - 2 < K - 1 by omega] using hrem
      have hΔ_pos : 0 < Tm1 - Tm := sub_pos.mpr (hFP.strictAnti
        (by change K - 1 - (m + 1) < K - 1 - m; omega))
      have hstep := firingStepMap_eq_traj_step hK c_m hR hβ hν.le le_rfl hm_anti
        (fun s hs ↦ by
          obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
          simp [hm_A, hA0_pos.le])
        (by simpa [hm_A] using hm_max) (by rw [hΔ_eq]; exact hΔ_pos.le)
      have hTm_nn : 0 ≤ Tm := hFP.y_nonneg _
      have hsh := htraj.shift hR hν.le le_rfl hTm_nn
      obtain ⟨hshX, hshA⟩ := hsh.eq_dfTraj hN hR hν.le le_rfl
      have hym_nn : ∀ k, 0 ≤ unpackClusterY u_m k := fun k ↦ by
        have := hm_anti.antitone (show k ≤ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from by
          change k.1 ≤ K - 1; omega)
        simpa using this
      have hcong := dfTraj_congr_on_Icc (β := β) hN hR hν.le le_rfl
        (x₀ := fun i ↦ clusterExpand c_m (unpackClusterY u_m) (σ i))
        (A₁ := fun s ↦ dfTrajA R β ν 0 (clusterExpand c yFP) AFP (s + Tm))
        (A₂ := fun s ↦ bwdLinearProfile β (clusterExpand c_m (unpackClusterY u_m))
          (unpackClusterA hK u_m) s)
        (fun i ↦ clusterExpand_nonneg (c := c_m) hym_nn _)
        (fun s hs ↦ by
          obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
          rw [add_comm, hm_Aeq 0 h0mem, bwdLinearProfile_zero, hm_A]; exact hA0_pos.le)
        (fun s hs ↦ by rw [add_comm, hm_Aeq s hs])
      obtain ⟨hpermX, hpermA⟩ := dfTraj_comp_perm (β := β) hN hR hν.le le_rfl
        (A_init := bwdLinearProfile β (clusterExpand c_m (unpackClusterY u_m))
          (unpackClusterA hK u_m))
        (clusterExpand_nonneg (c := c_m) hym_nn)
        (fun s hs ↦ by
          obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
          rw [bwdLinearProfile_zero, hm_A]; exact hA0_pos.le) σ
      rw [Function.comp_def] at hpermX hpermA
      have hA_next : unpackClusterA hK (clusterReturnPhi hK c R β ν (m + 1) (0, uFP)) = AFP 0 := by
        have h1 := hshA (Tm1 - Tm) (by linarith [hΔ_pos])
        rw [hm_Xeq, show Tm1 - Tm + Tm = Tm1 by ring] at h1
        have h2' := h1.trans ((hcong.2 (Tm1 - Tm) (by linarith [hΔ_pos])).trans
          (hpermA (Tm1 - Tm) (by linarith [hΔ_pos])))
        rw [← hΔ_eq] at h2'
        have hs0 := hstep.2.2 0 h0mem
        rw [add_zero, bwdLinearProfile_zero] at hs0
        rw [clusterReturnPhi_succ, ← hs0, ← h2']
        exact hA_const ⟨K - 1 - (m + 1), by omega⟩
      have hX_next : dfTrajX R β ν 0 (clusterExpand c yFP) AFP Tm1 =
          fun i ↦ clusterExpand (rotateDistPow hK c (m + 1))
            (unpackClusterY (clusterReturnPhi hK c R β ν (m + 1) (0, uFP)))
            (permRotate hK c_m (σ i)) := by
        have h1 := hshX (Tm1 - Tm) hΔ_pos.le
        rw [hm_Xeq, show Tm1 - Tm + Tm = Tm1 by ring] at h1
        rw [h1, hcong.1 (Tm1 - Tm) hΔ_pos.le, hpermX (Tm1 - Tm) hΔ_pos.le, ← hΔ_eq]
        ext i; change dfTrajX R β ν 0 (clusterExpand c_m (unpackClusterY u_m)) _ _ (σ i) = _
        rw [hstep.2.1]; dsimp only
        rw [← rotateDistPow_succ, clusterReturnPhi_succ]
      have hanti_next : StrictAnti
          (unpackClusterY (clusterReturnPhi hK c R β ν (m + 1) (0, uFP))) := by
        intro a b hab
        have hval : ∀ k : Fin K,
            unpackClusterY (clusterReturnPhi hK c R β ν (m + 1) (0, uFP)) k =
              if k.1 = 0 then rVal0 - u_m ⟨K - 2, by omega⟩
              else if hk : k.1 < K - 1 then
                unpackClusterY u_m ⟨k.1 - 1, by omega⟩ - u_m ⟨K - 2, by omega⟩
              else 0 := fun k ↦ by
          by_cases hk0 : k.1 = 0
          · have hlt0 : (0 : ℕ) < K - 1 := by omega
            have hm_A' :
                unpackClusterA hK (clusterReturnPhi hK c R β ν m (0, uFP)) = AFP 0 := hm_A
            dsimp only [u_m, rVal0]
            simp only [clusterReturnPhi_succ, unpackClusterY_apply, hk0, hlt0, ↓reduceIte,
              firingStepMap_apply, h2, ↓reduceDIte, bwdAffineEval_zero_tau, hm_A']
          · by_cases hkl : k.1 < K - 1
            · have hk1 : k.1 - 1 < K - 1 := by omega
              dsimp only [u_m]
              simp only [clusterReturnPhi_succ, unpackClusterY_apply, hkl, ↓reduceIte,
                firingStepMap_apply, h2, ↓reduceDIte, hk0, hk1]
            · simp [hkl, hk0]
        rw [hval a, hval b]
        by_cases ha0 : a.1 = 0
        · have hb0 : b.1 ≠ 0 := by omega
          simp only [ha0, ↓reduceIte, hb0]
          by_cases hbl : b.1 < K - 1
          · simp only [hbl, ↓reduceDIte]
            have hle : unpackClusterY u_m ⟨b.1 - 1, by omega⟩ ≤ unpackClusterY u_m ⟨0, hK⟩ :=
              hm_anti.antitone (Nat.zero_le _)
            linarith [hm_max]
          · simp only [hbl, ↓reduceDIte]
            have hle : u_m ⟨K - 2, by omega⟩ ≤ unpackClusterY u_m ⟨0, hK⟩ := by
              have := hm_anti.antitone
                (show (⟨0, hK⟩ : Fin K) ≤ ⟨K - 2, by omega⟩ from Nat.zero_le _)
              simpa [show K - 2 < K - 1 by omega] using this
            linarith [hm_max]
        · have hb0 : b.1 ≠ 0 := by omega
          have hal : a.1 < K - 1 := by omega
          simp only [ha0, hb0, hal, ↓reduceIte, ↓reduceDIte]
          by_cases hbl : b.1 < K - 1
          · simp only [hbl, ↓reduceDIte]
            have := hm_anti (show (⟨a.1 - 1, by omega⟩ : Fin K) < ⟨b.1 - 1, by omega⟩ by
              change a.1 - 1 < b.1 - 1; omega)
            linarith
          · simp only [hbl, ↓reduceDIte]
            have := hm_anti (show (⟨a.1 - 1, by omega⟩ : Fin K) < ⟨K - 2, by omega⟩ by
              change a.1 - 1 < K - 2; omega)
            have ha1 : a.1 - 1 < K - 1 := by omega
            have hk2 : K - 2 < K - 1 := by omega
            simp only [unpackClusterY_apply, ha1, hk2, ↓reduceIte] at this
            simp only [unpackClusterY_apply, ha1, ↓reduceIte]
            linarith
      refine ⟨hanti_next, hA_next, ?_, fun k hk ↦ ?_, fun s hs ↦ ?_,
        ⟨σ.trans (permRotate hK c_m), hX_next⟩⟩
      · have hlt0 : (0 : ℕ) < K - 1 := by omega
        have hm_A' : unpackClusterA hK (clusterReturnPhi hK c R β ν m (0, uFP)) = AFP 0 := hm_A
        have hΔ_eq' : clusterReturnPhi hK c R β ν m (0, uFP) ⟨K - 2, by omega⟩ = Tm1 - Tm := by
          change u_m ⟨K - 2, by omega⟩ = Tm1 - Tm
          rw [← firingStepTime_of_two_le hK h2 c_m R β ν 0 u_m, hΔ_eq]
        simp only [clusterReturnPhi_succ, unpackClusterY_apply, hlt0, ↓reduceIte,
          firingStepMap_apply, h2, ↓reduceDIte, bwdAffineEval_zero_tau, hm_A', hΔ_eq']
        dsimp [rVal0]; linarith
      · have hlt : m + 1 + k.1 < K - 1 := by omega
        have hne0 : m + 1 + k.1 ≠ 0 := by omega
        have hΔ_eq' : clusterReturnPhi hK c R β ν m (0, uFP) ⟨K - 2, by omega⟩ = Tm1 - Tm := by
          change u_m ⟨K - 2, by omega⟩ = Tm1 - Tm
          rw [← firingStepTime_of_two_le hK h2 c_m R β ν 0 u_m, hΔ_eq]
        simp only [clusterReturnPhi_succ, unpackClusterY_apply, hlt, ↓reduceIte,
          firingStepMap_apply, h2, ↓reduceDIte, hne0, hΔ_eq']
        have hrem := hm_rem k (by omega)
        have hlt' : m + k.1 < K - 1 := by omega
        have hidx : (⟨m + 1 + k.1 - 1, by omega⟩ : Fin K) = ⟨m + k.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; simp only [unpackClusterY_apply, hlt', ↓reduceIte] at hrem
        change clusterReturnPhi hK c R β ν m (0, uFP) ⟨m + k.1, _⟩ = yFP k - Tm at hrem
        linarith
      · obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
        rw [add_zero, bwdLinearProfile_zero, hA_next]; exact hA_const ⟨K - 1 - (m + 1), by omega⟩
  have hprops : ∀ m < K,
      let u_m := clusterReturnPhi hK c R β ν m (0, uFP)
      let c_m := rotateDistPow hK c m
      StrictAnti (unpackClusterY u_m) ∧
      0 < unpackClusterA hK u_m ∧
      unpackClusterY u_m ⟨0, hK⟩ < R + ν * unpackClusterA hK u_m ∧
      0 < firingStepTime hK c_m R β ν 0 u_m := fun m hm ↦ by
    obtain ⟨hanti, hA, hmax, _, _, _⟩ := hstep_all m hm
    refine ⟨hanti, hA.symm ▸ hA0_pos, hA.symm ▸ hmax, ?_⟩
    by_cases h2 : 2 ≤ K
    · rw [firingStepTime_of_two_le hK h2]
      have hlt := hanti (show (⟨K - 2, by omega⟩ : Fin K) < ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ by
        change K - 2 < K - 1; omega)
      simpa [show K - 2 < K - 1 by omega] using hlt
    · rw [firingStepTime_of_one hK (by omega), bwdAffineEval_zero_tau, hA]
      linarith [mul_pos hν hA0_pos]
  refine ⟨hprops, ?_⟩
  have hret := returnPhi_eq_returnMapCluster hK c hR hβ hν.le le_rfl (u := uFP) fun m hm ↦ by
    obtain ⟨hanti, hA, hmax, hΔ⟩ := hprops m hm
    exact ⟨hanti, fun s hs ↦ by
      obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
      rw [bwdLinearProfile_zero]; exact hA.le, by simpa using hmax, hΔ.le⟩
  have hyu : unpackClusterY uFP = yFP := unpackClusterY_packClusterState hK hFP.last_zero _
  have hcong := returnMapCluster_congr_A hK R β ν 0 hR hν.le le_rfl c
    (y₀ := unpackClusterY uFP)
    (A₁ := bwdLinearProfile β (clusterExpand c (unpackClusterY uFP)) (unpackClusterA hK uFP))
    (A₂ := AFP)
    (fun k ↦ by rw [hyu]; exact hFP.y_nonneg k)
    (fun s hs ↦ by
      obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
      rw [bwdLinearProfile_zero, unpackClusterA_packClusterState]; exact hA0_pos.le)
    (fun s hs ↦ by
      obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
      rw [bwdLinearProfile_zero, unpackClusterA_packClusterState])
  have hy_eq : unpackClusterY (returnPhi hK c R β ν 0 uFP) = yFP := by
    rw [hret.1, hcong.1, hyu, hFP.fixed_y]
  have hA_eq : unpackClusterA hK (returnPhi hK c R β ν 0 uFP) = AFP 0 := by
    have h0 := hret.2 0 h0mem
    rw [bwdLinearProfile_zero, hcong.2 0 h0mem, hyu, hFP.fixed_A 0 h0mem] at h0
    exact h0.symm
  rw [← packClusterState_unpack hK (returnPhi hK c R β ν 0 uFP), hy_eq, hA_eq]

/-- Open-neighborhood finite-dimensional reduction: in a neighborhood of `(0, uFP)` (for any
`τ = 0` partially synchronized fixed point `hFP`), `returnPhi` coincides with the
infinite-dimensional cluster return map `(returnMapClusterY, returnMapClusterA)` on
`bwdLinearProfile` for all `τ ≥ 0`. -/
theorem eventually_returnPhi_eq_returnMapCluster {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    {yFP : Fin K → ℝ} {AFP : ℝ → ℝ} (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP) :
    let uFP := packClusterState hK yFP (AFP 0)
    ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP),
      0 ≤ p.1 →
        unpackClusterY (returnPhi hK c R β ν p.1 p.2) =
          returnMapClusterY c R β ν p.1 (unpackClusterY p.2)
            (bwdLinearProfile β (clusterExpand c (unpackClusterY p.2)) (unpackClusterA hK p.2)) ∧
        (∀ s ∈ Icc (-p.1) 0,
          returnMapClusterA c R β ν p.1 (unpackClusterY p.2)
            (bwdLinearProfile β (clusterExpand c (unpackClusterY p.2)) (unpackClusterA hK p.2)) s =
            bwdLinearProfile β
              (clusterExpand c (unpackClusterY (returnPhi hK c R β ν p.1 p.2)))
              (unpackClusterA hK (returnPhi hK c R β ν p.1 p.2)) s) := by
  intro uFP
  obtain ⟨hprops, _⟩ := isPartSyncFixedPoint_zero_step_props hK c hR hβ hν hcond hFP
  have hstep_ev : ∀ m : Fin K,
      ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP),
        let u_m := clusterReturnPhi hK c R β ν m.1 p
        let c_m := rotateDistPow hK c m.1
        StrictAnti (unpackClusterY u_m) ∧
        p.1 * (clusterPrefixMean hK c_m u_m + p.1) < unpackClusterA hK u_m ∧
        unpackClusterY u_m ⟨0, hK⟩ <
          R + ν * bwdAffineEval β (clusterPrefixMean hK c_m u_m) p.1 (unpackClusterA hK u_m) ∧
        p.1 < firingStepTime hK c_m R β ν p.1 u_m := by
    intro m
    obtain ⟨hanti0, hA0, hmax0, hΔ0⟩ := hprops m.1 m.isLt
    set c_m := rotateDistPow hK c m.1
    have hΦ_cd := contDiff_clusterReturnPhi hK c R β ν m.1
    have hΦ_cont : Continuous (clusterReturnPhi hK c R β ν m.1) := hΦ_cd.continuous
    have hcoord_cont : ∀ k : Fin K,
        Continuous (fun p : ℝ × (Fin K → ℝ) ↦ clusterReturnPhi hK c R β ν m.1 p k) :=
      fun k ↦ (continuous_apply k).comp hΦ_cont
    have hy_cont : ∀ k : Fin K,
        Continuous (fun p : ℝ × (Fin K → ℝ) ↦
          unpackClusterY (clusterReturnPhi hK c R β ν m.1 p) k) := fun k ↦ by
      by_cases hk : k.1 < K - 1
      · simpa [unpackClusterY_apply, hk] using hcoord_cont k
      · simpa [unpackClusterY_apply, hk] using continuous_const
    have hA_cont : Continuous (fun p : ℝ × (Fin K → ℝ) ↦
        unpackClusterA hK (clusterReturnPhi hK c R β ν m.1 p)) :=
      hcoord_cont ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
    have hm_cd : ContDiff ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦
        clusterPrefixMean hK c_m (clusterReturnPhi hK c R β ν m.1 p)) :=
      (contDiff_clusterPrefixMean hK c_m).comp (contDiff_fst.prodMk hΦ_cd)
    have hA_cd : ContDiff ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦
        unpackClusterA hK (clusterReturnPhi hK c R β ν m.1 p)) :=
      contDiff_pi.mp hΦ_cd ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
    have hAbwd_cont : Continuous (fun p : ℝ × (Fin K → ℝ) ↦
        bwdAffineEval β (clusterPrefixMean hK c_m (clusterReturnPhi hK c R β ν m.1 p))
          p.1 (unpackClusterA hK (clusterReturnPhi hK c R β ν m.1 p))) :=
      (contDiff_bwdAffineEval β hm_cd contDiff_fst hA_cd).continuous
    have hΔ_cont : Continuous (fun p : ℝ × (Fin K → ℝ) ↦
        firingStepTime hK c_m R β ν p.1 (clusterReturnPhi hK c R β ν m.1 p)) := by
      by_cases h2 : 2 ≤ K
      · simp only [firingStepTime, h2, ↓reduceDIte]; exact hcoord_cont ⟨K - 2, by omega⟩
      · simp only [firingStepTime, h2, ↓reduceDIte]
        exact continuous_const.add (continuous_const.mul hAbwd_cont)
    have hev_anti : ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP),
        StrictAnti (unpackClusterY (clusterReturnPhi hK c R β ν m.1 p)) := by
      have hpair : ∀ q : Fin K × Fin K,
          ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP),
            q.1 < q.2 →
              unpackClusterY (clusterReturnPhi hK c R β ν m.1 p) q.2 <
                unpackClusterY (clusterReturnPhi hK c R β ν m.1 p) q.1 := by
        intro q; by_cases hlt : q.1 < q.2
        · filter_upwards [((hy_cont q.2).continuousAt.eventually_lt (hy_cont q.1).continuousAt
            (hanti0 hlt))] with p hp _ using hp
        · exact Eventually.of_forall fun _ h ↦ absurd h hlt
      filter_upwards [eventually_all.mpr hpair] with p hp a b hab using hp (a, b) hab
    have hev_thr : ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP),
        p.1 * (clusterPrefixMean hK c_m (clusterReturnPhi hK c R β ν m.1 p) + p.1) <
          unpackClusterA hK (clusterReturnPhi hK c R β ν m.1 p) :=
      (continuous_fst.mul (hm_cd.continuous.add continuous_fst)).continuousAt.eventually_lt
        hA_cont.continuousAt (by simpa using hA0)
    have hev_max : ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP),
        unpackClusterY (clusterReturnPhi hK c R β ν m.1 p) ⟨0, hK⟩ <
          R + ν * bwdAffineEval β (clusterPrefixMean hK c_m (clusterReturnPhi hK c R β ν m.1 p))
            p.1 (unpackClusterA hK (clusterReturnPhi hK c R β ν m.1 p)) :=
      (hy_cont ⟨0, hK⟩).continuousAt.eventually_lt
        (continuous_const.add (continuous_const.mul hAbwd_cont)).continuousAt
        (by simpa using hmax0)
    have hev_Δ : ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP),
        p.1 < firingStepTime hK c_m R β ν p.1 (clusterReturnPhi hK c R β ν m.1 p) :=
      continuous_fst.continuousAt.eventually_lt hΔ_cont.continuousAt hΔ0
    filter_upwards [hev_anti, hev_thr, hev_max, hev_Δ] with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  filter_upwards [eventually_all.mpr hstep_ev] with p hp hp_nn
  rcases p with ⟨τ, u⟩
  refine returnPhi_eq_returnMapCluster hK c hR hβ hν.le hp_nn fun m hm ↦ ?_
  obtain ⟨hanti, hthr, hmax, hΔ⟩ := hp ⟨m, hm⟩
  refine ⟨hanti, ?_, hmax, hΔ.le⟩
  have hy_nn : ∀ k, 0 ≤ unpackClusterY (clusterReturnPhi hK c R β ν m (τ, u)) k := fun k ↦ by
    have := hanti.antitone (show k ≤ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from by
      change k.1 ≤ K - 1; omega)
    simpa using this
  refine bwdLinearProfile_nonneg hp_nn (clusterExpand_nonneg (c := rotateDistPow hK c m) hy_nn) ?_
  have hle := bwdThreshold_le_mul hβ hp_nn (clusterExpand_nonneg (c := rotateDistPow hK c m) hy_nn)
  rw [meanConc_clusterExpand_unpackClusterY hK] at hle
  exact hle.trans hthr.le

end Papers.arxiv_2405_07752
